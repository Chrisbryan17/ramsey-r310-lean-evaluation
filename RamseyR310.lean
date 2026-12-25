import Mathlib

open scoped BigOperators

namespace RamseyR310

abbrev V41 := Fin 41

def antiSet (G : SimpleGraph V41) (v : V41) : Set V41 :=
  {w | w ∉ G.neighborSet v ∧ w ≠ v}

def antiNeighborhood (G : SimpleGraph V41) (v : V41) :
    SimpleGraph (antiSet G v) :=
  SimpleGraph.induce (antiSet G v) G

instance antiNeighborhoodDecidableRel
    (G : SimpleGraph V41) [DecidableRel G.Adj] (v : V41) :
    DecidableRel (antiNeighborhood G v).Adj := by
  unfold antiNeighborhood
  infer_instance

def Ramsey39Bound : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α]
      (H : SimpleGraph α) [DecidableRel H.Adj],
    H.CliqueFree 3 → H.indepNum ≤ 8 → Fintype.card α ≤ 35

theorem degree_le_indepNum_of_triangleFree
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (v : V41) :
    G.degree v ≤ G.indepNum := by
  have hN : G.IsIndepSet ↑(G.neighborFinset v) := by
    simpa using (G.isIndepSet_neighborSet_of_triangleFree htri v)
  simpa using
    (SimpleGraph.IsIndepSet.card_le_indepNum
      (G := G) (t := G.neighborFinset v) hN)

theorem degree_le_nine
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hα : G.indepNum ≤ 9) (v : V41) :
    G.degree v ≤ 9 := by
  exact le_trans (degree_le_indepNum_of_triangleFree G htri v) hα

theorem antiNeighborhood_cliqueFree
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (v : V41) :
    (antiNeighborhood G v).CliqueFree 3 := by
  intro t ht
  have ht' : (((⊤ : G.Subgraph).induce (antiSet G v)).coe).IsNClique 3 t := by
    simpa [antiNeighborhood, SimpleGraph.induce_eq_coe_induce_top] using ht
  exact htri _ <|
    SimpleGraph.IsNClique.of_induce
      (G := G) (S := (⊤ : G.Subgraph)) (F := antiSet G v) ht'

theorem antiNeighborhood_indepNum_le_eight
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (hα : G.indepNum ≤ 9) (v : V41) :
    (antiNeighborhood G v).indepNum ≤ 8 := by
  classical
  let e : antiSet G v ↪ V41 :=
    ⟨Subtype.val, by
      intro a b h
      exact Subtype.ext h⟩
  rcases SimpleGraph.exists_isNIndepSet_indepNum (G := antiNeighborhood G v) with ⟨s, hs⟩
  let t : Finset V41 := Finset.map e s
  have hs' :
      (((⊤ : G.Subgraph).induce (antiSet G v)).coe).IsNIndepSet
        (antiNeighborhood G v).indepNum s := by
    simpa [antiNeighborhood, SimpleGraph.induce_eq_coe_induce_top] using hs
  have hsG : G.IsNIndepSet (antiNeighborhood G v).indepNum t := by
    simpa [t] using
      ((SimpleGraph.isNIndepSet_induce
        (G := G) (F := antiSet G v)
        (s := s) (n := (antiNeighborhood G v).indepNum)).mp hs')

  have hv_not_mem_t : v ∉ t := by
    intro hv
    rcases Finset.mem_map.mp hv with ⟨w, hw, hwv⟩
    exact w.2.2 (by simpa using hwv)

  have hnot_adj_v_of_mem_t : ∀ b : V41, b ∈ t → ¬ G.Adj v b := by
    intro b hb
    rcases Finset.mem_map.mp hb with ⟨w, hw, rfl⟩
    exact fun hAdj => w.2.1 (by simpa using hAdj)

  have hIndep_insert_set : G.IsIndepSet (insert v (↑t : Set V41)) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | ha'
    · rcases Set.mem_insert_iff.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hnot_adj_v_of_mem_t b hb'
    · rcases Set.mem_insert_iff.mp hb with rfl | hb'
      · intro hAdj
        exact hnot_adj_v_of_mem_t a ha' (G.symm hAdj)
      · exact hsG.isIndepSet ha' hb' hab

  have hIndep_insert : G.IsIndepSet ↑(insert v t) := by
    simpa [t] using hIndep_insert_set

  have hbound : (insert v t).card ≤ G.indepNum := by
    exact SimpleGraph.IsIndepSet.card_le_indepNum
      (G := G) (t := insert v t) hIndep_insert

  have htcard : t.card = (antiNeighborhood G v).indepNum := by
    simpa [t] using hs.card_eq

  have hcard_insert : (insert v t).card = (antiNeighborhood G v).indepNum + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_mem_t, htcard]

  omega

lemma antiSet_toFinset
    (G : SimpleGraph V41) [DecidableRel G.Adj] (v : V41) :
    (antiSet G v).toFinset = Finset.univ.erase v \ G.neighborFinset v := by
  ext w
  simp [antiSet, G.mem_neighborFinset, and_comm]

theorem card_antiSet
    (G : SimpleGraph V41) [DecidableRel G.Adj] (v : V41) :
    Fintype.card (antiSet G v) = 40 - G.degree v := by
  classical
  rw [← Set.toFinset_card]
  rw [antiSet_toFinset]
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro w hw
    simp [Finset.mem_erase]
    intro h
    subst w
    rw [G.mem_neighborFinset] at hw
    exact G.loopless.irrefl v hw

  rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
    G.card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin]

theorem degree_ge_five_of_Ramsey39
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hα : G.indepNum ≤ 9)
    (hR39 : Ramsey39Bound)
    (v : V41) :
    5 ≤ G.degree v := by
  have hAtri : (antiNeighborhood G v).CliqueFree 3 :=
    antiNeighborhood_cliqueFree G htri v
  have hAα : (antiNeighborhood G v).indepNum ≤ 8 :=
    antiNeighborhood_indepNum_le_eight G hα v
  have hAcard : Fintype.card (antiSet G v) ≤ 35 :=
    hR39 (H := antiNeighborhood G v) hAtri hAα
  have hcard : Fintype.card (antiSet G v) = 40 - G.degree v :=
    card_antiSet G v
  omega

theorem not_regular_degree_nine
    (G : SimpleGraph V41) [DecidableRel G.Adj] :
    ¬ G.IsRegularOfDegree 9 := by
  intro hreg
  have hsum : (∑ x : V41, G.degree x) = 41 * 9 := by
    simp [SimpleGraph.IsRegularOfDegree.degree_eq hreg]
  have hEven : Even (∑ x : V41, G.degree x) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hOdd : ¬ Even (41 * 9) := by
    decide
  exact hOdd (hsum ▸ hEven)

theorem exists_degree_le_eight
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hα : G.indepNum ≤ 9) :
    ∃ v : V41, G.degree v ≤ 8 := by
  by_contra h
  push_neg at h
  have hupper : ∀ v : V41, G.degree v ≤ 9 := fun v =>
    degree_le_nine G htri hα v
  have hreg : G.IsRegularOfDegree 9 := by
    intro v
    exact le_antisymm (hupper v) (h v)
  exact not_regular_degree_nine G hreg

theorem degree_window
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hα : G.indepNum ≤ 9)
    (hR39 : Ramsey39Bound) :
    ∀ v : V41, 5 ≤ G.degree v ∧ G.degree v ≤ 9 := by
  intro v
  constructor
  · exact degree_ge_five_of_Ramsey39 G htri hα hR39 v
  · exact degree_le_nine G htri hα v

theorem antiNeighborhood_card_interval
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hα : G.indepNum ≤ 9)
    (hR39 : Ramsey39Bound)
    (v : V41) :
    31 ≤ Fintype.card (antiSet G v) ∧ Fintype.card (antiSet G v) ≤ 35 := by
  have hv : 5 ≤ G.degree v ∧ G.degree v ≤ 9 :=
    degree_window G htri hα hR39 v
  have hcard : Fintype.card (antiSet G v) = 40 - G.degree v :=
    card_antiSet G v
  omega

def IsR310Witness (G : SimpleGraph V41) [DecidableRel G.Adj] : Prop :=
  G.CliqueFree 3 ∧ G.indepNum ≤ 9

theorem exists_root_degree_interval
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hα : G.indepNum ≤ 9)
    (hR39 : Ramsey39Bound) :
    ∃ v : V41, 5 ≤ G.degree v ∧ G.degree v ≤ 8 := by
  rcases exists_degree_le_eight G htri hα with ⟨v, hv8⟩
  have hv5 : 5 ≤ G.degree v :=
    (degree_window G htri hα hR39 v).1
  exact ⟨v, hv5, hv8⟩

theorem exists_root_antineighborhood_interval
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hα : G.indepNum ≤ 9)
    (hR39 : Ramsey39Bound) :
    ∃ v : V41, 32 ≤ Fintype.card (antiSet G v) ∧
      Fintype.card (antiSet G v) ≤ 35 := by
  rcases exists_root_degree_interval G htri hα hR39 with ⟨v, hv5, hv8⟩
  have hcard : Fintype.card (antiSet G v) = 40 - G.degree v :=
    card_antiSet G v
  refine ⟨v, ?_, ?_⟩
  · omega
  · omega

theorem exists_root_r39_candidate
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hα : G.indepNum ≤ 9)
    (hR39 : Ramsey39Bound) :
    ∃ v : V41,
      (antiNeighborhood G v).CliqueFree 3 ∧
      (antiNeighborhood G v).indepNum ≤ 8 ∧
      32 ≤ Fintype.card (antiSet G v) ∧
      Fintype.card (antiSet G v) ≤ 35 := by
  rcases exists_root_antineighborhood_interval G htri hα hR39 with ⟨v, h32, h35⟩
  refine ⟨v, ?_, ?_, h32, h35⟩
  · exact antiNeighborhood_cliqueFree G htri v
  · exact antiNeighborhood_indepNum_le_eight G hα v

structure RootCandidate (G : SimpleGraph V41) [DecidableRel G.Adj] where
  v : V41
  hdeg5 : 5 ≤ G.degree v
  hdeg8 : G.degree v ≤ 8
  htri : (antiNeighborhood G v).CliqueFree 3
  hα : (antiNeighborhood G v).indepNum ≤ 8
  h32 : 32 ≤ Fintype.card (antiSet G v)
  h35 : Fintype.card (antiSet G v) ≤ 35

theorem exists_rootCandidate
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hα : G.indepNum ≤ 9)
    (hR39 : Ramsey39Bound) :
    Nonempty (RootCandidate G) := by
  rcases exists_root_r39_candidate G htri hα hR39 with
    ⟨v, hAtri, hAα, h32, h35⟩
  have hcard : Fintype.card (antiSet G v) = 40 - G.degree v :=
    card_antiSet G v
  have hdeg5 : 5 ≤ G.degree v := by
    omega
  have hdeg8 : G.degree v ≤ 8 := by
    omega
  exact ⟨⟨v, hdeg5, hdeg8, hAtri, hAα, h32, h35⟩⟩

structure AbstractRootCandidate where
  A : Type
  instFintypeA : Fintype A
  instDecEqA : DecidableEq A
  H : SimpleGraph A
  instDecRelH : DecidableRel H.Adj
  htri : H.CliqueFree 3
  hα : H.indepNum ≤ 8
  h32 : 32 ≤ Fintype.card A
  h35 : Fintype.card A ≤ 35

attribute [instance] AbstractRootCandidate.instFintypeA
attribute [instance] AbstractRootCandidate.instDecEqA
attribute [instance] AbstractRootCandidate.instDecRelH

noncomputable def RootCandidate.toAbstract
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (rc : RootCandidate G) :
    AbstractRootCandidate := by
  classical
  refine
    { A := antiSet G rc.v
      instFintypeA := CategoryTheory.FinCategory.fintypeObj
      instDecEqA := inferInstance
      H := antiNeighborhood G rc.v
      instDecRelH := antiNeighborhoodDecidableRel G rc.v
      htri := rc.htri
      hα := rc.hα
      h32 := rc.h32
      h35 := rc.h35 }

structure GlueData
    (A : Type) [Fintype A] [DecidableEq A]
    (H : SimpleGraph A) [DecidableRel H.Adj] where
  B : Type
  instFintypeB : Fintype B
  instDecEqB : DecidableEq B
  hB5 : 5 ≤ Fintype.card B
  hB8 : Fintype.card B ≤ 8
  nbrSet : B → Set A
  indep_nbrSet : ∀ b, H.IsIndepSet (nbrSet b)

attribute [instance] GlueData.instFintypeB
attribute [instance] GlueData.instDecEqB

theorem card_neighborSubtype_eq_degree
    (G : SimpleGraph V41) [DecidableRel G.Adj] (v : V41) :
    Fintype.card {w // w ∈ G.neighborSet v} = G.degree v := by
  exact G.card_neighborSet_eq_degree (v := v)

noncomputable def rootCandidate_to_glueData
    (G : SimpleGraph V41) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (rc : RootCandidate G) :
    @GlueData
      (antiSet G rc.v)
      CategoryTheory.FinCategory.fintypeObj
      inferInstance
      (antiNeighborhood G rc.v)
      (antiNeighborhoodDecidableRel G rc.v) := by
  classical
  letI : Fintype (antiSet G rc.v) := CategoryTheory.FinCategory.fintypeObj
  letI : DecidableEq (antiSet G rc.v) := inferInstance
  letI : DecidableRel (antiNeighborhood G rc.v).Adj := antiNeighborhoodDecidableRel G rc.v
  have hcardB : Fintype.card {w // w ∈ G.neighborSet rc.v} = G.degree rc.v := by
    exact card_neighborSubtype_eq_degree G rc.v
  refine @GlueData.mk
    (antiSet G rc.v)
    CategoryTheory.FinCategory.fintypeObj
    inferInstance
    (antiNeighborhood G rc.v)
    (antiNeighborhoodDecidableRel G rc.v)
    {w // w ∈ G.neighborSet rc.v}
    (G.neighborSetFintype rc.v)
    inferInstance
    (by
      rw [hcardB]
      exact rc.hdeg5)
    (by
      rw [hcardB]
      exact rc.hdeg8)
    (fun u => {x | G.Adj u.1 x.1})
    ?_
  intro u
  rw [SimpleGraph.isIndepSet_iff]
  intro a ha b hb hab habA
  have habG : G.Adj a.1 b.1 := by
    simpa [antiNeighborhood] using habA
  exact htri {u.1, a.1, b.1} <|
    SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, habG⟩

namespace GlueData

variable {A : Type} [Fintype A] [DecidableEq A]
variable {H : SimpleGraph A} [DecidableRel H.Adj]

abbrev ExtV (gd : GlueData A H) := Option (gd.B ⊕ A)

def root (gd : GlueData A H) : gd.ExtV := none

def nbr (gd : GlueData A H) (b : gd.B) : gd.ExtV := some (Sum.inl b)

def anti (gd : GlueData A H) (a : A) : gd.ExtV := some (Sum.inr a)

def preAdj (gd : GlueData A H) : gd.ExtV → gd.ExtV → Prop
  | none, some (Sum.inl _) => True
  | some (Sum.inl b), some (Sum.inr a) => a ∈ gd.nbrSet b
  | some (Sum.inr a₁), some (Sum.inr a₂) => H.Adj a₁ a₂
  | _, _ => False

noncomputable instance preAdjDecidableRel (gd : GlueData A H) :
    DecidableRel gd.preAdj := by
  classical
  intro x y
  cases x <;> cases y <;> dsimp [GlueData.preAdj] <;> infer_instance

noncomputable def extensionGraph (gd : GlueData A H) : SimpleGraph gd.ExtV :=
  SimpleGraph.fromRel gd.preAdj

noncomputable instance extensionGraphDecidableRel (gd : GlueData A H) :
    DecidableRel (gd.extensionGraph).Adj := by
  unfold GlueData.extensionGraph
  infer_instance

@[simp] theorem root_ne_nbr (gd : GlueData A H) (b : gd.B) :
    gd.root ≠ gd.nbr b := by
  simp [GlueData.root, GlueData.nbr]

@[simp] theorem root_ne_anti (gd : GlueData A H) (a : A) :
    gd.root ≠ gd.anti a := by
  simp [GlueData.root, GlueData.anti]

@[simp] theorem nbr_ne_anti (gd : GlueData A H) (b : gd.B) (a : A) :
    gd.nbr b ≠ gd.anti a := by
  simp [GlueData.nbr, GlueData.anti]

@[simp] theorem adj_root_nbr (gd : GlueData A H) (b : gd.B) :
    (gd.extensionGraph).Adj (gd.root) (gd.nbr b) := by
  simp [GlueData.extensionGraph, GlueData.preAdj, GlueData.root, GlueData.nbr,
    SimpleGraph.fromRel_adj]

@[simp] theorem not_adj_root_anti (gd : GlueData A H) (a : A) :
    ¬ (gd.extensionGraph).Adj (gd.root) (gd.anti a) := by
  simp [GlueData.extensionGraph, GlueData.preAdj, GlueData.root, GlueData.anti,
    SimpleGraph.fromRel_adj]

@[simp] theorem not_adj_nbr_nbr (gd : GlueData A H) (b₁ b₂ : gd.B) :
    ¬ (gd.extensionGraph).Adj (gd.nbr b₁) (gd.nbr b₂) := by
  intro hAdj
  rw [GlueData.extensionGraph, SimpleGraph.fromRel_adj] at hAdj
  simpa [GlueData.nbr, GlueData.preAdj] using hAdj.2

@[simp] theorem adj_nbr_anti_iff
    (gd : GlueData A H) (b : gd.B) (a : A) :
    (gd.extensionGraph).Adj (gd.nbr b) (gd.anti a) ↔ a ∈ gd.nbrSet b := by
  simp [GlueData.extensionGraph, GlueData.preAdj, GlueData.nbr, GlueData.anti,
    SimpleGraph.fromRel_adj]

@[simp] theorem adj_anti_anti_iff
    (gd : GlueData A H) (a₁ a₂ : A) :
    (gd.extensionGraph).Adj (gd.anti a₁) (gd.anti a₂) ↔ H.Adj a₁ a₂ := by
  constructor
  · intro hAdj
    rw [GlueData.extensionGraph, SimpleGraph.fromRel_adj] at hAdj
    rcases hAdj with ⟨_, hAdj | hAdj⟩
    · simpa [GlueData.anti, GlueData.preAdj] using hAdj
    · exact H.symm <| by simpa [GlueData.anti, GlueData.preAdj] using hAdj
  · intro hAdj
    rw [GlueData.extensionGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl ?_⟩
    intro hEq
    have hEq' : a₁ = a₂ := by
      simpa [GlueData.anti] using hEq
    subst hEq'
    exact H.loopless.irrefl _ hAdj
    simpa [GlueData.anti, GlueData.preAdj] using hAdj

theorem extensionGraph_has_expected_blocks
    (gd : GlueData A H) :
    (∀ b, (gd.extensionGraph).Adj gd.root (gd.nbr b)) ∧
    (∀ a, ¬ (gd.extensionGraph).Adj gd.root (gd.anti a)) ∧
    (∀ b₁ b₂, ¬ (gd.extensionGraph).Adj (gd.nbr b₁) (gd.nbr b₂)) ∧
    (∀ b a, (gd.extensionGraph).Adj (gd.nbr b) (gd.anti a) ↔ a ∈ gd.nbrSet b) ∧
    (∀ a₁ a₂, (gd.extensionGraph).Adj (gd.anti a₁) (gd.anti a₂) ↔ H.Adj a₁ a₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b
    simp
  · intro a
    simp
  · intro b₁ b₂
    simp
  · intro b a
    simp
  · intro a₁ a₂
    simp

end GlueData

end RamseyR310
