import Canon.Coxeter.TitsConjecture
import Canon.GroupTheory.Coxeter.Examples
import Canon.GroupTheory.Coxeter.Graph
import Canon.GroupTheory.RightAngledArtinGroup
import Canon.Lemmas.Coxeter.ArtinTits

/-!
# Tests for the commutation graph of a Coxeter matrix

* it is the complement of the Coxeter graph, and it restricts to induced subgraphs;
* the types `A`, the dihedral types with entry `2` and `∞`, and every simple graph as a
  commutation graph;
* adjacent indices give commuting generators of the Artin group, and for a right-angled Coxeter
  matrix the Artin group is the right-angled Artin group of the commutation graph.
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The commutation graph is the complement of the Coxeter graph. -/
theorem commutationGraph_eq_compl_graph : M.commutationGraph = M.graphᶜ := by
  ext i j
  simp only [commutationGraph, SimpleGraph.compl_adj, graph_adj]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Restricting the matrix gives the induced subgraph. -/
theorem commutationGraph_restrict (I : Set B) :
    (M.restrict I).commutationGraph = M.commutationGraph.induce I := by
  ext i j
  rfl

/-- In type `A` the commuting pairs are those that are at least two apart. -/
theorem commutationGraph_A_adj (n : ℕ) (i j : Fin n) :
    (CoxeterMatrix.A n).commutationGraph.Adj i j ↔ i.val + 1 < j.val ∨ j.val + 1 < i.val := by
  show (if i = j then 1 else if _ then 3 else 2) = 2 ↔ _
  by_cases h : i = j
  · subst h; simp
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    rw [if_neg h]
    split_ifs with h3 <;> simp <;> omega

/-- In type `A₃` the outer generators commute and neighbours do not. -/
theorem commutationGraph_A_three :
    (CoxeterMatrix.A 3).commutationGraph.Adj 0 2 ∧
      ¬ (CoxeterMatrix.A 3).commutationGraph.Adj 0 1 := by
  rw [commutationGraph_A_adj, commutationGraph_A_adj]
  decide

/-- An entry `∞` gives no edge. -/
theorem commutationGraph_infiniteDihedral : infiniteDihedral.commutationGraph = ⊥ := by
  ext i j
  simp only [commutationGraph, SimpleGraph.bot_adj, iff_false]
  by_cases h : i = j
  · subst h; simp
  · simp [infiniteDihedral, h]

/-- An entry `2` gives an edge. -/
theorem commutationGraph_dihedral_two : (dihedral 2 le_rfl).commutationGraph = ⊤ := by
  ext i j
  simp only [commutationGraph, SimpleGraph.top_adj]
  by_cases h : i = j
  · subst h; simp
  · simp [dihedral, h]

/-- An entry `4` gives no edge. -/
theorem not_commutationGraph_B_two_adj : ¬ (CoxeterMatrix.B 2).commutationGraph.Adj 0 1 := by
  simp [commutationGraph, CoxeterMatrix.B]

/-- Every simple graph is the commutation graph of a Coxeter matrix. -/
theorem exists_commutationGraph_eq (G : SimpleGraph B) :
    ∃ M : CoxeterMatrix B, M.commutationGraph = G := by
  refine ⟨ofSimpleGraph Gᶜ, ?_⟩
  ext i j
  by_cases h : i = j
  · subst h; simp
  · by_cases hG : G.Adj i j <;>
      simp [commutationGraph, ofSimpleGraph, h, hG, SimpleGraph.compl_adj]

/-- Adjacent indices give commuting generators of the Artin group. -/
theorem commute_of_commutationGraph_adj {i j : B} (h : M.commutationGraph.Adj i j) :
    Commute (M.braidGenerator i) (M.braidGenerator j) :=
  M.braidGenerator_commute h

/-- For a right-angled Coxeter matrix the Artin group is the right-angled Artin group of the
commutation graph, generator by generator. -/
theorem rightAngledArtinGroup_commutationGraph_equiv (hM : M.IsRightAngled) :
    ∃ e : M.commutationGraph.RightAngledArtinGroup ≃* M.BraidGroup,
      ∀ i, e (M.commutationGraph.artinGenerator i) = M.braidGenerator i := by
  let G := M.commutationGraph
  have comm : ∀ {i j}, G.Adj i j → G.artinGenerator i * G.artinGenerator j =
      G.artinGenerator j * G.artinGenerator i := by
    intro i j h
    have e := PresentedGroup.one_of_mem (rels := G.edgeCommutators)
      (show FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ ∈
        G.edgeCommutators from ⟨i, j, h, rfl⟩)
    simp only [map_mul, map_inv] at e
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)
  let φ : G.RightAngledArtinGroup →* M.BraidGroup :=
    PresentedGroup.toGroup (rels := G.edgeCommutators) (f := M.braidGenerator) (by
      rintro r ⟨i, j, h, rfl⟩
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [(M.braidGenerator_commute h).eq, mul_inv_cancel_right, mul_inv_cancel])
  let ψ : M.BraidGroup →* G.RightAngledArtinGroup :=
    BraidGroup.lift G.artinGenerator fun i j => by
      by_cases h : i = j
      · rw [h]
      · rcases hM i j h with h2 | h2
        · have e : M i j = 2 := by
            by_cases h0 : M i j = 0
            · simp [entryENat, h0] at h2
            · exact_mod_cast (by simpa [entryENat, h0] using h2 : ((M i j : ℕ) : ℕ∞) = ((2 : ℕ) : ℕ∞))
          simp only [CoxeterSystem.braidWord, M.symmetric j i, e, CoxeterSystem.alternatingWord,
            List.concat_eq_append, List.nil_append, List.cons_append, List.map_cons,
            List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          exact comm e
        · have e : M i j = 0 := by
            by_contra h0
            simp [entryENat, h0] at h2
          simp [CoxeterSystem.braidWord, M.symmetric j i, e, CoxeterSystem.alternatingWord]
  refine ⟨MonoidHom.toMulEquiv φ ψ ?_ ?_,
    fun i => show φ (G.artinGenerator i) = M.braidGenerator i from PresentedGroup.toGroup.of _⟩
  · refine PresentedGroup.ext fun i => ?_
    show ψ (φ (G.artinGenerator i)) = G.artinGenerator i
    rw [show φ (G.artinGenerator i) = M.braidGenerator i from PresentedGroup.toGroup.of _]
    exact BraidGroup.lift_braidGenerator _ _ i
  · refine BraidGroup.hom_ext fun i => ?_
    show φ (ψ (M.braidGenerator i)) = M.braidGenerator i
    rw [BraidGroup.lift_braidGenerator]
    exact PresentedGroup.toGroup.of _

end CoxeterMatrix
