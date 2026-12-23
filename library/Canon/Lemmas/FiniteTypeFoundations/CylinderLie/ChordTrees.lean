/-
Trees as elements of the Drinfeld–Kohno Lie algebra.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordRoots
import Canon.Lemmas.ChordDiagram.DrinfeldKohno
import Canon.Lemmas.Jacobi.Forest.WordRelations
import Canon.Lemmas.Jacobi.TreeCount
import Canon.Lemmas.Algebra.Lie.FreeGraded

/-!
# Trees as elements of the Drinfeld–Kohno Lie algebra

A tree with `k` trivalent vertices whose legs are numbered by strands gives an element of degree
`k + 1` of the Drinfeld–Kohno Lie algebra: the word read from any leg `l`, the letter `q` standing
for the generator of the strands of `l` and `q`. It does not depend on `l`, it changes its sign
when a vertex is turned over and it satisfies IHX.

## Main results

* `ChordRoot.isInfinitesimalBraid_genFamily`: the generators have the relations.
* `ChordRoot.fromRoot_word_mem_gradedPart`: the degree of the element of a tree.
* `ChordRoot.fromRoot_word_conj_swap_slots`, `ChordRoot.fromRoot_word_ihx`: AS and IHX.
-/

noncomputable section

namespace FiniteTypeFoundations.ChordRoot

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The generators of the Drinfeld–Kohno Lie algebra have the relations of infinitesimal braids. -/
theorem isInfinitesimalBraid_genFamily :
    IsInfinitesimalBraid (genFamily (n := n) R) where
  symm p q _ := genFamily_comm R p q
  comm p q r s := lie_genFamily_of_disjoint R p q r s
  four p q r := lie_genFamily_add R p q r

/-- A bracketing read from a root outside it has as degree the number of its letters. -/
theorem fromRoot_mem_gradedPart {v : Fin n} {S : Finset (Fin n)}
    {K : FreeLieAlgebra R (Fin n)} (hK : Bracketing S K) (hv : v ∉ S) :
    fromRoot (genFamily R) v K ∈ gradedPart R n S.card := by
  induction hK with
  | of p =>
    have hvp : v ≠ p := by simpa using hv
    rw [FreeLieAlgebra.lift_of_apply, Finset.card_singleton, genFamily_of_ne R hvp]
    exact Submodule.mem_map_of_mem (FreeLieAlgebra.of_mem_gradedPart_one _)
  | @lie S T J K hST _ _ ihJ ihK =>
    simp only [Finset.mem_union, not_or] at hv
    rw [LieHom.map_lie, Finset.card_union_of_disjoint hST]
    obtain ⟨a, ha, ea⟩ := ihJ hv.1
    obtain ⟨b, hb, eb⟩ := ihK hv.2
    refine ⟨⁅a, b⁆, FreeLieAlgebra.lie_mem_gradedPart ha hb, ?_⟩
    rw [← ea, ← eb]
    exact LieHom.map_lie _ a b

variable {V L : Type*} [Fintype V] [Fintype L] {D : Jacobi.Diagram V L} {c : L → Fin n}

/-- The element of a tree with `k` trivalent vertices has degree `k + 1`. -/
theorem fromRoot_word_mem_gradedPart (hc : D.Connected) (hD : ¬ D.HasCycle)
    (hinj : Function.Injective c) (l : L) :
    fromRoot (genFamily R) (c l) (D.word R c (Sum.inr l)) ∈
      gradedPart R n (Fintype.card V + 1) := by
  classical
  have hr := Jacobi.Diagram.reads_card hD (Sum.inr l : Jacobi.HalfEdge V L)
  obtain ⟨hnd, hb⟩ := bracketing_word (R := R) hc hD hinj _ _ hr
  have hl := Jacobi.Diagram.notMem_leaves_inr hD (Fintype.card (Jacobi.HalfEdge V L)) l
  have h := fromRoot_mem_gradedPart hb (v := c l) (by
    rintro hmem
    obtain ⟨a, ha, e⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hmem)
    exact hl (hinj e ▸ ha))
  have hcard : Multiset.card (D.leaves (Fintype.card (Jacobi.HalfEdge V L)) (Sum.inr l)) + 1 =
      Fintype.card L := by
    have e := congrArg Multiset.card
      (Jacobi.Diagram.edgeLeaves_eq_univ hc hD (Sum.inr l : Jacobi.HalfEdge V L))
    rw [Jacobi.Diagram.edgeLeaves, Multiset.card_add,
      Jacobi.Diagram.card_halfEdge_eq_succ (Sum.inr l : Jacobi.HalfEdge V L),
      Jacobi.Diagram.leaves_succ_of_inr D _ (D.pair_pair (Sum.inr l)),
      Multiset.card_singleton] at e
    rw [Jacobi.Diagram.card_halfEdge_eq_succ (Sum.inr l : Jacobi.HalfEdge V L)]
    exact e
  rw [Multiset.toFinset_card_of_nodup (hnd.map hinj), Multiset.card_map] at h
  have h2 := Jacobi.Diagram.card_add_two_eq_card hc hD
  rwa [show Multiset.card (D.leaves (Fintype.card (Jacobi.HalfEdge V L)) (Sum.inr l)) =
    Fintype.card V + 1 by omega] at h

variable [DecidableEq V] [DecidableEq L]

/-- **AS for the element of a tree.** -/
theorem fromRoot_word_conj_swap_slots (hc : D.Connected) (hD : ¬ D.HasCycle) (v : V)
    {i j : Fin 3} (hij : i ≠ j) (l : L) :
    fromRoot (genFamily R) (c l)
        ((D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).word R c (Sum.inr l)) =
      -fromRoot (genFamily R) (c l) (D.word R c (Sum.inr l)) := by
  rw [Jacobi.Diagram.word_conj_swap_slots_of_linked hD c v hij (hc.2 _ _), map_neg]

/-- **IHX for the element of a tree.** -/
theorem fromRoot_word_ihx (hc : D.Connected) (hD : ¬ D.HasCycle) {v w : V} (hvw : v ≠ w)
    (hp : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (l : L) :
    fromRoot (genFamily R) (c l) (D.word R c (Sum.inr l)) =
      fromRoot (genFamily R) (c l)
          ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).word R c (Sum.inr l)) +
        fromRoot (genFamily R) (c l)
          ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).word R c (Sum.inr l)) := by
  rw [← map_add, ← Jacobi.Diagram.word_conj_swap_ihx_of_linked hD c hvw hp (hc.2 _ _)]

end FiniteTypeFoundations.ChordRoot
