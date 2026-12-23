/-
Two great circles that meet form no closed 1-manifold.
-/
import Canon.Lemmas.ComparisonTheorems.TameLink.CrossPolytope
import Canon.Lemmas.ComparisonTheorems.TameLink.Submanifold

/-!
# Two great circles with common points

Two great circles of the 3-sphere that meet are made up of edges of the cross-polytope, four of
which meet at each common point.  So their union is no closed 1-manifold.

## Main results

* `ComparisonTheorems.TameLink.not_isClosedManifold_crossingCircles`.
-/

open Metric Set

namespace ComparisonTheorems.TameLink

/-- The edges of the cross-polytope of `ℝ⁴` in the plane of the first and the third coordinate. -/
def crossingSquare : Finset (Finset (Fin 8)) := {{0, 2}, {2, 4}, {4, 6}, {6, 0}}

/-- These edges make up a great circle. -/
theorem iUnion_crossingSquare : ⋃ e ∈ crossingSquare, (crossPolytope 4).simplex e =
    {x | x.1 1 = 0 ∧ x.1 3 = 0} := by
  ext x
  have h0 := le_total 0 (x.1 0)
  have h2 := le_total 0 (x.1 2)
  simp only [crossingSquare, mem_iUnion₂, Finset.mem_insert, Finset.mem_singleton, exists_prop,
    exists_eq_or_imp, exists_eq_left, mem_simplex_crossPolytope_four, mem_ofPred_eq,
    le_antisymm_iff (α := ℝ)]
  simp
  tauto

/-- When edges cover a set, the edge whose vertices lie on every simplex through one of the points
is among them. -/
theorem pair_mem_of_forall {P : Finset (Finset (Fin 8))}
    {L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hP : ∀ e ∈ P, e.card = 2)
    (hU : ⋃ e ∈ P, (crossPolytope 4).simplex e = L) {x} (hx : x ∈ L) {a b : Fin 8} (hab : a ≠ b)
    (h : ∀ s : Finset (Fin 8), x ∈ (crossPolytope 4).simplex s → a ∈ s ∧ b ∈ s) :
    {a, b} ∈ P := by
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (hU.symm.subset hx)
  have hs : ({a, b} : Finset (Fin 8)) ⊆ e := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact h e hxe
  rwa [Finset.eq_of_subset_of_card_le hs (by rw [hP e he, Finset.card_pair hab])]

/-- **Crossing circles are no manifold.** The union of two great circles with common points is no
closed 1-manifold. -/
theorem not_isClosedManifold_crossingCircles : ¬ TopManifold.IsClosedManifold 1
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 2 = 0 ∧ x.1 3 = 0 ∨ x.1 1 = 0 ∧ x.1 3 = 0} := by
  intro h
  have hS : ((firstSquare ∪ crossingSquare : Finset (Finset (Fin 8))) : Set (Finset (Fin 8))) ⊆
      (crossPolytope 4).faces := by
    show ∀ e ∈ firstSquare ∪ crossingSquare,
      e.Nonempty ∧ ∀ i : Fin 4, Fin.castAdd 4 i ∈ e → Fin.natAdd 4 i ∉ e
    decide +kernel
  have hU : ⋃ e ∈ ((firstSquare ∪ crossingSquare : Finset (Finset (Fin 8))) : Set (Finset (Fin 8))),
      (crossPolytope 4).simplex e =
        {x | x.1 2 = 0 ∧ x.1 3 = 0 ∨ x.1 1 = 0 ∧ x.1 3 = 0} := by
    refine (Finset.set_biUnion_union _ _ _).trans ?_
    rw [iUnion_firstSquare, iUnion_crossingSquare]
    rfl
  obtain ⟨(P : Finset (Finset (Fin 8))), hP, h2, hPU⟩ :=
    (isClosedManifold_one_iff (crossPolytope 4)).1 ⟨⟨_, hS, hU⟩, h⟩
  have hn (i : Fin 4) (hi : i ≠ 0) (c : ℝ) (hc : c ^ 2 = (4 / 5) ^ 2) :
      (EuclideanSpace.single 0 (3 / 5) + EuclideanSpace.single i c : EuclideanSpace ℝ (Fin 4)) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real]
    simp [hi, hc, EuclideanSpace.inner_single_left]
    norm_num
  have hc := fun e he => (hP e he).2
  have m1 : {0, 1} ∈ P := pair_mem_of_forall hc hPU
    (x := ⟨_, hn 1 (by decide) (4 / 5) rfl⟩) (.inl (by simp)) (by decide) fun s hs => by
      have hs := mem_simplex_crossPolytope_four.1 hs
      exact ⟨by_contra fun h => absurd (hs.1.1 h) (by simp),
        by_contra fun h => absurd (hs.2.1.1 h) (by simp)⟩
  have m5 : {0, 5} ∈ P := pair_mem_of_forall hc hPU
    (x := ⟨_, hn 1 (by decide) (-(4 / 5)) (neg_sq _)⟩) (.inl (by simp)) (by decide) fun s hs => by
      have hs := mem_simplex_crossPolytope_four.1 hs
      exact ⟨by_contra fun h => absurd (hs.1.1 h) (by simp),
        by_contra fun h => absurd (hs.2.1.2 h) (by simp)⟩
  have m2 : {0, 2} ∈ P := pair_mem_of_forall hc hPU
    (x := ⟨_, hn 2 (by decide) (4 / 5) rfl⟩) (.inr (by simp)) (by decide) fun s hs => by
      have hs := mem_simplex_crossPolytope_four.1 hs
      exact ⟨by_contra fun h => absurd (hs.1.1 h) (by simp),
        by_contra fun h => absurd (hs.2.2.1.1 h) (by simp)⟩
  have h3 : ({{0, 1}, {0, 5}, {0, 2}} : Finset (Finset (Fin 8))) ⊆ {e ∈ P | 0 ∈ e} := by
    simp [Finset.insert_subset_iff, m1, m5, m2]
  have h4 := (Finset.card_le_card h3).trans_eq (h2 _ m1 (0 : Fin 8) (Finset.mem_insert_self _ _))
  exact absurd h4 (by decide)

end ComparisonTheorems.TameLink
