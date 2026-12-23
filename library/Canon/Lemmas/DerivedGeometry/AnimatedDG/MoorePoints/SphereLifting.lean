import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.MooreEquivalence

/-!
# Surjective Moore equivalences lift spheres

A map of simplicial abelian groups that is surjective in every dimension and a Moore equivalence
has a kernel without homotopy, so a simplex of the target whose faces lift to a compatible family
lifts to a simplex with these faces.

## Main results

* `DerivedGeometry.IsMooreEquivalence.exists_preimage_faceZero`
* `DerivedGeometry.IsMooreEquivalence.exists_lift_faces`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

variable {E B : SimplicialObject AddCommGrpCat.{u}} {g : E ⟶ B}

/-- A simplex without faces over zero is the face `0` of a simplex over zero whose other faces
vanish. -/
theorem IsMooreEquivalence.exists_preimage_faceZero (hg : IsMooreEquivalence g)
    (hs : ∀ d, Function.Surjective (g.app d)) {n : ℕ} {z : E _⦋n⦌} (hz : HasNoFaces z)
    (hz₀ : g.app _ z = 0) :
    ∃ u : E _⦋n + 1⦌, g.app _ u = 0 ∧ E.δ 0 u = z ∧ ∀ j, j ≠ 0 → E.δ j u = 0 := by
  obtain ⟨u, hu₀, hu⟩ := hg.injective z hz (hz₀.symm ▸ IsMooreNull.zero)
  have hr : HasNoFaces (g.app _ u) := fun l => by
    rw [← app_δ_apply]
    by_cases hl : l = 0
    · rw [hl, hu₀, hz₀]
    · rw [hu l hl, map_zero]
  obtain ⟨a, ha, t, ht₀, ht⟩ := hg.surjective _ hr
  obtain ⟨v, hv, hv'⟩ := exists_preimage_horn g 0 (hs _) ht
  have hv₀ : HasNoFaces (E.δ 0 v) := hasNoFaces_δ_zero hv'
  refine ⟨u - a - E.δ 0 v, ?_, ?_, fun j hj => ?_⟩
  · rw [map_sub, map_sub, app_δ_apply, hv, ht₀, sub_self]
  · rw [map_sub, map_sub, hu₀, ha 0, hv₀ 0, sub_zero, sub_zero]
  · rw [map_sub, map_sub, hu j hj, ha j, hv₀ j, sub_zero, sub_zero]

/-- A compatible family over the faces of a simplex is the family of faces of a simplex over
it. -/
theorem IsMooreEquivalence.exists_lift_faces (hg : IsMooreEquivalence g)
    (hs : ∀ d, Function.Surjective (g.app d)) {n : ℕ} {x : Fin (n + 2) → E _⦋n⦌}
    (hx : IsSphere x) {y : B _⦋n + 1⦌} (hy : ∀ j, g.app _ (x j) = B.δ j y) :
    ∃ v : E _⦋n + 1⦌, g.app _ v = y ∧ ∀ j, E.δ j v = x j := by
  obtain ⟨e, he⟩ := exists_horn_eq (hx.isHorn 0)
  obtain ⟨w, hw, hw'⟩ := exists_preimage_horn g 0 (hs _) (w := y - g.app _ e) fun j hj => by
    rw [map_sub, ← app_δ_apply, he j hj, hy, sub_self]
  have he' : ∀ j, j ≠ 0 → E.δ j (e + w) = x j := fun j hj => by
    rw [map_add, he j hj, hw' j hj, add_zero]
  have hgv : g.app _ (e + w) = y := by rw [map_add, hw, add_sub_cancel]
  obtain ⟨u, hu, hu₀, hu'⟩ := hg.exists_preimage_faceZero hs (hasNoFaces_sub hx he') (by
    rw [map_sub, app_δ_apply, hgv, hy, sub_self])
  refine ⟨e + w + u, by rw [map_add, hgv, hu, add_zero], fun j => ?_⟩
  rw [map_add]
  by_cases hj : j = 0
  · rw [hj, hu₀, add_sub_cancel]
  · rw [he' j hj, hu' j hj, add_zero]

end DerivedGeometry
