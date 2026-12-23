/-
Abelian representations of the central extension of a surface group.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli

/-!
# Commuting values on the generators of the extended surface group

Pairwise commuting elements of a group, one for each standard generator of the surface group, are
the values of a homomorphism of its central extension that kills the central generator.
-/

namespace FlatConnection

/-- Pairwise commuting values on the standard generators extend to a homomorphism of the central
extension of the surface group that sends the central generator to `1`. -/
theorem exists_extensionHom_of_commute {g : ℕ} {G : Type*} [Group G] (v : Fin g × Fin 2 → G)
    (hv : ∀ x y, Commute (v x) (v y)) :
    ∃ h : SurfaceGroupExtension g →* G, h (SurfaceGroupExtension.centre g) = 1 ∧
      ∀ x, h (PresentedGroup.of (some x)) = v x := by
  have hword : ∀ L : List (Fin g), ((L.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]).map
        fun y => cond y.2 (v y.1) (v y.1)⁻¹).prod = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, mul_one]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cond]
      rw [← mul_assoc, (hv (i, 0) (i, 1)).eq]
      group
  have hrels : ∀ r ∈ surfaceExtensionRels g,
      FreeGroup.lift (fun o : Option (Fin g × Fin 2) => o.elim 1 v) r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_none, inv_one, mul_one,
        FreeGroup.map.mk, FreeGroup.lift_mk, List.map_map]
      exact hword _
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_none, Option.elim_some,
        one_mul, inv_one, mul_one, mul_inv_cancel]
  exact ⟨PresentedGroup.toGroup hrels, PresentedGroup.toGroup.of hrels,
    fun x => PresentedGroup.toGroup.of hrels⟩

end FlatConnection
