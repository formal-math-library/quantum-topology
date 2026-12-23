/-
The cylinder over a collared bordism, a bordism from the bordism to itself.
-/
import Canon.Bordism.TwoBordism
import Canon.Bordism.SideCollar
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Bordism.CylinderOrientation

/-!
# The cylinder over a bordism

For a bordism `S` from `M` to `N`, the cylinder `[0, 1] × S` is a bordism from `S` to `S`: it
represents the identity 2-morphism of `S` in the bordism bicategory.

## Main definitions

* `BordismB.TwoBordism.cylinder S`: the cylinder `[0, 1] × S`, from `S` to `S`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The cylinder over a bordism `S` from `M` to `N`, a bordism from `S` to `S`.  Its manifold is
the product `[0, 1] × S`, segment first, with the product of the standard orientation of the
segment and the orientation of `S`.  The source is `{0} × S`, with collar
`(t, p) ↦ (t / (1 + 2 t), p)`; the target is `{1} × S`, with collar
`(t, p) ↦ (1 - t / (1 + 2 t), p)`.  The sides are `[0, 1] × ∂S`: the collar of the side over `M`
sends `(t, (u, x))` to `(u, S.inCollar (t, x))`, and the collar of the side over `N` sends
`(t, (u, y))` to `(u, S.outCollar (t, y))`.

See more: schommer-pries-thesis-2d-extended-tqft p.209
See more: carqueville-runkel-introductory-lectures-tqft p.33
Convention: the identity of `S` among the oriented bordisms between bordisms of the second source; the segment comes first, segment times `S` for the first source's `W × I`, with the product orientation and the collars `t ↦ t / (1 + 2 t)` and `t ↦ 1 - t / (1 + 2 t)` of its ends, as for `BordismB.cylinder`. -/
def cylinder (S : BordismB M N) : TwoBordism S S where
  carrier := Set.Icc (0 : ℝ) 1 × S.carrier
  orientation := (Manifold.Orientation.icc 0 1).prod S.orientation
  sourceCollar := cylinderInCollar S.carrier
  targetCollar := cylinderOutCollar S.carrier
  inCollar p := sideCollar S.inCollar (p.1, cylinderDiffeomorph M p.2)
  outCollar p := sideCollar S.outCollar (p.1, cylinderDiffeomorph N p.2)
  isLocalDiffeomorph_sourceCollar := isLocalDiffeomorph_cylinderInCollar
  injective_sourceCollar := injective_cylinderInCollar
  preserves_sourceCollar := preserves_cylinderInCollar S.orientation
  isLocalDiffeomorph_targetCollar := isLocalDiffeomorph_cylinderOutCollar
  injective_targetCollar := injective_cylinderOutCollar
  reverses_targetCollar := reverses_cylinderOutCollar S.orientation
  isLocalDiffeomorph_inCollar :=
    isLocalDiffeomorph_sideCollar_comp (cylinderDiffeomorph M) S.isLocalDiffeomorph_inCollar
  injective_inCollar := injective_sideCollar_comp (cylinderDiffeomorph M) S.injective_inCollar
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_sideCollar_comp (cylinderDiffeomorph N) S.isLocalDiffeomorph_outCollar
  injective_outCollar := injective_sideCollar_comp (cylinderDiffeomorph N) S.injective_outCollar
  disjoint_range_sourceCollar_targetCollar := disjoint_range_cylinderCollars
  disjoint_range_inCollar_outCollar := by
    rw [range_sideCollar_comp, range_sideCollar_comp]
    exact Set.disjoint_prod.2 (Or.inr S.disjoint_range)
  exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ _ _ _ => rfl⟩
  exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ _ _ _ => rfl⟩
  exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ _ _ _ => rfl⟩
  exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ _ _ _ => rfl⟩
  boundary_eq := by
    rw [image_sideCollar_comp, image_sideCollar_comp, ← image_sideCollar, ← image_sideCollar]
    exact boundary_Icc_prod S.boundary_eq

end TwoBordism

end BordismB
