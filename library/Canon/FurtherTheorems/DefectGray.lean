/-
The decorated spheres that give the 3-morphisms of the Gray category with duals of a defect theory.
-/
import Canon.DefectTQFT.Gray.BendPictures
import Canon.Lemmas.DefectTQFT.Gray.Realise.Spheres
import Canon.Lemmas.FurtherTheory.ChartedSphere.Round
import Mathlib.LinearAlgebra.Ray

/-!
# Spheres decorated with diagrams of lines and folds

The diagrams of two parallel 2-morphisms `X` and `Y` are glued to the boundary of a cube, with `X`
on the bottom and `Y` on the top, and projected from the centre onto the round sphere around it.

## Main definitions

* `FurtherTheorems.DefectGray.decoratedSphere X Y`: the sphere `S_{X,Y}` of two parallel 2-morphisms.
-/

noncomputable section

namespace FurtherTheorems.DefectGray

open DefectTQFT FurtherTheory.ChartedSphere

universe u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b}

/-- The decorated surface `S` is the boundary of the cube between the diagrams of `X` and `Y`,
projected from the centre. `onCube` puts `S` on the boundary of the unit cube, with the strata,
labels and orientations drawn there: `X` on the bottom, `Y` on the top, their common side faces on
the rest, and the outward normal last. `onSphere` puts `S` on the smallest sphere around the cube,
every point on the same ray from the centre. -/
def IsProjectedCube (X Y : FoldedSequence f g) (S : DefectObj D) : Prop :=
  ∃ (onCube : S.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph X Y)
      fun q => [cubeOutward q]) (onSphere : S.complex.Space ≃ₜ roundSphere),
    ∀ x, SameRay ℝ ((onCube.toHomeomorph x).1 - fun _ => 1 / 2) ((onSphere x).1 - fun _ => 1 / 2)

/-- The boundary of the cube between two diagrams is triangulated along its strata. -/
theorem exists_isProjectedCube (X Y : FoldedSequence f g) : ∃ S, IsProjectedCube X Y S := by
  obtain ⟨S, φ, -⟩ := exists_sphere FoldedLabel.isLineOrFold_glyph X Y (p := 0)
    ⟨fun _ => by simp, 0, .inl rfl⟩
  obtain ⟨r, hr⟩ := exists_radialProjection
  refine ⟨S, φ, φ.toHomeomorph.trans r, fun x => ?_⟩
  obtain ⟨t, ht, h⟩ := hr (φ.toHomeomorph x)
  rw [Homeomorph.trans_apply, show (r _).1 - _ = t • _ from funext h]
  exact SameRay.sameRay_nonneg_smul_right _ (zero_le_one.trans ht)

/-- The decorated sphere `S_{X,Y}` of two parallel 2-morphisms `X` and `Y` of `T_Z`. Their diagrams,
which may have folds, are glued to the boundary of a cube, and the strata of this cube are projected
from its centre onto the smallest sphere around it. The sphere is an object of the bordism category
of the defect data, to which a defect theory assigns the 3-morphisms from `X` to `Y`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.32
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.33
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39
Convention: the boundary of the cube stands for the round sphere by radial projection; `X` and `Y` are represented by their standard piecewise linear diagrams; the surface is triangulated, and any two triangulations are isomorphic by exactly one isomorphism that keeps the places on the cube. -/
def decoratedSphere (X Y : FoldedSequence f g) : DefectObj D :=
  (exists_isProjectedCube X Y).choose

end FurtherTheorems.DefectGray

end
