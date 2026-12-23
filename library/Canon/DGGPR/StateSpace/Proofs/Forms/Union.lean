/-
Two fillings side by side in a category of cobordisms.
-/
import Canon.Lemmas.CategoryTheory.FillingKernel
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.Lemmas.DGGPR.Universal.Category

/-!
# Disjoint unions of fillings

## Main results

* `DGGPR.beside_homMk`: two fillings side by side as a disjoint union.
-/

open scoped Manifold ContDiff
open BordismB Canon CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- Two fillings side by side as a disjoint union. -/
theorem beside_homMk {L : CobordismLaws C} {X Y : Cob L}
    {A : DecoratedCobordism DecoratedSurface.empty X.surface}
    {B : DecoratedCobordism DecoratedSurface.empty Y.surface} (hA : A.IsAdmissible)
    (hB : B.IsAdmissible) {V} (hV : V.IsAdmissible) (h : A.IsDisjointUnion B V) :
    FillingKernel.beside (Cob.homMk (S := 𝟙_ (Cob L)) A hA) (Cob.homMk (S := 𝟙_ (Cob L)) B hB) =
      Cob.homMk (S := 𝟙_ (Cob L)) (T := X ⊗ Y) (V.relabelIn
        (SurfaceIso.emptySum DecoratedSurface.empty).symm) (hV.relabelIn _) := by
  let g := (SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)).symm
  have h₁ := Cob.isGluing_glue (Cob.cylinder L g) ⟨V, hV⟩
  have h₂ : Cob.homMk (S := 𝟙_ (Cob L)) A hA ⊗ₘ Cob.homMk (S := 𝟙_ (Cob L)) B hB =
    Cob.homMk (S := 𝟙_ (Cob L) ⊗ 𝟙_ (Cob L)) (T := X ⊗ Y) V hV := Cob.homMk_tensor hA hB hV h
  rw [FillingKernel.beside, h₂]
  exact (Cob.homMk_comp (S := 𝟙_ (Cob L)) (T := 𝟙_ (Cob L) ⊗ 𝟙_ (Cob L)) (U := X ⊗ Y)
    (Cob.cylinder L g).2 hV (Cob.glue (Cob.cylinder L g) ⟨V, hV⟩).2 h₁).trans
    (Cob.homMk_congr _ _ ((Cob.isMappingCylinder_cylinder g).gluing_left h₁))

end DGGPR

end
