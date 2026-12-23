/-
The value at `ℂ` of the functor of a link.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TangleKernel
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.PointVariety
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CohomologySheaf
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PointLikeKernels
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformToModules

/-!
# The value at `ℂ` of the functor of a link

The functor `D(Y₀) ⥤ D(Y₀)` of a link is determined by its value at `ℂ`, a complex of graded vector
spaces, and the bigraded space of the link is the cohomology of that complex.

## Main results

* `FurtherTheory.TangleKernel.nonempty_cohomologySheaf_transform_equiv_cohomology`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram CautisKamnitzer

noncomputable section

namespace FurtherTheory.TangleKernel

open EquivariantSheaf FurtherNotions.CautisKamnitzer

variable {N : ℕ} (s : ℤ) (w : Fin 2 → ℤ)

attribute [local instance] wordOrder in
/-- **The bigraded cohomology of a kernel on `Y₀ × Y₀` is that of the value of its functor at `ℂ`**,
the structure sheaf of the point `Y₀`. -/
theorem nonempty_cohomologySheaf_transform_equiv_cohomology
    (K : BoundedDerived ((chartDiagram (Nat.zero_le N) (-2 * s) w).prod
      (chartDiagram (Nat.zero_le N) (-2 * s) w))) (i j : ℤ) :
    Nonempty ((cohomologySheaf ((transform K).obj
        (structureSheaf (chartDiagram (Nat.zero_le N) (-2 * s) w))) i).obj.obj
          ⟨⟨Finset.univ, Finset.univ_nonempty⟩, j⟩ ≃ₗ[ℂ] cohomology s w K i j) := by
  let _ : Unique (Fin 0 → Fin 2) := Pi.uniqueOfIsEmpty _
  let X := chartDiagram (Nat.zero_le N) (-2 * s) w
  let δ := Map.diagonal X
  obtain ⟨h⟩ := DerivedCategory.nonempty_homology_mapDerivedCategory_iso
    (Linear.RightModule.restrict (k := ℂ) (δ.siteFunctor (bijective_app_pointLike δ)))
    ((toModules _).obj K) i
  let e : (toModules X).obj ((transform K).obj (structureSheaf X)) ≅ _ :=
    (transformToModules K).app (structureSheaf X) ≪≫
      ((fourierMukai X X).obj _).mapIso structureSheafToModules ≪≫
      (fourierMukaiEvalUnitIso X).app ((toModules _).obj K) ≪≫
      (derivedPullbackIsoRestrict δ (bijective_app_pointLike δ)).app _
  let ev : X.Modules ⥤ ModuleCat.{0} ℂ := ObjectProperty.ι _ ⋙
    (evaluation X.Site _).obj ⟨⟨Finset.univ, Finset.univ_nonempty⟩, j⟩
  exact ⟨((DerivedCategory.homologyFunctor _ i ⋙ ev).mapIso e ≪≫ ev.mapIso h ≪≫
    valueIso (X.prod X) _
      (B := ⟨(⟨Finset.univ, Finset.univ_nonempty⟩, ⟨Finset.univ, Finset.univ_nonempty⟩), j⟩)
      rfl).toLinearEquiv⟩

end FurtherTheory.TangleKernel
