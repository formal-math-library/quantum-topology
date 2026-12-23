/-
Extension of scalars of flat resolutions.
-/
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.Diagonal
import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Extension of scalars of flat resolutions

A flat resolution of a module keeps its cohomology in degree zero only after extension of scalars
along `f : R → S` if the module is flat, or if it is the extension of scalars of an `S`-module
along a flat section of `f`.

## Main results

* `CochainComplex.exactAt_map_extendScalars_of_flat`
* `CochainComplex.exactAt_map_extendScalars_of_section`
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace CochainComplex

variable {R S : Type u} [CommRing R] [CommRing S] {F : CochainComplex (ModuleCat.{u} R) ℤ}
  [F.IsStrictlyLE 0] (hF : ∀ i, Module.Flat R (F.X i)) {M : ModuleCat.{u} R}
  (π : F ⟶ (single _ (ComplexShape.up ℤ) 0).obj M) [QuasiIso π] (f : R →+* S)

include hF π in
/-- A flat resolution of a flat module, extended, has cohomology in degree zero only. -/
theorem exactAt_map_extendScalars_of_flat [Module.Flat R M] {n : ℤ} (hn : n ≠ 0) :
    (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex _).obj F).ExactAt n := by
  have hM (i : ℤ) : Module.Flat R (((single _ (ComplexShape.up ℤ) 0).obj M).X i) := by
    by_cases hi : i = 0
    · subst hi
      exact Module.Flat.of_linearEquiv (singleObjXSelf (ComplexShape.up ℤ) 0 M).toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
      infer_instance
  have := (quasiIso_map_extendScalars f π 0 hF hM).quasiIsoAt n
  refine (exactAt_iff_of_quasiIsoAt
    (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex _).map π) n).2 ?_
  exact ShortComplex.exact_of_isZero_X₂ _ ((ModuleCat.extendScalars.{u, u, u} f).map_isZero
    (isZero_single_obj_X (ComplexShape.up ℤ) 0 M n hn))

include hF π in
/-- A flat resolution of a module extended along a flat section has, extended back, cohomology in
degree zero only. -/
theorem exactAt_map_extendScalars_of_section (g : S →+* R) (hfg : f.comp g = RingHom.id S)
    (hflat : g.Flat) {M₀ : ModuleCat.{u} S} (e : M ≅ (ModuleCat.extendScalars g).obj M₀) {n : ℤ}
    (hn : n ≠ 0) :
    (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex _).obj F).ExactAt n := by
  let L := (ModuleCat.restrictScalars f).obj (ModuleCat.of S S)
  let σ : F ⟶ (single _ (ComplexShape.up ℤ) 0).obj ((ModuleCat.extendScalars g).obj M₀) :=
    π ≫ (single _ _ 0).map e.hom
  have := (quasiIso_extendScalars_diagonal g f hfg hflat hF σ).quasiIsoAt n
  have h : (((tensorRight L).mapHomologicalComplex _).obj F).ExactAt n :=
    (exactAt_iff_of_quasiIsoAt (((tensorRight L).mapHomologicalComplex _).map σ) n).2
      (ShortComplex.exact_of_isZero_X₂ _ ((tensorRight L).map_isZero
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 _ n hn)))
  let r := ModuleCat.restrictScalars.{u} f
  let ε : ModuleCat.extendScalars.{u, u, u} f ⋙ r ≅ tensorRight L :=
    show tensorLeft L ≅ tensorRight L from BraidedCategory.tensorLeftIsoTensorRight L
  exact (ShortComplex.exact_map_iff_of_faithful _ r).1
    (h.of_iso ((NatIso.mapHomologicalComplex ε _).app F).symm)

end CochainComplex
