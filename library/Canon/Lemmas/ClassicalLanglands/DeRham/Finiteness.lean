import Canon.ClassicalLanglands.DeRhamCohomology
import Canon.Lemmas.ClassicalLanglands.DeRham.Amplitude

/-!
# Finiteness of de Rham cohomology of smooth proper schemes

For a scheme `X` smooth of relative dimension `d` and proper over a field of characteristic zero
the groups `Ext^m(O_X, O_X)` of sheaves of D-modules are finite-dimensional and vanish for
`m > 2d`. On an injective resolution of `O_X` they are computed by the closed global forms of
degree zero, and the short exact sequences of closed forms reduce their cohomology, downwards in
the degree of the forms, to the cohomology of the coherent sheaves `Ω^j_X`.

## Main results

* `ClassicalLanglands.finite_ext_structureModule`.
* `ClassicalLanglands.subsingleton_ext_structureModule_of_lt`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open CategoryTheory.Abelian

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} (d : ℕ)
  [SmoothOfRelativeDimension d X.hom] [Smooth X.hom] [IsProper X.hom]

include d in
/-- The complexes of closed forms have finite homology. -/
theorem finite_homology_closedFormsComplex (I : InjectiveResolution (structureModule X)) :
    ∀ (e j : ℕ), d < j + e → ∀ m : ℕ,
      Module.Finite (CommRingCat.of k) ((closedFormsComplex I j).homology m) := by
  intro e
  induction e with
  | zero =>
    intro j hj m
    have := ModuleCat.subsingleton_of_isZero (isZero_homology_closedFormsComplex_of_lt d I hj m)
    infer_instance
  | succ e ih =>
    intro j hj m
    have hS := closedFormsSequence_shortExact I j
    have hK := finite_homology_formsComplex I j m
    cases m with
    | zero =>
      have hmono := HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (closedFormsι I j) 0
        (fun i => by simp)
      exact Module.Finite.of_injective (HomologicalComplex.homologyMap (closedFormsι I j) 0).hom
        ((ModuleCat.mono_iff_injective _).1 hmono)
    | succ m =>
      have hC := ih (j + 1) (by omega) m
      clear ih
      have hr := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
        (hS.homology_exact₁ m (m + 1) (by simp))
      have : Module.Finite (CommRingCat.of k)
          (LinearMap.ker (HomologicalComplex.homologyMap (closedFormsι I j) (m + 1)).hom) :=
        Module.Finite.equiv (LinearEquiv.ofEq
          (LinearMap.range (hS.δ m (m + 1) (by simp)).hom) _ hr)
      have : Module.Finite (CommRingCat.of k) _ :=
        Module.Finite.equiv (LinearMap.quotKerEquivRange
          (HomologicalComplex.homologyMap (closedFormsι I j) (m + 1)).hom).symm
      exact Module.Finite.of_submodule_quotient
        (LinearMap.ker (HomologicalComplex.homologyMap (closedFormsι I j) (m + 1)).hom)

attribute [local instance] hasExt_differentialOperatorSheaf

include d in
/-- **De Rham cohomology of a smooth proper scheme is finite-dimensional.** -/
theorem finite_ext_structureModule (m : ℕ) :
    FiniteDimensional k (Ext (structureModule X) (structureModule X) m) := by
  have := SheafOfModules.isGrothendieckAbelian.{u} (differentialOperatorSheaf X)
  let I : InjectiveResolution (structureModule X) := InjectiveResolution.of _
  have := finite_homology_closedFormsComplex d I (d + 1) 0 (by omega) m
  have : Module.Finite k ((I.homComplex k (structureModule X)).homology m) :=
    Module.Finite.equiv (HomologicalComplex.homologyMapIso
      (asIso (homComplexToClosedForms I)) m).symm.toLinearEquiv
  exact I.finite_ext_of_finite_homology k m

/-- **It vanishes above twice the dimension.** -/
theorem subsingleton_ext_structureModule_of_lt {m : ℕ} (hm : 2 * d < m) :
    Subsingleton (Ext (structureModule X) (structureModule X) m) := by
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec (structureMap X)
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  exact subsingleton_ext_of_isSeparated d coherent_forgetAction_structureModule.isQuasicoherent hm

end ClassicalLanglands

end
