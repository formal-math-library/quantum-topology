/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.ClassicalLanglands.DModule.ChartDualOperators
import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartExt
import Canon.Lemmas.ClassicalLanglands.DModule.HolonomicLocal
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ExtVanishing
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Morphism
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Dimension
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# The dual of a holonomic module in degree zero

In a chart of dimension `m` the sections of `H⁰ D M`, for coherent `M`, are the extensions of
degree `m` of those of `M` by the operators, operators acting through the transposition: `H⁰ D M`
is the chart dual of `M`. For holonomic `M` these extensions have characteristic dimension at
most `m`, so `H⁰ D M` is holonomic.

## Main results

* `ClassicalLanglands.isHolonomicDModule_of_dualExt`
* `ClassicalLanglands.isChartDual_homology_duality`
* `ClassicalLanglands.isHolonomicDModule_homology_duality`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace FilteredAlgebra Abelian

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {S M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- In a chart the sections given by the dual extensions have characteristic dimension at most
that of the chart. -/
theorem hasCharDimLE_of_dualExt {U : X.left.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin m))
    (hM : (differentialFrameOn X hU c).HasCharDimLE (dSections M U) m)
    (E : DualExt.{u} (ModuleCat.of (differentialOperatorsOn X U) (dSections M U)) m →+
      sectionsModule X S U) (hE : Function.Bijective E)
    (hPE : ∀ P x, E ((differentialFrameOn X hU c).transposeEquiv P • x) = P • E x) :
    (differentialFrameOn X hU c).HasCharDimLE (dSections S U) m := by
  have := smooth_sections (k := k) (X := X) hU
  have := finiteType_sections (X := X) hU
  have := isNoetherianRing_sections (X := X) hU
  have : IsRegularRing Γ(X.left, U) := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  let Φ := differentialFrameOn X hU c
  let := Module.compHom (DualExt.{u} (ModuleCat.of (differentialOperatorsOn X U) (dSections M U)) m)
    Φ.transposeEquiv.toRingHom
  have h := DifferentialFrame.HasCharDimLE.dualExt (Φ := Φ) (isCoordinate_differentialFrameOn hU c)
    (fun Q _ => inferInstance) (fun Q _ => c.height_add_ringKrullDim_quotient_mvPolynomial Q)
    (M := ModuleCat.of (differentialOperatorsOn X U) (dSections M U)) hM
  let E' : DualExt.{u} (ModuleCat.of (differentialOperatorsOn X U) (dSections M U)) m
      →ₗ[differentialOperatorsOn X U] sectionsModule X S U :=
    { E with map_smul' := hPE }
  exact (DifferentialFrame.HasCharDimLE.transposeEquiv (Φ := Φ) (fun _ _ => rfl) h).of_surjective
    E' hE.2

/-- **A module given by the dual extensions of a holonomic module is holonomic.** -/
theorem isHolonomicDModule_of_dualExt (hM : IsHolonomicDModule M)
    (h : ∀ (U : X.left.Opens) (hU : IsAffineOpen U) (m : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin m)),
      ((forgetAction X).obj S).IsLocalizingOn U ∧
      ∃ E : DualExt.{u} (ModuleCat.of (differentialOperatorsOn X U) (dSections M U)) m →+
          sectionsModule X S U, Function.Bijective E ∧
        ∀ P x, E ((differentialFrameOn X hU c).transposeEquiv P • x) = P • E x) :
    IsHolonomicDModule S := by
  choose m U hle hxU hU hc using fun x : X.left =>
    exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  have hdim : ∀ x : X.left, (differentialFrameOn X (hU x) (hc x).some).HasCharDimLE
      (dSections S (U x)) (m x) := fun x => by
    obtain ⟨-, E, hE, hPE⟩ := h (U x) (hU x) (m x) (hc x).some
    exact hasCharDimLE_of_dualExt (hU x) (hc x).some
      ((isHolonomicDModule_iff.1 hM).2 ⟨U x, hU x⟩ (m x) (hc x).some) E hE hPE
  refine isHolonomicDModule_of_forall_exists ⟨?_, fun x => ⟨U x, hxU x, hU x, (hdim x).1⟩⟩
    fun x => ⟨⟨U x, hU x⟩, m x, (hc x).some, hxU x, hdim x⟩
  exact Scheme.Modules.isQuasicoherent_of_isLocalizingOn ((forgetAction X).obj S) U hU
    (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩)
    fun x => (h (U x) (hU x) (m x) (hc x).some).1

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The degree zero cohomology of the dual of a coherent module in a chart. -/
theorem exists_homology_zero_duality_dualExt_equiv (hM : IsCoherentDModule M) {U : X.left.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin m)) :
    let S := (DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (Opposite.op ((DerivedCategory.singleFunctor _ 0).obj M)))
    ((forgetAction X).obj S).IsLocalizingOn U ∧
      ∃ E : DualExt.{u} (ModuleCat.of (differentialOperatorsOn X U) (dSections M U)) m →+
          sectionsModule X S U, Function.Bijective E ∧
        ∀ P x, E ((differentialFrameOn X hU c).transposeEquiv P • x) = P • E x := by
  have := smooth_sections (k := k) (X := X) hU
  have := isNoetherianRing_sections (X := X) hU
  have : IsNoetherianRing (differentialOperatorsOn X U) :=
    LanglandsStatement.isNoetherianRing_differentialOperatorsOn U hU c
  have h := exists_homology_duality_dualExt_equiv hU c hM m
  rw [sub_self] at h
  exact h

/-- **The dual of a coherent module is its chart dual in degree zero.** -/
theorem isChartDual_homology_duality (hM : IsCoherentDModule M) :
    IsChartDual ((DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (Opposite.op ((DerivedCategory.singleFunctor _ 0).obj M)))) M :=
  isChartDual_of_dualExt fun _ hU _ c =>
    (exists_homology_zero_duality_dualExt_equiv hM hU c).2

/-- **The dual of a holonomic module is holonomic in degree zero.** -/
theorem isHolonomicDModule_homology_duality (hM : IsHolonomicDModule M) :
    IsHolonomicDModule ((DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (Opposite.op ((DerivedCategory.singleFunctor _ 0).obj M)))) :=
  isHolonomicDModule_of_dualExt hM fun _ hU _ c =>
    exists_homology_zero_duality_dualExt_equiv hM.1 hU c

end ClassicalLanglands

end
