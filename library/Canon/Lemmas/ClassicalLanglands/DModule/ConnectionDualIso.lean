/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionDualSheaf
import Canon.Lemmas.ClassicalLanglands.DModule.DualAway
import Canon.Lemmas.ClassicalLanglands.DModule.DualityConcentration
import Canon.Lemmas.ClassicalLanglands.DModule.IntermediatePairDual

/-!
# The dual of a connection is a connection in degree zero

If on charts the cohomology in degree zero of the dual of an integrable connection is given by the
extensions by the operators, the functions acting through the transpose, then the dual is an
integrable connection in degree zero.

## Main results

* `ClassicalLanglands.exists_isIntegrableConnection_iso_duality`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite Abelian

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A chart dual has, on charts, sections given by the extensions by the operators on the open,
the functions acting through the transpose. -/
theorem exists_dualExt_of_isChartDual {A M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h : IsChartDual A M) (U : X.left.Opens) (hU : IsAffineOpen U) (n : ℕ)
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    haveI := hasExt_of_enoughInjectives.{u} (ModuleCat.{u} (differentialOperatorsOn X U))
    ∃ ε : dSections A U ≃+ FilteredAlgebra.DualExt.{u} (dSections M U) n, ∀ a x,
      ε (mulOn X U a • x) = (differentialFrameOn X hU c).transpose.coeff a • ε x := by
  refine (h U hU n c).elim fun e he => ?_
  let := sectionsOperatorsModule hU c M
  refine (FilteredAlgebra.exists_dualExt_addEquiv_of_ringEquiv
    (D := differentialOperators k Γ(X.left, U)) (D' := differentialOperatorsOn X U)
    (M := dSections M U) (M' := dSections M U) (operatorsOnEquiv hU c) (AddEquiv.refl _)
    (fun _ _ => rfl) n).elim fun T hT => ?_
  refine ⟨e.trans T.symm, fun a x => T.injective ?_⟩
  have hmul : operatorsOnEquiv hU c (c.differentialFrame.coeff a) = mulOn X U a :=
    coe_differentialFrameOn_coeff X hU c a
  refine (T.apply_symm_apply _).trans ?_
  refine ((congrArg (fun P => e (P • x)) hmul.symm).trans (he _ x)).trans ?_
  refine Eq.trans ?_ (hT (MulOpposite.op (c.differentialFrame.coeff a)) (T.symm (e x))).symm
  exact (congrArg (· • e x) (c.differentialFrame.transposeEquiv_coeff a)).trans
    (congrArg (MulOpposite.op (c.differentialFrame.coeff a) • ·) (T.apply_symm_apply _).symm)

/-- **Duality takes a connection to a connection.** -/
theorem exists_isIntegrableConnection_iso_duality
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)} (hL : IsIntegrableConnection L)
    (hqc : isQuasicoherentDModule X ((DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj L)))))
    (h : IsChartDual ((DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj L)))) L) :
    ∃ L', IsIntegrableConnection L' ∧
      Nonempty ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj L)) ≅
        (DerivedCategory.singleFunctor _ 0).obj L') :=
  ⟨_, isIntegrableConnection_of_dualExt hqc hL (exists_dualExt_of_isChartDual h),
    DerivedCategory.nonempty_iso_singleFunctor_homology _ fun _ hi =>
      isZero_homology_duality_single hL.isHolonomicDModule hi⟩

end ClassicalLanglands
