/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.DualAway

/-!
# Chart duals from extensions by the sheaf of operators

If in every chart the sections of `A` are, bijectively and through the transposition, the
extensions of the sections of `M` by the operators on the chart, then `A` has the extensions of
`M` by the operators on the functions as sections, in the sense of `IsChartDual`.

## Main results

* `ClassicalLanglands.isChartDual_of_dualExt`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace FilteredAlgebra

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {A M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The transposition on a chart corresponds to that of the operators on its functions. -/
theorem transposeEquiv_operatorsOnEquiv {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (P : differentialOperators k Γ(X.left, U)) :
    (differentialFrameOn X hU c).transposeEquiv (operatorsOnEquiv hU c P) =
      MulOpposite.op (operatorsOnEquiv hU c (c.differentialFrame.transposeEquiv P).unop) :=
  DifferentialFrame.transposeEquiv_map (Φ := c.differentialFrame)
    (Φ' := differentialFrameOn X hU c) (operatorsOnEquiv hU c).toRingHom id (fun _ => rfl)
    (fun _ => rfl) P

/-- **Sections given by the extensions by the operators form a chart dual.** -/
theorem isChartDual_of_dualExt
    (h : ∀ (U : X.left.Opens) (hU : IsAffineOpen U) (n : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin n)),
      ∃ E : DualExt.{u} (ModuleCat.of (differentialOperatorsOn X U) (dSections M U)) n →+
          sectionsModule X A U, Function.Bijective E ∧
        ∀ P x, E ((differentialFrameOn X hU c).transposeEquiv P • x) = P • E x) :
    IsChartDual A M := fun U hU n c => by
  let := sectionsOperatorsModule hU c M
  obtain ⟨E, hE, hPE⟩ := h U hU n c
  let ε : dSections M U ≃+ dSections M U := AddEquiv.refl _
  have hT := exists_dualExt_addEquiv_of_ringEquiv
    (D := differentialOperators k Γ(X.left, U)) (D' := differentialOperatorsOn X U)
    (M := dSections M U) (M' := dSections M U) (operatorsOnEquiv hU c) ε (fun _ _ => rfl) n
  obtain ⟨T, hT⟩ := hT
  let F := AddEquiv.ofBijective E hE
  refine ⟨F.symm.trans T, fun P x => ?_⟩
  have h1 : F.symm (operatorsOnEquiv hU c P • x) =
      MulOpposite.op (operatorsOnEquiv hU c (c.differentialFrame.transposeEquiv P).unop) •
        F.symm x := by
    have h2 := hPE (operatorsOnEquiv hU c P) (F.symm x)
    have h3 := transposeEquiv_operatorsOnEquiv hU c P
    have h4 : E (F.symm x) = x := F.apply_symm_apply x
    refine F.symm_apply_eq.2 ?_
    refine Eq.trans ?_ (congrArg (fun a => E (a • F.symm x)) h3)
    exact ((congrArg (operatorsOnEquiv hU c P • ·) h4).symm.trans h2.symm)
  exact (congrArg T h1).trans (hT _ _)

end ClassicalLanglands

end
