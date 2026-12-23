/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Genus
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Rational
import Canon.Lemmas.FloerAnalysis.Diag.GeneralPosition.Basic
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartCohomology
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.Points
import Canon.MainEquivalence.CurveGenus

/-!
# The topological genus of a curve

The genus of the surface of complex points of a smooth projective curve is the genus of its field of
rational functions, the dimension of the first cohomology of the structure sheaf.

## Main results

* `SatakeTheory.MainEquivalence.curveGenus_eq_of_isOfType`: the genus.
* `ClassicalLanglands.Picard.TwoChartCover.finrank_quotient_of_isOfType`: the same by two charts.
* `ClassicalLanglands.Picard.TwoChartCover.exists_add_eq_of_isOfType`: on a sphere the functions on the
  overlap of two charts are sums of functions on the charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands CurveField CurveField.Complex Module
open SatakeTheory.MainEquivalence StackVerlinde.Bridge

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]

/-- **The genus of the surface of complex points** is the genus of the curve. -/
theorem SatakeTheory.MainEquivalence.curveGenus_eq_of_isOfType {g : ℕ}
    (hX : Surface.IsOfType (analyticPoints X) g 0 0) : curveGenus X = g := by
  have h := finrank_holomorphicOneForms_surface (K := RationalFunctions X)
  rw [FloerAnalysis.Diag.finrank_holomorphicOneForms_of_isOfType
    (hX.of_homeomorph (surfaceHomeo X).symm)] at h
  exact h.symm

namespace ClassicalLanglands.Picard.TwoChartCover

/-- The genus of the surface of complex points is the dimension of the first cohomology of the
structure sheaf, by two charts. -/
theorem finrank_quotient_of_isOfType {g : ℕ} (hX : Surface.IsOfType (analyticPoints X) g 0 0)
    (C : TwoChartCover X.hom) : finrank ℂ (C.toTwoChartCurve.A ⧸
      (LinearMap.range C.toTwoChartCurve.i₀.toLinearMap ⊔
        LinearMap.range C.toTwoChartCurve.i₁.toLinearMap)) = g := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := {}
  let := HasDerivedCategory.standard X.left.Modules
  let := HasDerivedCategory.standard (ModuleCat (CommRingCat.of ℂ))
  rw [← C.finrank_cohomology_one_unit, ← CurveBridge.genus_eq_finrank_cohomology_one X.hom]
  exact curveGenus_eq_of_isOfType hX

/-- On a sphere every function on the overlap of two charts is a sum of functions on the charts. -/
theorem exists_add_eq_of_isOfType (hX : Surface.IsOfType (analyticPoints X) 0 0 0)
    (C : TwoChartCover X.hom) (a : C.toTwoChartCurve.A) :
    ∃ a₀ a₁, C.toTwoChartCurve.i₀ a₀ + C.toTwoChartCurve.i₁ a₁ = a := by
  let D := C.toTwoChartCurve
  let K := FractionRing D.A
  have := D.isCurveField K
  obtain ⟨P, -, h₀, h₁⟩ := exists_poles (k := ℂ) (D.coordField K)
  obtain ⟨e⟩ := D.nonempty_quotient_equiv_H1 h₀ h₁ 0
  have hr : LinearMap.range (D.twistedDifference 0) =
      LinearMap.range D.i₀.toLinearMap ⊔ LinearMap.range D.i₁.toLinearMap := by
    rw [← LinearMap.range_neg D.i₁.toLinearMap, ← LinearMap.range_coprod]
    congr 1
    ext p <;> simp
  have hd : divisorLattice (0 : AlgebraicSet.Place ℂ K →₀ ℤ) = regular :=
    funext fun x ↦ by rw [divisorLattice, Finsupp.zero_apply, neg_zero, ordGE_zero]
  rw [zero_smul, hd, hr] at e
  have := finiteDimensional_H1_regular (k := ℂ) (K := K)
  have := Module.Finite.equiv e.symm
  have h : Subsingleton (D.A ⧸ (LinearMap.range D.i₀.toLinearMap ⊔ LinearMap.range D.i₁.toLinearMap)) :=
    finrank_zero_iff.1 (C.finrank_quotient_of_isOfType hX)
  obtain ⟨_, ⟨a₀, rfl⟩, _, ⟨a₁, rfl⟩, h⟩ :=
    Submodule.mem_sup.1 ((Submodule.Quotient.subsingleton_iff.1 h).ge (Submodule.mem_top (x := a)))
  exact ⟨a₀, a₁, h⟩

end ClassicalLanglands.Picard.TwoChartCover
