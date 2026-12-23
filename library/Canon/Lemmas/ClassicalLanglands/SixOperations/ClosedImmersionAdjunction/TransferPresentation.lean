/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DualityCoordinate
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DerivedPart
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DerivedUnit
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TransferData
import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChartPresentation

/-!
# The transfer bimodule of a closed immersion is presented by pullbacks of equations

For a closed immersion `j : Z ⟶ X` of smooth schemes the number of equations near a point is the
difference of the dimensions there, and they are regular on the germs of operators of `X`. So on
each part where the dimensions are constant `D_{X←Z}` is presented by their pullbacks, and near
every point it is in the situation of Kashiwara's unit.

## Main results

* `ClassicalLanglands.isPresentedByPullbacks_transferBimoduleLeft`
* `ClassicalLanglands.isKashiwaraNear_transferBimoduleLeft`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

open RelativeBimodule SixOperations SixOperations.SheafRightQuotient

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom]

/-- The coordinates cutting out a subspace are regular on the germs of operators. -/
theorem isStalkRegular_mulOn_coord {U : X.left.Opens} (hU : IsAffineOpen U) {r d : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)) {x : X.left} (hx : x ∈ U) :
    IsStalkRegular (differentialOperatorSheaf X) (fun l => mulOn X U (c.coord (.inr l))) hx
      (SheafOfModules.unit (differentialOperatorSheaf X)) :=
  isStalkRegular_of_isLeftRegular _ _ hx _ fun W hxW => by
    obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
    refine ⟨X.left.basicOpen g, hgW, X.left.basicOpen_le g, hxg, ?_⟩
    let := restrictionAlgebra X (X.left.basicOpen_le g)
    have := isScalarTower_restriction X (X.left.basicOpen_le g)
    have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
      hU.isLocalization_basicOpen g
    let c' := c.localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g)
    let : Algebra ℚ Γ(X.left, X.left.basicOpen g) :=
      ((algebraMap k Γ(X.left, X.left.basicOpen g)).comp (algebraMap ℚ k)).toAlgebra
    have : IsNoetherianRing Γ(X.left, X.left.basicOpen g) :=
      isNoetherianRing_sections (X := X) (hU.basicOpen g)
    let R := differentialOperatorSheaf X
    let b : Fin d → R.obj.obj (op U) := fun l => mulOn X U (c.coord (.inr l))
    have h : resElts R b (X.left.basicOpen_le g) =
        fun l => (differentialFrameOn X (hU.basicOpen g) (c'.reindex finSumFinEquiv)).coeff
          (c'.coord (.inr l)) :=
      funext fun l => (restrictOperators_mulOn (X.left.basicOpen_le g) (c.coord (.inr l))).trans
        (coe_differentialFrameOn_coeff X (hU.basicOpen g) _ _).symm
    rw [h]
    exact RightQuotient.isLeftRegular_coeff
      (differentialFrameOn X (hU.basicOpen g) (c'.reindex finSumFinEquiv))
      (fun l => c'.coord (.inr l)) c'.slice.isRightRegular_coord

variable [Smooth Z.hom] (j : Z ⟶ X) [IsClosedImmersion j.left]

/-- **`D_{X←Z}` is presented by pullbacks on each part of constant dimensions.** -/
theorem isPresentedByPullbacks_transferBimoduleLeft (p : ℕ × ℕ) :
    IsPresentedByPullbacks (transferBimoduleLeft j) (dimensionPairLocus j p) (p.2 - p.1) := by
  intro z hz
  obtain ⟨U, hU, hxU, hb, hc⟩ :=
    exists_adapted_affineOpen j le_rfl (subset_coborder ⟨z, rfl⟩ : j.left z ∈ j.left.coborderRange)
  have hzU : z ∈ j.left ⁻¹ᵁ U := hxU
  rcases hc with hbot | ⟨hV, hπ, r, d, c, hker⟩
  · rw [hbot] at hzU
    exact hzU.elim
  obtain ⟨c', -⟩ := exists_coordinateSystem_deriv j c hπ hker
  have := smooth_sections (X := X) hU
  have := smooth_sections (X := Z) hV
  have hX := le_dimensionLocus_of_coordinateSystem hU (c.reindex finSumFinEquiv) hxU
  have hZ := le_dimensionLocus_of_coordinateSystem hV c' hzU
  obtain rfl : p.1 = r := by_contra fun h => ((pairwise_disjoint_dimensionLocus Z h).le
    (show z ∈ dimensionLocus Z p.1 ⊓ dimensionLocus Z r from ⟨hz.1, hZ⟩)).elim
  have h₂ : p.2 = p.1 + d := by_contra fun h => ((pairwise_disjoint_dimensionLocus X h).le
    (show j.left z ∈ dimensionLocus X p.2 ⊓ dimensionLocus X (p.1 + d) from ⟨hz.2, hX⟩)).elim
  obtain rfl : d = p.2 - p.1 := by omega
  obtain ⟨e, he⟩ := exists_generatesAlong_transferBimoduleLeft j hU hb c hker
  exact ⟨_, hzU, e, U, le_rfl, fun l => mulOn X U (c.coord (.inr l)), he.isPresentedBy,
    fun _ _ => (Commute.all _ _).map (mulOn X U), isLocallyRightRegular_mulOn_coord hU c,
    isStalkRegular_mulOn_coord hU c hxU⟩

/-- **`D_{X←Z}` is near every point in the situation of Kashiwara's unit.** -/
theorem isKashiwaraNear_transferBimoduleLeft : (transferBimoduleLeft j).IsKashiwaraNear := fun z =>
  let ⟨d, U, hz, e, a, h⟩ := exists_isKashiwaraAt_transferBimoduleLeft j z
  ⟨d, U, hz, e, a, h⟩

end ClassicalLanglands
