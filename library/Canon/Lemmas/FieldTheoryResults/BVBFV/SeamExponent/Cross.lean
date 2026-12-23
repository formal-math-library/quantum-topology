/-
The form of the seam between the residual fields of the two pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Quadratic
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Residual
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.FrontVariable
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.SlotTerm

/-!
# The form of the seam between residual fields

A residual field of the first piece restricts to a field on the seam, and a field on the seam forms
a component with a residual field of the second piece.  So the seam couples the coordinates of the
two pieces by the integrals over it of the products of their forms.

## Main definitions

* `FieldTheoryResults.BVBFV.residualCross`: the bilinear form in the coordinates.

## Main results

* `FieldTheoryResults.BVBFV.leafPairing_seamField`: it is a component, with the coordinate of the first piece
  replaced by the field on the seam.
* `FieldTheoryResults.BVBFV.degree_add_eq_zero_of_residualCross_ne_zero`,
  `FieldTheoryResults.BVBFV.isLeft_of_residualCross_ne_zero`, `FieldTheoryResults.BVBFV.residualCross_mem_range`,
  `FieldTheoryResults.BVBFV.isBiformal_pairEntries_residualCross`: it is a form as in
  `FieldTheoryResults.BVBFV.hasExponent_of_stripped`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} (G : BoundaryGluing M₂ M₁ M)
  (W₂ : ResidualSpace M₂) (W₁ : ResidualSpace M₁) {ι : Type}

open Classical in
/-- The coefficient of the form of the seam at two coordinates: the integral over the seam of the
product of the forms of an `A`-field of the first piece and a `B`-field of the second. -/
def crossCoefficient : Bool × ι × W₂.Res → Bool × ι × W₁.Res → ℝ
  | (true, i, r), (false, j, s) =>
      if i = j then
        -(-1) ^ (W₂.deg r * W₁.deg s) * Manifold.integral (𝓡 n) G.seamOrientation
          (wedgeForms
            (pullback (𝓡 n) (𝓡 n) G.seam₁ (pullback (𝓡 n) (𝓡∂ (n + 1)) M₂.incl (W₂.chi r).1))
            (pullback (𝓡 n) (𝓡 n) G.seam₂ (pullback (𝓡 n) (𝓡∂ (n + 1)) M₁.incl (W₁.chiDual s).1)))
      else 0
  | _, _ => 0

/-- The form of the seam between residual coordinates of the two pieces. -/
def residualCross (y : (W₂.gaugeData.variables ι).Point) (z : (W₁.gaugeData.variables ι).Point) :
    StateRing :=
  couplingForm (crossCoefficient G W₂ W₁) y z

variable {W₂ W₁}

/-- Only coordinates of opposite degrees are coupled. -/
theorem degree_add_eq_zero_of_residualCross_ne_zero {y : (W₂.gaugeData.variables ι).Point}
    {z : (W₁.gaugeData.variables ι).Point} (h : residualCross G W₂ W₁ y z ≠ 0) :
    (W₂.gaugeData.variables ι).degree y.1 + (W₁.gaugeData.variables ι).degree z.1 = 0 := by
  obtain ⟨⟨a, i, r⟩ | _, v⟩ := y
  swap
  · exact absurd rfl h
  obtain ⟨⟨b, j, s⟩ | _, w⟩ := z
  swap
  · exact absurd rfl h
  have hc : crossCoefficient G W₂ W₁ (a, i, r) (b, j, s) ≠ 0 := fun h0 => h (by
    simp [residualCross, couplingForm, h0, constantCoefficient, hbarMonomial_zero])
  rcases a with _ | _ <;> rcases b with _ | _ <;> try exact absurd rfl hc
  have hd : W₂.deg r + (n + 1 - W₁.deg s) = n := by
    by_contra hd
    refine hc ?_
    rw [crossCoefficient, Manifold.integral, dif_neg (by rwa [finrank_euclideanSpace_fin]),
      mul_zero, ite_self]
  have := W₁.deg_le s
  show 1 - (W₂.deg r : ℤ) + ((W₁.deg s : ℤ) - 2) = 0
  omega

/-- Only residual coordinates are coupled. -/
theorem isLeft_of_residualCross_ne_zero {y : (W₂.gaugeData.variables ι).Point}
    {z : (W₁.gaugeData.variables ι).Point} (h : residualCross G W₂ W₁ y z ≠ 0) :
    Sum.isLeft y.1 ∧ Sum.isLeft z.1 := by
  obtain ⟨_ | _, v⟩ := y
  · obtain ⟨_ | _, w⟩ := z
    · exact ⟨rfl, rfl⟩
    · exact absurd rfl h
  · exact absurd rfl h

/-- The values are real multiples of `i/ħ`. -/
theorem residualCross_mem_range (y : (W₂.gaugeData.variables ι).Point)
    (z : (W₁.gaugeData.variables ι).Point) :
    residualCross G W₂ W₁ y z ∈ LinearMap.range actionCoeff := by
  obtain ⟨_ | _, v⟩ := y
  · obtain ⟨_ | _, w⟩ := z
    · exact ⟨_, actionCoeff_apply _⟩
    · exact zero_mem _
  · exact zero_mem _

/-- The form gives a function formal in each list. -/
theorem isBiformal_pairEntries_residualCross :
    IsBiformal (pairEntries (residualCross G W₂ W₁ (ι := ι))) :=
  isBiformal_pairEntries_couplingForm _

/-- **A residual field of the first piece as a field on the seam.** -/
theorem leafPairing_seamField (i : ι) (r : W₂.Res) (v : ℝ)
    (α : formsOn M₁ (range G.seam₂) (W₂.deg r))
    (hα : pullback (𝓡 n) (𝓡 n) G.seam₂ α.1 = residualOnSeam G W₂ r v)
    (z : (W₁.gaugeData.variables ι).Point) :
    leafPairing M₁.boundaryOrientation (seamField G W₁.gaugeData.deg i α) z =
      residualCross G W₂ W₁ ⟨Sum.inl (true, i, r), v⟩ z := by
  classical
  obtain ⟨⟨b, j, s⟩ | j, w⟩ := z
  swap
  · refine (leafPairing_eq_constantCoefficient _ _).trans ?_
    refine (congrArg (constantCoefficient · (-1)) (leafValue_eq_zero_of_alike ?_)).trans ?_
    · rfl
    · rw [constantCoefficient, hbarMonomial_zero, map_zero]
      rfl
  change ℝ at w
  rw [leafPairing, show frontPairing M₁.boundaryOrientation
    (⟨Sum.inl (b, j, s), w⟩ : (W₁.gaugeData.variables ι).Point)
      (seamField G W₁.gaugeData.deg i α) = 0 from rfl, mul_zero, add_zero]
  refine (frontPairing_fieldA i _ b j s w).trans ?_
  change _ = constantCoefficient (Complex.I *
    ((v * w * crossCoefficient G W₂ W₁ (true, i, r) (b, j, s) : ℝ) : ℂ)) (-1)
  by_cases h : b = false ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, crossCoefficient, if_pos rfl]
    have hI := (integral_seam₂ G α ((W₁.chiDual s).2.1.const_smul w)).trans (congrArg (-·)
      (show _ = v * (w * _) by
        rw [hα, residualOnSeam, Manifold.pullback_smul, Manifold.pullback_smul,
          Manifold.pullback_smul, Manifold.pullback_smul, integral_wedgeForms_smul_left,
          integral_wedgeForms_smul_right]))
    refine congrArg (constantCoefficient · (-1))
      ((congrArg (fun x : ℝ => _ * (x : ℂ)) hI).trans ?_)
    rw [show signParity _ = signParity (W₂.deg r * W₁.deg s : ℕ) from signParity_congr (by
      have h2 : (2 : ZMod 2) = 0 := by decide
      push_cast
      linear_combination -(W₂.deg r : ZMod 2) * h2), ← ofReal_neg_one_pow]
    push_cast
    ring
  · have hc : crossCoefficient G W₂ W₁ (true, i, r) (b, j, s) = 0 := by
      rcases b with _ | _
      · exact if_neg fun e => h ⟨rfl, e.symm⟩
      · rfl
    rw [if_neg h, hc]
    simp [constantCoefficient, hbarMonomial_zero]

end FieldTheoryResults.BVBFV
