/-
The value of a functional with a form in the place of a composite field.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorKernel
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.FieldTheoryResults.BVBFV.SideForm

/-!
# The value of a functional after a collapse

## Main results

* `FieldTheoryResults.BVBFV.valueAtField_eq`: the value is that after a collapse with the form.
* `FieldTheoryResults.BVBFV.valueAtField_smul`: it is homogeneous in the form.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

/-- A field set to zero at a point. -/
theorem awayFrom_eq_offPoint (hn : n = 0) (y : N) (x : (G.variables ι).Point) :
    awayFrom hn y x = offPoint G y x := by
  obtain ⟨r | c, α⟩ := x
  · rfl
  · refine congrArg (Sigma.mk (Sum.inr c)) (Eq.symm ?_)
    exact dif_pos (removePoint hn y _).2

/-- Multiplication by a constant series. -/
theorem constantCoefficient_zero_mul (c : ℂ) (a : StateRing) :
    constantCoefficient c 0 * a = c • a := by
  rw [constantCoefficient, hbarMonomial, LaurentPolynomial.T_zero, mul_one, Algebra.smul_def,
    PowerSeries.algebraMap_apply]
  rfl

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (J : List ι)
  (F : List (G.variables ι).Point → StateRing) (rest : List (G.variables ι).Point)

/-- **The value at a form is that after a collapse** with this form. -/
theorem valueAtField_eq (a : StateRing)
    (σ : SideForm n N (bif inA then G.aPart else G.aPartᶜ)) :
    valueAtField oN inA J (a, σ) F rest = a * collapsedValue G oN inA J σ.1 σ.2.1 F rest := by
  unfold valueAtField collapsedValue
  refine congrArg (a * ·) ?_
  by_cases hJ : J = []
  · rw [dif_pos hJ, dif_neg (not_not.2 hJ)]
    by_cases hn : n = 0
    · rw [dif_pos hn, if_pos hn]
      refine finsum_congr fun y => ?_
      rw [constantCoefficient_zero_mul, List.map_congr_left fun x _ => awayFrom_eq_offPoint hn y x]
    · rw [dif_neg hn, if_neg hn, constantCoefficient_zero_mul]
  · rw [dif_neg hJ, dif_pos hJ, dif_pos σ.2.2]

open Classical in
/-- The value at a form is homogeneous in it. -/
theorem valueAtField_smul {F : List (G.variables ι).Point → StateRing}
    (hF : ∀ i (c : ℝ) v, F (⟨i, c • v⟩ :: rest) = c • F (⟨i, v⟩ :: rest)) (a : StateRing) (c : ℝ)
    {q : ℕ} (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q) :
    valueAtField oN inA J (a, ⟨q, c • α⟩) F rest =
      c • valueAtField oN inA J (a, ⟨q, α⟩) F rest := by
  have hint : ∀ (β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) (x : StateRing),
      ((Manifold.integral (𝓡 n) oN (c • β) : ℝ) : ℂ) • x =
        c • ((Manifold.integral (𝓡 n) oN β : ℝ) : ℂ) • x := fun β x => by
    rw [← algebraMap_smul ℂ c (_ • x), smul_smul]
    refine congrArg (· • x) ?_
    by_cases hq : q = Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    · rw [Manifold.LocalCohomology.integral_smul_form oN c β hq, Complex.ofReal_mul]
      rfl
    · rw [Manifold.integral, Manifold.integral, dif_neg hq, dif_neg hq, Complex.ofReal_zero,
        mul_zero]
  have hsum : ∀ f : N → StateRing, c • ∑ᶠ y, f y = ∑ᶠ y, c • f y := smul_finsum c
  have hpoint : ∀ y : N, (fun z => if z = y then (c • α).1 z else 0) =
      c • fun z => if z = y then α.1 z else 0 := fun y => funext fun z => by
    rw [Pi.smul_apply]
    split_ifs
    · rfl
    · exact (smul_zero c).symm
  unfold valueAtField
  rw [← mul_smul_comm]
  refine congrArg (a * ·) ?_
  dsimp only
  split_ifs with hJ hn
  · rw [hsum]
    refine finsum_congr fun y => ?_
    rw [← hint, ← hpoint]
  · exact hint _ _
  · exact hF (Sum.inr (inA, ⟨J, hJ⟩, q)) c α

section Multiples

variable {oN inA J rest} {F : List (G.variables ι).Point → StateRing}
  (hF : ∀ i (c : ℝ) v, F (⟨i, c • v⟩ :: rest) = c • F (⟨i, v⟩ :: rest))

include hF

/-- The value at the zero form. -/
theorem valueAtField_zero_of_smul (a : StateRing) (q : ℕ) :
    valueAtField oN inA J (a, (⟨q, 0⟩ : SideForm n N (bif inA then G.aPart else G.aPartᶜ))) F rest =
      0 := by
  have h := valueAtField_smul oN inA J rest hF a 0
    (0 : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q)
  rwa [zero_smul, zero_smul] at h

/-- The value after a collapse with a multiple of a form. -/
theorem collapsedValue_eq_smul {c : ℝ} {σ : SideForm n N (bif inA then G.aPart else G.aPartᶜ)}
    {q : ℕ} {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hq : q = σ.1)
    (h : ∀ y, (⟨q, α y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) = ⟨σ.1, c • σ.2.1 y⟩) :
    collapsedValue G oN inA J q α F rest = c • valueAtField oN inA J (1, σ) F rest := by
  subst hq
  obtain rfl : α = (c • σ.2).1 := funext fun y => eq_of_heq (Sigma.mk.inj_iff.1 (h y)).2
  rw [← valueAtField_smul oN inA J rest hF, valueAtField_eq, one_mul]

end Multiples

end FieldTheoryResults.BVBFV
