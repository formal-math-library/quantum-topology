/-
The pairing along a seam of one point.
-/
import Canon.Lemmas.FieldTheory.BVBFV.StateRing
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.PointContraction
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Linear

/-!
# Pairing along a point

On a seam of one point the fields `𝔹` and `𝔸` are multiples of one odd field each.  So the Gaussian
integral over them has two terms: the product of the functionals without fields on the seam and that
of their values on one field on either side.

## Main definitions

* `BVBFV.IsPointSeries`: a function of fields on the seam is given by two series.

## Main results

* `BVBFV.isSeamIntegral_point`: **the integral over the fields at one point.**

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {M₁ M₂ M : PolarisedManifold 0} {G : BoundaryGluing M₂ M₁ M} {P : PolarisedManifold 0}
  {j : G.S → P.N} {inA : Bool} (y : G.S)

variable (G j) in
/-- A function of fields on a seam of one point `y`: it is `A` without fields, `B` times the value
of a field at `y`, and zero on more fields. -/
def IsPointSeries (v : FieldSeries P Unit inA) (A B : StateRing) : Prop :=
  (∀ i p β, v 0 i p β = A) ∧
  (∀ i p β, (∀ r, ∀ z ∉ range j, (β r).1 z = 0) → v 1 i p β = ((β 0).1 (j y) 0 : ℝ) • B) ∧
  ∀ k i p β, (∀ r, ∀ z ∉ range j, (β r).1 z = 0) → v (k + 2) i p β = 0

variable [Subsingleton G.S]

include y in
/-- A number is a kernel of itself. -/
theorem isFieldKernel_point_zero {p : Fin 0 → Fin (0 + 1)} {v : FieldFunction P inA p} {z : ℂ}
    (hv : ∀ β, v β = z) : IsFieldKernel G j inA v (.ofParts (constantKernel G z)) := by
  rw [IsFieldKernel, SeamForm.parts_ofParts]
  refine ⟨isBlockHomogeneous_constantKernel G _ fun r => r.elim0,
    fun β _ => ⟨isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩
  rw [configurationIntegral_point_of_le_one _ _ (Nat.zero_le 1) y,
    kernelIntegrand_constantKernel_zero G z _ fun _ => List.ofFn_zero, pow_zero, one_mul, hv]

/-- The kernel of a multiple of the value of one field. -/
theorem isFieldKernel_point_one {p : Fin 1 → Fin (0 + 1)} {v : FieldFunction P inA p} {z : ℂ}
    (hv : ∀ β, (∀ r, ∀ z ∉ range j, (β r).1 z = 0) → v β = ((β 0).1 (j y) 0 : ℝ) * z) :
    IsFieldKernel G j inA v
      (.ofParts (constantKernel G (pointSign G.seamOrientation y * -z))) := by
  obtain rfl : p = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
  rw [IsFieldKernel, SeamForm.parts_ofParts]
  refine ⟨isBlockHomogeneous_constantKernel G _ fun r => rfl,
    fun β hβ => ⟨isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩
  simp only [List.ofFn_succ, List.ofFn_zero]
  rw [configurationIntegral_point_of_le_one _ _ le_rfl y,
    kernelIntegrand_constantKernel_one G _ _, pow_one, pointSign_neg, hv β hβ]
  erw [pullback_zero_form]
  have hs := pointSign_mul_self G y
  have h0 : (β 0).1 (j y) 0 = (β 0).1 (j y) ![] := congrArg _ (funext fun a : Fin 0 => a.elim0)
  rw [h0]
  push_cast
  linear_combination -((β 0).1 (j y) ![] : ℂ) * z * hs

variable {v₂ : FieldSeries M₂ Unit false} {v₁ : FieldSeries M₁ Unit true} {A B C D : StateRing}

/-- The terms of the integral over the fields at one point. -/
def pointTerm (A B C D : StateRing) (s : ℂ) (k : ℕ) (K₂ : ℕ) (e₂ : ℤ) (K₁ : ℕ) (e₁ : ℤ) : ℂ :=
  match k with
  | 0 => (PowerSeries.coeff K₂ A).coeff e₂ * (PowerSeries.coeff K₁ C).coeff e₁
  | 1 => s * ((PowerSeries.coeff K₂ B).coeff e₂ * (PowerSeries.coeff K₁ D).coeff e₁)
  | _ + 2 => 0

/-- These are the terms. -/
theorem isTermFamily_pointTerm (h₂ : IsPointSeries G G.seam₁ y v₂ A B)
    (h₁ : IsPointSeries G G.seam₂ y v₁ C D) (d : ℤ) :
    IsTermFamily G v₂ v₁ d fun k _ => pointTerm A B C D
      (pointSign G.seamOrientation y * ((d.negOnePow : ℤˣ) : ℤ)) k := by
  intro k i K₂ e₂ K₁ e₁
  match k with
  | 0 =>
    refine ⟨fun _ => .ofParts (constantKernel G ((PowerSeries.coeff K₂ A).coeff e₂)),
      fun _ => .ofParts (constantKernel G ((PowerSeries.coeff K₁ C).coeff e₁)),
      fun q => isFieldKernel_point_zero y fun β => ?_,
      fun q => isFieldKernel_point_zero y fun β => ?_,
      isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩
    · rw [fieldCoeff, h₂.1]
    · rw [fieldCoeff, h₁.1]
    · rw [configurationIntegral_point_of_le_one _ _ (Nat.zero_le 1) y, contractionIntegrand_eq]
      simp [SeamForm.parts_ofParts, kernelProduct_constantKernel, wickSign, pointTerm]
  | 1 =>
    refine ⟨fun _ => _, fun _ => _, fun q => isFieldKernel_point_one y
        (z := (PowerSeries.coeff K₂ B).coeff e₂) fun β hβ => ?_,
      fun q => isFieldKernel_point_one y (z := (PowerSeries.coeff K₁ D).coeff e₁) fun β hβ => ?_,
      isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩
    · rw [fieldCoeff, h₂.2.1 i q β hβ, coeff_smul_stateRing]
    · rw [fieldCoeff, h₁.2.1 i q β hβ, coeff_smul_stateRing]
    · have hs := pointSign_mul_self G y
      rw [configurationIntegral_point_of_le_one _ _ le_rfl y, contractionIntegrand_eq]
      simp only [SeamForm.parts_ofParts, kernelProduct_constantKernel]
      rw [Fintype.sum_eq_single (fun _ : Fin 1 => (0 : Fin (0 + 1))) fun q hq =>
        absurd (funext fun r => Subsingleton.elim (α := Fin 1) _ _) hq]
      have hw : wickSign 0 (fun _ : Fin 1 => (0 : Fin (0 + 1))) d = -d.negOnePow := by
        simp [wickSign, Int.negOnePow_add]
      rw [hw, pointSign_neg, pointTerm]
      push_cast
      linear_combination -(pointSign G.seamOrientation y : ℂ) * ((d.negOnePow : ℤˣ) : ℤ) *
        (PowerSeries.coeff K₂ B).coeff e₂ * (PowerSeries.coeff K₁ D).coeff e₁ * hs
  | k + 2 =>
    exact ⟨fun _ => _, fun _ => _, fun q => isFieldKernel_zero fun β hβ => by
        rw [fieldCoeff, h₂.2.2 k i q β hβ]; simp,
      fun q => isFieldKernel_zero fun β hβ => by rw [fieldCoeff, h₁.2.2 k i q β hβ]; simp,
      isConfigurationIntegrable_of_dim_zero _ _ _,
      (configurationIntegral_point_eq_zero _ _ (Nat.le_add_left 2 k) _).symm⟩

/-- The powers of `ħ` in the first coefficients of a series are bounded. -/
theorem exists_hbarBound (s : StateRing) (K : ℕ) :
    ∃ N : ℕ, ∀ K' ≤ K, ∀ e : ℤ, (N : ℤ) < |e| → (PowerSeries.coeff K' s).coeff e = 0 := by
  refine ⟨(Finset.range (K + 1)).sup fun K' => (PowerSeries.coeff K' s).coeff.support.sup
    Int.natAbs, fun K' hK' e he => ?_⟩
  by_contra h0
  have h1 := (Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 h0)).trans
    (Finset.le_sup (f := fun K' => (PowerSeries.coeff K' s).coeff.support.sup Int.natAbs)
      (Finset.mem_range.2 (show K' < K + 1 by omega)))
  have h2 := Int.natCast_natAbs e
  omega

/-- The coefficients of a product, with bounds for the first factor. -/
theorem coeff_mul_of_hbarBound {s t : StateRing} {K : ℕ} {m : ℤ}
    (hm : ∀ K' ≤ K, ∀ e : ℤ, m < |e| → (PowerSeries.coeff K' s).coeff e = 0) (e : ℤ) :
    (PowerSeries.coeff K (s * t)).coeff e = ∑ K₂ ∈ Finset.range (K + 1), ∑ e₂ ∈ Finset.Icc (-m) m,
      (PowerSeries.coeff K₂ s).coeff e₂ * (PowerSeries.coeff (K - K₂) t).coeff (e - e₂) := by
  rw [EmptyStateModel.coeff_coeff_mul]
  refine Finset.sum_congr rfl fun K₂ hK => finsum_eq_sum_of_support_subset _ fun e₂ he => ?_
  rw [Finset.coe_Icc, mem_Icc, ← abs_le]
  exact not_lt.1 fun h => he (mul_eq_zero_of_left
    (hm K₂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK)) e₂ h) _)

/-- **The integral of two functions of the fields at one point.** -/
theorem isFieldIntegral_point (h₂ : IsPointSeries G G.seam₁ y v₂ A B)
    (h₁ : IsPointSeries G G.seam₂ y v₁ C D) (d : ℤ) :
    IsFieldIntegral G v₂ v₁ d (A * C + PowerSeries.C (hbarMonomial
      (Complex.I * (pointSign G.seamOrientation y * ((d.negOnePow : ℤˣ) : ℤ))) 1) * (B * D)) := by
  set s : ℂ := pointSign G.seamOrientation y * ((d.negOnePow : ℤˣ) : ℤ)
  refine ⟨_, isTermFamily_pointTerm y h₂ h₁ d, fun K => ?_⟩
  obtain ⟨N, hN⟩ := exists_hbarBound A K
  obtain ⟨N', hN'⟩ := exists_hbarBound B K
  refine ⟨N + N' + 1, fun k i q K' hK e he β hβ => ?_, fun e => ?_⟩
  · match k with
    | 0 =>
      rw [fieldCoeff, h₂.1]
      exact hN K' hK e (by omega)
    | 1 =>
      rw [fieldCoeff, h₂.2.1 i q β hβ, coeff_smul_stateRing, hN' K' hK e (by omega), mul_zero]
      rfl
    | k + 2 =>
      rw [fieldCoeff, h₂.2.2 k i q β hβ]
      simp
  · rw [termSum, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by
      simp [pointTerm]]
    simp only [Fintype.sum_unique, pointTerm]
    have h1 := coeff_mul_of_hbarBound (t := D) (m := (N + N' + 1 : ℕ))
      (fun K' hK e he => hN' K' hK e (by omega)) (e - 1)
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_mul_of_hbarBound (s := A) (m := (N + N' + 1 : ℕ)) fun K' hK e he =>
        hN K' hK e (by omega)]
    have h2 : (PowerSeries.coeff K (PowerSeries.C (hbarMonomial (Complex.I * s) 1) *
        (B * D))).coeff e = Complex.I * s * (PowerSeries.coeff K (B * D)).coeff (e - 1) := by
      rw [PowerSeries.coeff_C_mul, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
      exact (AddMonoidAlgebra.coeff_single_mul_apply ..).trans
        (congrArg (_ * ·) (congrArg _ (neg_add_eq_sub 1 e)))
    rw [h2, h1, add_comm]
    simp [Finset.mul_sum, sub_right_comm, mul_assoc, s]

/-! ### Formal functionals -/

omit [Subsingleton G.S] in
/-- The field `b` of degree zero on one side of the boundary, as a variable with one letter. -/
abbrev oneField {ρ : Type} (deg : ρ → ℕ)
    (b : sideForms 0 P.N (bif inA then P.aPart else P.aPartᶜ) 0) :
    (compositeSpace 0 P.N Unit ρ P.aPart deg).Point :=
  ⟨Sum.inr (inA, ⟨[()], List.cons_ne_nil _ _⟩, 0), b⟩

/-- **A formal functional depends on the fields at one point by two series**: its values without and
with one field `b` there. -/
theorem isPointSeries_fieldSeries {ρ : Type} {deg : ρ → ℕ}
    {f : List (compositeSpace 0 P.N Unit ρ P.aPart deg).Point → StateRing}
    (hf : f ∈ formalFunctionals _ StateRing)
    {b : sideForms 0 P.N (bif inA then P.aPart else P.aPartᶜ) 0}
    (hb : ∀ z ∉ range j, b.1 z = 0) (hb' : b.1 (j y) 0 = 1)
    (a : List (compositeSpace 0 P.N Unit ρ P.aPart deg).Point) :
    IsPointSeries G j y (fieldSeries inA f a) (f a) (f (oneField deg b :: a)) := by
  have key : ∀ β : sideForms 0 P.N (bif inA then P.aPart else P.aPartᶜ) 0,
      (∀ z ∉ range j, β.1 z = 0) → β = (β.1 (j y) 0 : ℝ) • b := fun β hβ =>
    Subtype.ext (funext fun z => ContinuousAlternatingMap.ext fun v => by
      obtain rfl : v = 0 := Subsingleton.elim _ _
      by_cases hz : z ∈ range j
      · obtain ⟨y', rfl⟩ := hz
        obtain rfl := Subsingleton.elim y' y
        show β.1 (j y') 0 = β.1 (j y') 0 * b.1 (j y') 0
        rw [hb', mul_one]
      · show β.1 z 0 = β.1 (j y) 0 * b.1 z 0
        rw [hβ z hz, hb z hz]
        exact (mul_zero _).symm)
  have h1 : ∀ (β : sideForms 0 P.N (bif inA then P.aPart else P.aPartᶜ) 0) pre post,
      (∀ z ∉ range j, β.1 z = 0) → f (pre ++ oneField deg β :: post) =
        (β.1 (j y) 0 : ℝ) • f (pre ++ oneField deg b :: post) := fun β pre post hβ =>
    (congrArg (fun γ => f (pre ++ oneField deg γ :: post)) (key β hβ)).trans
      (hf.2.1 pre post (oneField deg b).1 _ (oneField deg b).2)
  refine ⟨fun i p β => rfl, fun i p β hβ => ?_, fun k i p β hβ => ?_⟩
  · obtain rfl : p = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
    exact h1 (β 0) [] a (hβ 0)
  · obtain rfl : p = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
    have h2 : ∀ post, f (oneField deg b :: oneField deg b :: post) = 0 := fun post =>
      eq_zero_of_odd_twice hf [] post (x := oneField deg b) (by
        cases inA
        exacts [⟨-1, rfl⟩, ⟨0, rfl⟩])
    rw [fieldSeries, sideVariables, List.ofFn_succ, List.ofFn_succ]
    refine (h1 (β 0) [] _ (hβ 0)).trans ?_
    refine (congrArg (_ • ·) ((h1 (β 1) [oneField deg b] _ (hβ 1)).trans
      (congrArg (_ • ·) (h2 _)))).trans ?_
    rw [smul_zero, smul_zero]

variable {ρ₁ ρ₂ : Type} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}
  {Ψ₂ : List (compositeSpace 0 M₂.N Unit ρ₂ M₂.aPart deg₂).Point → StateRing}
  {Ψ₁ : List (compositeSpace 0 M₁.N Unit ρ₁ M₁.aPart deg₁).Point → StateRing}

/-- **The integral over the fields at one point** of the product of two formal functionals: the
product of their values without fields there plus `± i ħ` times that of their values on fields `b`
and `b'` with the value one. -/
theorem isSeamIntegral_point (h₂ : Ψ₂ ∈ formalFunctionals _ StateRing)
    (h₁ : Ψ₁ ∈ formalFunctionals _ StateRing)
    {b : sideForms 0 M₂.N (bif false then M₂.aPart else M₂.aPartᶜ) 0}
    (hb : ∀ z ∉ range G.seam₁, b.1 z = 0) (hby : b.1 (G.seam₁ y) 0 = 1)
    {b' : sideForms 0 M₁.N (bif true then M₁.aPart else M₁.aPartᶜ) 0}
    (hb' : ∀ z ∉ range G.seam₂, b'.1 z = 0) (hby' : b'.1 (G.seam₂ y) 0 = 1)
    (a : List (compositeSpace 0 M₂.N Unit ρ₂ M₂.aPart deg₂).Point)
    (c : List (compositeSpace 0 M₁.N Unit ρ₁ M₁.aPart deg₁).Point) :
    IsSeamIntegral G Ψ₂ Ψ₁ a c (Ψ₂ a * Ψ₁ c + PowerSeries.C (hbarMonomial (Complex.I *
      (pointSign G.seamOrientation y * (((GradedSpace.listDegree _ a).negOnePow : ℤˣ) : ℤ))) 1) *
        (Ψ₂ (oneField deg₂ b :: a) * Ψ₁ (oneField deg₁ b' :: c))) :=
  isSeamIntegral_iff.2 (isFieldIntegral_point y (isPointSeries_fieldSeries y h₂ hb hby a)
    (isPointSeries_fieldSeries y h₁ hb' hby' c) _)

end BVBFV
