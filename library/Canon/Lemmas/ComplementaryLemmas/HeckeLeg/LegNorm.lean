import Canon.AlgebraicGeometry.FarguesFontaine.CoverFunctions.Leg
import Canon.Lemmas.ComplementaryLemmas.BunG.GaussNorm
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The equation of a leg has zeros

For a valuation ring `O` we compute the Gauss norm of the equation `t` of a leg on a circle that
misses the leg. There one term of the series is larger than all others, so multiplication by `t`
scales the norm. Hence `t` is not nilpotent.

## Main results

* `ComplementaryLemmas.LegNorm.legEquation_pow_ne_zero`: no power of `t` vanishes.
* `ComplementaryLemmas.LegNorm.not_isUnit_legEquation`: `t` is not invertible.
-/

noncomputable section

universe u

open WittVector
open scoped NNReal

namespace ComplementaryLemmas.LegNorm

open WittGauss

variable {p : ℕ} [Fact p.Prime]

section General

variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [PreValuationRing O] {ϖ : O}
  {w : Valuation O ℝ≥0} (hw : ∀ a, w a ≤ 1) (hϖ : w ϖ ≠ 0) (hϖ' : w ϖ < 1)

section

variable {r : ℝ≥0} (hr₀ : 0 < r) (hr : r < 1)

include hw hr₀ hϖ hr hϖ'

theorem norm_add_le (f g : Functions p ϖ) :
    norm w r (f + g) ≤ max (norm w r f) (norm w r g) := by
  have h := continuous_norm (p := p) (ϖ := ϖ) w r
  induction f, g using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_le (h.comp continuous_add)
      ((h.comp continuous_fst).max (h.comp continuous_snd))
  | ih f g =>
    rw [← UniformSpace.Completion.coe_add, norm_coe hw hr₀ hϖ hr hϖ', norm_coe hw hr₀ hϖ hr hϖ',
      norm_coe hw hr₀ hϖ hr hϖ']
    exact fracNorm_add_le hw hr₀ hϖ hr.le f g

theorem norm_teichmuller_mul (b : O) (f : Functions p ϖ) :
    norm w r (CoverFunctions.of (p : WittVector p O) (teichmuller p ϖ) (teichmuller p b) * f) =
      w b * norm w r f := by
  have h := continuous_norm (p := p) (ϖ := ϖ) w r
  induction f using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (h.comp (continuous_const.mul continuous_id)) (continuous_const.mul h)
  | ih f =>
    refine (congrArg (norm w r) (UniformSpace.Completion.coe_mul _ _).symm).trans ?_
    rw [norm_coe hw hr₀ hϖ hr hϖ', norm_coe hw hr₀ hϖ hr hϖ',
      fracNorm_algebraMap_mul hw hr₀ hϖ hr.le (gaussNorm_teichmuller_mul b)]

theorem norm_zero : norm w r (0 : Functions p ϖ) = 0 := by
  have h := norm_teichmuller_mul hw hϖ hϖ' hr₀ hr 0 (0 : Functions p ϖ)
  rwa [mul_zero, map_zero, zero_mul] at h

theorem norm_neg_le (f : Functions p ϖ) : norm w r (-f) ≤ norm w r f := by
  rw [← neg_one_mul]
  refine (norm_mul_le hw hr₀ hϖ hr hϖ' _ _).trans (mul_le_of_le_one_left' ?_)
  rw [← map_one (CoverFunctions.of (p : WittVector p O) (teichmuller p ϖ)), ← map_neg,
    norm_of hw hr₀ hϖ hr hϖ']
  exact gaussNorm_le_one hw hr.le _

/-- A series has at most the norm of its largest term. -/
theorem norm_le_of_hasSum {ι : Type*} {f : ι → Functions p ϖ} {s : Functions p ϖ} (hf : HasSum f s)
    {c : ℝ≥0} (h : ∀ i, norm w r (f i) ≤ c) : norm w r s ≤ c := by
  refine (isClosed_le (continuous_norm (p := p) (ϖ := ϖ) w r) continuous_const).mem_of_tendsto hf
    (.of_forall fun t => ?_)
  induction t using Finset.cons_induction with
  | empty => exact (norm_zero hw hϖ hϖ' hr₀ hr).trans_le zero_le
  | cons i t hi ih =>
    rw [Finset.sum_cons]
    exact (norm_add_le hw hϖ hϖ' hr₀ hr _ _).trans (max_le (h i) ih)

end

section Numbers

variable {β x y : ℝ≥0} (hβ : β ≤ 1) {p m : ℕ} (hp : 2 ≤ p) (hm : m ≠ 0)

include hp hm in
theorem exponent_le : (2 * p + 1) * p ^ m ≤ (2 * p - 1) * (m * p ^ m) + 2 * p := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  have h : 2 * (2 + q) - 1 = 2 * q + 3 := by omega
  rw [h]
  obtain rfl | hm' : m = 1 ∨ 2 ≤ m := by omega
  · apply le_of_eq
    ring
  · refine le_trans ?_ (Nat.le_add_right _ _)
    rw [← mul_assoc]
    gcongr
    nlinarith

include hp hm in
theorem exponent_le' : (2 * p - 1) * m + (2 * p + 1) ≤ 2 * p * p ^ m := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  have h : 2 * (2 + q) - 1 = 2 * q + 3 := by omega
  rw [h]
  induction m, Nat.one_le_iff_ne_zero.2 hm using Nat.le_induction with
  | base => nlinarith
  | succ m hm' ih =>
    have h₁ := ih (by omega)
    rw [pow_succ]
    nlinarith [Nat.zero_le (q * ((2 + q) ^ m)), Nat.zero_le (q * q * ((2 + q) ^ m)),
      Nat.zero_le (q * m)]

include hβ hp hm

theorem pow_mul_le_of_pow_eq (hx : x ^ p ^ m = β ^ (2 * p)) :
    (β ^ (2 * p - 1)) ^ m * x ≤ β ^ (2 * p + 1) := by
  refine (pow_le_pow_iff_left₀ zero_le zero_le (pow_pos (zero_lt_two.trans_le hp) m).ne').1 ?_
  rw [mul_pow, hx, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one zero_le hβ (exponent_le hp hm)

theorem le_of_pow_mul_eq (hβ₀ : β ≠ 0)
    (hy : (β ^ (2 * p - 1)) ^ m * y = (β ^ (2 * p)) ^ p ^ m * x) : y ≤ β ^ (2 * p + 1) * x := by
  have h : 0 < (β ^ (2 * p - 1)) ^ m := pow_pos (pow_pos (pos_iff_ne_zero.2 hβ₀) _) _
  refine (mul_le_mul_iff_right₀ h).1 ?_
  rw [hy, ← mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
  gcongr ?_ * x
  exact pow_le_pow_of_le_one zero_le hβ (exponent_le' hp hm)

end Numbers

section Leg

/-- The Gauss norm of a function on `Y_S`. -/
def curveNorm (w : Valuation O ℝ≥0) (r : ℝ≥0) (f : CurveFunctions p ϖ) : ℝ≥0 :=
  norm (p := p) (ϖ := ϖ) w r f

variable (k : Type) [Field k] [CharP k p] [Algebra k O] {a : O} (ha : SameZeros a ϖ) {β : ℝ≥0}
  (hβ₀ : β ≠ 0) (hβ : β < 1) (h : w a = β ^ (2 * p))

include hw hϖ hϖ' hβ₀ hβ h

theorem norm_legTerm_mul_le {n : ℤ} (hn : n ≠ 0) (f : CurveFunctions p ϖ) :
    curveNorm w (β ^ (2 * p - 1)) (CurveFunctions.legTerm k ϖ a n * f) ≤
      β ^ (2 * p + 1) * curveNorm w (β ^ (2 * p - 1)) f := by
  have hp := (Fact.out : p.Prime).two_le
  have hr₀ : 0 < β ^ (2 * p - 1) := pow_pos (pos_iff_ne_zero.2 hβ₀) _
  have hr : β ^ (2 * p - 1) < 1 := pow_lt_one₀ zero_le hβ (by omega)
  have h₁ (m : ℕ) (f : CurveFunctions p ϖ) : curveNorm w (β ^ (2 * p - 1))
      ((p : CurveFunctions p ϖ) ^ m * f) =
        (β ^ (2 * p - 1)) ^ m * curveNorm w (β ^ (2 * p - 1)) f :=
    norm_p_pow_mul hw hr₀ hϖ hr hϖ' m f
  have h₂ (b : O) (f : CurveFunctions p ϖ) : curveNorm w (β ^ (2 * p - 1))
      (CurveFunctions.of p ϖ (teichmuller p b) * f) =
        w b * curveNorm w (β ^ (2 * p - 1)) f :=
    norm_teichmuller_mul hw hϖ hϖ' hr₀ hr b f
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [CurveFunctions.legTerm, zpow_natCast, Units.val_pow_eq_pow_val, CurveFunctions.val_unit,
      mul_assoc, h₁, h₂, ← mul_assoc]
    gcongr
    refine pow_mul_le_of_pow_eq hβ.le hp (by simpa using hn) ?_
    rw [← map_pow, ← h, ← CurveFunctions.frobeniusEquivOfAlgebra_pow k, ← RingAut.mul_apply,
      zpow_neg, zpow_natCast, mul_inv_cancel]
    rfl
  · refine le_of_pow_mul_eq hβ.le hp (m := m) (by simpa using hn) hβ₀ ?_
    rw [← h₁, CurveFunctions.legTerm, ← mul_assoc, ← mul_assoc, neg_neg, zpow_natCast,
      CurveFunctions.frobeniusEquivOfAlgebra_pow, ← h, ← map_pow, ← h₂]
    congr 2
    rw [← CurveFunctions.val_unit, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg,
      zpow_natCast, mul_inv_cancel, Units.val_one, one_mul]

include ha in
/-- On a circle that misses the leg, its equation has constant absolute value. -/
theorem norm_legEquation_mul (f : CurveFunctions p ϖ) :
    curveNorm w (β ^ (2 * p - 1)) (CurveFunctions.legEquation k ϖ a * f) =
      w a * curveNorm w (β ^ (2 * p - 1)) f := by
  have hp := (Fact.out : p.Prime).two_le
  have hr₀ : 0 < β ^ (2 * p - 1) := pow_pos (pos_iff_ne_zero.2 hβ₀) _
  have hr : β ^ (2 * p - 1) < 1 := pow_lt_one₀ zero_le hβ (by omega)
  have h₀ : CurveFunctions.legTerm k ϖ a 0 = CurveFunctions.of p ϖ (teichmuller p a) := by
    simp [CurveFunctions.legTerm]
  set N := curveNorm w (β ^ (2 * p - 1)) f with hN
  set x := CurveFunctions.legEquation k ϖ a * f
  set y := CurveFunctions.of p ϖ (teichmuller p a) * f with hy
  have hyN : curveNorm w (β ^ (2 * p - 1)) y = w a * N :=
    norm_teichmuller_mul hw hϖ hϖ' hr₀ hr a f
  have hxy : curveNorm w (β ^ (2 * p - 1)) (x - y) ≤ β ^ (2 * p + 1) * N := by
    have h₁ := hasSum_ite_sub_hasSum
      ((CurveFunctions.summable_legTerm (p := p) k ha).hasSum.mul_right f) 0
    rw [h₀] at h₁
    refine norm_le_of_hasSum hw hϖ hϖ' hr₀ hr h₁ fun n => ?_
    split_ifs with hn
    · exact (norm_zero hw hϖ hϖ' hr₀ hr).trans_le zero_le
    · exact norm_legTerm_mul_le hw hϖ hϖ' k hβ₀ hβ h hn f
  have h₁ : curveNorm w (β ^ (2 * p - 1)) x ≤ max (w a * N) (β ^ (2 * p + 1) * N) := by
    rw [← add_sub_cancel y x, ← hyN]
    exact (norm_add_le hw hϖ hϖ' hr₀ hr _ _).trans (max_le_max le_rfl hxy)
  have h₂ : w a * N ≤ max (curveNorm w (β ^ (2 * p - 1)) x) (β ^ (2 * p + 1) * N) := by
    rw [← hyN, ← sub_sub_cancel x y, sub_eq_add_neg]
    exact (norm_add_le hw hϖ hϖ' hr₀ hr _ _).trans
      (max_le_max le_rfl ((norm_neg_le hw hϖ hϖ' hr₀ hr _).trans hxy))
  rw [h] at h₁ h₂ ⊢
  obtain hN₀ | hN₀ := eq_or_ne N 0
  · simpa [hN₀] using h₁
  · have h₃ : β ^ (2 * p + 1) * N < β ^ (2 * p) * N := by
      rw [pow_succ]
      exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right (pow_pos (pos_iff_ne_zero.2 hβ₀) _) hβ)
        (pos_iff_ne_zero.2 hN₀)
    refine le_antisymm (h₁.trans (max_le le_rfl h₃.le)) ((le_max_iff.1 h₂).resolve_right h₃.not_ge)

end Leg

end General

section

variable {O : Type u} [CommRing O] [PerfectRing O p] [PreValuationRing O] {ϖ : O}
  {w : Valuation O ℝ≥0} (hw : ∀ a, w a ≤ 1) (hϖ : w ϖ ≠ 0) (hϖ' : w ϖ < 1) (k : Type) [Field k]
  [CharP k p] [Algebra k O] {a : O} (ha : SameZeros a ϖ)

include hw hϖ hϖ' ha

/-- The equation of a leg is not nilpotent. -/
theorem legEquation_pow_ne_zero (n : ℕ) : CurveFunctions.legEquation (p := p) k ϖ a ^ n ≠ 0 := by
  have : Nontrivial O := ⟨ϖ, 0, fun h => hϖ (by rw [h, map_zero])⟩
  have := charP_of_injective_algebraMap (algebraMap k O).injective p
  have hp := (Fact.out : p.Prime).pos
  have h₀ : w a ≠ 0 := by
    obtain ⟨m, b, hb⟩ := ha.exists_dvd_pow
    intro h
    have h₁ := congrArg w hb
    rw [map_pow, map_mul, h, zero_mul] at h₁
    exact pow_ne_zero m hϖ h₁
  have h₁ : w a < 1 := by
    obtain ⟨m, b, hb⟩ := ha.exists_dvd_pow'
    by_contra h
    have h₁ := congrArg w hb
    rw [map_pow, map_mul] at h₁
    exact (h₁.trans_lt (mul_lt_one_of_lt_of_le hϖ' (hw b))).not_ge (one_le_pow₀ (not_lt.1 h))
  obtain ⟨β, hβ⟩ : ∃ β : ℝ≥0, β ^ (2 * p) = w a := ⟨_, NNReal.rpow_inv_natCast_pow _ (by omega)⟩
  have hβ₀ : β ≠ 0 := by rintro rfl; exact h₀ (hβ.symm.trans (zero_pow (by omega)))
  have hβ₁ : β < 1 := by
    by_contra h
    exact h₁.not_ge (hβ ▸ one_le_pow₀ (not_lt.1 h))
  have hr₀ : 0 < β ^ (2 * p - 1) := pow_pos (pos_iff_ne_zero.2 hβ₀) _
  have hr : β ^ (2 * p - 1) < 1 := pow_lt_one₀ zero_le hβ₁ (by omega)
  have h (n : ℕ) : curveNorm w (β ^ (2 * p - 1)) (CurveFunctions.legEquation (p := p) k ϖ a ^ n) =
      w a ^ n := by
    induction n with
    | zero => exact (norm_one hw hr₀ hϖ hr hϖ').trans (pow_zero _).symm
    | succ n ih =>
      rw [pow_succ', norm_legEquation_mul hw hϖ hϖ' k ha hβ₀ hβ₁ hβ.symm, ih, pow_succ']
  intro h'
  have h'' := h n
  rw [h'] at h''
  exact pow_ne_zero n h₀ (h''.symm.trans (norm_zero hw hϖ hϖ' hr₀ hr))

/-- The equation of a leg has zeros. -/
theorem not_isUnit_legEquation : ¬ IsUnit (CurveFunctions.legEquation (p := p) k ϖ a) := fun h =>
  zero_ne_one (eq_of_frobeniusEquiv_eq hw hϖ hϖ' k h (a := 0) (b := 1) (by
    rw [pow_zero, mul_one, pow_one, mul_comm, CurveFunctions.frobeniusEquiv_legEquation k ha]))

end

end ComplementaryLemmas.LegNorm
