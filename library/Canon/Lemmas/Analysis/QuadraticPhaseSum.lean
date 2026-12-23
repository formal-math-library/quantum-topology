/-
Bounds for exponential sums with a quadratic phase.
-/
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Exponential sums with a quadratic phase

The sums `∑_{t < T} e (a t + c t ^ 2 / r)`, `e x = exp (2 π i x)`, of at most `r` terms are
bounded by a multiple of `√(r (1 + log r))` that depends only on `c ≠ 0`, so they are `o (r)`
uniformly in `a`; this is Weyl's differencing.  Away from stationary points the summation by
parts gives the sharper bound of Kusmin and Landau, here with weights `1 / t`.

## Main results

* `QuadraticPhaseSum.norm_sq_sum_range_le`: Weyl differencing on a short range.
* `QuadraticPhaseSum.exists_norm_sum_range_le`: the bound on ranges of length at most `r`.
* `QuadraticPhaseSum.norm_sum_range_smul_le`: summation by parts.
* `QuadraticPhaseSum.norm_sum_range_div_le`: sums with weights `1 / t` whose phase has increments
  away from the integers.
-/

open Real Finset
open scoped FourierTransform ComplexConjugate

namespace QuadraticPhaseSum

theorem coe_fourierChar_add (x y : ℝ) : (𝐞 (x + y) : ℂ) = 𝐞 x * 𝐞 y := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

theorem coe_fourierChar_intCast (k : ℤ) : (𝐞 (k : ℝ) : ℂ) = 1 := by
  rw [Real.fourierChar_apply, ← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1
  push_cast
  ring

theorem coe_fourierChar_add_intCast (x : ℝ) (k : ℤ) : (𝐞 (x + k) : ℂ) = 𝐞 x := by
  rw [coe_fourierChar_add, coe_fourierChar_intCast, mul_one]

theorem conj_coe_fourierChar (x : ℝ) : conj (𝐞 x : ℂ) = 𝐞 (-x) := by
  rw [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

theorem norm_coe_fourierChar_sub_one (x : ℝ) : ‖(𝐞 x : ℂ) - 1‖ = |2 * sin (π * x)| := by
  rw [Real.fourierChar_apply, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  congr 2
  ring_nf

theorem norm_coe_fourierChar_sub_le (x y : ℝ) :
    ‖(𝐞 x : ℂ) - 𝐞 y‖ ≤ 2 * π * |x - y| := by
  have h : (𝐞 x : ℂ) - 𝐞 y = 𝐞 y * ((𝐞 (x - y) : ℂ) - 1) := by
    rw [mul_sub, ← coe_fourierChar_add, mul_one, add_sub_cancel]
  rw [h, norm_mul, Circle.norm_coe, one_mul, norm_coe_fourierChar_sub_one, abs_mul, abs_two,
    mul_assoc, mul_le_mul_iff_right₀ two_pos]
  exact (Real.abs_sin_le_abs (x := π * (x - y))).trans (by rw [abs_mul, abs_of_pos pi_pos])

/-- A number at distance at least `δ` from the integers has `e x` at distance at least `4 δ`
from one. -/
theorem four_mul_le_norm_coe_fourierChar_sub_one {x δ : ℝ} (hx : ∀ k : ℤ, δ ≤ |x - k|) :
    4 * δ ≤ ‖(𝐞 x : ℂ) - 1‖ := by
  rw [← coe_fourierChar_add_intCast x (-round x), norm_coe_fourierChar_sub_one, abs_mul, abs_two]
  have h1 : |x - round x| ≤ 1 / 2 := abs_sub_round x
  have h2 := mul_abs_le_abs_sin (x := π * (x - round x))
    (by rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos])
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at h2
  rw [Int.cast_neg, ← sub_eq_add_neg]
  linarith [hx (round x)]

/-- The square of the norm of a sum, by the differences of the indices. -/
theorem normSq_sum_range (z : ℕ → ℂ) (T : ℕ) :
    Complex.normSq (∑ t ∈ range T, z t) = ∑ t ∈ range T, Complex.normSq (z t) +
      2 * (∑ h ∈ range T, ∑ t ∈ range (T - (h + 1)), z (t + (h + 1)) * conj (z t)).re := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h : ∑ h ∈ range (T + 1), ∑ t ∈ range (T + 1 - (h + 1)), z (t + (h + 1)) * conj (z t) =
        (∑ h ∈ range T, ∑ t ∈ range (T - (h + 1)), z (t + (h + 1)) * conj (z t)) +
          z T * conj (∑ t ∈ range T, z t) := by
      rw [sum_range_succ, Nat.sub_self, range_zero, sum_empty, add_zero, map_sum, mul_sum,
        ← sum_range_reflect (fun t => z T * conj (z t)) T, ← sum_add_distrib]
      refine sum_congr rfl fun h hh => ?_
      have hh := mem_range.1 hh
      rw [show T + 1 - (h + 1) = T - (h + 1) + 1 by omega, sum_range_succ,
        show T - (h + 1) + (h + 1) = T by omega, show T - 1 - h = T - (h + 1) by omega]
    rw [sum_range_succ, sum_range_succ, h, Complex.normSq_add, ih, Complex.add_re]
    have : ((∑ t ∈ range T, z t) * conj (z T)).re = (z T * conj (∑ t ∈ range T, z t)).re := by
      simp [Complex.mul_re]
      ring
    rw [this]
    ring

theorem norm_geom_sum_le {q : ℂ} (hq : ‖q‖ = 1) (hq1 : q ≠ 1) (n : ℕ) :
    ‖∑ t ∈ range n, q ^ t‖ ≤ 2 / ‖q - 1‖ := by
  rw [geom_sum_eq hq1, norm_div]
  gcongr
  exact (norm_sub_le _ _).trans (by rw [norm_pow, hq, one_pow, norm_one]; norm_num)

/-- Weyl's differencing on a range of length at most `1 / (4 |b|)`. -/
theorem norm_sq_sum_range_le (a : ℝ) {b : ℝ} (hb : b ≠ 0) {T : ℕ} (hT : 4 * |b| * T ≤ 1) :
    ‖∑ t ∈ range T, (𝐞 (a * t + b * t ^ 2) : ℂ)‖ ^ 2 ≤ T + (1 + log T) / (2 * |b|) := by
  rw [← Complex.normSq_eq_norm_sq, normSq_sum_range]
  refine add_le_add (le_of_eq (by simp [Circle.normSq_coe])) ?_
  have hb' : 0 < |b| := abs_pos.2 hb
  have inner : ∀ h ∈ range T, ‖∑ t ∈ range (T - (h + 1)),
      (𝐞 (a * ((t + (h + 1) : ℕ) : ℝ) + b * ((t + (h + 1) : ℕ) : ℝ) ^ 2) : ℂ) *
        conj (𝐞 (a * t + b * (t : ℝ) ^ 2) : ℂ)‖ ≤ (4 * |b|)⁻¹ * ((h + 1 : ℕ) : ℝ)⁻¹ := by
    intro h hh
    set x : ℝ := 2 * b * (h + 1 : ℕ) with hx
    have hq : ∀ k : ℤ, |x| ≤ |x - k| := by
      intro k
      have hle : |x| ≤ 1 / 2 := by
        have : ((h + 1 : ℕ) : ℝ) ≤ T := Nat.cast_le.2 (mem_range.1 hh)
        rw [hx, abs_mul, abs_mul, abs_two, Nat.abs_cast]
        nlinarith
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        linarith [abs_sub_abs_le_abs_sub (k : ℝ) x, abs_sub_comm (k : ℝ) x]
    have hxpos : 0 < |x| := abs_pos.2 (by positivity)
    have hne := four_mul_le_norm_coe_fourierChar_sub_one hq
    have hterm : ∀ t : ℕ, (𝐞 (a * ((t + (h + 1) : ℕ) : ℝ) +
        b * ((t + (h + 1) : ℕ) : ℝ) ^ 2) : ℂ) * conj (𝐞 (a * t + b * (t : ℝ) ^ 2) : ℂ) =
          (𝐞 (a * (h + 1 : ℕ) + b * ((h + 1 : ℕ) : ℝ) ^ 2) : ℂ) * (𝐞 x : ℂ) ^ t := by
      intro t
      rw [conj_coe_fourierChar, ← coe_fourierChar_add, ← Circle.coe_pow,
        ← AddChar.map_nsmul_eq_pow, ← coe_fourierChar_add]
      congr 2
      rw [hx, nsmul_eq_mul]
      push_cast
      ring
    simp_rw [hterm]
    rw [← mul_sum, norm_mul, Circle.norm_coe, one_mul]
    refine (norm_geom_sum_le (Circle.norm_coe _) ?_ _).trans ?_
    · intro he
      rw [he] at hne
      simp at hne
      linarith
    · calc 2 / ‖(𝐞 x : ℂ) - 1‖ ≤ 2 / (4 * |x|) := by gcongr
        _ = _ := by
          rw [hx, abs_mul, abs_mul, abs_two, Nat.abs_cast]
          field_simp
  refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    ((norm_sum_le _ _).trans (sum_le_sum inner))) two_pos.le).trans ?_
  rw [← mul_sum]
  have hH : ∑ h ∈ range T, ((h + 1 : ℕ) : ℝ)⁻¹ ≤ 1 + log T :=
    le_of_eq_of_le (by simp [harmonic]) (harmonic_le_one_add_log T)
  calc 2 * ((4 * |b|)⁻¹ * ∑ h ∈ range T, ((h + 1 : ℕ) : ℝ)⁻¹)
      ≤ 2 * ((4 * |b|)⁻¹ * (1 + log T)) := by gcongr
    _ = _ := by field_simp; ring

/-- The sums of at most `r` terms with the phase `a t + c t ^ 2 / r` are bounded by a multiple of
`√(r (1 + log r))` which depends only on `c`. -/
theorem exists_norm_sum_range_le {c : ℝ} (hc : c ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a : ℝ) (r T : ℕ), 0 < r → T ≤ r →
      ‖∑ t ∈ range T, (𝐞 (a * t + c * t ^ 2 / r) : ℂ)‖ ≤ C * √(r * (1 + log r)) := by
  set D : ℕ := ⌈4 * |c|⌉₊ + 1 with hD
  refine ⟨(2 * D : ℕ) * √(1 + 1 / (2 * |c|)), by positivity, fun a r T hr hT => ?_⟩
  set B : ℝ := √(1 + 1 / (2 * |c|)) * √(r * (1 + log r)) with hB
  have hlog : (0 : ℝ) ≤ log r := log_natCast_nonneg r
  have short : ∀ (a : ℝ) (L : ℕ), L * D ≤ r →
      ‖∑ t ∈ range L, (𝐞 (a * t + c * t ^ 2 / r) : ℂ)‖ ≤ B := by
    intro a L hL
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr
    have hLr : (L : ℝ) ≤ r :=
      Nat.cast_le.2 ((Nat.le_mul_of_pos_right _ (by omega)).trans hL)
    have hL' : 4 * |c / r| * L ≤ 1 := by
      have h1 : (L : ℝ) * D ≤ r := by exact_mod_cast hL
      have h2 : 4 * |c| ≤ D := (Nat.le_ceil _).trans (by rw [hD]; push_cast; linarith)
      rw [abs_div, Nat.abs_cast, mul_div_assoc', div_mul_eq_mul_div, div_le_one hrpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    have := norm_sq_sum_range_le a (div_ne_zero hc hrpos.ne') hL'
    have hlogL : log L ≤ log r := by
      rcases Nat.eq_zero_or_pos L with rfl | hL0
      · simpa using hlog
      · exact log_le_log (Nat.cast_pos.2 hL0) hLr
    simp_rw [div_mul_eq_mul_div] at this
    rw [hB, ← sqrt_mul (by positivity)]
    refine le_sqrt_of_sq_le (this.trans ?_)
    calc (L : ℝ) + (1 + log L) / (2 * |c / r|) ≤ r + (1 + log r) / (2 * |c / r|) := by gcongr
      _ = r + r * (1 + log r) * (1 / (2 * |c|)) := by
        rw [abs_div, Nat.abs_cast]
        field_simp
      _ ≤ (1 + 1 / (2 * |c|)) * (r * (1 + log r)) := by
        nlinarith [mul_nonneg hrpos.le hlog]
  -- cut the range into blocks of length `L`
  set L : ℕ := r / D with hLdef
  rcases Nat.eq_zero_or_pos L with hL0 | hL0
  · -- fewer than `D` terms
    have hTD : T ≤ D :=
      hT.trans ((Nat.div_eq_zero_iff.1 (hLdef ▸ hL0)).resolve_left (by omega)).le
    refine (norm_sum_le _ _).trans ?_
    simp only [Circle.norm_coe, sum_const, card_range, nsmul_eq_mul, mul_one]
    calc (T : ℝ) ≤ (2 * D : ℕ) * (1 * 1) := by
          rw [mul_one, mul_one]; exact Nat.cast_le.2 (by omega)
      _ ≤ (2 * D : ℕ) * (√(1 + 1 / (2 * |c|)) * √(r * (1 + log r))) := by
          gcongr
          · exact one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))
          · refine one_le_sqrt.2 ?_
            have : (1 : ℝ) ≤ r := by exact_mod_cast hr
            nlinarith
      _ = _ := (mul_assoc _ _ _).symm
  · have hLD : L * D ≤ r := Nat.div_mul_le_self r D
    have blocks : ∀ j T, T ≤ j * L →
        ‖∑ t ∈ range T, (𝐞 (a * t + c * t ^ 2 / r) : ℂ)‖ ≤ j * B := by
      intro j
      induction j with
      | zero => intro T hT; simp [Nat.le_zero.1 (by simpa using hT)]
      | succ j ih =>
        intro T hT
        rcases le_or_gt T (j * L) with h | h
        · refine (ih T h).trans ?_
          gcongr
          simp
        obtain ⟨s, rfl⟩ : ∃ s, T = j * L + s := ⟨T - j * L, by omega⟩
        rw [sum_range_add]
        push_cast
        refine (norm_add_le _ _).trans ?_
        rw [add_mul, one_mul]
        refine add_le_add (ih _ le_rfl) ?_
        have hsL : s ≤ L := by rw [Nat.succ_mul] at hT; omega
        have hshift : ∀ t : ℕ, (𝐞 (a * (j * L + t : ℝ) + c * (j * L + t : ℝ) ^ 2 / r) : ℂ) =
            (𝐞 (a * (j * L : ℝ) + c * (j * L : ℝ) ^ 2 / r) : ℂ) *
              𝐞 ((a + 2 * c * (j * L) / r) * t + c * (t : ℝ) ^ 2 / r) := by
          intro t
          rw [← coe_fourierChar_add]
          congr 2
          ring
        simp_rw [hshift]
        rw [← mul_sum, norm_mul, Circle.norm_coe, one_mul]
        exact short _ s ((Nat.mul_le_mul_right D hsL).trans hLD)
    have hrj : r ≤ 2 * D * L := by
      have h := Nat.div_add_mod r D
      have h' := Nat.mod_lt r (show 0 < D by omega)
      rw [← hLdef] at h
      nlinarith
    refine (blocks (2 * D) T (hT.trans hrj)).trans_eq ?_
    rw [hB, mul_assoc]

/-- Summation by parts: if the partial sums of `z` are at most `B`, then a sum of `w t * z t` is
at most `B` times the last weight and the variation of `w`. -/
theorem norm_sum_range_smul_le {T : ℕ} {w z : ℕ → ℂ} {B : ℝ}
    (hB : ∀ n ≤ T + 1, ‖∑ t ∈ range n, z t‖ ≤ B) :
    ‖∑ t ∈ range (T + 1), w t * z t‖ ≤
      B * (‖w T‖ + ∑ t ∈ range T, ‖w (t + 1) - w t‖) := by
  have := sum_range_by_parts w z (T + 1)
  simp only [smul_eq_mul] at this
  rw [this, Nat.add_sub_cancel, mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _ le_rfl) (norm_nonneg _)
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _ (by have := mem_range.1 ht; omega)) (norm_nonneg _)

/-- A sum with the weights `1 / (K + t)` whose phase has increments at distance at least `δ` from
the integers that move by at most `η` at a step. -/
theorem norm_sum_range_div_le {φ : ℕ → ℝ} {δ η : ℝ} {K T : ℕ} (hK : 0 < K) (hδ : 0 < δ)
    (hη : 0 ≤ η) (h1 : ∀ t ≤ T, ∀ k : ℤ, δ ≤ |φ (t + 1) - φ t - k|)
    (h2 : ∀ t < T, |φ (t + 2) - 2 * φ (t + 1) + φ t| ≤ η) :
    ‖∑ t ∈ range (T + 1), (((K + t : ℕ) : ℝ)⁻¹ : ℂ) * (𝐞 (φ t) : ℂ)‖ ≤
      1 / (δ * K) + π * η / (4 * δ ^ 2) * ∑ t ∈ range T, ((K + t : ℕ) : ℝ)⁻¹ := by
  set q : ℕ → ℂ := fun t => (𝐞 (φ (t + 1) - φ t) : ℂ) - 1
  have hq : ∀ t ≤ T, 4 * δ ≤ ‖q t‖ := fun t ht =>
    four_mul_le_norm_coe_fourierChar_sub_one (h1 t ht)
  have hq0 : ∀ t ≤ T, q t ≠ 0 := fun t ht h => by
    have := hq t ht
    rw [h, norm_zero] at this
    linarith
  set u : ℕ → ℂ := fun t => (((K + t : ℕ) : ℝ)⁻¹ : ℂ) / q t
  set E : ℕ → ℂ := fun t => (𝐞 (φ t) : ℂ)
  have hterm : ∀ t ∈ range (T + 1),
      (((K + t : ℕ) : ℝ)⁻¹ : ℂ) * (𝐞 (φ t) : ℂ) = u t * (E (t + 1) - E t) := by
    intro t ht
    have ht := hq0 t (by have := mem_range.1 ht; omega)
    have : E (t + 1) - E t = E t * q t := by
      simp only [E, q]
      rw [mul_sub, ← coe_fourierChar_add, mul_one, add_sub_cancel]
    rw [this]
    simp only [u, E]
    field_simp
  rw [sum_congr rfl hterm]
  refine (norm_sum_range_smul_le (B := 2) fun n _ => ?_).trans ?_
  · rw [sum_range_sub]
    exact (norm_sub_le _ _).trans (by simp only [E, Circle.norm_coe]; norm_num)
  have hu : ∀ t ≤ T, ‖u t‖ ≤ ((K + t : ℕ) : ℝ)⁻¹ / (4 * δ) := fun t ht => by
    simp only [u, norm_div, Complex.norm_real, norm_inv, Real.norm_natCast]
    gcongr
    exact hq t ht
  have hvar : ∀ t < T, ‖u (t + 1) - u t‖ ≤ (((K + t : ℕ) : ℝ)⁻¹ - ((K + (t + 1) : ℕ) : ℝ)⁻¹) /
      (4 * δ) + π * η / (8 * δ ^ 2) * ((K + t : ℕ) : ℝ)⁻¹ := by
    intro t ht
    have h0 := hq0 t ht.le
    have h1' := hq0 (t + 1) ht
    have e : u (t + 1) - u t =
        ((((K + (t + 1) : ℕ) : ℝ)⁻¹ : ℂ) - (((K + t : ℕ) : ℝ)⁻¹ : ℂ)) / q (t + 1) +
          (((K + t : ℕ) : ℝ)⁻¹ : ℂ) * (q t - q (t + 1)) / (q t * q (t + 1)) := by
      simp only [u]
      field_simp
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div]
      have hmono : ((K + (t + 1) : ℕ) : ℝ)⁻¹ ≤ ((K + t : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by push_cast; linarith)
      gcongr
      · rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
      · exact hq (t + 1) ht
    · rw [norm_div, norm_mul, norm_mul]
      simp only [norm_inv, Complex.norm_real, Real.norm_natCast]
      have hd : ‖q t - q (t + 1)‖ ≤ 2 * π * η := by
        simp only [q, sub_sub_sub_cancel_right]
        refine (norm_coe_fourierChar_sub_le _ _).trans ?_
        gcongr
        rw [abs_sub_comm]
        exact le_of_eq_of_le (by ring_nf) (h2 t ht)
      calc ((K + t : ℕ) : ℝ)⁻¹ * ‖q t - q (t + 1)‖ / (‖q t‖ * ‖q (t + 1)‖)
          ≤ ((K + t : ℕ) : ℝ)⁻¹ * (2 * π * η) / (4 * δ * (4 * δ)) := by
            gcongr
            · exact hq t ht.le
            · exact hq (t + 1) ht
        _ = _ := by field_simp; ring
  calc 2 * (‖u T‖ + ∑ t ∈ range T, ‖u (t + 1) - u t‖)
      ≤ 2 * (((K + T : ℕ) : ℝ)⁻¹ / (4 * δ) + ∑ t ∈ range T,
          ((((K + t : ℕ) : ℝ)⁻¹ - ((K + (t + 1) : ℕ) : ℝ)⁻¹) / (4 * δ) +
            π * η / (8 * δ ^ 2) * ((K + t : ℕ) : ℝ)⁻¹)) := by
        gcongr with t ht
        · exact hu T le_rfl
        · exact hvar t (mem_range.1 ht)
    _ ≤ _ := by
        rw [sum_add_distrib, ← sum_div, sum_range_sub' (fun t => ((K + t : ℕ) : ℝ)⁻¹), ← mul_sum]
        simp only [Nat.add_zero]
        ring_nf
        linarith [show (0 : ℝ) ≤ δ⁻¹ * (K : ℝ)⁻¹ by positivity]

end QuadraticPhaseSum
