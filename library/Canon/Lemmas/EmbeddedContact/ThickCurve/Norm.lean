/-
The norm of a thick holomorphic curve is bounded by its trace.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The norm and the trace of a thick curve

A two-form `τ` on `ℂ × ℂ` that is positive and of type `(1, 1)` for a complex structure near the
standard one is bounded by its trace `τ (e, i e) + τ (f, i f)`, where `e`, `f` is the standard
basis. For a thick curve this holds up to errors of the order of its inverse width.

## Main definitions

* `EmbeddedContact.twoForm`: a two-form at a point as a bilinear form.
* `EmbeddedContact.euclid`: the euclidean inner product of `ℂ × ℂ`.

## Main results

* `EmbeddedContact.abs_le_trace`: the linear algebra.
* `EmbeddedContact.exists_norm_le_trace`: the bound for thick curves.
-/

open Complex

noncomputable section

namespace EmbeddedContact

/-- A two-form at a point as a bilinear form. -/
def twoForm (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : LinearMap.BilinForm ℝ (ℂ × ℂ) :=
  have h (x y z : ℂ × ℂ) : Function.update ![x, y] 1 z = ![x, z] := by
    ext i : 1
    fin_cases i <;> rfl
  LinearMap.mk₂ ℝ (fun x y => T ![x, y]) (fun x x' y => T.vecCons_add _ _ _)
    (fun c x y => T.vecCons_smul _ _ _)
    (fun x y y' => by simpa only [h] using T.map_update_add ![x, y] 1 y y')
    (fun c x y => by simpa only [h] using T.map_update_smul ![x, y] 1 c y)

/-- The values of the bilinear form. -/
theorem twoForm_apply (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (x y : ℂ × ℂ) : twoForm T x y = T ![x, y] :=
  rfl

/-- The bilinear form is alternating. -/
theorem twoForm_self (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (x : ℂ × ℂ) : twoForm T x x = 0 :=
  T.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by simp)

/-- The bilinear form is antisymmetric. -/
theorem twoForm_swap (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (x y : ℂ × ℂ) :
    twoForm T y x = -twoForm T x y := by
  have h := twoForm_self T (x + y)
  simp only [map_add, LinearMap.add_apply, twoForm_self] at h
  linarith

/-- The euclidean inner product. -/
def euclid : LinearMap.BilinForm ℝ (ℂ × ℂ) :=
  LinearMap.mk₂ ℝ
    (fun x y => x.1.re * y.1.re + x.1.im * y.1.im + (x.2.re * y.2.re + x.2.im * y.2.im))
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

/-- The values of the euclidean inner product. -/
theorem euclid_apply (x y : ℂ × ℂ) : euclid x y =
    x.1.re * y.1.re + x.1.im * y.1.im + (x.2.re * y.2.re + x.2.im * y.2.im) := rfl

/-- The square of the euclidean norm. -/
theorem euclid_self (x : ℂ × ℂ) : euclid x x = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [euclid_apply, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]

/-- The euclidean norm is at least the norm of the product. -/
theorem sq_norm_le_euclid (x : ℂ × ℂ) : ‖x‖ ^ 2 ≤ euclid x x := by
  rw [euclid_self]
  rcases max_choice ‖x.1‖ ‖x.2‖ with h | h <;> rw [Prod.norm_def, h] <;>
    nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]

/-- The euclidean norm is at most `√2` times the norm of the product. -/
theorem euclid_le (x : ℂ × ℂ) : euclid x x ≤ 2 * ‖x‖ ^ 2 := by
  rw [euclid_self]
  nlinarith [norm_fst_le x, norm_snd_le x, norm_nonneg x.1, norm_nonneg x.2]

/-- The euclidean inner product is bounded. -/
theorem abs_euclid_le (x y : ℂ × ℂ) : |euclid x y| ≤ 2 * (‖x‖ * ‖y‖) := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h := LinearMap.BilinForm.apply_sq_le_of_symm euclid
    (fun x => (sq_nonneg _).trans (sq_norm_le_euclid x)) ⟨fun x y => by
      rw [euclid_apply, euclid_apply, RingHom.id_apply]
      ring⟩ x y
  refine h.trans ((mul_le_mul (euclid_le x) (euclid_le y)
    ((sq_nonneg _).trans (sq_norm_le_euclid y)) (by positivity)).trans_eq (by ring))

/-- A non-negative quadratic form is bounded by its trace. -/
theorem apply_self_le_trace {B : LinearMap.BilinForm ℝ (ℂ × ℂ)} (hB : ∀ x, 0 ≤ B x x)
    (x : ℂ × ℂ) : B x x ≤ euclid x x *
      (B (1, 0) (1, 0) + B (I, 0) (I, 0) + B (0, 1) (0, 1) + B (0, I) (0, I)) := by
  have h (v w : ℂ × ℂ) (a b : ℝ) : a * b * (B v w + B w v) ≤ a ^ 2 * B w w + b ^ 2 * B v v := by
    have := hB (a • w - b • v)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
    linarith
  have hx : x = x.1.re • (1, 0) + x.1.im • (I, 0) + (x.2.re • (0, 1) + x.2.im • (0, I)) := by
    ext <;> simp
  have h₁ := h (1, 0) (I, 0) x.1.re x.1.im
  have h₂ := h (1, 0) (0, 1) x.1.re x.2.re
  have h₃ := h (1, 0) (0, I) x.1.re x.2.im
  have h₄ := h (I, 0) (0, 1) x.1.im x.2.re
  have h₅ := h (I, 0) (0, I) x.1.im x.2.im
  have h₆ := h (0, 1) (0, I) x.2.re x.2.im
  rw [euclid_apply]
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linarith

/-- The linear algebra. -/
theorem abs_le_trace {T : LinearMap.BilinForm ℝ (ℂ × ℂ)} (hT : ∀ x y, T y x = -T x y)
    {J : ℂ × ℂ →L[ℝ] ℂ × ℂ} {k : ℝ} (hJ : ∀ x, J (J x) = -x)
    (hi : ∀ x, ‖J x - I • x‖ ≤ ‖x‖ / 8) (hk : 0 ≤ k) (hp : ∀ x, -(k * ‖x‖ ^ 2) ≤ T x (J x))
    (hs : ∀ x y, |T (J x) (J y) - T x y| ≤ k * ‖x‖ * ‖y‖) :
    0 ≤ T (1, 0) (I, 0) + T (0, 1) (0, I) + 5 * k ∧ ∀ x y,
      |T x y| ≤ (10 * (T (1, 0) (I, 0) + T (0, 1) (0, I)) + 60 * k) * (‖x‖ * ‖y‖) := by
  -- the metric of the form
  set B : LinearMap.BilinForm ℝ (ℂ × ℂ) :=
    (1 / 2 : ℝ) • (T.compl₂ J.toLinearMap + (T.compl₂ J.toLinearMap).flip) + k • euclid with hB
  have hBa (x y : ℂ × ℂ) : B x y = 1 / 2 * (T x (J y) + T y (J x)) + k * euclid x y := rfl
  have hB0 (x : ℂ × ℂ) : 0 ≤ B x x := by
    rw [hBa]
    nlinarith [hp x, sq_norm_le_euclid x]
  have hJn (x : ℂ × ℂ) : ‖J x‖ ≤ 9 / 8 * ‖x‖ := by
    have := norm_add_le (J x - I • x) (I • x)
    rw [sub_add_cancel, norm_smul, Complex.norm_I] at this
    linarith [hi x]
  set H := B (1, 0) (1, 0) + B (I, 0) (I, 0) + B (0, 1) (0, 1) + B (0, I) (0, I) with hH
  have hH0 : 0 ≤ H := by linarith [hB0 (1, 0), hB0 (I, 0), hB0 (0, 1), hB0 (0, I)]
  have htr (x : ℂ × ℂ) : B x x ≤ 2 * ‖x‖ ^ 2 * H :=
    (apply_self_le_trace hB0 x).trans (mul_le_mul_of_nonneg_right (euclid_le x) hH0)
  have hCS (x y : ℂ × ℂ) : B x y ^ 2 ≤ B x x * B y y := by
    refine LinearMap.BilinForm.apply_sq_le_of_symm B hB0 ⟨fun x y => ?_⟩ x y
    rw [hBa, hBa, euclid_apply, euclid_apply, RingHom.id_apply]
    ring
  -- the form is nearly the metric
  have hTB (x y : ℂ × ℂ) : |T x (J y)| ≤ |B x y| + 3 * k * ‖x‖ * ‖y‖ := by
    have h₁ : |T x (J y) - T y (J x)| ≤ k * ‖x‖ * (9 / 8 * ‖y‖) := by
      have h := hs x (J y)
      rw [hJ, map_neg, hT y] at h
      refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left (hJn y) (by positivity)))
      rw [← abs_neg]
      ring_nf
    have h₂ := abs_euclid_le x y
    have h₃ : T x (J y) = B x y + 1 / 2 * (T x (J y) - T y (J x)) - k * euclid x y := by
      rw [hBa]
      ring
    have h₄ := abs_le.1 h₁
    have h₅ := abs_le.1 h₂
    have h₆ := neg_abs_le (B x y)
    have h₇ := le_abs_self (B x y)
    have h₈ : 0 ≤ k * ‖x‖ * ‖y‖ := by positivity
    have h₉ := mul_le_mul_of_nonneg_left h₅.1 hk
    have h₁₀ := mul_le_mul_of_nonneg_left h₅.2 hk
    rw [h₃]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hT0 (x y : ℂ × ℂ) : |T x y| ≤ |B x (J y)| + 3 * k * ‖x‖ * ‖J y‖ := by
    have := hTB x (J y)
    rwa [hJ, map_neg, abs_neg] at this
  have hb (b : ℂ × ℂ) (hb : ‖b‖ = 1) :
      B b b ≤ T b (I • b) + 2 * k + B b b / 4 + H / 32 + k / 2 := by
    set d := J b - I • b with hd
    have hdn : ‖d‖ ≤ 1 / 8 := by simpa [hb] using hi b
    have hJd : ‖J d‖ ≤ 9 / 64 := (hJn d).trans (by linarith)
    have h₁ : T b (J b) = T b (I • b) + T b d := by
      rw [← map_add, hd]
      congr 1
      abel
    have h₂ : B (J d) (J d) ≤ H / 32 + k / 16 := by
      have h₃ : B (J d) (J d) = T d (J d) + k * euclid (J d) (J d) := by
        rw [hBa, hJ, map_neg, hT (J d) d]
        ring
      have h₄ : T d (J d) ≤ H / 32 := by
        have h₅ : B d d = T d (J d) + k * euclid d d := by
          rw [hBa]
          ring
        have h₆ := mul_nonneg hk ((sq_nonneg _).trans (sq_norm_le_euclid d))
        have h₇ : 2 * ‖d‖ ^ 2 * H ≤ 1 / 32 * H :=
          mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg d]) hH0
        linarith [htr d]
      have h₅ : k * euclid (J d) (J d) ≤ k * (1 / 16) :=
        mul_le_mul_of_nonneg_left ((euclid_le _).trans (by nlinarith [norm_nonneg (J d)])) hk
      linarith
    have h₃ : |B b (J d)| ≤ B b b / 4 + B (J d) (J d) := by
      refine abs_le_of_sq_le_sq ((hCS b (J d)).trans ?_) (by linarith [hB0 b, hB0 (J d)])
      nlinarith [sq_nonneg (B b b / 4 - B (J d) (J d))]
    have h₄ := (le_abs_self _).trans (hT0 b d)
    rw [hb] at h₄
    have h₅ : B b b ≤ T b (J b) + 2 * k := by
      have h₆ := mul_le_mul_of_nonneg_left (euclid_le b) hk
      rw [hb] at h₆
      rw [hBa]
      linarith
    nlinarith
  have h₁ := hb (1, 0) (by simp)
  have h₂ := hb (I, 0) (by simp)
  have h₃ := hb (0, 1) (by simp)
  have h₄ := hb (0, I) (by simp)
  have e₁ : T (I, 0) (I • (I, 0)) = T (1, 0) (I, 0) := by
    rw [hT (I, 0) (1, 0), ← map_neg]
    simp
  have e₂ : T (0, I) (I • (0, I)) = T (0, 1) (0, I) := by
    rw [hT (0, I) (0, 1), ← map_neg]
    simp
  have hHt : H ≤ 16 / 5 * (T (1, 0) (I, 0) + T (0, 1) (0, I)) + 16 * k := by
    rw [e₁] at h₂
    rw [e₂] at h₄
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h₁ h₃
    linarith
  refine ⟨by linarith, fun x y => (hT0 x y).trans ?_⟩
  have h₅ : |B x (J y)| ≤ 2 * H * (‖x‖ * ‖J y‖) := by
    refine abs_le_of_sq_le_sq ((hCS x (J y)).trans ?_) (by positivity)
    exact (mul_le_mul (htr x) (htr (J y)) (hB0 _) (by positivity)).trans_eq (by ring)
  have h₆ := mul_le_mul_of_nonneg_left (hJn y) (norm_nonneg x)
  have h₇ : 0 ≤ ‖x‖ * ‖y‖ := by positivity
  calc |B x (J y)| + 3 * k * ‖x‖ * ‖J y‖ ≤ (2 * H + 3 * k) * (‖x‖ * ‖J y‖) := by linarith
    _ ≤ (2 * H + 3 * k) * (‖x‖ * (9 / 8 * ‖y‖)) := mul_le_mul_of_nonneg_left h₆ (by positivity)
    _ = 9 / 8 * (2 * H + 3 * k) * (‖x‖ * ‖y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h₇

/-- **The norm is bounded by the trace.** -/
theorem exists_norm_le_trace (K : ℝ) : ∃ C, 0 < C ∧ ∀ J ε U Z τ, 0 < ε → IsNearlyStandard J K U →
    IsThickCurve J K ε U Z τ → ∀ p ∈ U,
      ‖τ p‖ ≤ C * (τ p ![(1, 0), (I, 0)] + τ p ![(0, 1), (0, I)] + C / ε) := by
  refine ⟨10 + 10 * |K|, by positivity, fun J ε U Z τ hε hJ hτ p hp => ?_⟩
  have hk : 0 ≤ K / ε := by
    have := (abs_nonneg _).trans (hτ.abs_sub_le p hp (1, 0) (1, 0))
    simpa using this
  have hK : 0 ≤ K := by
    have := mul_nonneg hk hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at this
  obtain ⟨h₁, h₂⟩ := abs_le_trace (T := twoForm (τ p)) (twoForm_swap _) (hJ.apply_apply p hp)
    (hJ.norm_sub_smul_le p hp) hk (hτ.neg_le p hp) (hτ.abs_sub_le p hp)
  simp only [twoForm_apply] at h₁ h₂
  set t := τ p ![(1, 0), (I, 0)] + τ p ![(0, 1), (0, I)]
  have h₃ : 10 * t + 60 * (K / ε) ≤ (10 + 10 * |K|) * (t + (10 + 10 * |K|) / ε) := by
    rw [abs_of_nonneg hK]
    have e₁ : (10 + 10 * K) * (t + (10 + 10 * K) / ε) - (10 * t + 60 * (K / ε)) =
        10 * K * (t + 5 * (K / ε)) + (100 + 140 * K + 50 * K ^ 2) / ε := by
      field_simp
      ring
    have e₂ : 0 ≤ (100 + 140 * K + 50 * K ^ 2) / ε := by positivity
    nlinarith [mul_nonneg hK h₁]
  refine ContinuousAlternatingMap.opNorm_le_bound _ (le_trans (by linarith) h₃) fun m => ?_
  have hm : m = ![m 0, m 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [Fin.prod_univ_two]
  conv_lhs => rw [hm]
  exact (h₂ _ _).trans (mul_le_mul_of_nonneg_right h₃ (by positivity))

end EmbeddedContact
