/-
Coordinates in which two twice crossing graphs are the zero section and a multiple of the sine.
-/
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.FloerAnalysis.ISO.TwoCrossings
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Sine coordinates for two twice crossing graphs

Let `f` and `g` be smooth functions of period `2π` with values in `(-1, 1)` whose difference has
two simple zeros in a period.  A change of coordinates `(u, y) ↦ (Φ u, η (u, y))` carries the
whole plane onto the strip, preserves the fibres and sends `y = 0` to the graph of `f` and
`y = c sin u` to the graph of `g`.  Composed with band coordinates it brings a short step of an
isotopy to its normal form.  The fibre map is a translate of a positive multiple of
`y ↦ y / √(1 + y²)`.

## Main results

* `FloerAnalysis.Isotopy.exists_sineCoordinates`: the change of coordinates.
-/

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open Set Function
open scoped ContDiff Real

/-! ### The line as an interval -/

/-- The increasing bijection `y / √(1 + y²)` of the line onto `(-1, 1)`. -/
def stripValue (y : ℝ) : ℝ :=
  y / √(1 + y ^ 2)

/-- The inverse `x / √(1 - x²)` of `stripValue`. -/
def stripInverse (x : ℝ) : ℝ :=
  x / √(1 - x ^ 2)

/-- The values lie in the interval. -/
theorem abs_stripValue_lt (y : ℝ) : |stripValue y| < 1 := by
  have h : 0 < √(1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [stripValue, abs_div, abs_of_pos h, div_lt_one h, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)

/-- The map onto the interval is smooth. -/
theorem contDiff_stripValue : ContDiff ℝ ∞ stripValue :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt
    fun y => (show (0 : ℝ) < 1 + y ^ 2 by positivity).ne')
    fun y => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + y ^ 2 by positivity)).ne'

/-- The derivative of the map onto the interval. -/
theorem hasDerivAt_stripValue (y : ℝ) :
    HasDerivAt stripValue (1 / ((1 + y ^ 2) * √(1 + y ^ 2))) y := by
  have h1 : 0 < 1 + y ^ 2 := by positivity
  have h := (hasDerivAt_id y).div (((hasDerivAt_pow 2 y).const_add 1).sqrt h1.ne')
    (Real.sqrt_pos.2 h1).ne'
  refine h.congr_deriv ?_
  have hs : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt h1.le
  have hs0 : √(1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  simp only [id]
  push_cast
  field_simp
  linear_combination y ^ 2 * hs

/-- The map onto the interval increases strictly. -/
theorem strictMono_stripValue : StrictMono stripValue :=
  strictMono_of_deriv_pos fun y => by rw [(hasDerivAt_stripValue y).deriv]; positivity

/-- The inverse is a right inverse on the interval. -/
theorem stripValue_stripInverse {x : ℝ} (hx : |x| < 1) : stripValue (stripInverse x) = x := by
  have h : 0 < 1 - x ^ 2 := sub_pos.2 (by simpa [sq_lt_one_iff_abs_lt_one] using hx)
  have e : 1 + (x / √(1 - x ^ 2)) ^ 2 = 1 / (1 - x ^ 2) := by
    rw [div_pow, Real.sq_sqrt h.le]; field_simp; ring
  rw [stripValue, stripInverse, e, one_div, Real.sqrt_inv]
  have := (Real.sqrt_pos.2 h).ne'
  field_simp

/-- The inverse is smooth on the interval. -/
theorem contDiffAt_stripInverse {x : ℝ} (hx : |x| < 1) : ContDiffAt ℝ ∞ stripInverse x := by
  have h : 0 < 1 - x ^ 2 := sub_pos.2 (by simpa [sq_lt_one_iff_abs_lt_one] using hx)
  exact contDiffAt_id.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h.ne')
    (Real.sqrt_pos.2 h).ne'

/-! ### The change of the angle -/

/-- An increasing diffeomorphism of the circle, lifted to the line: the rotation by `a` after a
hyperbolic translation of parameter `r` which fixes the two points `±π/2`, moved so that `0`
goes to `a`. -/
def angleChange (a r u : ℝ) : ℝ :=
  a + u + 2 * Real.arctan (r * Real.cos u / (1 + r * Real.sin u)) - 2 * Real.arctan r

/-- The denominator in the change of the angle is positive. -/
theorem one_add_mul_sin_pos {r : ℝ} (hr : |r| < 1) (u : ℝ) : 0 < 1 + r * Real.sin u := by
  have h : |r * Real.sin u| ≤ |r| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one u)
  linarith [(abs_le.1 h).1]

/-- The change of the angle is smooth. -/
theorem contDiff_angleChange (a : ℝ) {r : ℝ} (hr : |r| < 1) :
    ContDiff ℝ ∞ (angleChange a r) := by
  refine ((contDiff_const.add contDiff_id).add (contDiff_const.mul
    (Real.contDiff_arctan.comp ?_))).sub contDiff_const
  exact (contDiff_const.mul Real.contDiff_cos).div
    (contDiff_const.add (contDiff_const.mul Real.contDiff_sin))
    fun u => (one_add_mul_sin_pos hr u).ne'

/-- The change of the angle has positive derivative. -/
theorem deriv_angleChange_pos (a : ℝ) {r : ℝ} (hr : |r| < 1) (u : ℝ) :
    0 < deriv (angleChange a r) u := by
  have hD := one_add_mul_sin_pos hr u
  have h := ((((hasDerivAt_id u).const_add a).add
    (((((Real.hasDerivAt_cos u).const_mul r).div (((Real.hasDerivAt_sin u).const_mul r).const_add
      1) hD.ne').arctan).const_mul 2))).sub_const (2 * Real.arctan r)
  rw [show angleChange a r = _ from rfl, HasDerivAt.deriv (h.congr_of_eventuallyEq (by
    exact Filter.EventuallyEq.rfl))]
  simp only [Pi.div_apply]
  have hN : 0 < (1 + r * Real.sin u) ^ 2 + (r * Real.cos u) ^ 2 := by positivity
  have key : 1 + 2 * (1 / (1 + (r * Real.cos u / (1 + r * Real.sin u)) ^ 2) *
      ((r * -Real.sin u * (1 + r * Real.sin u) - r * Real.cos u * (r * Real.cos u)) /
        (1 + r * Real.sin u) ^ 2)) =
      (1 - r ^ 2) / ((1 + r * Real.sin u) ^ 2 + (r * Real.cos u) ^ 2) := by
    field_simp
    linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq u
  rw [key]
  exact div_pos (sub_pos.2 (by simpa [sq_lt_one_iff_abs_lt_one] using hr)) hN

/-- The change of the angle commutes with the period. -/
theorem angleChange_add_period (a r u : ℝ) :
    angleChange a r (u + 2 * π) = angleChange a r u + 2 * π := by
  simp [angleChange]
  ring

/-- Every ordered pair of points of a period is the image of `0` and `π`. -/
theorem exists_angleChange {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) :
    ∃ r, |r| < 1 ∧ angleChange a r 0 = a ∧ angleChange a r π = b := by
  set x := (π - (b - a)) / 4
  have hx : x ∈ Ioo (-(π / 4)) (π / 4) := by constructor <;> simp only [x] <;> linarith
  have hpi := Real.pi_pos
  have h1 : Real.tan x < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hx.1]) (by linarith) hx.2
  have h2 : -1 < Real.tan x := by
    rw [← Real.tan_pi_div_four, ← Real.tan_neg]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith [hx.2]) hx.1
  refine ⟨Real.tan x, abs_lt.2 ⟨h2, h1⟩, by simp [angleChange], ?_⟩
  simp [angleChange, Real.arctan_tan (show -(π / 2) < x by linarith [hx.1])
    (show x < π / 2 by linarith [hx.2]), x]
  ring

/-! ### The coordinates -/

/-- The quotient of periodic functions, continued over the zeros, is periodic. -/
theorem periodic_quotient {p q : ℝ → ℝ} {T : ℝ} (hp : Periodic p T) (hq : Periodic q T) :
    Periodic (SmoothDivision.quotient p q) T := fun u => by
  simp only [SmoothDivision.quotient, hp u, hq u, periodic_deriv hp u, periodic_deriv hq u]

/-- **Sine coordinates.**  Two graphs in the strip whose difference has two simple zeros are the
zero section and the graph of `c sin` in suitable fibre-preserving coordinates of the strip. -/
theorem exists_sineCoordinates {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfp : Periodic f (2 * π)) (hgp : Periodic g (2 * π)) (hfb : ∀ θ, |f θ| < 1)
    (hgb : ∀ θ, |g θ| < 1) {a b : ℝ} (h : IsTwoCrossing (fun θ => g θ - f θ) a b) {c : ℝ}
    (hc : 0 < c) :
    ∃ (Φ : ℝ → ℝ) (A : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ Φ ∧ StrictMono Φ ∧ Surjective Φ ∧
      (∀ u, 0 < deriv Φ u) ∧ (∀ u, Φ (u + 2 * π) = Φ u + 2 * π) ∧ Φ 0 = a ∧ Φ π = b ∧
      ContDiff ℝ ∞ A ∧ (∀ u y, (A (u, y)).1 = Φ u) ∧ (∀ p, |(A p).2| < 1) ∧
      (∀ u y, A (u + 2 * π, y) = A (u, y) + (2 * π, 0)) ∧ Injective A ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → ∃ x, A x = p) ∧ (∀ p, Bijective (fderiv ℝ A p)) ∧
      (∀ u, A (u, 0) = (Φ u, f (Φ u))) ∧ ∀ u, A (u, c * Real.sin u) = (Φ u, g (Φ u)) := by
  obtain ⟨r, hr, hΦ0, hΦπ⟩ := exists_angleChange h.lt h.lt_add
  set Φ := angleChange a r
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_angleChange a hr
  have hΦd : ∀ u, 0 < deriv Φ u := deriv_angleChange_pos a hr
  have hmono : StrictMono Φ := strictMono_of_deriv_pos hΦd
  have hshift : ∀ u, Φ (u + 2 * π) = Φ u + 2 * π := angleChange_add_period a r
  have hsurj : Surjective Φ := by
    intro v
    have hk : ∀ n : ℤ, Φ (n * (2 * π)) = a + n * (2 * π) := fun n => by
      have hp : Periodic (fun u => Φ u - u) (2 * π) := fun u => by simp [hshift u]
      have := hp.int_mul n 0
      simp only [zero_add, sub_zero, hΦ0] at this
      linarith
    have hpi := Real.two_pi_pos
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc
      (show ((⌊(v - a) / (2 * π)⌋ : ℤ) : ℝ) * (2 * π) ≤
          ((⌊(v - a) / (2 * π)⌋ + 1 : ℤ) : ℝ) * (2 * π) by push_cast; linarith)
      hΦ.continuous.continuousOn (show v ∈ Icc _ _ by
        rw [hk, hk, mem_Icc]
        have h1 := Int.floor_le ((v - a) / (2 * π))
        have h2 := Int.lt_floor_add_one ((v - a) / (2 * π))
        rw [le_div_iff₀ hpi] at h1
        rw [div_lt_iff₀ hpi] at h2
        push_cast
        constructor <;> linarith)
    exact ⟨u, hu⟩
  set F : ℝ → ℝ := fun u => stripInverse (f (Φ u))
  set N : ℝ → ℝ := fun u => stripInverse (g (Φ u)) - F u
  have hT : ∀ {e : ℝ → ℝ}, ContDiff ℝ ∞ e → (∀ θ, |e θ| < 1) →
      ContDiff ℝ ∞ fun u => stripInverse (e (Φ u)) := by
    intro e he hb
    exact contDiff_iff_contDiffAt.2 fun u =>
      (contDiffAt_stripInverse (hb _)).comp (f := e ∘ Φ) u (he.comp hΦ).contDiffAt
  have hF : ContDiff ℝ ∞ F := hT hf hfb
  have hN : ContDiff ℝ ∞ N := (hT hg hgb).sub hF
  have hFp : Periodic F (2 * π) := fun u => by simp [F, hshift u, hfp (Φ u)]
  have hNp : Periodic N (2 * π) := fun u => by simp [N, hshift u, hgp (Φ u), hFp u]
  have hN0 : ∀ u, N u = 0 ↔ Real.sin u = 0 := by
    intro u
    have he : N u = 0 ↔ g (Φ u) - f (Φ u) = 0 := by
      refine ⟨fun hu => ?_, fun hu => by simp [N, F, sub_eq_zero.1 hu]⟩
      have hu' : stripInverse (g (Φ u)) = stripInverse (f (Φ u)) := sub_eq_zero.1 hu
      have := congrArg stripValue hu'
      rw [stripValue_stripInverse (hgb _), stripValue_stripInverse (hfb _)] at this
      simp [this]
    rw [he, h.eq_zero_iff, Real.sin_eq_zero_iff]
    have hp : Periodic (fun u => Φ u - u) (2 * π) := fun v => by simp [hshift v]
    have e0 : ∀ n : ℤ, Φ (n * (2 * π)) = a + n * (2 * π) := fun n => by
      have := hp.int_mul n 0
      simp only [zero_add, sub_zero, hΦ0] at this
      linarith
    have e1 : ∀ n : ℤ, Φ (π + n * (2 * π)) = b + n * (2 * π) := fun n => by
      have := hp.int_mul n π
      simp only [hΦπ] at this
      linarith
    constructor
    · rintro ⟨n, hn | hn⟩
      · exact ⟨2 * n, by rw [hmono.injective (hn.trans (e0 n).symm)]; push_cast; ring⟩
      · exact ⟨2 * n + 1, by rw [hmono.injective (hn.trans (e1 n).symm)]; push_cast; ring⟩
    · rintro ⟨n, rfl⟩
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · exact ⟨m, Or.inl (by rw [← e0 m]; congr 1; push_cast; ring)⟩
      · exact ⟨m, Or.inr (by rw [← e1 m]; congr 1; push_cast; ring)⟩
  have hNd : ∀ u, N u = 0 → deriv N u ≠ 0 := by
    intro u hu hd
    -- differentiate `stripValue (F + N) - stripValue F = (g - f) ∘ Φ`
    have hval : (fun v => stripValue (F v + N v) - stripValue (F v)) =
        fun v => g (Φ v) - f (Φ v) := by
      funext v
      simp [N, F, stripValue_stripInverse (hgb _), stripValue_stripInverse (hfb _)]
    have h1 := ((hasDerivAt_stripValue (F u + N u)).comp u
      (((hF.differentiable (by simp)) u).hasDerivAt.add
        ((hN.differentiable (by simp)) u).hasDerivAt)).sub
      ((hasDerivAt_stripValue (F u)).comp u ((hF.differentiable (by simp)) u).hasDerivAt)
    have h2 : HasDerivAt (fun v => g (Φ v) - f (Φ v))
        (deriv (fun θ => g θ - f θ) (Φ u) * deriv Φ u) u :=
      ((h.contDiff.differentiable (by simp)) (Φ u)).hasDerivAt.comp u
        ((hΦ.differentiable (by simp)) u).hasDerivAt
    have heq := (h1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hval.symm)).unique h2
    rw [hu, hd, add_zero, add_zero, sub_self] at heq
    have hz : g (Φ u) - f (Φ u) = 0 := by
      have := congrFun hval u
      simpa [hu] using this.symm
    exact mul_ne_zero (h.deriv_ne_zero hz) (hΦd u).ne' heq.symm
  set k : ℝ → ℝ := SmoothDivision.quotient N fun u => c * Real.sin u
  have hcs : ∀ u, c * Real.sin u = 0 → N u = 0 ∧ deriv (fun u => c * Real.sin u) u ≠ 0 :=
    fun u hu => by
      have hs : Real.sin u = 0 := (mul_eq_zero.1 hu).resolve_left hc.ne'
      refine ⟨(hN0 u).2 hs, ?_⟩
      rw [((Real.hasDerivAt_sin u).const_mul c).deriv]
      refine mul_ne_zero hc.ne' fun h0 => ?_
      have := Real.sin_sq_add_cos_sq u
      simp [hs, h0] at this
  have hk : ContDiff ℝ ∞ k :=
    SmoothDivision.contDiff_quotient hN (contDiff_const.mul Real.contDiff_sin) hcs
  have hkp : Periodic k (2 * π) := periodic_quotient hNp fun u => by simp
  have hk0 : ∀ u, k u ≠ 0 := by
    intro u
    by_cases hs : c * Real.sin u = 0
    · rw [show k u = _ from SmoothDivision.quotient_of_eq hs]
      exact div_ne_zero (hNd u (hcs u hs).1) (hcs u hs).2
    · rw [show k u = _ from SmoothDivision.quotient_of_ne hs]
      exact div_ne_zero (fun h0 => hs (by simp [(hN0 u).1 h0])) hs
  have hkpos : ∀ u, 0 < k u := by
    have hhalf : 0 < k (π / 2) := by
      have hs : c * Real.sin (π / 2) ≠ 0 := by simp [hc.ne']
      rw [show k (π / 2) = _ from SmoothDivision.quotient_of_ne hs]
      refine div_pos ?_ (by simp [hc])
      have hpi := Real.pi_pos
      have hI : Φ (π / 2) ∈ Ioo a b :=
        ⟨hΦ0 ▸ hmono (by linarith), hΦπ ▸ hmono (by linarith)⟩
      have hlt : f (Φ (π / 2)) < g (Φ (π / 2)) := by linarith [h.pos _ hI]
      rw [← stripValue_stripInverse (hfb (Φ (π / 2))),
        ← stripValue_stripInverse (hgb (Φ (π / 2))), strictMono_stripValue.lt_iff_lt] at hlt
      simp only [N, F]
      linarith
    intro u
    by_contra hu
    obtain ⟨v, -, hv⟩ := intermediate_value_uIcc hk.continuous.continuousOn
      (show (0 : ℝ) ∈ uIcc (k u) (k (π / 2)) from mem_uIcc.2 (Or.inl ⟨not_lt.1 hu, hhalf.le⟩))
    exact hk0 v hv
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (Φ p.1, stripValue (F p.1 + k p.1 * p.2))
  have hA : ContDiff ℝ ∞ A := (hΦ.comp contDiff_fst).prodMk (contDiff_stripValue.comp
    ((hF.comp contDiff_fst).add ((hk.comp contDiff_fst).mul contDiff_snd)))
  refine ⟨Φ, A, hΦ, hmono, hsurj, hΦd, hshift, hΦ0, hΦπ, hA, fun u y => rfl,
    fun p => abs_stripValue_lt _, fun u y => ?_, ?_, ?_, ?_, fun u => ?_, fun u => ?_⟩
  · simp [A, hshift, hFp u, hkp u]
  · rintro ⟨u, y⟩ ⟨u', y'⟩ he
    simp only [A, Prod.mk.injEq] at he
    obtain rfl := hmono.injective he.1
    have := strictMono_stripValue.injective he.2
    simp [(mul_right_inj' (hk0 u)).1 (add_left_cancel this)]
  · rintro ⟨θ, ρ⟩ hρ
    obtain ⟨u, rfl⟩ := hsurj θ
    refine ⟨(u, (stripInverse ρ - F u) / k u), ?_⟩
    simp only [A, mul_div_cancel₀ _ (hk0 u), add_sub_cancel, stripValue_stripInverse hρ]
  · rintro ⟨u, y⟩
    have hAd := (hA.differentiable (by simp)) (u, y)
    have hd1 : ∀ v : ℝ × ℝ, (fderiv ℝ A (u, y) v).1 = deriv Φ u * v.1 := by
      intro v
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => (A p).1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ A (u, y))) (u, y) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (u, y) hAd.hasFDerivAt
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => (A p).1)
          ((deriv Φ u) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, y) :=
        HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (u, y)
          ((hΦ.differentiable (by simp)) u).hasDerivAt hasFDerivAt_fst
      simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (h1.unique h2)
    have hd2 : fderiv ℝ A (u, y) (0, 1) =
        (0, 1 / ((1 + (F u + k u * y) ^ 2) * √(1 + (F u + k u * y) ^ 2)) * k u) := by
      have hl : HasDerivAt (fun t : ℝ => (u, t)) (0, 1) y :=
        (hasDerivAt_const y u).prodMk (hasDerivAt_id y)
      have h1 := hAd.hasFDerivAt.comp_hasDerivAt y hl
      have h2 : HasDerivAt (fun t => A (u, t))
          ((0 : ℝ), 1 / ((1 + (F u + k u * y) ^ 2) * √(1 + (F u + k u * y) ^ 2)) * k u) y :=
        (hasDerivAt_const y (Φ u)).prodMk ((hasDerivAt_stripValue _).comp y
          (by simpa using ((hasDerivAt_id y).const_mul (k u)).const_add (F u)))
      exact h1.unique h2
    suffices hi : Injective (fderiv ℝ A (u, y)) from
      ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ A (u, y)).toLinearMap)).1 hi⟩
    rintro ⟨v₁, v₂⟩ ⟨w₁, w₂⟩ he
    have e1 : v₁ = w₁ := by
      have := congrArg Prod.fst he
      rw [hd1, hd1] at this
      exact mul_left_cancel₀ (hΦd u).ne' this
    subst e1
    have he' : fderiv ℝ A (u, y) ((v₂ - w₂) • (0, 1)) = 0 := by
      rw [show (v₂ - w₂) • ((0 : ℝ), (1 : ℝ)) = (v₁, v₂) - (v₁, w₂) by simp, map_sub, he,
        sub_self]
    rw [map_smul, hd2, Prod.smul_mk, Prod.mk_eq_zero] at he'
    have hne : 1 / ((1 + (F u + k u * y) ^ 2) * √(1 + (F u + k u * y) ^ 2)) * k u ≠ 0 :=
      mul_ne_zero (by positivity) (hk0 u)
    rw [sub_eq_zero.1 ((smul_eq_zero.1 he'.2).resolve_right hne)]
  · simp [A, F, stripValue_stripInverse (hfb _)]
  · have hkN : c * Real.sin u * k u = N u :=
      SmoothDivision.mul_quotient (g := fun u => c * Real.sin u) (fun v hv => (hcs v hv).1) u
    simp only [A, mul_comm (k u), hkN, N, add_sub_cancel, stripValue_stripInverse (hgb _)]

end Isotopy

end FloerAnalysis
