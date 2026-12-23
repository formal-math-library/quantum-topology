/-
Monotonicity for holomorphic curves in dimension four.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Norm
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CycleStokes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Monotonicity for holomorphic curves

The area of a holomorphic curve in a ball grows at least like the square of the radius. This is
Stokes' theorem for a radial function times the symplectic form of the tangent space at the centre.
The function `1 / ρ² + 24 K / ρ` of the distance gives a second term that is larger than all errors
that come from the change of the complex structure.

## Main definitions

* `EmbeddedContact.IsInvariantProduct`: scalar products that are invariant under a complex
  structure.

## Main results

* `EmbeddedContact.exists_area_div_sq_le`: monotonicity.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace EmbeddedContact

/-- A scalar product that is invariant under a complex structure. -/
structure IsInvariantProduct (j : ℂ × ℂ →L[ℝ] ℂ × ℂ) (Q : LinearMap.BilinForm ℝ (ℂ × ℂ)) :
    Prop where
  apply_apply (x : ℂ × ℂ) : j (j x) = -x
  symm (x y : ℂ × ℂ) : Q x y = Q y x
  apply_map_map (x y : ℂ × ℂ) : Q (j x) (j y) = Q x y
  sq_norm_le (x : ℂ × ℂ) : ‖x‖ ^ 2 ≤ Q x x
  le_sq_norm (x : ℂ × ℂ) : Q x x ≤ 3 * ‖x‖ ^ 2

variable {j : ℂ × ℂ →L[ℝ] ℂ × ℂ} {Q : LinearMap.BilinForm ℝ (ℂ × ℂ)}

/-- A complex structure near the standard one has an invariant scalar product. -/
theorem exists_isInvariantProduct (hj : ∀ x, j (j x) = -x) (h : ∀ x, ‖j x - I • x‖ ≤ ‖x‖ / 8) :
    ∃ Q, IsInvariantProduct j Q := by
  let Q : LinearMap.BilinForm ℝ (ℂ × ℂ) := (3 / 5 : ℝ) • (euclid + euclid.compl₁₂ j.toLinearMap
    j.toLinearMap)
  have hQ (x y : ℂ × ℂ) : Q x y = 3 / 5 * (euclid x y + euclid (j x) (j y)) := rfl
  have he (x y : ℂ × ℂ) : euclid x y = euclid y x := by
    rw [euclid_apply, euclid_apply]
    ring
  have hn (x : ℂ × ℂ) : 7 / 8 * ‖x‖ ≤ ‖j x‖ ∧ ‖j x‖ ≤ 9 / 8 * ‖x‖ := by
    have h₁ := norm_add_le (j x - I • x) (I • x)
    have h₂ := norm_sub_le (j x) (j x - I • x)
    rw [sub_add_cancel, norm_smul, norm_I] at h₁
    rw [sub_sub_cancel, norm_smul, norm_I] at h₂
    constructor <;> linarith [h x]
  refine ⟨Q, hj, fun x y => ?_, fun x y => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hQ, hQ, he x, he (j x)]
  · rw [hQ, hQ, hj, hj, map_neg, map_neg, LinearMap.neg_apply, neg_neg, add_comm]
  · rw [hQ]
    have h₁ := sq_norm_le_euclid x
    have h₂ := sq_norm_le_euclid (j x)
    have h₃ := pow_le_pow_left₀ (by positivity) (hn x).1 2
    nlinarith [sq_nonneg ‖x‖]
  · rw [hQ]
    have h₁ := euclid_le x
    have h₂ := euclid_le (j x)
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) (hn x).2 2
    nlinarith [sq_nonneg ‖x‖]

namespace IsInvariantProduct

/-- The Cauchy-Schwarz inequality. -/
theorem sq_le (h : IsInvariantProduct j Q) (x y : ℂ × ℂ) : Q x y ^ 2 ≤ Q x x * Q y y :=
  LinearMap.BilinForm.apply_sq_le_of_symm Q (fun x => (sq_nonneg _).trans (h.sq_norm_le x))
    ⟨fun x y => h.symm x y⟩ x y

/-- The Cauchy-Schwarz inequality for the hermitian product. -/
theorem sq_add_sq_le (h : IsInvariantProduct j Q) (x v : ℂ × ℂ) :
    Q x v ^ 2 + Q (j x) v ^ 2 ≤ Q x x * Q v v := by
  have h₀ (x : ℂ × ℂ) : 0 ≤ Q x x := (sq_nonneg _).trans (h.sq_norm_le x)
  have h₁ : Q x (j x) = 0 := by
    have := h.apply_map_map x (j x)
    rw [h.apply_apply, map_neg, h.symm (j x)] at this
    linarith
  have h₂ := h₀ (Q x x • v - Q x v • x - Q (j x) v • j x)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    h.symm (j x) x, h₁, h.apply_map_map x x, h.symm v x, h.symm v (j x)] at h₂
  rcases (h₀ x).eq_or_lt with hx | hx
  · have h₃ := h.sq_le x v
    have h₄ := h.sq_le (j x) v
    rw [h.apply_map_map] at h₄
    rw [← hx, zero_mul] at *
    linarith
  · have h₃ : 0 ≤ Q x x * (Q x x * Q v v - (Q x v ^ 2 + Q (j x) v ^ 2)) := by linarith
    linarith [nonneg_of_mul_nonneg_right h₃ hx]

/-- The integrand of Stokes' theorem for a radial function, on a nearly complex plane. -/
theorem le_add (h : IsInvariantProduct j Q) {x v e : ℂ × ℂ} {κ g a : ℝ} (hκ : 0 ≤ κ)
    (he : ‖e‖ ≤ κ * ‖v‖) (hg : 0 ≤ g) (ha : 0 ≤ a) :
    g * ((1 - 2 * κ) * Q v v) - a * (Q x x * ((1 + 4 * κ) * Q v v)) ≤
      g * Q (j v) (j v + e) -
        a * (Q x v * Q (j x) (j v + e) - Q x (j v + e) * Q (j x) v) := by
  have h₀ (x : ℂ × ℂ) : 0 ≤ Q x x := (sq_nonneg _).trans (h.sq_norm_le x)
  have hee : Q e e ≤ (2 * κ) ^ 2 * Q v v := by
    refine (h.le_sq_norm e).trans ?_
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) he 2
    have h₂ := mul_le_mul_of_nonneg_left (h.sq_norm_le v) (sq_nonneg κ)
    nlinarith [mul_nonneg (sq_nonneg κ) (h₀ v)]
  have h₁ : |Q (j v) e| ≤ 2 * κ * Q v v := by
    refine abs_le_of_sq_le_sq ((h.sq_le _ _).trans ?_) (mul_nonneg (by positivity) (h₀ v))
    rw [h.apply_map_map]
    calc _ ≤ Q v v * ((2 * κ) ^ 2 * Q v v) := mul_le_mul_of_nonneg_left hee (h₀ v)
      _ = _ := by ring
  have h₂ {a b : ℂ × ℂ} (ha : Q a a = Q x x) (hb : Q b b = Q x x) :
      |Q a v * Q b e| ≤ 2 * κ * (Q x x * Q v v) := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (mul_nonneg (h₀ x) (h₀ v)))
    have i₁ := h.sq_le a v
    have i₂ := h.sq_le b e
    rw [ha] at i₁
    rw [hb] at i₂
    calc _ = Q a v ^ 2 * Q b e ^ 2 := by ring
      _ ≤ (Q x x * Q v v) * (Q x x * ((2 * κ) ^ 2 * Q v v)) :=
          mul_le_mul i₁ (i₂.trans (mul_le_mul_of_nonneg_left hee (h₀ x))) (sq_nonneg _)
            (mul_nonneg (h₀ x) (h₀ v))
      _ = _ := by ring
  have h₃ := h₂ rfl (h.apply_map_map x x)
  have h₄ := h₂ (h.apply_map_map x x) rfl
  have h₅ := h.sq_add_sq_le x v
  have h₆ : Q x (j v) = -Q (j x) v := by
    have := h.apply_map_map x (j v)
    rw [h.apply_apply, map_neg] at this
    linarith
  have e₁ : Q x v * Q (j x) (j v + e) - Q x (j v + e) * Q (j x) v =
      Q x v ^ 2 + Q (j x) v ^ 2 + Q x v * Q (j x) e - Q (j x) v * Q x e := by
    rw [map_add, map_add, h.apply_map_map, h₆]
    ring
  have e₂ : Q (j v) (j v + e) = Q v v + Q (j v) e := by rw [map_add, h.apply_map_map]
  rw [e₁, e₂]
  have h₇ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h₁) hg
  have h₈ : Q x v ^ 2 + Q (j x) v ^ 2 + Q x v * Q (j x) e - Q (j x) v * Q x e ≤
      Q x x * ((1 + 4 * κ) * Q v v) := by
    linarith [le_of_abs_le h₃, neg_le_of_abs_le h₄]
  have h₉ := mul_le_mul_of_nonneg_left h₈ ha
  linarith

end IsInvariantProduct

/-- The function `1 / ρ² + 24 K / ρ` compensates errors of the size `K r`. -/
theorem div_pow_four_le {K s ρ u r : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hu : u + s ^ 2 = ρ ^ 2)
    (hr : 0 ≤ r) (hru : r ^ 2 ≤ u) (hKρ : 16 * K * ρ ≤ 1) :
    s ^ 2 / ρ ^ 4 ≤ (1 / ρ ^ 2 + 24 * K / ρ) * (1 - 2 * (K * r)) -
      (1 / ρ ^ 4 + 12 * K / ρ ^ 3) * (u * (1 + 4 * (K * r))) := by
  have hrρ : r ≤ ρ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg s]) hρ.le |> le_of_abs_le
  have e : (1 / ρ ^ 2 + 24 * K / ρ) * (1 - 2 * (K * r)) -
      (1 / ρ ^ 4 + 12 * K / ρ ^ 3) * (u * (1 + 4 * (K * r))) =
      ((ρ ^ 2 + 24 * K * ρ ^ 3) * (1 - 2 * (K * r)) -
        (1 + 12 * K * ρ) * (u * (1 + 4 * (K * r)))) / ρ ^ 4 := by
    field_simp
  rw [e]
  gcongr
  have h₀ : 0 ≤ K * ρ := by positivity
  have h₁ : K * r ≤ K * ρ := by gcongr
  have h₂ : 0 ≤ K * r := by positivity
  have h₃ : u ≤ ρ ^ 2 := by nlinarith [sq_nonneg s]
  have h₄ : (12 * (K * ρ) + 4 * (K * r) + 48 * ((K * ρ) * (K * r))) * u ≤
      (12 * (K * ρ) + 4 * (K * ρ) + 48 * ((K * ρ) * (K * ρ))) * ρ ^ 2 := by
    have : 0 ≤ u := (sq_nonneg r).trans hru
    gcongr
  have h₅ : (1 + 24 * (K * ρ)) * (K * r) ≤ (1 + 24 * (K * ρ)) * (K * ρ) := by gcongr
  have h₆ : 0 ≤ K * ρ * (1 - 16 * (K * ρ)) := mul_nonneg h₀ (by linarith)
  have h₇ := mul_le_mul_of_nonneg_right h₅ (sq_nonneg ρ)
  have h₈ := mul_nonneg h₆ (sq_nonneg ρ)
  have h₉ : s ^ 2 = ρ ^ 2 - u := by linarith
  rw [h₉]
  linarith

/-- The boundary term. -/
theorem mul_mul_le_four {K s ρ u r : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hu : u + s ^ 2 = ρ ^ 2)
    (hr : 0 ≤ r) (hru : r ^ 2 ≤ u) (hKρ : 16 * K * ρ ≤ 1) :
    (1 / ρ ^ 2 + 24 * K / ρ) * (u * (1 + 4 * (K * r))) ≤ 4 := by
  have hrρ : r ≤ ρ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg s]) hρ.le |> le_of_abs_le
  have e : (1 / ρ ^ 2 + 24 * K / ρ) * (u * (1 + 4 * (K * r))) =
      (1 + 24 * K * ρ) * (u * (1 + 4 * (K * r))) / ρ ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h₁ : K * r ≤ K * ρ := by gcongr
  have h₂ : 0 ≤ K * r := by positivity
  have h₃ : u ≤ ρ ^ 2 := by nlinarith [sq_nonneg s]
  have h₄ : 0 ≤ u := (sq_nonneg r).trans hru
  calc _ ≤ (1 + 3 / 2) * (ρ ^ 2 * (1 + 4 * (1 / 16))) := by
        gcongr
        · linarith
        · linarith
    _ ≤ _ := by linarith [sq_nonneg ρ]

/-- The radial function and its derivative. -/
theorem fderiv_radial {Q : LinearMap.BilinForm ℝ (ℂ × ℂ)} (hQs : ∀ x y, Q x y = Q y x)
    (h₀ : ∀ x, 0 ≤ Q x x) (p : ℂ × ℂ) (K t : ℝ) {s : ℝ} (hs : 0 < s) :
    let g : ℂ × ℂ → ℝ := fun x => Real.smoothTransition (7 - 2 * Q (x - p) (x - p) / t ^ 2) *
      (1 / √(Q (x - p) (x - p) + s ^ 2) ^ 2 + 24 * K / √(Q (x - p) (x - p) + s ^ 2))
    ContDiff ℝ ∞ g ∧ ∀ x v, fderiv ℝ g x v = -(2 * Q (x - p) v) *
      (Real.smoothTransition (7 - 2 * Q (x - p) (x - p) / t ^ 2) *
        (1 / √(Q (x - p) (x - p) + s ^ 2) ^ 4 + 12 * K / √(Q (x - p) (x - p) + s ^ 2) ^ 3) +
      2 * deriv Real.smoothTransition (7 - 2 * Q (x - p) (x - p) / t ^ 2) *
        (1 / √(Q (x - p) (x - p) + s ^ 2) ^ 2 + 24 * K / √(Q (x - p) (x - p) + s ^ 2)) /
          t ^ 2) := by
  intro g
  have hQ (x : ℂ × ℂ) : 0 < Q (x - p) (x - p) + s ^ 2 := by linarith [h₀ (x - p), pow_pos hs 2]
  have hu : ContDiff ℝ ∞ fun x => Q (x - p) (x - p) := by
    change ContDiff ℝ ∞ fun x => Q.toContinuousBilinearMap (x - p) (x - p)
    fun_prop
  refine ⟨?_, fun x v => ?_⟩
  · have h₁ : ContDiff ℝ ∞ fun x => √(Q (x - p) (x - p) + s ^ 2) :=
      (hu.add contDiff_const).sqrt fun x => (hQ x).ne'
    have h₂ (x) : √(Q (x - p) (x - p) + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hQ x)).ne'
    exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      ((contDiff_const.mul hu).div_const _))).mul ((contDiff_const.div (h₁.pow 2) fun x =>
        pow_ne_zero 2 (h₂ x)).add (contDiff_const.div h₁ h₂))
  · set u := Q (x - p) (x - p) with hux
    have hu₁ : HasFDerivAt (fun x => Q (x - p) (x - p))
        ((2 : ℝ) • Q.toContinuousBilinearMap (x - p)) x := by
      have h₁ := (Q.toContinuousBilinearMap.hasFDerivAt_of_bilinear
        ((hasFDerivAt_id x).sub_const p) ((hasFDerivAt_id x).sub_const p))
      refine h₁.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [hQs w, two_mul]
    have hρ : √(u + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hQ x)).ne'
    have d₁ : HasDerivAt (fun r => √(r + s ^ 2)) (1 / (2 * √(u + s ^ 2))) u := by
      simpa using ((hasDerivAt_id u).add_const (s ^ 2)).sqrt (hQ x).ne'
    have d₂ := (d₁.pow 2).inv (pow_ne_zero 2 hρ)
    have d₃ := (d₁.inv hρ).const_mul (24 * K)
    have d₄ : HasDerivAt (fun r => 7 - 2 * r / t ^ 2) (-(2 / t ^ 2)) u := by
      simpa using (((hasDerivAt_id u).const_mul 2).div_const (t ^ 2)).const_sub 7
    have d₅ := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (7 - 2 * u / t ^ 2)).hasDerivAt.comp u d₄
    have d₆ := (d₅.mul (d₂.add d₃)).comp_hasFDerivAt x hu₁
    have d₇ := d₆.congr_of_eventuallyEq (f₁ := g) (.of_forall fun x => by
      simp [g, div_eq_mul_inv])
    rw [d₇.fderiv]
    simp
    field_simp
    ring

/-- The integrand of Stokes' theorem at one point. -/
theorem IsInvariantProduct.indicator_le (h : IsInvariantProduct j Q) {K s t c : ℝ} (hK : 0 ≤ K)
    (hs : 0 < s) (hst : s ≤ t) (ht : 48 * K * t ≤ 1)
    (hc : ∀ y ∈ Icc (-1 : ℝ) 7, deriv Real.smoothTransition y ≤ c) {x v w : ℂ × ℂ}
    (hw : ‖w - j v‖ ≤ K * ‖x‖ * ‖v‖) {u ρ φ φ' : ℝ} (hu : u = Q x x) (hρ : ρ = √(u + s ^ 2))
    (hφ : φ = Real.smoothTransition (7 - 2 * u / t ^ 2))
    (hφ' : φ' = deriv Real.smoothTransition (7 - 2 * u / t ^ 2)) :
    (ball 0 s).indicator (fun _ => ‖v‖ ^ 2 / (16 * s ^ 2)) x -
        (ball 0 (2 * t)).indicator (fun _ => 24 * c / t ^ 2 * ‖v‖ ^ 2) x ≤
      φ * (1 / ρ ^ 2 + 24 * K / ρ) * Q (j v) w -
        (φ * (1 / ρ ^ 4 + 12 * K / ρ ^ 3) + 2 * φ' * (1 / ρ ^ 2 + 24 * K / ρ) / t ^ 2) *
          (Q x v * Q (j x) w - Q x w * Q (j x) v) := by
  have ht₀ : 0 < t := hs.trans_le hst
  have hx : ‖x‖ ^ 2 ≤ u := hu ▸ h.sq_norm_le x
  have hu₀ : 0 ≤ u := (sq_nonneg _).trans hx
  have hρ₀ : 0 < ρ := hρ ▸ Real.sqrt_pos.2 (by positivity)
  have hρ₂ : u + s ^ 2 = ρ ^ 2 := by rw [hρ, Real.sq_sqrt (by positivity)]
  have hφ₀ : 0 ≤ φ := hφ ▸ Real.smoothTransition.nonneg _
  have hφ₁ : 0 ≤ φ' := hφ' ▸ Real.smoothTransition.monotone.deriv_nonneg
  have hc₀ : 0 ≤ c := Real.smoothTransition.monotone.deriv_nonneg.trans (hc 0 (by norm_num))
  rcases lt_or_ge u (4 * t ^ 2) with hut | hut
  · have hρt : ρ ≤ 3 * t := by
      refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
      nlinarith [pow_le_pow_left₀ hs.le hst 2]
    have hKρ : 16 * K * ρ ≤ 1 := by
      refine le_trans ?_ ht
      calc _ ≤ 16 * K * (3 * t) := by gcongr
        _ = _ := by ring
    have k₁ := h.le_add (x := x) (v := v) (e := w - j v) (κ := K * ‖x‖)
      (g := φ * (1 / ρ ^ 2 + 24 * K / ρ))
      (a := φ * (1 / ρ ^ 4 + 12 * K / ρ ^ 3) + 2 * φ' * (1 / ρ ^ 2 + 24 * K / ρ) / t ^ 2)
      (by positivity) hw (by positivity) (by positivity)
    rw [add_sub_cancel, ← hu] at k₁
    refine le_trans ?_ k₁
    set n := Q v v with hn
    have hn₁ : ‖v‖ ^ 2 ≤ n := h.sq_norm_le v
    have hn₃ : n ≤ 3 * ‖v‖ ^ 2 := h.le_sq_norm v
    have hn₀ : 0 ≤ n := (sq_nonneg _).trans hn₁
    have k₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_pow_four_le hK hρ₀ hρ₂
      (norm_nonneg x) hx hKρ) hφ₀) hn₀
    have k₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_mul_le_four hK hρ₀ hρ₂
      (norm_nonneg x) hx hKρ) (by positivity : 0 ≤ 2 * φ' / t ^ 2)) hn₀
    have k₄ : (ball 0 s).indicator (fun _ => ‖v‖ ^ 2 / (16 * s ^ 2)) x ≤
        φ * (s ^ 2 / ρ ^ 4) * n := by
      by_cases hxs : x ∈ ball 0 s
      · have i₁ : u ≤ 3 * s ^ 2 := by
          rw [hu]
          refine (h.le_sq_norm x).trans ?_
          have := (mem_ball_zero_iff.1 hxs).le
          gcongr
        have i₂ : φ = 1 := hφ ▸ Real.smoothTransition.one_of_one_le (by
          have : 2 * u / t ^ 2 ≤ 6 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [pow_le_pow_left₀ hs.le hst 2]
          linarith)
        have i₃ : ρ ^ 4 ≤ 16 * s ^ 2 * s ^ 2 :=
          calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
            _ ≤ (4 * s ^ 2) ^ 2 := by
              gcongr
              linarith
            _ = _ := by ring
        rw [indicator_of_mem hxs, i₂, one_mul, div_le_iff₀ (by positivity), div_mul_eq_mul_div,
          div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        calc _ ≤ n * (16 * s ^ 2 * s ^ 2) := by gcongr
          _ = _ := by ring
      · rw [indicator_of_notMem hxs]
        positivity
    have k₅ : 2 * φ' / t ^ 2 * 4 * n ≤
        (ball 0 (2 * t)).indicator (fun _ => 24 * c / t ^ 2 * ‖v‖ ^ 2) x := by
      have i₁ : ‖x‖ < 2 * t := by
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        linarith
      have i₂ : φ' ≤ c := hφ' ▸ hc _ ⟨by
        have : 2 * u / t ^ 2 ≤ 8 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith, by
        have : 0 ≤ 2 * u / t ^ 2 := by positivity
        linarith⟩
      rw [indicator_of_mem (mem_ball_zero_iff.2 i₁)]
      calc _ ≤ 2 * c / t ^ 2 * 4 * (3 * ‖v‖ ^ 2) := by gcongr
        _ = _ := by ring
    refine (sub_le_sub (k₄.trans k₂) (k₃.trans k₅)).trans_eq ?_
    ring
  · have h₁ : 7 - 2 * u / t ^ 2 < 0 := by
      have : 8 ≤ 2 * u / t ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    have h₂ : φ = 0 := hφ ▸ Real.smoothTransition.zero_of_nonpos h₁.le
    have h₃ : φ' = 0 := by
      have : Real.smoothTransition =ᶠ[𝓝 (7 - 2 * u / t ^ 2)] fun _ => 0 :=
        (gt_mem_nhds h₁).mono fun z hz => Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
      rw [hφ', this.deriv_eq, deriv_const]
    have h₄ : x ∉ ball 0 s := fun hx => by
      have i₁ := (mem_ball_zero_iff.1 hx).le
      have i₂ := h.le_sq_norm x
      nlinarith [pow_le_pow_left₀ (norm_nonneg x) i₁ 2, pow_le_pow_left₀ hs.le hst 2,
        pow_pos ht₀ 2]
    have h₅ : 0 ≤ (ball 0 (2 * t)).indicator (fun _ => 24 * c / t ^ 2 * ‖v‖ ^ 2) x :=
      indicator_nonneg (fun _ _ => by positivity) x
    rw [indicator_of_notMem h₄, h₂, h₃]
    simpa using h₅

/-- **Monotonicity**: the area in balls grows at least like the square of the radius. -/
theorem exists_area_div_sq_le (K : ℝ) : ∃ C, 0 < C ∧ ∀ (Ω : Type) [MeasurableSpace Ω]
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (U : Set (ℂ × ℂ)) (ν : Measure Ω) (y v : Ω → ℂ × ℂ), IsOpen U →
    IsNearlyStandard J K U → IsHolomorphicCycle J U ν y v → ∀ p s t, 0 < s → s ≤ t → t ≤ C⁻¹ →
      closedBall p (2 * t) ⊆ U → (∫ q in y ⁻¹' ball p s, ‖v q‖ ^ 2 ∂ν) / s ^ 2 ≤
        C * (∫ q in y ⁻¹' ball p (2 * t), ‖v q‖ ^ 2 ∂ν) / t ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ y ∈ Icc (-1 : ℝ) 7, deriv Real.smoothTransition y ≤ c := by
    obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 7)
      ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
    exact ⟨c, fun y hy => (le_abs_self _).trans (hc y hy)⟩
  have hc₀ : 0 ≤ c := Real.smoothTransition.monotone.deriv_nonneg.trans (hc 0 (by norm_num))
  refine ⟨384 * c + 48 * |K| + 1, by positivity,
    fun Ω _ J U ν y v hU hJ h p s t hs hst ht hpU => ?_⟩
  have ht₀ : 0 < t := hs.trans_le hst
  have hp : p ∈ U := hpU (mem_closedBall_self (by positivity))
  have hKt : 48 * |K| * t ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 384 * c + 48 * |K| + 1)
    rw [mul_inv_cancel₀ (by positivity)] at h₁
    refine le_trans ?_ h₁
    gcongr
    linarith
  obtain ⟨Q, hQ⟩ := exists_isInvariantProduct (hJ.apply_apply p hp) (hJ.norm_sub_smul_le p hp)
  obtain ⟨hg, hg'⟩ := fderiv_radial hQ.symm (fun x => (sq_nonneg _).trans (hQ.sq_norm_le x)) p |K| t
    hs
  set g : ℂ × ℂ → ℝ := fun x => Real.smoothTransition (7 - 2 * Q (x - p) (x - p) / t ^ 2) *
    (1 / √(Q (x - p) (x - p) + s ^ 2) ^ 2 + 24 * |K| / √(Q (x - p) (x - p) + s ^ 2)) with hgd
  have hg₀ : Function.support g ⊆ closedBall p (2 * t) := fun x hx => by
    by_contra hxt
    rw [mem_closedBall_iff_norm, not_le] at hxt
    refine hx (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _)
    have h₁ : 8 ≤ 2 * Q (x - p) (x - p) / t ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hQ.sq_norm_le (x - p), pow_le_pow_left₀ (by positivity) hxt.le 2]
    linarith
  let B : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • Q.toContinuousBilinearMap.comp (J p)
  obtain ⟨hi, h₀⟩ := h.integral_bilinear hU hJ hg
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (2 * t)) hg₀)
    ((closure_minimal hg₀ isClosed_closedBall).trans hpU) p B
  -- the lower bound of the integrand
  have hB {r : ℝ} : NullMeasurableSet (y ⁻¹' ball p r) ν :=
    h.aemeasurable_point.nullMeasurable measurableSet_ball
  have low : ∀ᵐ q ∂ν, (y ⁻¹' ball p s).indicator (fun q => ‖v q‖ ^ 2 / (16 * s ^ 2)) q -
      (y ⁻¹' ball p (2 * t)).indicator (fun q => 24 * c / t ^ 2 * ‖v q‖ ^ 2) q ≤
        fderiv ℝ g (y q) (v q) * B (y q - p) (J (y q) (v q)) -
          fderiv ℝ g (y q) (J (y q) (v q)) * B (y q - p) (v q) +
            g (y q) * (B (v q) (J (y q) (v q)) - B (J (y q) (v q)) (v q)) := by
    filter_upwards [h.ae_mem] with q hq
    have hw : ‖J (y q) (v q) - J p (v q)‖ ≤ |K| * ‖y q - p‖ * ‖v q‖ := by
      rw [← sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      refine (hJ.norm_sub_le _ p hq hp).trans ?_
      gcongr
      exact le_abs_self K
    have k := hQ.indicator_le (abs_nonneg K) hs hst hKt hc hw rfl rfl rfl rfl
    have hQJ (a b : ℂ × ℂ) : Q (J p a) b = -Q (J p b) a := by
      have := hQ.apply_map_map (J p a) b
      rw [hQ.apply_apply, map_neg, LinearMap.neg_apply, hQ.symm a] at this
      exact this.symm
    have hBa (a b : ℂ × ℂ) : B a b = 1 / 2 * Q (J p a) b := rfl
    have hm (r : ℝ) (f : Ω → ℝ) : (y ⁻¹' ball p r).indicator f q =
        (ball 0 r).indicator (fun _ => f q) (y q - p) := by
      simp only [indicator, mem_preimage, mem_ball_iff_norm, sub_zero]
    rw [hm, hm]
    refine k.trans_eq ?_
    rw [hg', hg', hBa, hBa, hBa, hBa, hQJ (J (y q) (v q)) (v q)]
    simp only [hgd]
    ring
  have h₁ := h.integrable
  have h₂ := integral_mono_ae (((h₁.div_const (16 * s ^ 2)).indicator₀ hB).sub
    ((h₁.const_mul (24 * c / t ^ 2)).indicator₀ hB)) hi low
  rw [h₀, integral_sub' ((h₁.div_const _).indicator₀ hB) ((h₁.const_mul _).indicator₀ hB),
    integral_indicator₀ hB, integral_indicator₀ hB, integral_div, integral_const_mul] at h₂
  set N₁ := ∫ q in y ⁻¹' ball p s, ‖v q‖ ^ 2 ∂ν
  set N₂ := ∫ q in y ⁻¹' ball p (2 * t), ‖v q‖ ^ 2 ∂ν
  have hN₂ : 0 ≤ N₂ := integral_nonneg fun _ => sq_nonneg _
  have e₁ : N₁ / (16 * s ^ 2) = N₁ / s ^ 2 / 16 := by rw [div_div, mul_comm (s ^ 2)]
  calc N₁ / s ^ 2 ≤ 16 * (24 * c / t ^ 2 * N₂) := by linarith
    _ = 384 * c * N₂ / t ^ 2 := by ring
    _ ≤ _ := by
      gcongr
      linarith [abs_nonneg K]

end EmbeddedContact
