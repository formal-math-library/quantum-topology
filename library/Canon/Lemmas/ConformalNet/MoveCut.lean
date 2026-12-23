import Canon.Lemmas.ConformalNet.IntervalMaps
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Moving a point of an interval

For two interior points of an interval there is a diffeomorphism of the interval that is the
identity near both ends and carries one point to the other: a composite of many short
translations, each damped by a bump function.

## Main results

* `ConformalNet.Interval.Emb.exists_moving`: this diffeomorphism.
-/

open Set
open scoped ContDiff

noncomputable section

namespace ConformalNet.Interval.Emb

/-- For points `p`, `q` of `(a, b)` a smooth increasing function moves `p` to `q` and is the
identity outside a compact part of `(a, b)`. -/
theorem exists_moving_fun {a b p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧ F p = q ∧
      ∃ ε > (0 : ℝ), ∀ x, x ≤ a + ε ∨ b - ε ≤ x → F x = x := by
  classical
  set lo := min p q with hlo
  set hi := max p q with hhi
  set c := (lo + hi) / 2 with hc
  set r := (hi - lo) / 2 with hr
  have h1 : a < lo := lt_min hp.1 hq.1
  have h2 : hi < b := max_lt hp.2 hq.2
  set d := min (lo - a) (b - hi) with hd
  have hd0 : 0 < d := lt_min (sub_pos.2 h1) (sub_pos.2 h2)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.2 min_le_max) zero_le_two
  let β : ContDiffBump c := ⟨r + d / 4, r + d / 2, by linarith, by linarith⟩
  have hβ : ContDiff ℝ ∞ (β : ℝ → ℝ) := β.contDiff
  have hone : ∀ x ∈ Icc lo hi, β x = 1 := fun x hx =>
    β.one_of_mem_closedBall (Metric.mem_closedBall.2 <| by
      rw [Real.dist_eq, abs_le]
      constructor <;> simp only [β, hc, hr] <;> linarith [hx.1, hx.2])
  have hzero : ∀ x, x ≤ a + d / 2 ∨ b - d / 2 ≤ x → β x = 0 := fun x hx =>
    β.zero_of_le_dist <| by
      rw [Real.dist_eq]
      rcases hx with hx | hx
      · refine le_trans ?_ (neg_le_abs _)
        simp only [β, hc, hr]
        linarith [min_le_left (lo - a) (b - hi)]
      · refine le_trans ?_ (le_abs_self _)
        simp only [β, hc, hr]
        linarith [min_le_right (lo - a) (b - hi)]
  obtain ⟨C, hC⟩ := (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.deriv β.hasCompactSupport)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨n, hn⟩ := exists_nat_gt (C * |q - p|)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  set t := (q - p) / n with ht
  let G : ℝ → ℝ := fun x => x + t * β x
  have hG : ContDiff ℝ ∞ G := contDiff_id.add (contDiff_const.mul hβ)
  have hG' : ∀ x, 0 < deriv G x := fun x => by
    have h : HasDerivAt G (1 + t * deriv (β : ℝ → ℝ) x) x :=
      (hasDerivAt_id' x).fun_add (((hβ.differentiable (by simp)) x).hasDerivAt.const_mul t)
    rw [h.deriv]
    have ht1 : |t * deriv (β : ℝ → ℝ) x| < 1 := by
      rw [abs_mul, ht, abs_div, abs_of_pos hn0, div_mul_eq_mul_div, div_lt_one hn0]
      refine lt_of_le_of_lt ?_ hn
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
    linarith [neg_le_abs (t * deriv (β : ℝ → ℝ) x)]
  have hiter : ∀ k : ℕ, k ≤ n → ContDiff ℝ ∞ G^[k] ∧ (∀ x, 0 < deriv G^[k] x) ∧
      G^[k] p = p + k * t ∧ ∀ x, x ≤ a + d / 2 ∨ b - d / 2 ≤ x → G^[k] x = x := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨contDiff_id, fun x => by simp, by simp, fun x _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hd1, hd2, hpk, hfix⟩ := ih (Nat.le_of_succ_le hk)
      have hmem : p + k * t ∈ Icc lo hi := by
        have hkn : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
          (div_le_one hn0).2 (Nat.cast_le.2 (Nat.le_of_succ_le hk))⟩
        have e : p + k * t = (1 - (k : ℝ) / n) * p + (k : ℝ) / n * q := by rw [ht]; ring
        rw [e]
        exact ⟨by nlinarith [min_le_left p q, min_le_right p q, hkn.1, hkn.2],
          by nlinarith [le_max_left p q, le_max_right p q, hkn.1, hkn.2]⟩
      rw [Function.iterate_succ']
      refine ⟨hG.comp hd1, fun x => ?_, ?_, fun x hx => ?_⟩
      · rw [deriv_comp _ ((hG.differentiable (by simp)) _) ((hd1.differentiable (by simp)) _)]
        exact mul_pos (hG' _) (hd2 x)
      · show G (G^[k] p) = _
        rw [hpk]
        show p + k * t + t * β (p + k * t) = _
        rw [hone _ hmem]
        push_cast
        ring
      · show G (G^[k] x) = x
        rw [hfix x hx]
        show x + t * β x = x
        rw [hzero x hx, mul_zero, add_zero]
  obtain ⟨hF, hF', hFp, hfix⟩ := hiter n le_rfl
  exact ⟨G^[n], hF, hF', by rw [hFp, ht]; field_simp; ring, d / 2, half_pos hd0, hfix⟩

variable {I : Interval}

/-- **Moving a point.**  An orientation preserving diffeomorphism of `I` that is the identity near
both ends carries a given interior point to another. -/
theorem exists_moving {p q : ℝ} (hp : p ∈ Ioo I.lo I.hi) (hq : q ∈ Ioo I.lo I.hi) :
    ∃ φ : Emb I I, φ.IsPreserving ∧ φ.range = I.carrier ∧
      (∃ ε > (0 : ℝ), ∀ x : I.carrier,
        (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → φ x = x) ∧
      ∀ x : I.carrier, (x : ℝ) = p → (φ x : ℝ) = q := by
  obtain ⟨F, hF, hF', hFp, ε, hε, hfix⟩ := exists_moving_fun hp hq
  have hmono : StrictMono F := strictMono_of_deriv_pos hF'
  have hlo : F I.lo = I.lo := hfix _ (.inl (by linarith))
  have hhi : F I.hi = I.hi := hfix _ (.inr (by linarith))
  have hm : ∀ x ∈ I.carrier, F x ∈ I.carrier := fun x hx =>
    ⟨hlo ▸ hmono.monotone hx.1, hhi ▸ hmono.monotone hx.2⟩
  refine ⟨ofFun F hF (fun x _ => (hF' x).ne') hm, fun x y h => hmono h, ?_,
    ⟨ε, hε, fun x hx => Subtype.ext (hfix x (hx.imp le_of_lt le_of_lt))⟩,
    fun x hx => by rw [← hFp, ← hx]; rfl⟩
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact hm x x.2) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc I.lt.le hF.continuous.continuousOn
    (by rw [hlo, hhi]; exact hy)
  exact ⟨⟨x, hx⟩, rfl⟩

end ConformalNet.Interval.Emb
