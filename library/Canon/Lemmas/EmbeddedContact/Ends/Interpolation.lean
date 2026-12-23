/-
Decay of all derivatives from the decay of a function.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Interpolation of decay

If the functions of a family decay exponentially in a depth and all their derivatives are bounded,
then all derivatives decay, with every smaller rate.  A first derivative is bounded by the function
and its second derivative, so the rates of the derivatives are a concave sequence, and a bounded
concave sequence does not fall.

## Main definitions

* `EmbeddedContact.Ends.HasDepthDecay ρ δ f`: the functions of the family `f` and all their
  derivatives decay with the rate `δ` in the depth `ρ`.

## Main results

* `EmbeddedContact.Ends.norm_fderiv_le_of_second`: the bound of a first derivative.
* `EmbeddedContact.Ends.HasDepthDecay.of_norm_le`: **the decay of the derivatives**.
-/

open Set Metric Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A first derivative is bounded by the function and the second derivative on a ball. -/
theorem norm_fderiv_le_of_second {f : E → F} {x : E} {h A B : ℝ} (hh : 0 < h)
    (hf : ∀ y ∈ closedBall x h, ContDiffAt ℝ 2 f y) (hA : ∀ y ∈ closedBall x h, ‖f y‖ ≤ A)
    (hB : ∀ y ∈ closedBall x h, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B) :
    ‖fderiv ℝ f x‖ ≤ 2 * A / h + B * h := by
  have hx : x ∈ closedBall x h := mem_closedBall_self hh.le
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x hx)
  have hB0 : 0 ≤ B := (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans (hB x hx)
  have h1 (y) (hy : y ∈ closedBall x h) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * h := by
    refine ((convex_closedBall x h).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y hy =>
      ((hf y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) hB hx
        hy).trans ?_
    exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hy) hB0
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain rfl | hv := eq_or_ne v 0
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  set w := (h / ‖v‖) • v with hw
  have hw1 : ‖w‖ = h := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv0.ne']
  have hy : x + w ∈ closedBall x h := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, hw1]
  have h2 := (convex_closedBall x h).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun y hy => (hf y hy).differentiableAt two_ne_zero) h1 hx hy
  rw [add_sub_cancel_left, hw1] at h2
  have h3 : ‖fderiv ℝ f x w‖ ≤ 2 * A + B * h * h := by
    have h4 := norm_sub_le (f (x + w) - f x) (f (x + w) - f x - fderiv ℝ f x w)
    rw [sub_sub_cancel] at h4
    have h5 := norm_sub_le (f (x + w)) (f x)
    linarith [hA _ hy, hA x hx]
  have h4 : fderiv ℝ f x w = (h / ‖v‖) • fderiv ℝ f x v := map_smul _ _ _
  rw [h4, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hv0] at h3
  rw [← mul_le_mul_iff_right₀ hh]
  refine h3.trans_eq ?_
  field_simp

/-- A concave sequence which is bounded below does not fall. -/
private theorem le_succ_of_concave {θ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ θ n)
    (h : ∀ n, min (θ n) ((θ n + θ (n + 2)) / 2) ≤ θ (n + 1)) (n : ℕ) : θ n ≤ θ (n + 1) := by
  by_contra! h1
  have h2 (k : ℕ) : θ (n + k + 1) ≤ θ (n + k) - (θ n - θ (n + 1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain h3 | h3 := min_le_iff.1 (h (n + k))
      · linarith
      · show θ (n + k + 2) ≤ θ (n + k + 1) - _
        linarith
  have h3 (k : ℕ) : θ (n + k) ≤ θ n - k * (θ n - θ (n + 1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (h2 k).trans ?_
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (θ n / (θ n - θ (n + 1)))
  rw [div_lt_iff₀ (by linarith)] at hk
  linarith [h0 (n + k), h3 k]

/-- The functions of a family and all their derivatives decay with the rate `δ` in the depth `ρ`, at
positive depths. -/
def HasDepthDecay (ρ : ι → E → ℝ) (δ : ℝ) (f : ι → E → F) : Prop :=
  ∀ (n : ℕ) (c : ℝ), 0 < c → ∃ C, ∀ i x, c ≤ ρ i x →
    ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C * Real.exp (-δ * ρ i x)

variable {ρ : ι → E → ℝ} {δ δ' : ℝ} {f : ι → E → F}

/-- The decay of one derivative between those of its neighbours. -/
private theorem exists_norm_succ_le (hρ : ∀ i x y, |ρ i x - ρ i y| ≤ ‖x - y‖)
    (hf : ∀ i x, 0 < ρ i x → ContDiffAt ℝ ∞ (f i) x) (n : ℕ) {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : ∀ c > 0, ∃ C, ∀ i x, c ≤ ρ i x →
      ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C * Real.exp (-α * ρ i x))
    (hβ : ∀ c > 0, ∃ C, ∀ i x, c ≤ ρ i x →
      ‖iteratedFDeriv ℝ (n + 2) (f i) x‖ ≤ C * Real.exp (-β * ρ i x)) {c : ℝ} (hc : 0 < c) :
    ∃ C, ∀ i x, c ≤ ρ i x →
      ‖iteratedFDeriv ℝ (n + 1) (f i) x‖ ≤ C * Real.exp (-min α ((α + β) / 2) * ρ i x) := by
  obtain ⟨A, hA⟩ := hα (c / 2) (half_pos hc)
  obtain ⟨B, hB⟩ := hβ (c / 2) (half_pos hc)
  set γ := max 0 ((α - β) / 2) with hγ
  refine ⟨2 * (|A| * Real.exp (α * c)) / (c / 2) + |B| * Real.exp (β * c) * (c / 2),
    fun i x hx => ?_⟩
  set h := c / 2 * Real.exp (-γ * ρ i x) with hh
  have hγ0 : 0 ≤ γ := le_max_left _ _
  have hh0 : 0 < h := by positivity
  have hhc : h ≤ c / 2 := mul_le_of_le_one_right (half_pos hc).le
    (Real.exp_le_one_iff.2 (by nlinarith))
  have hball (y) (hy : y ∈ closedBall x h) : c / 2 ≤ ρ i y ∧ ρ i x - c ≤ ρ i y := by
    have h1 := (abs_le.1 ((hρ i y x).trans (mem_closedBall_iff_norm.1 hy))).1
    constructor <;> linarith
  have hk {C μ : ℝ} (hμ : 0 ≤ μ) {y : E} (hy : y ∈ closedBall x h) {v : ℝ}
      (hv : v ≤ C * Real.exp (-μ * ρ i y)) :
      v ≤ |C| * Real.exp (μ * c) * Real.exp (-μ * ρ i x) := by
    refine hv.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg C)
    nlinarith [(hball y hy).2]
  have h1 := norm_fderiv_le_of_second (f := iteratedFDeriv ℝ n (f i)) hh0
    (fun y hy => ((hf i y ((half_pos hc).trans_le (hball y hy).1)).iteratedFDeriv_right (m := 2)
      (i := n) (by norm_cast; exact WithTop.coe_le_coe.2 le_top)))
    (fun y hy => hk hα0 hy (hA i y (hball y hy).1)) fun y hy => hk (C := B) hβ0 hy ?_
  · rw [norm_fderiv_iteratedFDeriv] at h1
    have h2 : α - γ = min α ((α + β) / 2) := by
      rw [hγ, sub_eq_iff_eq_add]
      rcases le_total α β with h | h
      · rw [min_eq_left (by linarith), max_eq_left (by linarith), add_zero]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
    have h3 : min α ((α + β) / 2) ≤ β + γ :=
      (min_le_right _ _).trans (by linarith [le_max_right 0 ((α - β) / 2)])
    have h4 : 2 * (|A| * Real.exp (α * c) * Real.exp (-α * ρ i x)) / h =
        2 * (|A| * Real.exp (α * c)) / (c / 2) * Real.exp (-min α ((α + β) / 2) * ρ i x) := by
      rw [← h2, hh, show -(α - γ) * ρ i x = -α * ρ i x - -γ * ρ i x by ring, Real.exp_sub]
      field_simp
    have h5 : |B| * Real.exp (β * c) * Real.exp (-β * ρ i x) * h ≤
        |B| * Real.exp (β * c) * (c / 2) * Real.exp (-min α ((α + β) / 2) * ρ i x) := by
      have h6 : Real.exp (-β * ρ i x) * Real.exp (-γ * ρ i x) ≤
          Real.exp (-min α ((α + β) / 2) * ρ i x) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [hc.trans_le hx]
      have h7 := mul_le_mul_of_nonneg_left h6
        (by positivity : 0 ≤ |B| * Real.exp (β * c) * (c / 2))
      rw [hh]
      linarith
    rw [h4] at h1
    rw [add_mul]
    exact h1.trans (add_le_add_right h5 _)
  · refine le_of_eq_of_le ?_ (hB i y (hball y hy).1)
    rw [fderiv_iteratedFDeriv, ← norm_iteratedFDeriv_one,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_one,
      norm_fderiv_iteratedFDeriv]

namespace HasDepthDecay

/-- Slower decay. -/
theorem mono (h : HasDepthDecay ρ δ f) (hδ : δ' ≤ δ) : HasDepthDecay ρ δ' f := fun n c hc => by
  obtain ⟨C, hC⟩ := h n c hc
  refine ⟨|C|, fun i x hx => (hC i x hx).trans ?_⟩
  refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
  nlinarith [hc.trans_le hx]

/-- Decay depends on the germs alone. -/
theorem congr {g : ι → E → F} (h : HasDepthDecay ρ δ f)
    (hfg : ∀ i x, 0 < ρ i x → f i =ᶠ[𝓝 x] g i) : HasDepthDecay ρ δ g := fun n c hc => by
  obtain ⟨C, hC⟩ := h n c hc
  exact ⟨C, fun i x hx => by
    rw [← ((hfg i x (hc.trans_le hx)).iteratedFDeriv ℝ n).eq_of_nhds]
    exact hC i x hx⟩

/-- Constants are bounded with all derivatives. -/
protected theorem const (v : F) : HasDepthDecay ρ 0 fun _ _ => v := fun n c _ =>
  ⟨‖v‖, fun i x _ => by
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ n => simp [iteratedFDeriv_const_of_ne n.succ_ne_zero]⟩

/-- Decay from the decay of the values and of the derivatives. -/
theorem of_fderiv (h : ∀ c > 0, ∃ C, ∀ i x, c ≤ ρ i x → ‖f i x‖ ≤ C * Real.exp (-δ * ρ i x))
    (hd : HasDepthDecay ρ δ fun i => fderiv ℝ (f i)) : HasDepthDecay ρ δ f := by
  intro n c hc
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero] using h c hc
  | succ n => simpa only [norm_iteratedFDeriv_fderiv] using hd n c hc

/-- Linear images decay. -/
theorem clm (L : F →L[ℝ] G) (hf : ∀ i x, 0 < ρ i x → ContDiffAt ℝ ∞ (f i) x)
    (h : HasDepthDecay ρ δ f) : HasDepthDecay ρ δ fun i x => L (f i x) := fun n c hc => by
  obtain ⟨C, hC⟩ := h n c hc
  refine ⟨‖L‖ * C, fun i x hx => ?_⟩
  rw [mul_assoc]
  exact (L.norm_iteratedFDeriv_comp_left (hf i x (hc.trans_le hx))
    (WithTop.coe_le_coe.2 le_top)).trans (mul_le_mul_of_nonneg_left (hC i x hx) (norm_nonneg L))

/-- Sums decay. -/
theorem add {g : ι → E → F} (hf : ∀ i x, 0 < ρ i x → ContDiffAt ℝ ∞ (f i) x)
    (hg : ∀ i x, 0 < ρ i x → ContDiffAt ℝ ∞ (g i) x) (h : HasDepthDecay ρ δ f)
    (h' : HasDepthDecay ρ δ g) : HasDepthDecay ρ δ fun i x => f i x + g i x := fun n c hc => by
  obtain ⟨C, hC⟩ := h n c hc
  obtain ⟨C', hC'⟩ := h' n c hc
  refine ⟨C + C', fun i x hx => ?_⟩
  have h1 (k : ι → E → F) (hk : ∀ i x, 0 < ρ i x → ContDiffAt ℝ ∞ (k i) x) :
      ContDiffAt ℝ n (k i) x := (hk i x (hc.trans_le hx)).of_le (WithTop.coe_le_coe.2 le_top)
  rw [fun_iteratedFDeriv_add_apply (h1 f hf) (h1 g hg), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC i x hx) (hC' i x hx))

end HasDepthDecay

/-- **The decay of the derivatives.**  If the functions of a family decay and all their derivatives
are bounded, then all derivatives decay with every smaller rate. -/
theorem HasDepthDecay.of_norm_le (hρ : ∀ i x y, |ρ i x - ρ i y| ≤ ‖x - y‖)
    (hf : ∀ i x, 0 < ρ i x → ContDiffAt ℝ ∞ (f i) x) (hb : HasDepthDecay ρ 0 f)
    (hd : ∀ c > 0, ∃ C, ∀ i x, c ≤ ρ i x → ‖f i x‖ ≤ C * Real.exp (-δ * ρ i x)) (hδ : 0 ≤ δ)
    (hδ' : δ' < δ) : HasDepthDecay ρ δ' f := by
  let Θ (n : ℕ) : Set ℝ := {θ | 0 ≤ θ ∧ θ ≤ δ ∧ ∀ c > 0, ∃ C, ∀ i x, c ≤ ρ i x →
    ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C * Real.exp (-θ * ρ i x)}
  have h0 (n : ℕ) : 0 ∈ Θ n := ⟨le_rfl, hδ, hb n⟩
  have hbd (n : ℕ) : BddAbove (Θ n) := ⟨δ, fun θ hθ => hθ.2.1⟩
  have h1 (n : ℕ) : min (sSup (Θ n)) ((sSup (Θ n) + sSup (Θ (n + 2))) / 2) ≤ sSup (Θ (n + 1)) := by
    refine le_of_forall_sub_le fun ε hε => ?_
    obtain ⟨α, hα, hα'⟩ := exists_lt_of_lt_csSup ⟨0, h0 n⟩ (sub_lt_self (sSup (Θ n)) hε)
    obtain ⟨β, hβ, hβ'⟩ :=
      exists_lt_of_lt_csSup ⟨0, h0 (n + 2)⟩ (sub_lt_self (sSup (Θ (n + 2))) hε)
    refine le_trans ?_ (le_csSup (hbd (n + 1)) (a := min α ((α + β) / 2))
      ⟨le_min hα.1 (by linarith [hα.1, hβ.1]), (min_le_left _ _).trans hα.2.1, fun c hc =>
        exists_norm_succ_le hρ hf n hα.1 hβ.1 hα.2.2 hβ.2.2 hc⟩)
    refine le_min ?_ ?_
    · linarith [min_le_left (sSup (Θ n)) ((sSup (Θ n) + sSup (Θ (n + 2))) / 2)]
    · linarith [min_le_right (sSup (Θ n)) ((sSup (Θ n) + sSup (Θ (n + 2))) / 2)]
  have h2 (n : ℕ) : δ ≤ sSup (Θ n) := by
    induction n with
    | zero => exact le_csSup (hbd 0) ⟨hδ, le_rfl, by simpa only [norm_iteratedFDeriv_zero] using hd⟩
    | succ n ih =>
      exact ih.trans (le_succ_of_concave (fun n => le_csSup (hbd n) (h0 n)) h1 n)
  intro n c hc
  obtain ⟨θ, hθ, hθ'⟩ := exists_lt_of_lt_csSup ⟨0, h0 n⟩ (hδ'.trans_le (h2 n))
  obtain ⟨C, hC⟩ := hθ.2.2 c hc
  refine ⟨|C|, fun i x hx => (hC i x hx).trans ?_⟩
  refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
  nlinarith [hc.trans_le hx]

end EmbeddedContact.Ends
