/-
Polynomial approximation that keeps the linear part at finitely many points.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Polynomial approximation of a function that is linear near some nodes

A continuous function on an interval that is affine near finitely many nodes is approximated by a
polynomial that, on a complex neighbourhood of the interval, is close to the function and, near a
node `t`, differs from the affine function by at most `ε ‖ξ - t‖`: the value at the node is
exact.

## Main results

* `Complex.exists_polynomial_near_linearised`.
-/

open Polynomial Set Filter Topology

namespace Complex

/-- A continuous function of a complex variable varies little near a compact real interval. -/
theorem exists_pos_norm_sub_le_near_Icc {E : Type*} [SeminormedAddCommGroup E] {F : ℂ → E}
    (hF : Continuous F) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ ξ : ℂ, ‖ξ - x‖ ≤ δ → ‖F ξ - F x‖ ≤ ε := by
  have h := (isCompact_Icc.image (s := Icc a b) continuous_ofReal).uniformContinuousAt_of_continuousAt
    F (fun x _ => hF.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδF⟩ := Metric.mem_uniformity_dist.1 h
  refine ⟨δ / 2, half_pos hδ, fun x hx ξ hξ => ?_⟩
  have h' : dist (F x) (F ξ) < ε := hδF (a := (x : ℂ)) (b := ξ)
    (by rw [dist_comm, dist_eq_norm]; linarith) (mem_image_of_mem _ hx)
  rw [dist_eq_norm, norm_sub_rev] at h'
  exact h'.le

/-- A continuous complex function on an interval is uniformly close to a polynomial. -/
theorem exists_polynomial_near {a b : ℝ} {g : ℝ → ℂ} (hg : ContinuousOn g (Icc a b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : ℂ[X], ∀ x ∈ Icc a b, ‖p.eval (x : ℂ) - g x‖ ≤ ε := by
  obtain ⟨p₁, h₁⟩ := exists_polynomial_near_of_continuousOn a b _
    (continuous_re.comp_continuousOn hg) (ε / 2) (half_pos hε)
  obtain ⟨p₂, h₂⟩ := exists_polynomial_near_of_continuousOn a b _
    (continuous_im.comp_continuousOn hg) (ε / 2) (half_pos hε)
  refine ⟨p₁.map ofRealHom + C I * p₂.map ofRealHom, fun x hx => ?_⟩
  have e : ∀ p : ℝ[X], (p.map ofRealHom).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := fun p => by
    rw [eval_map]
    exact eval₂_hom _ x
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := (h₁ x hx).le
  have h2 := (h₂ x hx).le
  simp only [Function.comp_apply] at h1 h2
  simp only [eval_add, eval_mul, eval_C, e, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re,
    I_im, ofReal_re, ofReal_im]
  norm_num
  linarith

/-- The product of the distances from `x` to some nodes, all in `[a, b]` with `x`, is bounded by
the power of the length of the interval. -/
theorem norm_eval_prod_le {ι : Type*} {a b x : ℝ} (hx : x ∈ Icc a b) {t : ι → ℝ} (s : Finset ι)
    (ht : ∀ i ∈ s, t i ∈ Icc a b) {k : ℕ} (hk : s.card ≤ k) :
    ‖(∏ i ∈ s, (X - C (t i : ℂ))).eval (x : ℂ)‖ ≤ (1 + (b - a)) ^ k := by
  rw [eval_prod, norm_prod]
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith [hx.1.trans hx.2]) hk)
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i hi => ?_
  rw [eval_sub, eval_X, eval_C, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2, (ht i hi).1, (ht i hi).2]

/-- **Polynomial approximation with exact values at nodes.** The function `f` is continuous on
`[a, b]` and affine, with slope `e j`, within `w` of the node `t j`. -/
theorem exists_polynomial_near_linearised {ι : Type*} [Fintype ι] {a b w : ℝ} (hw : 0 < w)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a b)) {t : ι → ℝ} (e : ι → ℂ)
    (hin : ∀ j, Icc (t j - w) (t j + w) ⊆ Icc a b)
    (hsep : ∀ i j, i ≠ j → t i ∉ Icc (t j - w) (t j + w))
    (hlin : ∀ j, ∀ x ∈ Icc (t j - w) (t j + w), f x = f (t j) + ((x - t j : ℝ) : ℂ) * e j) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ q : ℂ[X], ∃ δ > 0,
      (∀ x ∈ Icc a b, ∀ ξ : ℂ, ‖ξ - x‖ ≤ δ → ‖q.eval ξ - f x‖ ≤ ε) ∧
        ∀ j, ∀ x ∈ Icc (t j - w) (t j + w), ∀ ξ : ℂ, ‖ξ - x‖ ≤ δ →
          ‖q.eval ξ - (f (t j) + (ξ - t j) * e j)‖ ≤ ε * ‖ξ - t j‖ := by
  classical
  have hmid : ∀ j, t j ∈ Icc (t j - w) (t j + w) := fun j => ⟨by linarith, by linarith⟩
  have ht : ∀ j, t j ∈ Icc a b := fun j => hin j (hmid j)
  have hinj : InjOn (fun j => (t j : ℂ)) (Finset.univ : Finset ι) := fun i _ j _ hij => by
    by_contra hne
    exact hsep i j hne ((ofReal_inj.1 hij : t i = t j) ▸ hmid j)
  set h := Lagrange.interpolate Finset.univ (fun j => (t j : ℂ)) fun j => f (t j)
  have hh : ∀ j, h.eval (t j : ℂ) = f (t j) := fun j =>
    Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ j)
  set ω : ℂ[X] := ∏ i, (X - C (t i : ℂ)) with hω
  set ω' : ι → ℂ[X] := fun j => ∏ i ∈ Finset.univ.erase j, (X - C (t i : ℂ)) with hω'
  have hsplit : ∀ j, ω = (X - C (t j : ℂ)) * ω' j := fun j =>
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  -- the quotient of the error of the interpolation near a node
  have hH : ∀ j, ∃ H : ℂ[X],
      C (f (t j)) + (X - C (t j : ℂ)) * C (e j) - h = (X - C (t j : ℂ)) * H := fun j =>
    dvd_iff_isRoot.2 (by simp [IsRoot, hh])
  choose H hH using hH
  have hne : ∀ j, ∀ x ∈ Icc (t j - w) (t j + w), (ω' j).eval (x : ℂ) ≠ 0 := fun j x hx => by
    rw [hω', eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    rw [eval_sub, eval_X, eval_C, sub_ne_zero, Ne, ofReal_inj]
    rintro rfl
    exact hsep i j (Finset.mem_erase.1 hi).1 hx
  have hω0 : ∀ x : ℝ, ω.eval (x : ℂ) = 0 ↔ ∃ j, x = t j := fun x => by
    simp [hω, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  -- the function to be approximated
  set g : ℝ → ℂ := fun x => if hx : ∃ j, x = t j then (H hx.choose).eval (x : ℂ) /
    (ω' hx.choose).eval (x : ℂ) else (f x - h.eval (x : ℂ)) / ω.eval (x : ℂ) with hg
  have hloc : ∀ j, ∀ x ∈ Icc (t j - w) (t j + w),
      g x = (H j).eval (x : ℂ) / (ω' j).eval (x : ℂ) := fun j x hx => by
    by_cases hx' : ∃ i, x = t i
    · have hj : hx'.choose = j := by
        by_contra hne'
        exact hsep _ j hne' (hx'.choose_spec ▸ hx)
      simp only [hg, dif_pos hx']
      rw [hj]
    · simp only [hg, dif_neg hx']
      have h1 : (x : ℂ) - t j ≠ 0 := sub_ne_zero.2 fun he => hx' ⟨j, ofReal_inj.1 he⟩
      have h2 := congrArg (eval (x : ℂ)) (hH j)
      simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C] at h2
      rw [hlin j x hx, ofReal_sub, h2, hsplit j, eval_mul, eval_sub, eval_X, eval_C,
        mul_div_mul_left _ _ h1]
  have hgc : ContinuousOn g (Icc a b) := by
    intro x hx
    by_cases hx' : ∃ j, x = t j
    · obtain ⟨j, rfl⟩ := hx'
      have hc : ContinuousAt (fun y : ℝ => (H j).eval (y : ℂ) / (ω' j).eval (y : ℂ)) (t j) :=
        (((H j).continuous.comp continuous_ofReal).continuousAt).div
          (((ω' j).continuous.comp continuous_ofReal).continuousAt) (hne j _ (hmid j))
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [Icc_mem_nhds (show t j - w < t j by linarith)
        (show t j < t j + w by linarith)] with y hy
      exact (hloc j y hy).symm
    · have hc : ContinuousWithinAt (fun y : ℝ => (f y - h.eval (y : ℂ)) / ω.eval (y : ℂ))
          (Icc a b) x :=
        ((hf x hx).sub (h.continuous.comp continuous_ofReal).continuousWithinAt).div
          (ω.continuous.comp continuous_ofReal).continuousWithinAt (mt (hω0 x).1 hx')
      refine hc.congr_of_eventuallyEq ?_ (dif_neg hx')
      have hev : ∀ᶠ y : ℝ in 𝓝 x, ω.eval (y : ℂ) ≠ 0 :=
        (ω.continuous.comp continuous_ofReal).continuousAt.eventually_ne (mt (hω0 x).1 hx')
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with y hy
      exact dif_neg (mt (hω0 y).2 hy)
  set B := (1 + (b - a)) ^ Fintype.card ι
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, 1, one_pos, fun x hx => absurd (hx.1.trans hx.2) (not_le.2 hba),
      fun j => absurd ((ht j).1.trans (ht j).2) (not_le.2 hba)⟩
  have hB : 0 < B := pow_pos (by linarith) _
  obtain ⟨p, hp⟩ := exists_polynomial_near hgc (show 0 < ε / (2 * B) by positivity)
  set q := h + ω * p with hq
  have hreal : ∀ x ∈ Icc a b, ‖q.eval (x : ℂ) - f x‖ ≤ ε / 2 := fun x hx => by
    have e1 : q.eval (x : ℂ) - f x = ω.eval (x : ℂ) * (p.eval (x : ℂ) - g x) := by
      rw [hq, eval_add, eval_mul]
      by_cases hx' : ∃ j, x = t j
      · rw [(hω0 x).2 hx']
        obtain ⟨j, rfl⟩ := hx'
        simp [hh]
      · simp only [hg, dif_neg hx']
        field_simp [mt (hω0 x).1 hx']
        ring
    rw [e1, norm_mul, show ε / 2 = B * (ε / (2 * B)) by field_simp]
    exact mul_le_mul (norm_eval_prod_le hx _ (fun i _ => ht i) le_rfl) (hp x hx) (norm_nonneg _)
      hB.le
  obtain ⟨δ₀, hδ₀, hnear⟩ := exists_pos_norm_sub_le_near_Icc q.continuous a b (half_pos hε)
  have hnode : ∀ j, ∃ δ > 0, ∀ x ∈ Icc (t j - w) (t j + w), ∀ ξ : ℂ, ‖ξ - x‖ ≤ δ →
      ‖q.eval ξ - (f (t j) + (ξ - t j) * e j)‖ ≤ ε * ‖ξ - t j‖ := fun j => by
    obtain ⟨δ, hδ, hδj⟩ := exists_pos_norm_sub_le_near_Icc (ω' j * p - H j).continuous
      (t j - w) (t j + w) (half_pos hε)
    refine ⟨δ, hδ, fun x hx ξ hξ => ?_⟩
    have e2 : q.eval ξ - (f (t j) + (ξ - t j) * e j) = (ξ - t j) * (ω' j * p - H j).eval ξ := by
      have h2 := congrArg (eval ξ) (hH j)
      simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C] at h2 ⊢
      rw [hq, hsplit j]
      simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C]
      linear_combination -h2
    have e3 : ‖(ω' j * p - H j).eval (x : ℂ)‖ ≤ ε / 2 := by
      have : (ω' j * p - H j).eval (x : ℂ) = (ω' j).eval (x : ℂ) * (p.eval (x : ℂ) - g x) := by
        rw [hloc j x hx, eval_sub, eval_mul]
        field_simp [hne j x hx]
      rw [this, norm_mul, show ε / 2 = B * (ε / (2 * B)) by field_simp]
      exact mul_le_mul (norm_eval_prod_le (hin j hx) _ (fun i _ => ht i)
        (Finset.card_le_univ _)) (hp x (hin j hx)) (norm_nonneg _) hB.le
    rw [e2, norm_mul, mul_comm ε]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    linarith [norm_le_norm_add_norm_sub' ((ω' j * p - H j).eval ξ) ((ω' j * p - H j).eval (x : ℂ)),
      hδj x hx ξ hξ]
  choose δ hδ hδn using hnode
  set δ' := Finset.univ.inf' Finset.univ_nonempty (fun o : Option ι => o.elim δ₀ δ) with hδ'
  refine ⟨q, δ', ?_, fun x hx ξ hξ => ?_, fun j x hx ξ hξ => hδn j x hx ξ (hξ.trans ?_)⟩
  · simp only [hδ', gt_iff_lt, Finset.lt_inf'_iff]
    rintro (_ | j) -
    exacts [hδ₀, hδ j]
  · have h1 := hnear x hx ξ (hξ.trans (Finset.inf'_le _ (Finset.mem_univ none)))
    linarith [norm_sub_le_norm_sub_add_norm_sub (q.eval ξ) (q.eval (x : ℂ)) (f x), hreal x hx]
  · exact Finset.inf'_le _ (Finset.mem_univ (some j))

end Complex
