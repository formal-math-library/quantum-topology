/-
Smooth functions of two variables that are even in the second one.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.Seeley.HalfSpace

/-!
# Even functions are functions of the square

A smooth function of two variables that is even in the second one is a smooth function of the first
variable and of the square of the second.  This is Whitney's theorem on even functions, with a
parameter.

## Main results

* `Checks.BrokenSurface.exists_eq_add_mul`: division by the second variable.
* `Checks.BrokenSurface.exists_eq_comp_sq`: Whitney's theorem.
* `Checks.BrokenSurface.exists_eq_comp_sq_add_mul`: every smooth function of two variables is
  `a (s, t²) + t b (s, t²)` with smooth functions `a` and `b`.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Checks.BrokenSurface

/-- The partial derivative of a smooth function in the direction `v` is smooth. -/
theorem contDiff_fderiv_apply {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ fun q => fderiv ℝ f q v :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- The derivative of a smooth function along the second variable. -/
theorem hasDerivAt_snd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    HasDerivAt (fun t => f (s, t)) (fderiv ℝ f (s, t) (0, 1)) t :=
  (hf.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

/-- A smooth function of two variables is its value at `t = 0` plus `t` times a smooth function. -/
theorem exists_eq_add_mul {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ s t, f (s, t) = f (s, 0) + t * g (s, t) := by
  have hd := contDiff_fderiv_apply hf (0, 1)
  refine ⟨fun q => ∫ x in (0 : ℝ)..1, fderiv ℝ f (q.1, x * q.2) (0, 1),
    contDiff_intervalIntegral_of_contDiff
      (ψ := fun (q : ℝ × ℝ) x => fderiv ℝ f (q.1, x * q.2) (0, 1))
      (hd.comp (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd))), fun s t => ?_⟩
  have hder : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => f (s, x * t))
      (t * fderiv ℝ f (s, x * t) (0, 1)) x := fun x _ => by
    have := (hasDerivAt_snd hf s (x * t)).comp x ((hasDerivAt_id x).mul_const t)
    simpa [Function.comp_def, mul_comm] using this
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (Continuous.intervalIntegrable (continuous_const.mul (hd.continuous.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const)))) 0 1)
  rw [intervalIntegral.integral_const_mul] at hint
  simp only [one_mul, zero_mul] at hint
  linarith

/-- The derivative of an even function is `t` times a smooth even function. -/
theorem exists_fderiv_eq_mul {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ s t, f (s, -t) = f (s, t)) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ s t, g (s, -t) = g (s, t)) ∧
      ∀ s t, fderiv ℝ f (s, t) (0, 1) = t * g (s, t) := by
  have hodd : ∀ s t, fderiv ℝ f (s, -t) (0, 1) = -fderiv ℝ f (s, t) (0, 1) := fun s t => by
    have h1 := (hasDerivAt_snd hf s (-t)).comp t (hasDerivAt_neg t)
    have h2 : ((fun t => f (s, t)) ∘ fun t => -t) = fun t => f (s, t) := funext fun t => he s t
    rw [h2] at h1
    have := h1.unique (hasDerivAt_snd hf s t)
    linarith
  have h0 : ∀ s, fderiv ℝ f (s, 0) (0, 1) = 0 := fun s => by
    have := hodd s 0
    rw [neg_zero] at this
    linarith
  obtain ⟨g, hg, hfg⟩ := exists_eq_add_mul (contDiff_fderiv_apply hf (0, 1))
  have hfg' : ∀ s t, fderiv ℝ f (s, t) (0, 1) = t * g (s, t) := fun s t => by
    rw [hfg s t, h0, zero_add]
  refine ⟨g, hg, fun s t => ?_, hfg'⟩
  rcases eq_or_ne t 0 with rfl | ht
  · rw [neg_zero]
  · have := hodd s t
    rw [hfg', hfg'] at this
    exact mul_left_cancel₀ ht (by linarith)

/-- The function `(s, y) ↦ f (s, √y)`, for an even function `f`, is smooth up to `y = 0`. -/
theorem contDiffOn_comp_sqrt (n : ℕ) : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f →
    (∀ s t, f (s, -t) = f (s, t)) →
    ContDiffOn ℝ n (fun q : ℝ × ℝ => f (q.1, √q.2)) (univ ×ˢ Ici 0) := by
  have hcont : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → Continuous fun q : ℝ × ℝ => f (q.1, √q.2) :=
    fun hf => hf.continuous.comp (continuous_fst.prodMk continuous_snd.sqrt)
  induction n with
  | zero =>
    intro f hf _
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (hcont hf).continuousOn
  | succ n ih =>
    intro f hf he
    obtain ⟨g, hg, hge, hfg⟩ := exists_fderiv_eq_mul hf he
    have hfs := contDiff_fderiv_apply hf (1, 0)
    have hfse : ∀ s t, fderiv ℝ f (s, -t) (1, 0) = fderiv ℝ f (s, t) (1, 0) := fun s t => by
      have h1 : ∀ t, HasDerivAt (fun s => f (s, t)) (fderiv ℝ f (s, t) (1, 0)) s := fun t =>
        (hf.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
      have h2 := h1 (-t)
      simp only [he] at h2
      exact h2.unique (h1 t)
    set D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun q =>
      fderiv ℝ f (q.1, √q.2) (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (g (q.1, √q.2) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ with hD
    have hDc : Continuous D := ((hcont hfs).smul continuous_const).add
      (((hcont hg).div_const 2).smul continuous_const)
    have hin : ∀ q ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
        HasFDerivAt (fun q : ℝ × ℝ => f (q.1, √q.2)) (D q) q := by
      rintro ⟨s, y⟩ ⟨-, hy⟩
      have hy' : 0 < √y := Real.sqrt_pos.2 hy
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, √q.2) : ℝ × ℝ))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((1 / (2 * √y)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, y) :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sqrt (show (s, y).2 ≠ 0 from ne_of_gt hy))
      refine ((hf.differentiable (by simp) (s, √y)).hasFDerivAt.comp (s, y) h1).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      have e1 : ((v.1, 1 / (2 * √y) * v.2) : ℝ × ℝ) =
          v.1 • (1, 0) + (1 / (2 * √y) * v.2) • (0, 1) := by simp
      show fderiv ℝ f (s, √y) (v.1, 1 / (2 * √y) * v.2) = _
      rw [e1, map_add, map_smul, map_smul, hfg]
      simp only [hD, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp
    have hcl : closure ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) = univ ×ˢ Ici 0 := by
      rw [closure_prod_eq, closure_univ, closure_Ioi]
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0))]
    refine ⟨fun h => absurd h (by simp), D, ?_, fun q _ => ?_⟩
    · exact ((ih hfs hfse).smul contDiffOn_const).add
        (((ih hg hge).div_const 2).smul contDiffOn_const)
    · rw [← hcl]
      refine hasFDerivWithinAt_closure_of_tendsto_fderiv
        (fun y hy => (hin y hy).differentiableAt.differentiableWithinAt)
        (convex_univ.prod (convex_Ioi 0)) (isOpen_univ.prod isOpen_Ioi)
        (fun y _ => (hcont hf).continuousWithinAt) ?_
      have hDq : ContinuousWithinAt D ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) q := hDc.continuousWithinAt
      refine hDq.tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hin y hy).fderiv.symm

/-- **Whitney's theorem on even functions**, with a parameter: a smooth function that is even in
the second variable is a smooth function of the first variable and the square of the second. -/
theorem exists_eq_comp_sq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ s t, f (s, -t) = f (s, t)) :
    ∃ a : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a ∧ ∀ s t, f (s, t) = a (s, t ^ 2) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f (q.1, √(-q.2))) (univ ×ˢ Iic 0) :=
    (contDiffOn_infty.2 fun n => contDiffOn_comp_sqrt n hf he).comp
      (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn
      fun q hq => ⟨mem_univ _, show 0 ≤ -q.2 from neg_nonneg.2 hq.2⟩
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace convex_univ
    (by simp) isClosed_univ h1
  rw [univ_prod_univ, contDiffOn_univ] at hg
  refine ⟨fun q => g (q.1, -q.2), hg.comp (contDiff_fst.prodMk contDiff_snd.neg), fun s t => ?_⟩
  show f (s, t) = g (s, -t ^ 2)
  rw [hgf s (mem_univ _) _ (neg_nonpos.2 (sq_nonneg t)), neg_neg, Real.sqrt_sq_eq_abs]
  rcases abs_choice t with h | h <;> rw [h]
  exact (he s t).symm

/-- Every smooth function of two variables is `a (s, t²) + t b (s, t²)` with smooth `a` and `b`. -/
theorem exists_eq_comp_sq_add_mul {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ a b : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      ∀ s t, f (s, t) = a (s, t ^ 2) + t * b (s, t ^ 2) := by
  have hf' : ContDiff ℝ ∞ fun q : ℝ × ℝ => f (q.1, -q.2) :=
    hf.comp (contDiff_fst.prodMk contDiff_snd.neg)
  obtain ⟨a, ha, hea⟩ := exists_eq_comp_sq ((hf.add hf').div_const 2)
    (fun s t => by simp only [neg_neg]; ring)
  obtain ⟨g, hg, hfg⟩ := exists_eq_add_mul ((hf.sub hf').div_const 2)
  have hfg' : ∀ s t, (f (s, t) - f (s, -t)) / 2 = t * g (s, t) := fun s t => by
    have := hfg s t
    simp only [neg_zero, sub_self, zero_div, zero_add] at this
    exact this
  obtain ⟨b, hb, hgb⟩ := exists_eq_comp_sq hg fun s t => by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [neg_zero]
    · have h1 := hfg' s (-t)
      have h2 := hfg' s t
      rw [neg_neg] at h1
      exact mul_left_cancel₀ ht (by linarith)
  refine ⟨a, b, ha, hb, fun s t => ?_⟩
  have h1 := hea s t
  have h2 := hfg' s t
  rw [hgb] at h2
  simp only at h1
  linarith

end Checks.BrokenSurface
