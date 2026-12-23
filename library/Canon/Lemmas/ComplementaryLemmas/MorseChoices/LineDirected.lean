/-
Directed pairs on the line.
-/
import Canon.Geometry.Manifold.MorseTheory.Choices
import Canon.Lemmas.ComplementaryLemmas.MorseChoices.LineFlow

/-!
# Directed pairs on the line

On the line the gradient of a function has the sign of its derivative for every metric. So the
boundary conditions of a directed pair do not depend on the metric. We show that a function whose
only critical point is a nondegenerate one at `0` is part of a directed pair if it satisfies the
boundary conditions.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Line

/-- The differential of a function on the line is multiplication by its derivative. -/
theorem mfderiv_eq_mul (F : ℝ → ℝ) (x a : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x a = deriv F x * a :=
  (congrArg (fun L : ℝ →L[ℝ] ℝ => L a) mfderiv_eq_fderiv).trans
    ((fderiv_eq_smul_deriv a).trans (mul_comm a _))

/-- The critical points of a function on the line are the zeros of its derivative. -/
theorem mfderiv_eq_zero_iff {F : ℝ → ℝ} {x : ℝ} :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x = 0 ↔ deriv F x = 0 := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x = 0 ↔ fderiv ℝ F x = 0 :=
    ⟨fun h => mfderiv_eq_fderiv.symm.trans h, fun h => mfderiv_eq_fderiv.trans h⟩
  rw [h, ← toSpanSingleton_deriv]
  exact ⟨fun h => by simpa using congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h, fun h => by simp [h]⟩

/-- A Riemannian metric on the line is `ρ dx²` for a positive function `ρ`. -/
theorem exists_inner_eq
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) :
    ∃ ρ : ℝ → ℝ, (∀ x, 0 < ρ x) ∧ ∀ x a b : ℝ, g.inner x a b = ρ x * (a * b) := by
  let L (x : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := g.inner x
  refine ⟨fun x => L x 1 1, fun x => g.pos x (1 : ℝ) (one_ne_zero (α := ℝ)), fun x a b => ?_⟩
  have h4 : L x a = a • L x 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have h5 : L x 1 b = b • L x 1 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  show L x a b = _
  rw [h4, smul_apply, h5, smul_eq_mul, smul_eq_mul]
  ring

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x}
  {F h₀ h₁ : ℝ → ℝ}

/-- On the line the boundary conditions of a directed pair do not depend on the metric. -/
theorem hasDirectedGradient_iff : HasDirectedGradient 𝓘(ℝ, ℝ) h₀ h₁ F g ↔
    (∀ x, 0 ≤ h₁ x → h₀ x = 0 → 0 < deriv h₀ x * deriv F x) ∧
      ∀ x, 0 ≤ h₀ x → h₁ x = 0 → deriv h₁ x * deriv F x < 0 := by
  obtain ⟨ρ, hρ, hg⟩ := exists_inner_eq g
  have key {v : ℝ → ℝ} (hv : ∀ x, ρ x * v x = deriv F x) {h : ℝ → ℝ} (x : ℝ) :
      deriv h x * deriv F x = ρ x * (deriv h x * v x) := by
    rw [← hv]
    ring
  constructor
  · rintro ⟨(v : ℝ → ℝ), hv, h0, h1⟩
    have hF (x : ℝ) : ρ x * v x = deriv F x := by
      simpa using (hg x (v x) 1).symm.trans ((hv x (1 : ℝ)).trans (mfderiv_eq_mul F x 1))
    refine ⟨fun x hx hx0 => ?_, fun x hx hx0 => ?_⟩
    · rw [key hF]
      exact mul_pos (hρ x) (lt_of_lt_of_eq (α := ℝ) (h0 x hx hx0) (mfderiv_eq_mul h₀ x (v x)))
    · rw [key hF]
      exact mul_neg_of_pos_of_neg (hρ x)
        (lt_of_eq_of_lt (α := ℝ) (mfderiv_eq_mul h₁ x (v x)).symm (h1 x hx hx0))
  · rintro ⟨h0, h1⟩
    have hF (x a : ℝ) : ρ x * (deriv F x / ρ x * a) = deriv F x * a := by
      rw [← mul_assoc, mul_div_cancel₀ _ (hρ x).ne']
    refine ⟨fun x => (deriv F x / ρ x : ℝ), fun x a => (hg x _ a).trans ((hF x a).trans
      (mfderiv_eq_mul F x a).symm), fun x hx hx0 => ?_, fun x hx hx0 => ?_⟩
    · refine lt_of_lt_of_eq (α := ℝ) ?_ (mfderiv_eq_mul h₀ x (deriv F x / ρ x)).symm
      rw [← mul_div_assoc]
      exact div_pos (h0 x hx hx0) (hρ x)
    · refine lt_of_eq_of_lt (α := ℝ) (mfderiv_eq_mul h₁ x (deriv F x / ρ x)) ?_
      rw [← mul_div_assoc]
      exact div_neg_of_neg_of_pos (h1 x hx hx0) (hρ x)

/-- If `F` agrees with a differentiable function `h` outside `(-1, 1)`, its derivative there is
`h'`, or `0` where `F` is not differentiable. -/
theorem deriv_eq_or_eq_zero {h h' : ℝ → ℝ} (hh : ∀ x, HasDerivAt h (h' x) x)
    (hFh : ∀ x ∉ Ioo (-1 : ℝ) 1, F x = h x) {x : ℝ} (hx : x ∉ Ioo (-1) 1) :
    deriv F x = h' x ∨ deriv F x = 0 := by
  by_cases hd : DifferentiableAt ℝ F x
  · left
    rcases le_or_gt x (-1) with h1 | h1
    · exact (uniqueDiffWithinAt_Iic x).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
        ((hh x).hasDerivWithinAt.congr_of_mem (fun y hy => hFh y fun h2 => by
          linarith [mem_Iic.1 hy, h2.1]) self_mem_Iic)
    · exact (uniqueDiffWithinAt_Ici x).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
        ((hh x).hasDerivWithinAt.congr_of_mem (fun y hy => hFh y fun h2 => hx
          ⟨h1, (mem_Ici.1 hy).trans_lt h2.2⟩) self_mem_Ici)
  · exact Or.inr (deriv_zero_of_not_differentiableAt hd)

/-- A function with `F' = σ x k(x)` on `(-1, 1)`, where `σ = ±1` and `k` is positive, is part of a
directed pair on a region in `(-1, 1)` if it satisfies the boundary conditions, and if outside
`(-1, 1)` its gradient does not point towards `0` for `σ = 1`, or away from `0` for `σ = -1`. -/
theorem exists_isDirectedPair {k : ℝ → ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hk : ContDiffOn ℝ ∞ k (Ioo (-1) 1)) (hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < k x)
    (hF : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (σ * (x * k x)) x)
    (hF' : ∀ x ∉ Ioo (-1 : ℝ) 1, 0 ≤ σ * (deriv F x * x))
    (hW : ∀ x, 0 ≤ h₀ x → 0 ≤ h₁ x → x ∈ Ioo (-1) 1)
    (h0 : ∀ x, 0 ≤ h₁ x → h₀ x = 0 → 0 < deriv h₀ x * deriv F x)
    (h1 : ∀ x, 0 ≤ h₀ x → h₁ x = 0 → deriv h₁ x * deriv F x < 0) :
    ∃ g, IsDirectedPair 𝓘(ℝ, ℝ) h₀ h₁ F g := by
  obtain ⟨ρ, hρ, hρ0, hρk⟩ := exists_pos_eventuallyEq one_pos hk hpos
  obtain ⟨(v : ℝ → ℝ), hv, hb⟩ := hasDirectedGradient_iff (g := metric ρ hρ hρ0).2 ⟨h0, h1⟩
  refine ⟨metric ρ hρ hρ0, fun x hx hx' => ?_, v, hv, ?_, hb⟩
  · exact contMDiffAt_iff_contDiffAt.2 ((contDiffOn_of_hasDerivAt hk hF).contDiffAt
      (isOpen_Ioo.mem_nhds (hW x hx hx')))
  · have hvF (x : ℝ) : ρ x * v x = deriv F x := by
      simpa using (metric_inner ρ hρ hρ0 x (v x) 1).symm.trans
        ((hv x (1 : ℝ)).trans (mfderiv_eq_mul F x 1))
    have h3 {x : ℝ} (hx : x ∈ Ioo (-(1 / 3) : ℝ) (1 / 3)) : x ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine isMorseSmaleOn (r := 1 / 3) (by norm_num) hσ
      ((hk.contDiffAt (Ioo_mem_nhds (by norm_num) one_pos)).differentiableAt (by simp))
      (hpos 0 ⟨by norm_num, one_pos⟩).ne' (fun x hx => hF x (h3 hx)) (fun x hx => ?_) (fun x => ?_)
      fun p hp hc => eq_zero_of_mfderiv_eq_zero hσ hpos hF (hW p hp.1 hp.2) hc
    · have h := hvF x
      rw [(hF x (h3 hx)).deriv, ← hρk x hx] at h
      exact mul_left_cancel₀ (hρ0 x).ne' (h.trans (by ring))
    · have h : 0 ≤ σ * (deriv F x * x) := by
        by_cases hx : x ∈ Ioo (-1) 1
        · rw [(hF x hx).deriv]
          have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
          calc (0 : ℝ) ≤ σ * σ * (k x * (x * x)) :=
                hσ2 ▸ (one_mul (k x * (x * x))).symm ▸
                  mul_nonneg (hpos x hx).le (mul_self_nonneg x)
            _ = _ := by ring
        · exact hF' x hx
      rw [← hvF] at h
      exact nonneg_of_mul_nonneg_right (h.trans_eq (by ring)) (hρ0 x)

/-- The critical points of a directed pair on the line are nondegenerate. -/
theorem deriv_deriv_ne_zero (h : IsDirectedPair 𝓘(ℝ, ℝ) h₀ h₁ F g) {x : ℝ} (hx₀ : 0 ≤ h₀ x)
    (hx₁ : 0 ≤ h₁ x) (hF : deriv F x = 0) : deriv (deriv F) x ≠ 0 := by
  intro h0
  obtain ⟨hs, v, -, hMS, -⟩ := h
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((contMDiffAt_iff_contDiffAt.1 (hs x hx₀ hx₁)).fderiv_right (m := 1)
      (by norm_cast)).differentiableAt one_ne_zero
  refine one_ne_zero (α := ℝ) (hMS.1 x ⟨hx₀, hx₁⟩ (mfderiv_eq_zero_iff.2 hF)
    (ContinuousLinearMap.ext fun w => ?_))
  exact (secondDerivInChart_apply hd 1 w).trans
    ((by rw [h0, zero_mul, zero_mul] : _ = _).trans (secondDerivInChart_apply hd 0 w).symm)

end ComplementaryLemmas.Line
