/-
Smooth weights of small slope for the two ends of a glued equation.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SectionTransfer

/-!
# Smooth weights at the ends

The exponents of a small rate at one end and the rate zero at the other are the weights of a glued
equation: each vanishes on a ray, grows linearly on the other and has slopes which are bounded by
the rate times one constant and move slowly.  As they are smooth, they also weigh the equations of
all orders.

## Main results

* `FarTopology.InstantonClosed.exists_weightExponent_end_bounds`: the weights.
* `FarTopology.InstantonClosed.exists_weightExponent_glue_bounds`: their sum along a neck.
-/

open Set Filter Topology
open FarTopology.InstantonClosed.Cylinder
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

/-- An exponent scales with its rates. -/
theorem weightExponent_smul (c a b t : ℝ) :
    weightExponent (c * a) (c * b) t = c * weightExponent a b t := by
  simp only [weightExponent]
  ring

/-- The exponent of the rate `1` after zero. -/
theorem weightExponent_zero_one (t : ℝ) :
    weightExponent 0 1 t = t * Real.smoothTransition t := by
  simp [weightExponent]

/-- The exponent of the rate `-1` before zero mirrors it. -/
theorem weightExponent_neg_one_zero (t : ℝ) :
    weightExponent (-1) 0 t = weightExponent 0 1 (-t) := by
  simp [weightExponent]

/-- The exponent of the rate `1` after zero lies between the positive part less `1` and zero on the
early ray. -/
theorem weightExponent_zero_one_bounds (t : ℝ) :
    0 ≤ weightExponent 0 1 t ∧ t - 1 ≤ weightExponent 0 1 t ∧
      (t ≤ 0 → weightExponent 0 1 t = 0) := by
  rw [weightExponent_zero_one]
  rcases le_total t 0 with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos ht]
    exact ⟨by simp, by linarith, fun _ => by simp⟩
  · refine ⟨mul_nonneg ht (Real.smoothTransition.nonneg t), ?_, fun h => ?_⟩
    · rcases le_total 1 t with h1 | h1
      · rw [Real.smoothTransition.one_of_one_le h1]
        linarith
      · linarith [mul_nonneg ht (Real.smoothTransition.nonneg t)]
    · simp [le_antisymm h ht]

/-- **The weights of the two ends.**  With one constant `D`, for each rate `δ` the exponents of
`-δ` early and of `δ` late are not negative, are at least linear there, vanish on the other ray,
and their slopes are at most `D * δ` and move at most at that speed. -/
theorem exists_weightExponent_end_bounds :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ, 0 ≤ δ → ∀ s,
      (HasDerivAt (weightExponent (-δ) 0) (deriv (weightExponent (-δ) 0) s) s ∧
        0 ≤ weightExponent (-δ) 0 s ∧ -δ * s - δ ≤ weightExponent (-δ) 0 s ∧
        |deriv (weightExponent (-δ) 0) s| ≤ D * δ ∧
        (0 < s → weightExponent (-δ) 0 s = 0 ∧ deriv (weightExponent (-δ) 0) s = 0)) ∧
      (HasDerivAt (weightExponent 0 δ) (deriv (weightExponent 0 δ) s) s ∧
        0 ≤ weightExponent 0 δ s ∧ δ * s - δ ≤ weightExponent 0 δ s ∧
        |deriv (weightExponent 0 δ) s| ≤ D * δ ∧
        (s < 0 → weightExponent 0 δ s = 0 ∧ deriv (weightExponent 0 δ) s = 0)) ∧
      ∀ t, |deriv (weightExponent 0 δ) s - deriv (weightExponent 0 δ) t| ≤ D * δ * |s - t| := by
  obtain ⟨⟨C, hC⟩, g, hg, -, C', hC'⟩ := isBddSmooth_deriv_weightExponent 0 1 1
  obtain ⟨-, C₀, hC₀⟩ := isBddSmooth_deriv_weightExponent (-1) 0 0
  refine ⟨|C| + |C'| + |C₀|, by positivity, fun δ hδ s => ?_⟩
  have hφ : ∀ a b t, HasDerivAt (weightExponent a b) (deriv (weightExponent a b) t) t :=
    fun a b t => ((contDiff_weightExponent a b).differentiable (by simp) t).hasDerivAt
  have e₀ : weightExponent (-δ) 0 = fun t => δ * weightExponent (-1) 0 t := funext fun t => by
    rw [← weightExponent_smul, mul_neg_one, mul_zero]
  have e₁ : weightExponent 0 δ = fun t => δ * weightExponent 0 1 t := funext fun t => by
    rw [← weightExponent_smul, mul_one, mul_zero]
  have d₀ : ∀ t, deriv (weightExponent (-δ) 0) t = δ * deriv (weightExponent (-1) 0) t :=
    fun t => by rw [e₀, deriv_const_mul_field]
  have d₁ : ∀ t, deriv (weightExponent 0 δ) t = δ * deriv (weightExponent 0 1) t := fun t => by
    rw [e₁, deriv_const_mul_field]
  obtain ⟨h0, h1, -⟩ := weightExponent_zero_one_bounds s
  obtain ⟨h0', h1', -⟩ := weightExponent_zero_one_bounds (-s)
  have hmul : ∀ {x c : ℝ}, |x| ≤ c → c ≤ |C| + |C'| + |C₀| →
      |δ * x| ≤ (|C| + |C'| + |C₀|) * δ := fun hx hc => by
    rw [abs_mul, abs_of_nonneg hδ, mul_comm _ δ]
    exact mul_le_mul_of_nonneg_left (hx.trans hc) hδ
  refine ⟨⟨hφ _ _ _, ?_, ?_, ?_, fun hs => ?_⟩, ⟨hφ _ _ _, ?_, ?_, ?_, fun hs => ?_⟩, fun t => ?_⟩
  · simp only [e₀, weightExponent_neg_one_zero]
    exact mul_nonneg hδ h0'
  · simp only [e₀, weightExponent_neg_one_zero]
    nlinarith
  · rw [d₀]
    exact hmul ((hC₀ s).trans (le_abs_self C₀)) (by linarith [abs_nonneg C, abs_nonneg C'])
  · have hz : ∀ u, 0 < u → weightExponent (-δ) 0 u = 0 := fun u hu => by
      rw [e₀]
      simp only [weightExponent_neg_one_zero]
      rw [(weightExponent_zero_one_bounds (-u)).2.2 (by linarith), mul_zero]
    refine ⟨hz s hs, ?_⟩
    rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ((eventually_gt_nhds hs).mono hz),
      deriv_const]
  · simp only [e₁]
    exact mul_nonneg hδ h0
  · simp only [e₁]
    nlinarith
  · rw [d₁]
    exact hmul ((hC s).trans (le_abs_self C)) (by linarith [abs_nonneg C', abs_nonneg C₀])
  · have hz : ∀ u, u < 0 → weightExponent 0 δ u = 0 := fun u hu => by
      rw [e₁]
      simp only [(weightExponent_zero_one_bounds u).2.2 hu.le, mul_zero]
    refine ⟨hz s hs, ?_⟩
    rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ((eventually_lt_nhds hs).mono hz),
      deriv_const]
  · have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := |C'|)
      (fun x _ => (hg x).hasDerivWithinAt) (fun x _ => (hC' x).trans (le_abs_self C'))
      (mem_univ t) (mem_univ s)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    rw [d₁, d₁, ← mul_sub, abs_mul, abs_of_nonneg hδ, mul_comm _ δ, mul_assoc δ]
    refine mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))) hδ
    linarith [abs_nonneg C, abs_nonneg C₀]

/-- **The weight of a neck.**  The sum of the weight of the early end and that of the late end
moved by `h` grows linearly at both ends and has a slope bounded smooth in every order. -/
theorem exists_weightExponent_glue_bounds {δ : ℝ} (hδ : 0 ≤ δ) (h : ℝ) :
    ∃ c : ℝ, ∀ j t,
      HasDerivAt (fun s => weightExponent (-δ) 0 s + weightExponent 0 δ (s - h))
        (deriv (weightExponent (-δ) 0) t + deriv (weightExponent 0 δ) (t - h)) t ∧
      IsBddSmooth j (fun s => deriv (weightExponent (-δ) 0) s +
        deriv (weightExponent 0 δ) (s - h)) ∧
      δ * |t| - c ≤ weightExponent (-δ) 0 t + weightExponent 0 δ (t - h) := by
  obtain ⟨D, -, hb⟩ := exists_weightExponent_end_bounds
  refine ⟨δ + δ * |h|, fun j t => ⟨(hb δ hδ t).1.1.add
    ((hb δ hδ (t - h)).2.1.1.comp_sub_const t h), (isBddSmooth_deriv_weightExponent _ _ j).add ?_,
    ?_⟩⟩
  · exact (isBddSmooth_deriv_weightExponent 0 δ j).comp_sub_const h
  · obtain ⟨-, h0, h1, -⟩ := (hb δ hδ t).1
    obtain ⟨-, h0', h1', -⟩ := (hb δ hδ (t - h)).2.1
    rcases abs_choice t with ht | ht <;> rw [ht]
    · nlinarith [mul_le_mul_of_nonneg_left (le_abs_self h) hδ]
    · nlinarith [mul_nonneg hδ (abs_nonneg h)]

end FarTopology.InstantonClosed

end
