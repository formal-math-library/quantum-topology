/-
Exponential decay of a function with bounded derivatives passes to all its derivatives.
-/
import Canon.FloerAnalysis.DiskRegularity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Decay of all derivatives on a half strip

If a smooth function on the half strip `[0, 1] × [R, ∞)` has all its derivatives bounded up to
the edges and itself decays at an exponential rate `δ`, then all the derivatives decay at the
one rate `δ / 2`.  The proof is Landau's inequality on segments inside the half strip: applied to
the function and to its derivative it improves a rate `θ δ` of the derivative to
`(1 + θ²) δ / 2`, and these rates tend to `δ`.

## Main results

* `FloerAnalysis.norm_apply_le_of_lipschitz_fderivWithin`: Landau's inequality along a segment of
  a convex set.
* `FloerAnalysis.exists_iteratedFDerivWithin_exp_decay`: the decay of all derivatives.
* `FloerAnalysis.iteratedFDerivWithin_halfStrip`: derivatives within the strip and within the
  half strip agree.
-/

open Set
open scoped ContDiff

namespace FloerAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The half strip is convex. -/
theorem convex_halfStrip (R : ℝ) : Convex ℝ (halfStrip R) :=
  (convex_Icc 0 1).prod (convex_Ici R)

/-- Derivatives within the half strip are unique. -/
theorem uniqueDiffOn_halfStrip (R : ℝ) : UniqueDiffOn ℝ (halfStrip R) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) (uniqueDiffOn_Ici R)

/-- Near a point of the half strip the half strip is the whole strip, so the derivatives of all
orders within the two sets agree there. -/
theorem iteratedFDerivWithin_halfStrip (f : ℝ × ℝ → F) (n : ℕ) {R : ℝ} {p : ℝ × ℝ}
    (hp : R < p.2) :
    iteratedFDerivWithin ℝ n f (halfStrip R) p =
      iteratedFDerivWithin ℝ n f (Icc 0 1 ×ˢ univ) p := by
  have h : halfStrip R ∩ {q | R < q.2} =
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∩ {q | R < q.2} := by
    ext q; simp only [halfStrip, mem_inter_iff, mem_prod, mem_Icc, mem_Ici, mem_univ, mem_ofPred_eq]
    constructor <;> rintro ⟨h₁, h₂⟩
    · exact ⟨⟨h₁.1, trivial⟩, h₂⟩
    · exact ⟨⟨h₁.1, h₂.le⟩, h₂⟩
  have ho : IsOpen {q : ℝ × ℝ | R < q.2} := isOpen_lt continuous_const continuous_snd
  rw [← iteratedFDerivWithin_inter_open ho hp, h, iteratedFDerivWithin_inter_open ho hp]

/-- Landau's inequality: on a segment from `x` to `y` of a convex set, on which the derivative
moves by at most `L`, the derivative at `x` in the direction `y - x` is controlled by the values
of the function at the two ends. -/
theorem norm_apply_le_of_lipschitz_fderivWithin {f : E → F} {s : Set E} (hs : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) {L : ℝ}
    (hL : ∀ z ∈ segment ℝ x y, ‖fderivWithin ℝ f s z - fderivWithin ℝ f s x‖ ≤ L) :
    ‖fderivWithin ℝ f s x (y - x)‖ ≤ ‖f y‖ + ‖f x‖ + L * ‖y - x‖ := by
  have hsub : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => ((hf z (hsub hz)).hasFDerivWithinAt).mono hsub) hL
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  calc ‖fderivWithin ℝ f s x (y - x)‖
      = ‖(f y - f x) - (f y - f x - fderivWithin ℝ f s x (y - x))‖ := by congr 1; abel
    _ ≤ ‖f y - f x‖ + L * ‖y - x‖ := (norm_sub_le _ _).trans (by linarith)
    _ ≤ ‖f y‖ + ‖f x‖ + L * ‖y - x‖ := by linarith [norm_sub_le (f y) (f x)]

/-- On a half strip, if a function decays at the rate `δ` and its second derivative at the rate
`b ≤ δ`, then its first derivative decays at the rate `(δ + b) / 2`. -/
theorem norm_fderivWithin_le_exp {f : ℝ × ℝ → F} {R δ b C C₂ : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hbδ : b ≤ δ) (hf : DifferentiableOn ℝ f (halfStrip R))
    (hf₂ : DifferentiableOn ℝ (fderivWithin ℝ f (halfStrip R)) (halfStrip R))
    (h₂ : ∀ p ∈ halfStrip R,
      ‖fderivWithin ℝ (fderivWithin ℝ f (halfStrip R)) (halfStrip R) p‖ ≤
        C₂ * Real.exp (-b * (p.2 - R)))
    (h₀ : ∀ p ∈ halfStrip R, ‖f p‖ ≤ C * Real.exp (-δ * (p.2 - R))) {p : ℝ × ℝ}
    (hp : p ∈ halfStrip R) :
    ‖fderivWithin ℝ f (halfStrip R) p‖ ≤
      (8 * C + C₂) * Real.exp (-((δ + b) / 2) * (p.2 - R)) := by
  set S := halfStrip R
  set x := p.2 - R with hx
  set e := Real.exp (-((δ - b) / 2) * x) with he'
  set w := Real.exp (-((δ + b) / 2) * x) with hw'
  have ht : R ≤ p.2 := hp.2
  have he : 0 < e := Real.exp_pos _
  have hw : 0 < w := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h0e : Real.exp (-δ * x) = e * w := by rw [← Real.exp_add]; congr 1; ring
  have h2e : Real.exp (-b * x) * e = w := by rw [← Real.exp_add]; congr 1; ring
  have hC₂ : 0 ≤ C₂ :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg (fderivWithin ℝ (fderivWithin ℝ f S) S p)).trans (h₂ p hp))
  have key : ∀ v : ℝ × ℝ, ‖v‖ = e / 2 → p + v ∈ S → 0 ≤ v.2 →
      ‖fderivWithin ℝ f S p v‖ ≤ e / 2 * ((4 * C + C₂ / 2) * w) := by
    intro v hv hmem hle
    have hconv := convex_halfStrip R
    have hseg : ∀ z ∈ segment ℝ p (p + v),
        ‖fderivWithin ℝ f S z - fderivWithin ℝ f S p‖ ≤
          C₂ * Real.exp (-b * x) * (e / 2) := by
      have hmem2 : ∀ z ∈ segment ℝ p (p + v), ∃ a ∈ Icc (0 : ℝ) 1, z = p + a • v := by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := (segment_eq_image' ℝ p (p + v)) ▸ hz
        exact ⟨a, ha, by simp⟩
      intro z hz
      have hsub := hconv.segment_subset hp hmem
      have hseg₂ : ∀ q ∈ segment ℝ p (p + v),
          ‖fderivWithin ℝ (fderivWithin ℝ f S) S q‖ ≤ C₂ * Real.exp (-b * x) := by
        intro q hq
        refine (h₂ q (hsub hq)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂)
        obtain ⟨a, ha, rfl⟩ := hmem2 q hq
        have : 0 ≤ b * (a * v.2) := mul_nonneg hb (mul_nonneg ha.1 hle)
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hx]
        linarith
      refine ((convex_segment p (p + v)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun q hq => (hf₂ q (hsub hq)).hasFDerivWithinAt.mono hsub) hseg₂
        (left_mem_segment ℝ p (p + v)) hz).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      obtain ⟨a, ha, rfl⟩ := hmem2 z hz
      rw [add_sub_cancel_left, norm_smul, hv, Real.norm_of_nonneg ha.1]
      nlinarith [ha.2]
    have h := norm_apply_le_of_lipschitz_fderivWithin hconv hf hp hmem hseg
    rw [add_sub_cancel_left, hv] at h
    have h1 : ‖f p‖ ≤ C * (e * w) := h0e ▸ h₀ p hp
    have h2 : ‖f (p + v)‖ ≤ C * (e * w) := by
      refine (h₀ _ hmem).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [← h0e]
      refine Real.exp_le_exp.2 ?_
      simp only [Prod.snd_add, hx]
      nlinarith
    have h3 : C₂ * Real.exp (-b * x) * (e / 2) * (e / 2) = C₂ * w * (e / 4) := by
      rw [← h2e]; ring
    nlinarith
  have hsnd : ‖fderivWithin ℝ f S p ((0 : ℝ), (1 : ℝ))‖ ≤ (4 * C + C₂ / 2) * w := by
    have h := key (0, e / 2)
      (by rw [Prod.norm_def, norm_zero, Real.norm_of_nonneg (by linarith : 0 ≤ e / 2),
        max_eq_right (by linarith)])
      ⟨by simpa using hp.1, by simp; linarith⟩ (by simp; linarith)
    rw [show ((0 : ℝ), e / 2) = (e / 2) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, norm_smul,
      Real.norm_of_nonneg (by linarith)] at h
    exact le_of_mul_le_mul_left h (by linarith)
  have hfst : ‖fderivWithin ℝ f S p ((1 : ℝ), (0 : ℝ))‖ ≤ (4 * C + C₂ / 2) * w := by
    have hs : 0 ≤ p.1 ∧ p.1 ≤ 1 := hp.1
    obtain ⟨σ, hσ, hσS⟩ : ∃ σ : ℝ, |σ| = 1 ∧ p.1 + σ * (e / 2) ∈ Icc (0 : ℝ) 1 := by
      rcases le_total p.1 (1 / 2) with h | h
      · exact ⟨1, abs_one, ⟨by linarith, by linarith⟩⟩
      · exact ⟨-1, by simp, ⟨by linarith, by linarith⟩⟩
    have hnorm : ‖σ * (e / 2)‖ = e / 2 := by
      rw [norm_mul, Real.norm_eq_abs, hσ, one_mul, Real.norm_of_nonneg (by linarith)]
    have h := key (σ * (e / 2), 0)
      (by rw [Prod.norm_def, hnorm, norm_zero, max_eq_left (by linarith)])
      ⟨by simpa using hσS, by simpa using ht⟩ le_rfl
    rw [show (σ * (e / 2), (0 : ℝ)) = (σ * (e / 2)) • ((1 : ℝ), (0 : ℝ)) by simp, map_smul,
      norm_smul, hnorm] at h
    exact le_of_mul_le_mul_left h (by linarith)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  calc ‖fderivWithin ℝ f S p v‖
      ≤ ‖v.1‖ * ‖fderivWithin ℝ f S p (1, 0)‖ + ‖v.2‖ * ‖fderivWithin ℝ f S p (0, 1)‖ := by
        conv_lhs => rw [hv, map_add, map_smul, map_smul]
        exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
    _ ≤ ‖v‖ * ((4 * C + C₂ / 2) * w) + ‖v‖ * ((4 * C + C₂ / 2) * w) :=
        add_le_add (mul_le_mul (norm_fst_le v) hfst (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (norm_snd_le v) hsnd (norm_nonneg _) (norm_nonneg _))
    _ = (8 * C + C₂) * w * ‖v‖ := by ring

universe u

/-- The smooth functions on a half strip all whose derivatives are bounded there: the class
within which decay passes from a function to its derivative. -/
def HasBoundedDerivs {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : ℝ × ℝ → G)
    (R : ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (halfStrip R) ∧
    ∀ n : ℕ, ∃ C, ∀ p ∈ halfStrip R, ‖iteratedFDerivWithin ℝ n f (halfStrip R) p‖ ≤ C

/-- The derivative of a function with bounded derivatives has bounded derivatives. -/
theorem HasBoundedDerivs.fderivWithin {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × ℝ → G} {R : ℝ} (hf : HasBoundedDerivs f R) :
    HasBoundedDerivs (fderivWithin ℝ f (halfStrip R)) R := by
  refine ⟨hf.1.fderivWithin (uniqueDiffOn_halfStrip R) le_rfl, fun n => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 (n + 1)
  exact ⟨C, fun p hp => by
    rw [norm_iteratedFDerivWithin_fderivWithin (uniqueDiffOn_halfStrip R) hp]; exact hC p hp⟩

/-- For a function with bounded derivatives which decays at a rate `δ`, the derivative decays
at every rate `θ δ` reached by iterating `θ ↦ (1 + θ²) / 2` from `0`; these rates tend to `δ`. -/
theorem exists_fderivWithin_exp_decay (k : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → G} {R δ C : ℝ},
      HasBoundedDerivs f R → 0 ≤ δ → 0 ≤ C →
      (∀ p ∈ halfStrip R, ‖f p‖ ≤ C * Real.exp (-δ * (p.2 - R))) →
      ∃ D ≥ 0, ∀ p ∈ halfStrip R, ‖fderivWithin ℝ f (halfStrip R) p‖ ≤
        D * Real.exp (-((fun θ : ℝ => (1 + θ ^ 2) / 2)^[k] 0 * δ) * (p.2 - R)) := by
  induction k with
  | zero =>
    intro G _ _ f R δ C hf _ _ _
    obtain ⟨D, hD⟩ := hf.2 1
    refine ⟨|D|, abs_nonneg D, fun p hp => ?_⟩
    simp only [Function.iterate_zero, id_eq, zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [← norm_iteratedFDerivWithin_one f (uniqueDiffOn_halfStrip R p hp)]
    exact (hD p hp).trans (le_abs_self D)
  | succ k ih =>
    intro G _ _ f R δ C hf hδ hC h₀
    have hU := uniqueDiffOn_halfStrip R
    obtain ⟨hθ0, hθ1⟩ : 0 ≤ (fun θ : ℝ => (1 + θ ^ 2) / 2)^[k] 0 ∧
        (fun θ : ℝ => (1 + θ ^ 2) / 2)^[k] 0 ≤ 1 := by
      clear ih
      induction k with
      | zero => simp
      | succ j hj =>
        rw [Function.iterate_succ_apply']
        exact ⟨by positivity, by nlinarith [hj.1, hj.2]⟩
    set θ := (fun θ : ℝ => (1 + θ ^ 2) / 2)^[k] 0 with hθ
    obtain ⟨D, hD, h₁⟩ := ih hf hδ hC h₀
    obtain ⟨D₂, hD₂, h₂⟩ := ih hf.fderivWithin (mul_nonneg hθ0 hδ) hD h₁
    refine ⟨8 * C + D₂, by positivity, fun p hp => ?_⟩
    have h := norm_fderivWithin_le_exp (b := θ * (θ * δ)) hC (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right (mul_le_one₀ hθ1 hθ0 hθ1) hδ])
      (hf.1.differentiableOn (by simp)) (hf.fderivWithin.1.differentiableOn (by simp)) h₂ h₀ hp
    convert h using 4
    rw [Function.iterate_succ_apply', ← hθ]
    ring

/-- Some iterate of `θ ↦ (1 + θ²) / 2` from `0` has its `n`-th power at least one half. -/
theorem exists_half_le_iterate_pow (n : ℕ) :
    ∃ k : ℕ, 0 ≤ (fun θ : ℝ => (1 + θ ^ 2) / 2)^[k] 0 ∧
      1 / 2 ≤ ((fun θ : ℝ => (1 + θ ^ 2) / 2)^[k] 0) ^ n := by
  set a : ℕ → ℝ := fun k => (fun θ : ℝ => (1 + θ ^ 2) / 2)^[k] 0 with ha
  have hsucc : ∀ k, a (k + 1) = (1 + a k ^ 2) / 2 := fun k => by
    simp only [ha, Function.iterate_succ_apply']
  have hmem : ∀ k, 0 ≤ a k ∧ a k ≤ 1 := fun k => by
    induction k with
    | zero => simp [ha]
    | succ j hj =>
      rw [hsucc]
      exact ⟨by positivity, by nlinarith [hj.1, hj.2]⟩
  -- the gaps `c k = 1 - a k` shrink at least like `2 / (k + 2)`
  have hgap : ∀ k : ℕ, (1 - a k) * (k + 2) ≤ 2 := fun k => by
    induction k with
    | zero => simp [ha]
    | succ j hj =>
      rw [hsucc]
      push_cast
      nlinarith [hmem j, mul_le_mul_of_nonneg_left hj (sub_nonneg.2 (hmem j).2)]
  refine ⟨4 * n, (hmem _).1, ?_⟩
  have hbern := one_add_mul_le_pow (a := a (4 * n) - 1) (by linarith [(hmem (4 * n)).1]) n
  rw [add_sub_cancel] at hbern
  have h := hgap (4 * n)
  push_cast at h
  have := (hmem (4 * n)).2
  show (1 : ℝ) / 2 ≤ a (4 * n) ^ n
  nlinarith

/-- If a smooth function on a half strip has all its derivatives bounded and decays at the rate
`δ`, then all its derivatives decay at the one rate `δ / 2`. -/
theorem exists_iteratedFDerivWithin_exp_decay {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × ℝ → G} {R δ C : ℝ} (hf : HasBoundedDerivs f R) (hδ : 0 ≤ δ)
    (h₀ : ∀ p ∈ halfStrip R, ‖f p‖ ≤ C * Real.exp (-δ * (p.2 - R))) (n : ℕ) :
    ∃ D ≥ 0, ∀ p ∈ halfStrip R,
      ‖iteratedFDerivWithin ℝ n f (halfStrip R) p‖ ≤ D * Real.exp (-(δ / 2) * (p.2 - R)) := by
  obtain ⟨k, hk0, hk⟩ := exists_half_le_iterate_pow n
  set θ := (fun θ : ℝ => (1 + θ ^ 2) / 2)^[k] 0
  have h₀' : ∀ p ∈ halfStrip R, ‖f p‖ ≤ |C| * Real.exp (-δ * (p.2 - R)) := fun p hp =>
    (h₀ p hp).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  suffices ∀ (G : Type _) [NormedAddCommGroup G] [NormedSpace ℝ G] (f : ℝ × ℝ → G) (δ C : ℝ),
      HasBoundedDerivs f R → 0 ≤ δ → 0 ≤ C →
      (∀ p ∈ halfStrip R, ‖f p‖ ≤ C * Real.exp (-δ * (p.2 - R))) →
      ∃ D ≥ 0, ∀ p ∈ halfStrip R, ‖iteratedFDerivWithin ℝ n f (halfStrip R) p‖ ≤
        D * Real.exp (-(θ ^ n * δ) * (p.2 - R)) by
    obtain ⟨D, hD, h⟩ := this G f δ |C| hf hδ (abs_nonneg C) h₀'
    refine ⟨D, hD, fun p hp => (h p hp).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD)⟩
    have : δ / 2 ≤ θ ^ n * δ := by nlinarith
    have : 0 ≤ p.2 - R := sub_nonneg.2 hp.2
    nlinarith
  clear hk h₀ h₀' hf hδ
  induction n with
  | zero =>
    intro G _ _ f δ C _ _ hC h₀
    exact ⟨C, hC, fun p hp => by simpa using h₀ p hp⟩
  | succ n ih =>
    intro G _ _ f δ C hf hδ hC h₀
    obtain ⟨D₁, hD₁, h₁⟩ := exists_fderivWithin_exp_decay k hf hδ hC h₀
    obtain ⟨D, hD, h⟩ := ih _ _ (θ * δ) D₁ hf.fderivWithin (mul_nonneg hk0 hδ) hD₁ h₁
    refine ⟨D, hD, fun p hp => ?_⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin (uniqueDiffOn_halfStrip R) hp]
    convert h p hp using 4
    ring

/-- The same in the form of `ConvergesExponentially`: one rate for all orders, in the weight
`e^{-δ t}`. -/
theorem exists_rate_forall_iteratedFDerivWithin_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ℝ × ℝ → G} {R δ C : ℝ} (hf : HasBoundedDerivs f R) (hδ : 0 < δ)
    (h₀ : ∀ p ∈ halfStrip R, ‖f p‖ ≤ C * Real.exp (-δ * (p.2 - R))) :
    ∃ δ' > 0, ∀ n : ℕ, ∃ D : ℝ, ∀ p ∈ halfStrip R,
      ‖iteratedFDerivWithin ℝ n f (halfStrip R) p‖ ≤ D * Real.exp (-δ' * p.2) := by
  refine ⟨δ / 2, by positivity, fun n => ?_⟩
  obtain ⟨D, _, h⟩ := exists_iteratedFDerivWithin_exp_decay hf hδ.le h₀ n
  refine ⟨D * Real.exp (δ / 2 * R), fun p hp => (h p hp).trans_eq ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

end FloerAnalysis
