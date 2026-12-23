/-
Logarithms on the lower half of a disc with three holes.
-/
import Canon.Surface.PlanarModel
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The lower half of the sphere with four holes

The part of the disc of radius `4` with holes about `-2`, `0` and `2` in the closed lower half plane
is a retract of the plane.  So a function on the disc without zeros has a continuous logarithm
there.

## Main result

* `FurtherNotions.SeamMoves.exists_log`: the logarithm.
-/

open Metric Set Surface.Planar

noncomputable section

namespace FurtherNotions.SeamMoves

/-- The closed lower half of the sphere with four holes. -/
def lowerHalf : Set ℂ :=
  holedDisc 4 {-2, 0, 2} ∩ {z | z.im ≤ 0}

/-- Membership in the closed lower half. -/
theorem mem_lowerHalf {z : ℂ} : z ∈ lowerHalf ↔ z.re ^ 2 + z.im ^ 2 ≤ 16 ∧
    (1 / 4 ≤ (z.re + 2) ^ 2 + z.im ^ 2 ∧ 1 / 4 ≤ z.re ^ 2 + z.im ^ 2 ∧
      1 / 4 ≤ (z.re - 2) ^ 2 + z.im ^ 2) ∧ z.im ≤ 0 := by
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ ↔ 1 / 4 ≤ w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← hn, ← pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg w) two_ne_zero]
    norm_num
  have h4 : ‖z‖ ≤ 4 ↔ z.re ^ 2 + z.im ^ 2 ≤ 16 := by
    rw [← hn, ← pow_le_pow_iff_left₀ (norm_nonneg z) (by norm_num) two_ne_zero]
    norm_num
  simp only [lowerHalf, holedDisc, mem_inter_iff, mem_sdiff, mem_closedBall_zero_iff, mem_iUnion,
    Finset.mem_insert, Finset.mem_singleton, mem_ball, exists_prop, not_exists, not_and, not_lt,
    forall_eq_or_imp, forall_eq, dist_eq_norm, mem_ofPred_eq, h4, h]
  simp [and_assoc]

/-- How far the holes reach below the point `x` of the real axis. -/
def depth (x : ℝ) : ℝ :=
  √(1 / 4 - min (min ((x + 2) ^ 2) (x ^ 2)) ((x - 2) ^ 2))

/-- The lower half circles are the points at this depth. -/
theorem depth_spec (x : ℝ) :
    (1 / 4 ≤ (x + 2) ^ 2 + depth x ^ 2 ∧ 1 / 4 ≤ x ^ 2 + depth x ^ 2 ∧
      1 / 4 ≤ (x - 2) ^ 2 + depth x ^ 2) ∧
    (depth x = 0 ∨ (x + 2) ^ 2 + depth x ^ 2 = 1 / 4 ∨ x ^ 2 + depth x ^ 2 = 1 / 4 ∨
      (x - 2) ^ 2 + depth x ^ 2 = 1 / 4) := by
  set m := min (min ((x + 2) ^ 2) (x ^ 2)) ((x - 2) ^ 2) with hm
  have h1 : m ≤ (x + 2) ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : m ≤ x ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : m ≤ (x - 2) ^ 2 := min_le_right _ _
  have hcase : m = (x + 2) ^ 2 ∨ m = x ^ 2 ∨ m = (x - 2) ^ 2 := by
    rcases min_choice (min ((x + 2) ^ 2) (x ^ 2)) ((x - 2) ^ 2) with h | h
    · rcases min_choice ((x + 2) ^ 2) (x ^ 2) with h' | h'
      exacts [.inl (h.trans h'), .inr (.inl (h.trans h'))]
    · exact .inr (.inr h)
  rcases le_or_gt (1 / 4) m with h | h
  · have h0 : depth x = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [h0]
    exact ⟨⟨by linarith, by linarith, by linarith⟩, .inl rfl⟩
  · have h0 : depth x ^ 2 = 1 / 4 - m := Real.sq_sqrt (by linarith)
    rw [h0]
    refine ⟨⟨by linarith, by linarith, by linarith⟩, .inr ?_⟩
    rcases hcase with h | h | h <;> rw [← h] <;> simp

/-- A retraction of the plane onto the closed lower half of the sphere with four holes. -/
def retract (z : ℂ) : ℂ :=
  ⟨4 / max 4 ‖z‖ * z.re, min (4 / max 4 ‖z‖ * z.im) (-depth (4 / max 4 ‖z‖ * z.re))⟩

/-- The retraction is continuous. -/
theorem continuous_retract : Continuous retract := by
  have h0 : ∀ z : ℂ, max 4 ‖z‖ ≠ 0 := fun z => (lt_max_of_lt_left (by norm_num)).ne'
  have hf : Continuous fun z : ℂ => 4 / max 4 ‖z‖ :=
    continuous_const.div (continuous_const.max continuous_norm) h0
  have hd : Continuous depth := by
    unfold depth
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((hf.mul Complex.continuous_re).prodMk ((hf.mul Complex.continuous_im).min
      (hd.comp (hf.mul Complex.continuous_re)).neg))

/-- The retraction maps into the closed lower half. -/
theorem retract_mem (z : ℂ) : retract z ∈ lowerHalf := by
  set s := 4 / max 4 ‖z‖
  set x := s * z.re with hx
  set y := s * z.im with hy
  have h4 : x ^ 2 + y ^ 2 ≤ 16 := by
    have hs : s * ‖z‖ ≤ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (lt_max_of_lt_left (by norm_num))]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have hs0 : 0 ≤ s * ‖z‖ := by positivity
    have : x ^ 2 + y ^ 2 = (s * ‖z‖) ^ 2 := by
      rw [mul_pow s ‖z‖, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [this]
    nlinarith
  have hd : 0 ≤ depth x := Real.sqrt_nonneg _
  obtain ⟨⟨h1, h2, h3⟩, h⟩ := depth_spec x
  have hre : (retract z).re = x := rfl
  have him : (retract z).im = min y (-depth x) := rfl
  have hle : (retract z).im ≤ -depth x := min_le_right _ _
  have hsq : depth x ^ 2 ≤ (retract z).im ^ 2 := by nlinarith
  refine mem_lowerHalf.2 ⟨?_, ?_, by linarith⟩
  · rcases min_choice y (-depth x) with e | e <;> rw [hre, him, e]
    · exact h4
    · rcases h with h | h | h | h
      · rw [h]
        nlinarith
      all_goals nlinarith
  · rw [hre]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The retraction fixes the closed lower half. -/
theorem retract_eq {z : ℂ} (hz : z ∈ lowerHalf) : retract z = z := by
  obtain ⟨h4, ⟨h1, h2, h3⟩, hi⟩ := mem_lowerHalf.1 hz
  have hn : ‖z‖ ≤ 4 := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg z) (by norm_num) two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    nlinarith
  have hs : 4 / max 4 ‖z‖ = 1 := by rw [max_eq_left hn, div_self (by norm_num)]
  have hd : 0 ≤ depth z.re := Real.sqrt_nonneg _
  have hle : z.im ≤ -depth z.re := by
    rcases (depth_spec z.re).2 with h | h | h | h
    · rw [h]
      simpa using hi
    all_goals nlinarith
  apply Complex.ext <;> simp only [retract, hs, one_mul]
  exact min_eq_left hle

/-- A function without zeros on the sphere with four holes has a continuous logarithm on its lower
half. -/
theorem exists_log {f : ℂ → ℂ} (hf : ContinuousOn f (holedDisc 4 {-2, 0, 2}))
    (h0 : ∀ z ∈ holedDisc 4 {-2, 0, 2}, f z ≠ 0) :
    ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z ∈ lowerHalf, Complex.exp (L z) = f z := by
  have hr : ∀ z, f (retract z) ≠ 0 := fun z => h0 _ (retract_mem z).1
  have hc : Continuous fun z => f (retract z) :=
    hf.comp_continuous continuous_retract fun z => (retract_mem z).1
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun z => ⟨f (retract z), hr z⟩, hc.subtype_mk _⟩ : C(ℂ, {z : ℂ // z ≠ 0})) 0
    (Complex.log (f (retract 0))) (Subtype.ext (Complex.exp_log (hr 0)))
  refine ⟨L, L.continuous, fun z hz => ?_⟩
  have h := congrArg Subtype.val (congrFun hL z)
  simpa [retract_eq hz] using h

end FurtherNotions.SeamMoves
