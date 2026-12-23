/-
Supports of the motions of circles near flat crossings, and of their sums.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Family
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sums of motions near flat crossings

The vertical motions near a flat crossing have supports in the disc of radius `5 / 8` about it,
closer to the crossing for higher levels, and vanish on the circles of the second family.  So do
their sums.

## Main results

* `FloerAnalysis.GenericCurves.IsFlat.finite_crossings`: flat crossings are finitely many.
* `FloerAnalysis.GenericCurves.IsMotionSum.hasCompactSupport`,
  `FloerAnalysis.GenericCurves.IsMotionSum.tsupport_subset`: the support of a sum of motions.
* `FloerAnalysis.GenericCurves.IsMotionSum.apply_eq_zero_of_mem`: it vanishes on the second circles.
-/

open Complex Metric Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

section Motion

variable {c z : ℂ} {ε : ℤˣ} {n : ℕ}

/-- A motion vanishes where the rescaled coordinate is not close to `1`. -/
theorem motion_eq_zero (h : 1 / 4 ≤ ‖(ε : ℤ) * 2 ^ (n + 1) * (z - c) - 1‖) :
    motion c ε n z = 0 := by
  rw [motion, bump.zero_of_le_dist (by rwa [dist_eq_norm]), ofReal_zero, zero_mul]

/-- The norm of the rescaled coordinate. -/
theorem norm_units_mul_two_pow_mul :
    ‖((ε : ℤ) : ℂ) * 2 ^ (n + 1) * (z - c)‖ = 2 ^ (n + 1) * ‖z - c‖ := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- A motion vanishes off the disc of radius `5 / 8`. -/
theorem motion_eq_zero_of_le_norm (h : 5 / 8 ≤ ‖z - c‖) : motion c ε n z = 0 := by
  refine motion_eq_zero ?_
  have h1 := norm_sub_norm_le (((ε : ℤ) : ℂ) * 2 ^ (n + 1) * (z - c)) 1
  have h2 : (2 : ℝ) ≤ 2 ^ (n + 1) := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (Nat.le_add_left 1 n)
  rw [norm_units_mul_two_pow_mul, norm_one] at h1
  nlinarith

/-- A motion vanishes near its centre. -/
theorem motion_eq_zero_of_norm_le (h : 2 ^ (n + 1) * ‖z - c‖ ≤ 3 / 4) : motion c ε n z = 0 := by
  refine motion_eq_zero ?_
  have h1 := norm_sub_norm_le 1 (((ε : ℤ) : ℂ) * 2 ^ (n + 1) * (z - c))
  rw [norm_units_mul_two_pow_mul, norm_one, norm_sub_rev 1] at h1
  linarith

/-- A motion vanishes on the line at the angle of one radian. -/
theorem motion_eq_zero_of_im_eq_zero (h : ((z - c) * exp (-I)).im = 0) : motion c ε n z = 0 := by
  refine motion_eq_zero ?_
  have hI : exp (-I) = exp ((-1 : ℝ) * I) := by simp
  have h0 : (((ε : ℤ) : ℂ) * 2 ^ (n + 1) * (z - c) * exp (-I)).im = 0 := by
    have : ((ε : ℤ) : ℂ) * 2 ^ (n + 1) * (z - c) * exp (-I) =
        ((ε : ℤ) * 2 ^ (n + 1) : ℝ) * ((z - c) * exp (-I)) := by push_cast; ring
    rw [this, im_ofReal_mul, h, mul_zero]
  calc (1 / 4 : ℝ) ≤ Real.sin 1 := by
        have := Real.sin_gt_sub_cube one_pos
        linarith
    _ ≤ |(((ε : ℤ) * 2 ^ (n + 1) * (z - c) - 1) * exp (-I)).im| := by
        rw [sub_mul, sub_im, h0, one_mul, hI, exp_ofReal_mul_I_im, Real.sin_neg, zero_sub, neg_neg]
        exact le_abs_self _
    _ ≤ _ := by
        refine (abs_im_le_norm _).trans ?_
        rw [norm_mul, hI, norm_exp_ofReal_mul_I, mul_one]

end Motion

variable {S : Type*} [TopologicalSpace S] {n : ℕ} {a b : Fin n → Circle → S}
  {φ : OpenPartialHomeomorph S ℂ}

section Crossings

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- Flat crossings are isolated. -/
theorem IsFlat.eq_of_mem (hφ : IsFlat a b φ) {p q : S} (hp : p ∈ crossings a b)
    (hq : q ∈ crossings a b) (h : ‖φ q - φ p‖ ≤ 1) : p = q := by
  by_contra hne
  exact disjoint_left.1 (hφ.disjoint hp hq hne) (mem_closedBall_iff_norm.2 h)
    (mem_closedBall_self zero_le_one)

/-- Flat crossings are finitely many. -/
theorem IsFlat.finite_crossings [T2Space S] (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) : (crossings a b).Finite := by
  have hcompact : ∀ {c : Fin n → Circle → S}, CurveFamily.IsCurveFamily c →
      IsCompact (Manifold3.circleSet c) := fun hc =>
    isCompact_iUnion fun k => isCompact_range (hc.continuous k)
  obtain ⟨t, ht, hcover⟩ := ((hcompact ha).inter (hcompact hb)).elim_nhds_subcover
    (fun p => φ ⁻¹' closedBall (φ p) 1) fun p hp =>
      (φ.continuousAt (hφ.mem_source p hp)).preimage_mem_nhds (closedBall_mem_nhds _ one_pos)
  refine t.finite_toSet.subset fun q hq => ?_
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hcover hq)
  exact hφ.eq_of_mem (ht p hp) hq (mem_closedBall_iff_norm.1 hqp) ▸ hp

end Crossings

namespace IsMotionSum

variable {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ}

/-- A sum of motions vanishes where all the motions in it do. -/
theorem apply_apply_eq_zero (hΛ : IsMotionSum a b φ w Λ) {z : ℂ} {c : Parameters a b}
    (h : ∀ i, c i ≠ 0 → motion (φ i.1) i.2.1 i.2.2 z = 0) : Λ z c = 0 := by
  refine (hΛ.hasSum z c).unique ?_
  convert hasSum_zero with i
  by_cases hi : c i = 0
  · rw [hi, mul_zero, zero_smul]
  · rw [h i hi, smul_zero]

/-- A sum of motions vanishes off the discs of radius `5 / 8` about the crossings. -/
theorem apply_eq_zero (hΛ : IsMotionSum a b φ w Λ) {z : ℂ}
    (h : ∀ p ∈ crossings a b, 5 / 8 ≤ ‖z - φ p‖) : Λ z = 0 :=
  ContinuousLinearMap.ext fun _ => hΛ.apply_apply_eq_zero fun i _ =>
    motion_eq_zero_of_le_norm (h _ i.1.2)

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] [T2Space S]

/-- The support of a sum of motions lies in the discs of radius `5 / 8` about the crossings. -/
theorem tsupport_subset_iUnion (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ)
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b) :
    tsupport Λ ⊆ ⋃ p ∈ crossings a b, closedBall (φ p) (5 / 8) := by
  refine closure_minimal (fun z hz => ?_)
    ((hφ.finite_crossings ha hb).isClosed_biUnion fun _ _ => isClosed_closedBall)
  by_contra hne
  simp only [mem_iUnion, mem_closedBall_iff_norm, exists_prop, not_exists, not_and, not_le] at hne
  exact hz (hΛ.apply_eq_zero fun p hp => (hne p hp).le)

/-- A sum of motions has compact support. -/
theorem hasCompactSupport (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ)
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b) :
    HasCompactSupport Λ :=
  ((hφ.finite_crossings ha hb).isCompact_biUnion fun _ _ =>
    isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (hΛ.tsupport_subset_iUnion hφ ha hb)

/-- The support of a sum of motions lies in the image of the chart. -/
theorem tsupport_subset (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ)
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b) :
    tsupport Λ ⊆ φ.target :=
  (hΛ.tsupport_subset_iUnion hφ ha hb).trans (iUnion₂_subset fun p hp =>
    (closedBall_subset_closedBall (by norm_num)).trans (hφ.closedBall_subset p hp))

omit [T2Space S] in
/-- A sum of motions vanishes on the circles of the second family. -/
theorem apply_eq_zero_of_mem (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) {q : S}
    (hq : q ∈ Manifold3.circleSet b) (hs : q ∈ φ.source) : Λ (φ q) = 0 := by
  refine ContinuousLinearMap.ext fun _ => hΛ.apply_apply_eq_zero fun i _ => ?_
  by_cases h : ‖φ q - φ i.1‖ ≤ 1
  · exact motion_eq_zero_of_im_eq_zero ((hφ.snd _ i.1.2 _ (mem_closedBall_iff_norm.2 h)).1
      (by rwa [φ.left_inv hs]))
  · exact motion_eq_zero_of_le_norm (by linarith [not_le.1 h])

end IsMotionSum

end FloerAnalysis.GenericCurves
