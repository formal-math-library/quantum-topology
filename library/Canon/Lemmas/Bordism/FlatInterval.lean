/-
The unit interval as a piece of the line.
-/
import Canon.Lemmas.Bordism.FlatDevelopment
import Canon.Lemmas.Manifold.IntervalUnitFrame

/-!
# The unit interval as a piece of the line

The affine maps from the unit interval to the line, their derivatives, and the neighbourhoods of
the two ends which they carry to neighbourhoods of the origin.  With the map `x ↦ a x` the interval
gets the flat metric in which it has length `a`.

This file contains lemmas and auxiliary definitions only.
-/

open Manifold Set
open scoped ContDiff

noncomputable section

namespace FlatFrame

/-- The unit vector of the line is not zero. -/
theorem single_ne_zero : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
  simp

/-- The derivative of the inclusion into the line is injective. -/
theorem dval_injective (x : Icc (0 : ℝ) 1) : Function.Injective (Models.Interval.dval x) := by
  intro v w h
  rw [Models.Interval.dval_eq, Models.Interval.dval_eq] at h
  refine PiLp.ext fun i ↦ ?_
  rw [Subsingleton.elim i 0]
  exact mul_left_cancel₀ (by split_ifs <;> norm_num) h

/-- The affine map `x ↦ a x + b` from the interval to the line. -/
def intervalMap (a b : ℝ) (x : Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 1) :=
  (a * x + b) • EuclideanSpace.single 0 1

/-- The affine maps are smooth. -/
theorem contMDiff_intervalMap (a b : ℝ) : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ (intervalMap a b) := by
  have h : ContDiff ℝ ∞ fun t : ℝ ↦
      (a * t + b) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
    fun_prop
  exact h.contMDiff.comp contMDiff_subtypeVal_Icc

/-- Their derivatives. -/
theorem mfderiv_intervalMap (a b : ℝ) (x : Icc (0 : ℝ) 1) (v : TangentSpace (𝓡∂ 1) x) :
    mfderiv (𝓡∂ 1) (𝓡 1) (intervalMap a b) x v =
      (a * Models.Interval.dval x v) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  have hg : HasFDerivAt (fun t : ℝ ↦
      (a * t + b) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
      ((a • (1 : ℝ →L[ℝ] ℝ)).smulRight (EuclideanSpace.single 0 1)) (x : ℝ) :=
    (((hasFDerivAt_id (x : ℝ)).const_smul a).add_const b).smul_const _
  have hx : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) x _ :=
    ((contMDiff_subtypeVal_Icc (n := 1) x).mdifferentiableAt one_ne_zero).hasMFDerivAt
  exact DFunLike.congr_fun (hg.hasMFDerivAt.comp x hx).mfderiv v

/-- The interval, placed on the line with length `|a|`. -/
def interval {a : ℝ} (ha : a ≠ 0) : Development (𝓡∂ 1) (Icc (0 : ℝ) 1) where
  toFun := intervalMap a 0
  contMDiff := contMDiff_intervalMap a 0
  injective_mfderiv x v w h := dval_injective x <| mul_left_cancel₀ ha <|
    smul_left_injective ℝ single_ne_zero <|
      (mfderiv_intervalMap a 0 x v).symm.trans (h.trans (mfderiv_intervalMap a 0 x w))

/-- The differential of this placement. -/
theorem interval_deriv {a : ℝ} (ha : a ≠ 0) (x : Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 1)) :
    (interval ha).deriv x v =
      (a * Models.Interval.dval x v) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) :=
  mfderiv_intervalMap a 0 x v

/-- The affine maps that are not constant are injective. -/
theorem intervalMap_injective {a : ℝ} (ha : a ≠ 0) (b : ℝ) : Function.Injective (intervalMap a b) :=
  fun _ _ h ↦ Subtype.ext (mul_left_cancel₀ ha (add_right_cancel
    (smul_left_injective ℝ single_ne_zero h)))

/-- The points of the interval near its end `t`. -/
def intervalEnd (t : ℝ) : Set (Icc (0 : ℝ) 1) :=
  {x | |(x : ℝ) - t| < 1 / 2}

/-- They form an open set. -/
theorem isOpen_intervalEnd (t : ℝ) : IsOpen (intervalEnd t) :=
  isOpen_lt (by fun_prop) continuous_const

/-- No point is near both ends. -/
theorem disjoint_intervalEnd : Disjoint (intervalEnd 0) (intervalEnd 1) :=
  Set.disjoint_left.2 fun x (h : |(x : ℝ) - 0| < 1 / 2) (h' : |(x : ℝ) - 1| < 1 / 2) ↦ by
    rw [abs_lt] at h h'
    linarith

/-- The boundary lies near the ends. -/
theorem boundary_interval_subset :
    (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ⊆ intervalEnd 0 ∪ intervalEnd 1 := by
  rw [boundary_Icc]
  rintro x (rfl | rfl)
  · exact .inl (by simp [intervalEnd])
  · exact .inr (by simp [intervalEnd])

/-- Only the end `t` goes to the origin under `x ↦ s (x - t)`. -/
theorem intervalMap_mem_iff {t s : ℝ} (hs : s ≠ 0) (x : Icc (0 : ℝ) 1) :
    intervalMap s (-(s * t)) x ∈
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ) ⁻¹' {0} ↔ (x : ℝ) = t := by
  simp [intervalMap, ← sub_eq_add_neg, ← mul_sub, hs, sub_eq_zero]

/-- At the left end the coordinate of a tangent vector is its derivative. -/
theorem dval_left {s : ℝ} (hs : s ≠ 0) {x : Icc (0 : ℝ) 1} (h : intervalMap s (-(s * 0)) x ∈
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ) ⁻¹' {0})
    (v : EuclideanSpace ℝ (Fin 1)) : Models.Interval.dval x v = WithLp.ofLp v 0 := by
  rw [Models.Interval.dval_eq, (intervalMap_mem_iff hs x).1 h, if_pos one_pos, one_mul]

/-- At the right end it is the opposite of its derivative. -/
theorem dval_right {s : ℝ} (hs : s ≠ 0) {x : Icc (0 : ℝ) 1} (h : intervalMap s (-(s * 1)) x ∈
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ) ⁻¹' {0})
    (v : EuclideanSpace ℝ (Fin 1)) : Models.Interval.dval x v = -WithLp.ofLp v 0 := by
  rw [Models.Interval.dval_eq, (intervalMap_mem_iff hs x).1 h, if_neg (lt_irrefl _), neg_one_mul]

/-- The end `t` goes to the origin under `x ↦ s (x - t)`. -/
theorem intervalMap_self (s t : ℝ) {x : Icc (0 : ℝ) 1} (h : (x : ℝ) = t) :
    intervalMap s (-(s * t)) x = 0 := by
  rw [intervalMap, h, add_neg_cancel, zero_smul]

/-- A boundary point is one of the two ends. -/
theorem mem_boundary_interval {x : Icc (0 : ℝ) 1} (hx : x ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) :
    (x : ℝ) = 0 ∨ (x : ℝ) = 1 := by
  rw [boundary_Icc] at hx
  exact hx.imp (congrArg Subtype.val) (congrArg Subtype.val)

/-- An end is near itself. -/
theorem mem_intervalEnd {t : ℝ} {x : Icc (0 : ℝ) 1} (h : (x : ℝ) = t) : x ∈ intervalEnd t := by
  simp [intervalEnd, h]

/-- Near an end the boundary consists of the points which `x ↦ s (x - t)` carries to the origin. -/
theorem boundary_inter_intervalEnd {t : ℝ} (ht : t = 0 ∨ t = 1) {s : ℝ} (hs : s ≠ 0) :
    (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∩ intervalEnd t = intervalEnd t ∩
      intervalMap s (-(s * t)) ⁻¹'
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ) ⁻¹' {0}) := by
  ext x
  rw [mem_inter_iff, mem_inter_iff, mem_preimage, intervalMap_mem_iff hs, and_comm, boundary_Icc]
  refine and_congr_right fun h ↦ ?_
  have h' : |(x : ℝ) - t| < 1 / 2 := h
  rw [abs_lt] at h'
  constructor
  · rintro (rfl | rfl)
    · rcases ht with rfl | rfl
      · rfl
      · simp at h'; norm_num at h'
    · rcases ht with rfl | rfl
      · simp at h'; norm_num at h'
      · rfl
  · rintro hxt
    rcases ht with rfl | rfl
    · exact .inl (Subtype.ext hxt)
    · exact .inr (Subtype.ext hxt)

/-- The origin is reached from near the end. -/
theorem surjOn_intervalMap {t : ℝ} (ht : t = 0 ∨ t = 1) (s : ℝ) :
    SurjOn (intervalMap s (-(s * t))) (intervalEnd t)
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ) ⁻¹' {0}) := by
  intro z hz
  refine ⟨⟨t, by rcases ht with rfl | rfl <;> simp⟩, by simp [intervalEnd], PiLp.ext fun i ↦ ?_⟩
  rw [Subsingleton.elim i 0, show WithLp.ofLp z 0 = 0 from hz]
  simp [intervalMap]

/-- The derivative of the coordinate of an affine map. -/
theorem mfderiv_proj_intervalMap (a b : ℝ) (x : Icc (0 : ℝ) 1) (v : TangentSpace (𝓡∂ 1) x) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ)
      (intervalMap a b x) (mfderiv (𝓡∂ 1) (𝓡 1) (intervalMap a b) x v) =
        a * Models.Interval.dval x v := by
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  refine (congrArg (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ)
    (mfderiv_intervalMap a b x v)).trans ?_
  simp

/-- The derivative of the coordinate of the line. -/
theorem mfderiv_proj_apply (z w : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ) z w =
      WithLp.ofLp w 0 := by
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

end FlatFrame
