import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFrame
import Canon.Lemmas.RibbonGraph.Tail.Cont
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Side vectors of ribbons

A ribbon of a diagram carries a normal of its band. A vector `L` along it is a side vector when
the velocity `T`, the vector `L` and the normal `ν` form a positive basis; it then spans the band
together with the velocity up to a deformation through such vectors. The side vectors at a point
form a convex cone, and side vectors prescribed at the two ends of a family of ribbons extend to
the whole family, by interpolating their coordinates in the frame `T`, `ν`, `ν × T`.

## Main results

* `RibbonGraphB.det3_cross3_middle_pos`: `ν × T` is a side vector.
* `RibbonGraphB.exists_sideFamily`: side vectors with prescribed values at both ends.
-/

noncomputable section

open Set
open scoped ContDiff

namespace RibbonGraphB

/-- The determinant of `T`, `ν × T`, `ν` is positive when `T` and `ν` are independent. -/
theorem det3_cross3_middle_pos {T ν : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![T, ν]) :
    0 < det3 T (cross3 ν T) ν := by
  have hT : T ≠ 0 := h.ne_zero 0
  have e : det3 T (cross3 ν T) ν = (cross3 ν T).1 ^ 2 + (cross3 ν T).2.1 ^ 2 +
      (cross3 ν T).2.2 ^ 2 := by
    simp only [det3, cross3]; ring
  rw [e]
  by_contra hle
  have h1 : (cross3 ν T).1 = 0 := by
    nlinarith [sq_nonneg (cross3 ν T).1, sq_nonneg (cross3 ν T).2.1, sq_nonneg (cross3 ν T).2.2]
  have h2 : (cross3 ν T).2.1 = 0 := by
    nlinarith [sq_nonneg (cross3 ν T).1, sq_nonneg (cross3 ν T).2.1, sq_nonneg (cross3 ν T).2.2]
  have h3 : (cross3 ν T).2.2 = 0 := by
    nlinarith [sq_nonneg (cross3 ν T).1, sq_nonneg (cross3 ν T).2.1, sq_nonneg (cross3 ν T).2.2]
  simp only [cross3] at h1 h2 h3
  have hind : ∀ a b : ℝ, a • T + b • ν = 0 → a = 0 ∧ b = 0 := LinearIndependent.pair_iff.1 h
  refine hT (Prod.ext ?_ (Prod.ext ?_ ?_))
  · by_contra hne
    refine hne (hind (-ν.1) T.1 ?_).2
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero]
    exact ⟨by ring, by linarith, by linarith⟩
  · by_contra hne
    refine hne (hind (-ν.2.1) T.2.1 ?_).2
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero]
    exact ⟨by linarith, by ring, by linarith⟩
  · by_contra hne
    refine hne (hind (-ν.2.2) T.2.2 ?_).2
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero]
    exact ⟨by linarith, by linarith, by ring⟩

/-- The determinant of `T`, a combination of `T`, `ν` and `ν × T`, and `ν`. -/
theorem det3_combination_cross3 (T ν : ℝ × ℝ × ℝ) (x y z : ℝ) :
    det3 T (x • T + y • ν + z • cross3 ν T) ν = z * det3 T (cross3 ν T) ν := by
  simp only [det3, cross3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The coordinates of a vector in the frame `T`, `ν`, `ν × T`. -/
theorem eq_frame_combination {T ν : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![T, ν])
    (v : ℝ × ℝ × ℝ) :
    ((dot3 v T * dot3 ν ν - dot3 v ν * dot3 T ν) / det3 T (cross3 ν T) ν) • T +
      ((dot3 v ν * dot3 T T - dot3 v T * dot3 T ν) / det3 T (cross3 ν T) ν) • ν +
      (det3 T v ν / det3 T (cross3 ν T) ν) • cross3 ν T = v := by
  have hG := (det3_cross3_middle_pos h).ne'
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    div_mul_eq_mul_div, ← add_div, div_eq_iff hG]
  simp only [det3, cross3, dot3]
  exact ⟨by ring, by ring, by ring⟩

/-- The coordinates of smooth families of vectors are smooth. -/
theorem contDiff_frame_coordinates {a b c : ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hi : ∀ t, LinearIndependent ℝ ![a t, b t]) :
    ContDiff ℝ ∞ (fun t => (dot3 (c t) (a t) * dot3 (b t) (b t) -
        dot3 (c t) (b t) * dot3 (a t) (b t)) / det3 (a t) (cross3 (b t) (a t)) (b t)) ∧
      ContDiff ℝ ∞ (fun t => (dot3 (c t) (b t) * dot3 (a t) (a t) -
        dot3 (c t) (a t) * dot3 (a t) (b t)) / det3 (a t) (cross3 (b t) (a t)) (b t)) ∧
      ContDiff ℝ ∞ (fun t => det3 (a t) (c t) (b t) /
        det3 (a t) (cross3 (b t) (a t)) (b t)) := by
  have hG : ∀ t, det3 (a t) (cross3 (b t) (a t)) (b t) ≠ 0 := fun t => (det3_cross3_middle_pos (hi t)).ne'
  have hd : ContDiff ℝ ∞ fun t => det3 (a t) (cross3 (b t) (a t)) (b t) := by
    unfold det3 cross3
    fun_prop
  refine ⟨ContDiff.div ?_ hd hG, ContDiff.div ?_ hd hG, ContDiff.div ?_ hd hG⟩ <;>
    · simp only [dot3, det3]
      fun_prop

/-- **Side vectors with prescribed ends.** For a smooth family of framed curves `(T, ν)`, with
`T` and `ν` independent at the parameters in `[0, 1]`, smooth families of side vectors at the two
ends extend to a smooth family of side vectors. -/
theorem exists_sideFamily {T ν : ℝ × ℝ → ℝ × ℝ × ℝ} (hT : ContDiff ℝ ∞ T) (hν : ContDiff ℝ ∞ ν)
    (hi : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![T (t, s), ν (t, s)])
    {L₀ L₁ : ℝ → ℝ × ℝ × ℝ} (hL₀ : ContDiff ℝ ∞ L₀) (hL₁ : ContDiff ℝ ∞ L₁)
    (h₀ : ∀ t, 0 < det3 (T (t, 0)) (L₀ t) (ν (t, 0)))
    (h₁ : ∀ t, 0 < det3 (T (t, 1)) (L₁ t) (ν (t, 1))) :
    ∃ L : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ L ∧ (∀ t, L (t, 0) = L₀ t) ∧
      (∀ t, L (t, 1) = L₁ t) ∧
      ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, 0 < det3 (T (t, s)) (L (t, s)) (ν (t, s)) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hx₀, hy₀, hz₀⟩ := contDiff_frame_coordinates (a := fun t => T (t, 0))
    (b := fun t => ν (t, 0)) (c := L₀) (hT.comp (contDiff_prodMk_left 0))
    (hν.comp (contDiff_prodMk_left 0)) hL₀ fun t => hi t 0 m0
  obtain ⟨hx₁, hy₁, hz₁⟩ := contDiff_frame_coordinates (a := fun t => T (t, 1))
    (b := fun t => ν (t, 1)) (c := L₁) (hT.comp (contDiff_prodMk_left 1))
    (hν.comp (contDiff_prodMk_left 1)) hL₁ fun t => hi t 1 m1
  set x₀ := fun t => (dot3 (L₀ t) (T (t, 0)) * dot3 (ν (t, 0)) (ν (t, 0)) -
    dot3 (L₀ t) (ν (t, 0)) * dot3 (T (t, 0)) (ν (t, 0))) /
      det3 (T (t, 0)) (cross3 (ν (t, 0)) (T (t, 0))) (ν (t, 0))
  set y₀ := fun t => (dot3 (L₀ t) (ν (t, 0)) * dot3 (T (t, 0)) (T (t, 0)) -
    dot3 (L₀ t) (T (t, 0)) * dot3 (T (t, 0)) (ν (t, 0))) /
      det3 (T (t, 0)) (cross3 (ν (t, 0)) (T (t, 0))) (ν (t, 0))
  set z₀ := fun t => det3 (T (t, 0)) (L₀ t) (ν (t, 0)) /
      det3 (T (t, 0)) (cross3 (ν (t, 0)) (T (t, 0))) (ν (t, 0))
  set x₁ := fun t => (dot3 (L₁ t) (T (t, 1)) * dot3 (ν (t, 1)) (ν (t, 1)) -
    dot3 (L₁ t) (ν (t, 1)) * dot3 (T (t, 1)) (ν (t, 1))) /
      det3 (T (t, 1)) (cross3 (ν (t, 1)) (T (t, 1))) (ν (t, 1))
  set y₁ := fun t => (dot3 (L₁ t) (ν (t, 1)) * dot3 (T (t, 1)) (T (t, 1)) -
    dot3 (L₁ t) (T (t, 1)) * dot3 (T (t, 1)) (ν (t, 1))) /
      det3 (T (t, 1)) (cross3 (ν (t, 1)) (T (t, 1))) (ν (t, 1))
  set z₁ := fun t => det3 (T (t, 1)) (L₁ t) (ν (t, 1)) /
      det3 (T (t, 1)) (cross3 (ν (t, 1)) (T (t, 1))) (ν (t, 1))
  refine ⟨fun p => ((1 - p.2) * x₀ p.1 + p.2 * x₁ p.1) • T p +
    ((1 - p.2) * y₀ p.1 + p.2 * y₁ p.1) • ν p +
    ((1 - p.2) * z₀ p.1 + p.2 * z₁ p.1) • cross3 (ν p) (T p), ?_, fun t => ?_, fun t => ?_,
    fun t s hs => ?_⟩
  · have hc := ContDiff.cross3 hν hT
    fun_prop
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact eq_frame_combination (hi t 0 m0) (L₀ t)
  · simp only [sub_self, one_mul, zero_mul, zero_add]
    exact eq_frame_combination (hi t 1 m1) (L₁ t)
  · rw [det3_combination_cross3]
    refine mul_pos ?_ (det3_cross3_middle_pos (hi t s hs))
    have p₀ : 0 < z₀ t := div_pos (h₀ t) (det3_cross3_middle_pos (hi t 0 m0))
    have p₁ : 0 < z₁ t := div_pos (h₁ t) (det3_cross3_middle_pos (hi t 1 m1))
    rcases hs.2.eq_or_lt with h | h
    · rw [h]; linarith
    · have := mul_pos (sub_pos.2 h) p₀
      have := mul_nonneg hs.1 p₁.le
      linarith

/-- A vector with a positive determinant against `T` and `ν` is independent of `T`. -/
theorem linearIndependent_of_det3_pos {T L ν : ℝ × ℝ × ℝ} (h : 0 < det3 T L ν) :
    LinearIndependent ℝ ![T, L] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 := congrArg (fun v => det3 v L ν) hab
  have h2 := congrArg (fun v => det3 T v ν) hab
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h1 h2
  simp only [det3] at h
  constructor <;> by_contra hne
  · exact (mul_ne_zero hne h.ne') (by linear_combination h1)
  · exact (mul_ne_zero hne h.ne') (by linear_combination h2)

/-- Side vectors form a convex set. -/
theorem det3_convex_middle {T L L' ν : ℝ × ℝ × ℝ} (h : 0 < det3 T L ν) (h' : 0 < det3 T L' ν)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 < det3 T ((1 - u) • L + u • L') ν := by
  have e : det3 T ((1 - u) • L + u • L') ν = (1 - u) * det3 T L ν + u * det3 T L' ν := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  rcases hu.2.eq_or_lt with h2 | h2
  · rw [h2]; linarith
  · have := mul_pos (sub_pos.2 h2) h
    have := mul_nonneg hu.1 h'.le
    linarith

end RibbonGraphB

end
