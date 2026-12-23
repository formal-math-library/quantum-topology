/-
A ball in the circle whose complement is a short arc.
-/
import Canon.Lemmas.EulerStructure.CircleField

/-!
# A ball in the circle whose complement is a short arc

The map `x ↦ 7 / 12 + s / (2 (1 + |s|))` modulo `1`, with `s = 11 x`, is an open embedding of
the line into the circle `ℝ / ℤ`.  The image of the open unit ball is the open arc of angles
between `1 / 8` and `25 / 24`: it contains all points of angles from `1 / 6` to `1`, and its
complement is the closed arc `Manifold.FlatTorus.circleGap` of angles from `1 / 24` to `1 / 8`.
-/

open Set Topology Metric
open scoped Manifold

namespace Manifold.FlatTorus

/-- The function `s ↦ s / (1 + |s|)`, a homeomorphism from the line onto the interval
`(-1, 1)`. -/
noncomputable def squash (s : ℝ) : ℝ := s / (1 + |s|)

theorem abs_squash (s : ℝ) : |squash s| = |s| / (1 + |s|) := by
  unfold squash
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + |s|)]

theorem abs_squash_lt_one (s : ℝ) : |squash s| < 1 := by
  rw [abs_squash, div_lt_one (by positivity)]
  linarith

theorem continuous_squash : Continuous squash :=
  continuous_id.div (continuous_const.add continuous_abs) fun s => by positivity

/-- The inverse of `squash` on the interval `(-1, 1)` is `y ↦ y / (1 - |y|)`. -/
theorem squash_div_one_sub_abs {y : ℝ} (hy : |y| < 1) : squash (y / (1 - |y|)) = y := by
  have h1 : 0 < 1 - |y| := by linarith
  unfold squash
  rw [abs_div, abs_of_pos h1]
  field_simp
  ring

theorem squash_div_one_sub_abs_squash (s : ℝ) : squash s / (1 - |squash s|) = s := by
  rw [abs_squash]
  unfold squash
  have h1 : (0 : ℝ) < 1 + |s| := by positivity
  field_simp
  ring

/-- The function `squash` is an open map. -/
theorem isOpenMap_squash : IsOpenMap squash := by
  intro U hU
  have himg : squash '' U = Ioo (-1 : ℝ) 1 ∩ (fun y : ℝ => y / (1 - |y|)) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨abs_lt.1 (abs_squash_lt_one s), ?_⟩
      show squash s / (1 - |squash s|) ∈ U
      rwa [squash_div_one_sub_abs_squash]
    · rintro ⟨hy, hyU⟩
      exact ⟨_, hyU, squash_div_one_sub_abs (abs_lt.2 hy)⟩
  rw [himg]
  refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_Ioo hU
  refine continuousOn_id.div (continuousOn_const.sub continuous_abs.continuousOn) fun y hy => ?_
  have := abs_lt.2 hy
  linarith

/-- The point with angle `t` depends openly on `t`. -/
theorem isOpenMap_angle : IsOpenMap angle := by
  have h : angle = proj ∘ fun t : ℝ => (WithLp.toLp 2 fun _ => t : EuclideanSpace ℝ (Fin 1)) :=
    rfl
  rw [h]
  refine isOpenMap_proj.comp ?_
  exact ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
    (PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).symm).isOpenMap

/-- The open embedding of the line into the circle whose value at `x` has the angle
`7 / 12 + s / (2 (1 + |s|))`, for `s = 11 x`. -/
noncomputable def circleBallMap (x : EuclideanSpace ℝ (Fin 1)) : FlatTorus 1 :=
  angle (7 / 12 + squash (11 * x 0) / 2)

/-- The map `circleBallMap` is an open embedding. -/
theorem isOpenEmbedding_circleBallMap : IsOpenEmbedding circleBallMap := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_angle.comp (continuous_const.add ((continuous_squash.comp
      (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous)).div_const 2))
  · intro x x' h
    obtain ⟨n, hn⟩ := angle_eq_angle_iff.1 h
    have h1 := abs_lt.1 (abs_squash_lt_one (11 * x 0))
    have h2 := abs_lt.1 (abs_squash_lt_one (11 * x' 0))
    have hn0 : n = 0 := by
      have h3 : (n : ℝ) < 1 := by rw [← hn]; linarith [h1.1, h2.2]
      have h4 : (-1 : ℝ) < n := by rw [← hn]; linarith [h1.2, h2.1]
      have h3' : n < 1 := by exact_mod_cast h3
      have h4' : -1 < n := by exact_mod_cast h4
      omega
    rw [hn0, Int.cast_zero] at hn
    have h5 : squash (11 * x' 0) = squash (11 * x 0) := by linarith
    have h6 : 11 * x' 0 = 11 * x 0 := by
      rw [← squash_div_one_sub_abs_squash (11 * x' 0), h5, squash_div_one_sub_abs_squash]
    ext i
    fin_cases i
    show x 0 = x' 0
    linarith
  · have h : circleBallMap = angle ∘ (fun y : ℝ => 7 / 12 + y / 2) ∘ squash ∘
        (fun t : ℝ => 11 * t) ∘ fun x : EuclideanSpace ℝ (Fin 1) => x 0 := rfl
    rw [h]
    refine isOpenMap_angle.comp (IsOpenMap.comp ?_ (isOpenMap_squash.comp (IsOpenMap.comp ?_ ?_)))
    · exact (⟨⟨fun y : ℝ => 7 / 12 + y / 2, fun z : ℝ => 2 * (z - 7 / 12), fun y => by ring,
        fun z => by ring⟩, by fun_prop, by fun_prop⟩ : ℝ ≃ₜ ℝ).isOpenMap
    · exact (Homeomorph.mulLeft₀ (11 : ℝ) (by norm_num)).isOpenMap
    · exact ((PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans
        (Homeomorph.funUnique (Fin 1) ℝ)).isOpenMap

/-- Every point of the circle whose angle differs from `7 / 12` by less than `11 / 24` lies in
the image of the open unit ball under `circleBallMap`. -/
theorem angle_mem_image_circleBallMap {θ : ℝ} (hθ : |2 * (θ - 7 / 12)| < 11 / 12) :
    angle θ ∈ circleBallMap '' ball 0 1 := by
  set y : ℝ := 2 * (θ - 7 / 12) with hy
  have hy1 : |y| < 1 := by linarith
  have h1 : 0 < 1 - |y| := by linarith
  refine ⟨(y / (1 - |y|) / 11) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_div, abs_div, abs_of_pos h1, abs_of_pos (by norm_num : (0 : ℝ) < 11),
      div_lt_one (by norm_num), div_lt_iff₀ h1]
    linarith
  · unfold circleBallMap
    have h0 : ((y / (1 - |y|) / 11) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) 0 =
        y / (1 - |y|) / 11 := by simp
    rw [h0, mul_div_cancel₀ _ (by norm_num : (11 : ℝ) ≠ 0), squash_div_one_sub_abs hy1, hy]
    congr 1
    ring

/-- The image of the open unit ball under `circleBallMap` contains every point of angle between
`1 / 6` and `1`. -/
theorem image_Icc_subset_image_circleBallMap :
    angle '' Icc (1 / 6 : ℝ) 1 ⊆ circleBallMap '' ball 0 1 := by
  rintro _ ⟨θ, hθ, rfl⟩
  refine angle_mem_image_circleBallMap (abs_lt.2 ⟨?_, ?_⟩)
  · linarith [hθ.1]
  · linarith [hθ.2]

/-- The complement of the image of the open unit ball under `circleBallMap` lies in the arc of
angles from `1 / 24` to `1 / 8`. -/
theorem compl_image_circleBallMap_subset : (circleBallMap '' ball 0 1)ᶜ ⊆ circleGap := by
  intro q hq
  obtain ⟨θ', rfl⟩ := angle_surjective q
  set θ : ℝ := θ' - ⌊θ' - 1 / 12⌋ with hθ
  have hangle : angle θ' = angle θ := by
    rw [hθ, sub_eq_add_neg, ← Int.cast_neg, angle_add_intCast]
  have h1 : 1 / 12 ≤ θ := by
    have := Int.floor_le (θ' - 1 / 12)
    linarith
  have h2 : θ < 13 / 12 := by
    have := Int.lt_floor_add_one (θ' - 1 / 12)
    linarith
  rw [hangle] at hq ⊢
  have h3 : ¬ |2 * (θ - 7 / 12)| < 11 / 12 := fun h => hq (angle_mem_image_circleBallMap h)
  rw [abs_lt, not_and_or, not_lt, not_lt] at h3
  rcases h3 with h3 | h3
  · exact ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩
  · refine ⟨θ - 1, ⟨by linarith, by linarith⟩, ?_⟩
    have := angle_add_intCast θ (-1)
    rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at this
    exact this

end Manifold.FlatTorus
