/-
The continued surfaces cut off at an ellipsoid.
-/
import Canon.Lemmas.BarNatan.Underlying.Boundary

/-!
# Cutting off continued surfaces

A surface in the cylinder, continued beyond the boundary, is cut off at the ellipsoid
`‖z‖ ^ 2 + (2 * t - 1) ^ 2 = 5`.  The map that shrinks the space onto the cylinder is a bijection of
the ellipsoid onto the boundary of the cylinder.

## Main definitions and results

* `BarNatan.Underlying.depth`: the function whose zeros are the ellipsoid.
* `BarNatan.Underlying.nonempty_homeomorph_border`: the boundary of the cut off surface.
-/

open Set Metric Topology Function FurtherNotions
open scoped ContDiff

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism

/-- The depth of a point inside the ellipsoid `‖z‖ ^ 2 + (2 * t - 1) ^ 2 = 5`. -/
def depth (p : ℂ × ℝ) : ℝ := 5 - ‖p.1‖ ^ 2 - (2 * p.2 - 1) ^ 2

/-- The depth is a smooth function. -/
theorem contDiff_depth : ContDiff ℝ ∞ depth :=
  (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)).sub
    (((contDiff_const.mul contDiff_snd).sub contDiff_const).pow 2)

/-- The ellipsoid bounds a compact set. -/
theorem isCompact_depth : IsCompact {p | 0 ≤ depth p} := by
  refine ((isCompact_closedBall (0 : ℂ) 3).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 3))
    ).of_isClosed_subset (isClosed_le continuous_const contDiff_depth.continuous) fun p hp => ?_
  have h : 0 ≤ 5 - ‖p.1‖ ^ 2 - (2 * p.2 - 1) ^ 2 := hp
  refine ⟨mem_closedBall_zero_iff.2 ?_, ?_, ?_⟩ <;> nlinarith [norm_nonneg p.1]

/-- The ellipsoid bounds a convex set. -/
theorem convex_depth : Convex ℝ {p | 0 ≤ depth p} := by
  intro p hp q hq a b ha hb hab
  have h1 : 0 ≤ 5 - ‖p.1‖ ^ 2 - (2 * p.2 - 1) ^ 2 := hp
  have h2 : 0 ≤ 5 - ‖q.1‖ ^ 2 - (2 * q.2 - 1) ^ 2 := hq
  have h3 : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h4 : ‖a • p.1 + b • q.1‖ ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
    obtain rfl : b = 1 - a := by linarith
    nlinarith [norm_nonneg (a • p.1 + (1 - a) • q.1), mul_nonneg (mul_nonneg ha hb)
      (sq_nonneg (‖p.1‖ - ‖q.1‖)), sq_nonneg (‖p.1‖ - ‖q.1‖)]
  show 0 ≤ 5 - ‖a • p.1 + b • q.1‖ ^ 2 - (2 * (a * p.2 + b * q.2) - 1) ^ 2
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.2 - q.2)), mul_nonneg ha h1,
    mul_nonneg hb h2]

/-- The box on which shrinking is injective lies inside the ellipsoid. -/
theorem prod_subset_depth : closedBall (0 : ℂ) 2 ×ˢ Icc (0 : ℝ) 1 ⊆ {p | 0 ≤ depth p} := by
  rintro p ⟨h1, h2, h3⟩
  have h1 := mem_closedBall_zero_iff.1 h1
  show 0 ≤ 5 - ‖p.1‖ ^ 2 - (2 * p.2 - 1) ^ 2
  nlinarith [norm_nonneg p.1]

/-- **Off the inside of the box** there is a ray of constant shrunk position along which the depth
decreases. -/
theorem exists_ray {p : ℂ × ℝ} (h : 2 ≤ ‖p.1‖ ∨ p.2 ≤ 0 ∨ 1 ≤ p.2) :
    ∃ (v : ℂ × ℝ) (c : ℝ), 0 < c ∧ ∀ s : ℝ, 0 ≤ s → shrinkSpace (p + s • v) = shrinkSpace p ∧
      depth (p + s • v) = depth p - ((1 + s) ^ 2 - 1) * c := by
  rcases h with h | h
  · refine ⟨(p.1, 0), ‖p.1‖ ^ 2, by positivity, fun s hs => ?_⟩
    have h1 : p.1 + s • p.1 = (1 + s) • p.1 := by rw [add_smul, one_smul]
    have h2 : ‖(1 + s) • p.1‖ = (1 + s) * ‖p.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    constructor
    · refine Prod.ext ?_ (by simp [shrinkSpace])
      show shrink (p.1 + s • p.1) = shrink p.1
      rw [h1, shrink_of_ge h, shrink_of_ge (by rw [h2]; nlinarith), h2, smul_smul]
      congr 1
      field_simp
    · simp only [depth, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_zero,
        add_zero, h1, h2]
      ring
  · refine ⟨(0, p.2 - 1 / 2), (2 * p.2 - 1) ^ 2, by
      rcases h with h | h <;> nlinarith, fun s hs => ⟨?_, ?_⟩⟩
    · refine Prod.ext (by simp [shrinkSpace]) ?_
      show Real.smoothTransition (p.2 + s * (p.2 - 1 / 2)) = Real.smoothTransition p.2
      rcases h with h | h
      · rw [Real.smoothTransition.zero_of_nonpos h, Real.smoothTransition.zero_of_nonpos]
        nlinarith
      · rw [Real.smoothTransition.one_of_one_le h, Real.smoothTransition.one_of_one_le]
        nlinarith
    · simp only [depth, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul]
      ring

/-- The ellipsoid is off the inside of the box. -/
theorem or_of_depth_eq_zero {p : ℂ × ℝ} (h : depth p = 0) : 2 ≤ ‖p.1‖ ∨ p.2 ≤ 0 ∨ 1 ≤ p.2 := by
  have h' : 5 - ‖p.1‖ ^ 2 - (2 * p.2 - 1) ^ 2 = 0 := h
  by_contra hn
  simp only [not_or, not_le] at hn
  nlinarith [norm_nonneg p.1, hn.1, hn.2.1, hn.2.2]

/-- Shrinking is injective on the ellipsoid. -/
theorem injOn_depth : InjOn shrinkSpace {p | depth p = 0} := by
  intro p hp q hq e
  have hp : 5 - ‖p.1‖ ^ 2 - (2 * p.2 - 1) ^ 2 = 0 := hp
  have hq : 5 - ‖q.1‖ ^ 2 - (2 * q.2 - 1) ^ 2 = 0 := hq
  have e1 : shrink p.1 = shrink q.1 := congrArg Prod.fst e
  have e2 : Real.smoothTransition p.2 = Real.smoothTransition q.2 := congrArg Prod.snd e
  have hn : ∀ z : ℂ, ‖z‖ < 2 ↔ ‖shrink z‖ < 1 := fun z =>
    ⟨norm_shrink_lt_one, fun h => lt_of_not_ge fun h' => by
      rw [norm_shrink, radialStep_of_ge h'] at h
      norm_num at h⟩
  have hpq : ‖p.1‖ < 2 ↔ ‖q.1‖ < 2 := by rw [hn, hn, e1]
  rcases lt_or_ge ‖p.1‖ 2 with h | h
  · have h1 : p.1 = q.1 := shrink_injOn (mem_closedBall_zero_iff.2 h.le)
      (mem_closedBall_zero_iff.2 (hpq.1 h).le) e1
    refine Prod.ext h1 ?_
    rw [← h1] at hq
    have h2 : 1 < (2 * p.2 - 1) ^ 2 := by nlinarith [norm_nonneg p.1]
    rcases le_or_gt p.2 0 with h3 | h3
    · rw [Real.smoothTransition.zero_of_nonpos h3, eq_comm,
        Real.smoothTransition.zero_iff_nonpos] at e2
      nlinarith
    · have h4 : 1 ≤ p.2 := by nlinarith
      rw [Real.smoothTransition.one_of_one_le h4, eq_comm,
        Real.smoothTransition.eq_one_iff_one_le] at e2
      nlinarith
  · have h' : 2 ≤ ‖q.1‖ := not_lt.1 fun h' => h.not_gt (hpq.2 h')
    have h2 : p.2 = q.2 := FloerTheory.BorderedUniqueness.Lower.strictMonoOn_smoothStep.injOn
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ e2
    rw [← h2] at hq
    have h3 : ‖p.1‖ = ‖q.1‖ := by nlinarith
    rw [shrink_of_ge h, shrink_of_ge h', h3] at e1
    exact Prod.ext (smul_right_injective ℂ (inv_ne_zero (by linarith)) e1) h2

/-- **The boundary of the cut off surface** is the boundary of the surface. -/
theorem nonempty_homeomorph_border {P : Set (ℂ × ℝ)} (hP : IsClosed P) (hb : P ⊆ solidCylinder) :
    Nonempty (↥(shrinkSpace ⁻¹' P ∩ {p | depth p = 0}) ≃ₜ border P) := by
  have hc : IsCompact (shrinkSpace ⁻¹' P ∩ {p | depth p = 0}) :=
    isCompact_depth.of_isClosed_subset ((hP.preimage contDiff_shrinkSpace.continuous).inter
      (isClosed_eq contDiff_depth.continuous continuous_const)) fun p hp => (hp.2 : depth p = 0).ge
  have := isCompact_iff_compactSpace.1 hc
  have hm : ∀ p, depth p = 0 → shrinkSpace p ∉ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun p hp h => by
    obtain ⟨h1, h2, h3⟩ := h
    have h1 := mem_ball_zero_iff.1 h1
    rcases or_of_depth_eq_zero hp with h | h | h
    · rw [shrinkSpace, Prod.map_fst, norm_shrink, radialStep_of_ge h] at h1
      norm_num at h1
    · exact h2.ne' (Real.smoothTransition.zero_of_nonpos h)
    · exact h3.ne (Real.smoothTransition.one_of_one_le h)
  let f : ↥(shrinkSpace ⁻¹' P ∩ {p | depth p = 0}) → border P := fun p =>
    ⟨shrinkSpace p, p.2.1, hm p p.2.2⟩
  have hf : Continuous f := by
    have := contDiff_shrinkSpace.continuous
    fun_prop
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fun p q h => Subtype.ext
    (injOn_depth p.2.2 q.2.2 (congrArg Subtype.val h)), fun y => ?_⟩)⟩
  obtain ⟨y, hy, hy'⟩ := y
  obtain ⟨x, rfl⟩ := range_shrinkSpace.symm.subset (hb hy)
  obtain ⟨p, hp, hpx⟩ := isCollapse_shrinkSpace.exists_eq x
  have hp0 : 2 ≤ ‖p.1‖ ∨ p.2 ≤ 0 ∨ 1 ≤ p.2 := by
    by_contra hn
    simp only [not_or, not_le] at hn
    refine hy' (hpx ▸ ⟨mem_ball_zero_iff.2 (norm_shrink_lt_one hn.1),
      Real.smoothTransition.pos_of_pos hn.2.1, Real.smoothTransition.lt_one_of_lt_one hn.2.2⟩)
  obtain ⟨v, c, hc0, h⟩ := exists_ray hp0
  have hd : 0 ≤ depth p / c := div_nonneg (prod_subset_depth hp) hc0.le
  obtain ⟨h1, h2⟩ := h (√(1 + depth p / c) - 1) (sub_nonneg.2 (Real.one_le_sqrt.2 (by linarith)))
  rw [add_sub_cancel, Real.sq_sqrt (by linarith), add_sub_cancel_left, div_mul_cancel₀ _ hc0.ne',
    sub_self] at h2
  exact ⟨⟨_, mem_preimage.2 (by rwa [h1, hpx]), h2⟩, Subtype.ext (h1.trans hpx)⟩

end BarNatan.Underlying

end
