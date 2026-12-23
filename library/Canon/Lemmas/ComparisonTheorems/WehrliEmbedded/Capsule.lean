/-
A closed surface in the solid cylinder that is a sphere and has a neck.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.BarNatan.LevelSurface
import Canon.Lemmas.FurtherNotions.AnnularCobordism.CircleRemoval
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SphereWindow

/-!
# The capsule

The capsule is the surface of revolution in the inside of the solid cylinder that consists of a tube
and of two caps.  It is a sphere in one ball, and in another ball it is a neck.  When this neck is
cut, the capsule becomes a pair of spheres, the cut capsule.

## Main results

* `ComparisonTheorems.WehrliEmbedded.isCobordism_capsule`,
  `ComparisonTheorems.WehrliEmbedded.isCobordism_cutCapsule`: both surfaces are cobordisms from the empty
  curve to itself.
* `ComparisonTheorems.WehrliEmbedded.exists_isWindow_capsule`: the capsule is a sphere in a ball.
* `ComparisonTheorems.WehrliEmbedded.exists_isWindow_neck_capsule`: the capsule has a neck, and the cut
  capsule differs from it by the cutting of the neck.
-/

open Set Metric FurtherNotions.AnnularCobordism BarNatan BarNatan.CylinderCobordism
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- The squared radius of one cap, continued by a negative function. -/
def oneCap (s : ℝ) : ℝ :=
  -1 + Real.smoothTransition (8 * s) * (capProfile s + 1)

/-- The function `oneCap` is smooth. -/
theorem contDiff_oneCap : ContDiff ℝ ∞ oneCap :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_capProfile.add contDiff_const))

/-- From `1 / 8` on, `oneCap` is the profile of a cap. -/
theorem oneCap_of_ge {s : ℝ} (h : 1 / 8 ≤ s) : oneCap s = capProfile s := by
  rw [oneCap, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Below `1 / 4` the function `oneCap` is negative. -/
theorem oneCap_neg {s : ℝ} (h : s < 1 / 4) : oneCap s < 0 := by
  rw [oneCap]
  rcases le_or_gt s 0 with h0 | h0
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · have h1 := Real.smoothTransition.le_one (8 * s)
    have h2 := Real.smoothTransition.nonneg (8 * s)
    rw [capProfile_of_le (by nlinarith)]
    nlinarith

/-- From `1 / 2` on, the cap is a tube of radius `1`. -/
theorem oneCap_of_half_le {s : ℝ} (h : 1 / 2 ≤ s) : oneCap s = 1 := by
  rw [oneCap_of_ge (by linarith), capProfile_of_ge (by nlinarith)]

/-- The function `oneCap` is bounded by `3`. -/
theorem oneCap_le_three (s : ℝ) : oneCap s ≤ 3 := by
  rw [oneCap]
  nlinarith [capProfile_le_three s, Real.smoothTransition.le_one (8 * s),
    Real.smoothTransition.nonneg (8 * s)]

/-- Where one cap meets the axis, it is regular. -/
theorem deriv_oneCap_ne_zero {s : ℝ} (h : oneCap s = 0) : s = 1 / 4 ∧ deriv oneCap s ≠ 0 := by
  have h1 : 1 / 4 ≤ s := not_lt.1 fun h1 => (oneCap_neg h1).ne h
  have h2 : oneCap =ᶠ[𝓝 s] capProfile := by
    filter_upwards [Ioi_mem_nhds (show (1 / 8 : ℝ) < s by linarith)] with x hx
    exact oneCap_of_ge (le_of_lt hx)
  have h3 : capProfile s = 0 := h2.eq_of_nhds ▸ h
  refine ⟨?_, h2.deriv_eq ▸ deriv_capProfile_ne_zero h3⟩
  have := sq_eq_of_capProfile_eq_zero h3
  nlinarith

/-- The squared radius of the capsule at the level `t`. -/
def capsuleProfile (t : ℝ) : ℝ :=
  (oneCap (8 * t - 2) + oneCap (6 - 8 * t) - 1) / 4

/-- The **capsule**, a tube closed by two caps. -/
def capsule : Set (ℂ × ℝ) :=
  LevelSurface.surface capsuleProfile

/-- The squared radius of the cut capsule at the level `t`. -/
def cutCapsuleProfile (t : ℝ) : ℝ :=
  capsuleProfile t + (capProfile (16 * t - 8) - 1) / 4

/-- The **cut capsule**, two spheres one above the other. -/
def cutCapsule : Set (ℂ × ℝ) :=
  LevelSurface.surface cutCapsuleProfile

/-- The lower half of the capsule is a cap of half the size. -/
theorem capsuleProfile_of_le {t : ℝ} (h : t ≤ 1 / 2) :
    capsuleProfile t = oneCap (8 * t - 2) / 4 := by
  rw [capsuleProfile, oneCap_of_half_le (s := 6 - 8 * t) (by linarith), add_sub_cancel_right]

/-- The upper half of the capsule is a cap of half the size, turned upside down. -/
theorem capsuleProfile_of_ge {t : ℝ} (h : 1 / 2 ≤ t) :
    capsuleProfile t = oneCap (6 - 8 * t) / 4 := by
  rw [capsuleProfile, oneCap_of_half_le (s := 8 * t - 2) (by linarith), add_sub_cancel_left]

/-- In the middle the capsule is a tube of radius `1 / 2`. -/
theorem capsuleProfile_mid {t : ℝ} (h : |8 * t - 4| ≤ 3 / 2) : capsuleProfile t = 1 / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [capsuleProfile, oneCap_of_half_le (s := 8 * t - 2) (by linarith),
    oneCap_of_half_le (s := 6 - 8 * t) (by linarith), add_sub_cancel_right]

/-- The squared radius of the capsule is a smooth function of the level. -/
theorem contDiff_capsuleProfile : ContDiff ℝ ∞ capsuleProfile :=
  (((contDiff_oneCap.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
    (contDiff_oneCap.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))).sub
      contDiff_const).div_const _

/-- The squared radius of the cut capsule is a smooth function of the level. -/
theorem contDiff_cutCapsuleProfile : ContDiff ℝ ∞ cutCapsuleProfile :=
  contDiff_capsuleProfile.add (((contDiff_capProfile.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub contDiff_const).div_const _)

/-- Where the capsule meets the axis, it is regular. -/
theorem deriv_capsuleProfile_ne_zero {t : ℝ} (h : capsuleProfile t = 0) :
    3 / 2 < |8 * t - 4| ∧ 0 < t ∧ t < 1 ∧ deriv capsuleProfile t ≠ 0 := by
  rcases le_total t (1 / 2) with ht | ht
  · rw [capsuleProfile_of_le ht] at h
    obtain ⟨h1, h2⟩ := deriv_oneCap_ne_zero (s := 8 * t - 2) (by linarith)
    have hd : HasDerivAt capsuleProfile (deriv oneCap (8 * t - 2) * (8 * 1) / 4) t := by
      refine ((((contDiff_oneCap.differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).const_mul 8).sub_const 2))).div_const 4).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show t < 1 / 2 by linarith)] with x hx
      exact capsuleProfile_of_le (le_of_lt hx)
    refine ⟨lt_abs.2 (Or.inr (by linarith)), by linarith, by linarith, ?_⟩
    rw [hd.deriv]
    intro h3
    exact h2 (by linarith)
  · rw [capsuleProfile_of_ge ht] at h
    obtain ⟨h1, h2⟩ := deriv_oneCap_ne_zero (s := 6 - 8 * t) (by linarith)
    have hd : HasDerivAt capsuleProfile (deriv oneCap (6 - 8 * t) * -(8 * 1) / 4) t := by
      refine ((((contDiff_oneCap.differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).const_mul 8).const_sub 6))).div_const 4).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show 1 / 2 < t by linarith)] with x hx
      exact capsuleProfile_of_ge (le_of_lt hx)
    refine ⟨lt_abs.2 (Or.inl (by linarith)), by linarith, by linarith, ?_⟩
    rw [hd.deriv]
    intro h3
    exact h2 (by linarith)

/-- Away from the middle level the capsule and the cut capsule have the same radius. -/
theorem cutCapsuleProfile_of_ge {t : ℝ} (h : 1 / 2 ≤ |16 * t - 8|) :
    cutCapsuleProfile t = capsuleProfile t := by
  rw [cutCapsuleProfile, capProfile_of_le_abs h]
  ring

/-- Around the middle level the cut capsule consists of two caps of half the size. -/
theorem cutCapsuleProfile_mid {t : ℝ} (h : |8 * t - 4| ≤ 3 / 2) :
    cutCapsuleProfile t = capProfile (16 * t - 8) / 4 := by
  rw [cutCapsuleProfile, capsuleProfile_mid h]
  ring

/-- The number `|16 * t - 8|` is twice `|8 * t - 4|`. -/
theorem abs_sixteen_mul (t : ℝ) : |16 * t - 8| = 2 * |8 * t - 4| := by
  rw [show 16 * t - 8 = 2 * (8 * t - 4) by ring, abs_mul, abs_two]

/-- Where the cut capsule meets the axis, it is regular. -/
theorem deriv_cutCapsuleProfile_ne_zero {t : ℝ} (h : cutCapsuleProfile t = 0) :
    0 < t ∧ t < 1 ∧ deriv cutCapsuleProfile t ≠ 0 := by
  have hc : Continuous fun x : ℝ => |8 * x - 4| := by fun_prop
  rcases le_or_gt |8 * t - 4| 1 with ht | ht
  · rw [cutCapsuleProfile_mid (by linarith)] at h
    have h1 : capProfile (16 * t - 8) = 0 := by linarith
    have hd : HasDerivAt cutCapsuleProfile (deriv capProfile (16 * t - 8) * (16 * 1) / 4) t := by
      refine ((((contDiff_capProfile.differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).const_mul 16).sub_const 8))).div_const 4).congr_of_eventuallyEq ?_
      filter_upwards [hc.continuousAt.eventually_lt_const (show |8 * t - 4| < 3 / 2 by linarith)]
        with x hx
      exact cutCapsuleProfile_mid hx.le
    obtain ⟨h2, h3⟩ := abs_le.1 ht
    refine ⟨by linarith, by linarith, ?_⟩
    rw [hd.deriv]
    intro h4
    exact deriv_capProfile_ne_zero h1 (by linarith)
  · rw [cutCapsuleProfile_of_ge (by linarith [abs_sixteen_mul t])] at h
    obtain ⟨-, h1, h2, h3⟩ := deriv_capsuleProfile_ne_zero h
    have h4 : cutCapsuleProfile =ᶠ[𝓝 t] capsuleProfile := by
      filter_upwards [hc.continuousAt.eventually_const_lt (show 1 / 2 < |8 * t - 4| by linarith)]
        with x hx
      exact cutCapsuleProfile_of_ge (by linarith [abs_sixteen_mul x])
    exact ⟨h1, h2, h4.deriv_eq ▸ h3⟩

/-- The squared radius of the capsule is at most `3 / 4`. -/
theorem capsuleProfile_le (t : ℝ) : capsuleProfile t ≤ 3 / 4 := by
  rcases le_total t (1 / 2) with ht | ht
  · rw [capsuleProfile_of_le ht]
    linarith [oneCap_le_three (8 * t - 2)]
  · rw [capsuleProfile_of_ge ht]
    linarith [oneCap_le_three (6 - 8 * t)]

/-- The squared radius of the cut capsule is at most `3 / 4`. -/
theorem cutCapsuleProfile_le (t : ℝ) : cutCapsuleProfile t ≤ 3 / 4 := by
  rcases le_total |8 * t - 4| 1 with ht | ht
  · rw [cutCapsuleProfile_mid (by linarith)]
    linarith [capProfile_le_three (16 * t - 8)]
  · rw [cutCapsuleProfile_of_ge (by linarith [abs_sixteen_mul t])]
    exact capsuleProfile_le t

/-- Up to the level `1 / 4` and from `3 / 4` on the squared radius of the capsule is negative. -/
theorem capsuleProfile_neg {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : capsuleProfile t < 0 := by
  rcases h with h | h
  · rw [capsuleProfile_of_le (by linarith)]
    linarith [oneCap_neg (s := 8 * t - 2) (by linarith)]
  · rw [capsuleProfile_of_ge (by linarith)]
    linarith [oneCap_neg (s := 6 - 8 * t) (by linarith)]

/-- Up to the level `1 / 4` and from `3 / 4` on the cut capsule has a negative squared radius. -/
theorem cutCapsuleProfile_neg {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : cutCapsuleProfile t < 0 := by
  rw [cutCapsuleProfile_of_ge]
  · exact capsuleProfile_neg h
  · rcases h with h | h
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))

/-- The capsule is a cobordism from the empty curve to itself. -/
theorem isCobordism_capsule : IsCobordism ∅ ∅ ∅ capsule := by
  have h := LevelSurface.isCobordism_surface contDiff_capsuleProfile
    (fun t _ => (capsuleProfile_le t).trans_lt (by norm_num)) fun t _ ht =>
      (deriv_capsuleProfile_ne_zero ht).2
  rwa [LevelSurface.setOf_norm_sq_eq_of_neg (capsuleProfile_neg (Or.inl (by norm_num))),
    LevelSurface.setOf_norm_sq_eq_of_neg (capsuleProfile_neg (Or.inr (by norm_num)))] at h

/-- The cut capsule is a cobordism from the empty curve to itself. -/
theorem isCobordism_cutCapsule : IsCobordism ∅ ∅ ∅ cutCapsule := by
  have h := LevelSurface.isCobordism_surface contDiff_cutCapsuleProfile
    (fun t _ => (cutCapsuleProfile_le t).trans_lt (by norm_num)) fun t _ ht =>
      deriv_cutCapsuleProfile_ne_zero ht
  rwa [LevelSurface.setOf_norm_sq_eq_of_neg (cutCapsuleProfile_neg (Or.inl (by norm_num))),
    LevelSurface.setOf_norm_sq_eq_of_neg (cutCapsuleProfile_neg (Or.inr (by norm_num)))] at h

/-- The capsule does not come near the two discs of the cylinder. -/
theorem isVertical_capsule : EmbeddedCob3.IsVertical capsule :=
  LevelSurface.exists_collar (ε := 1 / 4) (by norm_num)
    (fun _ _ h => Or.inr ⟨capsuleProfile_neg (Or.inl h.le),
      capsuleProfile_neg (Or.inl (by norm_num))⟩)
    fun _ h _ => Or.inr ⟨capsuleProfile_neg (Or.inr (by linarith)),
      capsuleProfile_neg (Or.inr (by norm_num))⟩

/-- The cut capsule does not come near the two discs of the cylinder. -/
theorem isVertical_cutCapsule : EmbeddedCob3.IsVertical cutCapsule :=
  LevelSurface.exists_collar (ε := 1 / 4) (by norm_num)
    (fun _ _ h => Or.inr ⟨cutCapsuleProfile_neg (Or.inl h.le),
      cutCapsuleProfile_neg (Or.inl (by norm_num))⟩)
    fun _ h _ => Or.inr ⟨cutCapsuleProfile_neg (Or.inr (by linarith)),
      cutCapsuleProfile_neg (Or.inr (by norm_num))⟩

/-- The capsule is a sphere in a ball. -/
theorem exists_isWindow_capsule : ∃ e : ℂ × ℝ → ℂ × ℝ,
    IsWindow (ball 0 1 ×ˢ Ioo 0 1) e ∧ e '' FurtherNotions.AnnularCobordism.sphere = capsule := by
  obtain ⟨e, he, hes⟩ := exists_sphereWindow
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨place 0 (1 / 2) ∘ e, he.comp (contDiff_place 0 _) (injective_place 0 hr)
    (bijective_fderiv_place 0 hr) fun q hq => ⟨?_, hq.2⟩, ?_⟩
  · have := mem_ball_zero_iff.1 hq.1
    rw [place, zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    linarith
  have key : ∀ (z : ℂ) (t : ℝ), (z, t) ∈ capsule ↔
      |8 * t - 4| < 2 ∧ 4 * ‖z‖ ^ 2 = capProfile (2 - |8 * t - 4|) := fun z t => by
    have h1 : capsuleProfile t = oneCap (2 - |8 * t - 4|) / 4 := by
      rcases le_total t (1 / 2) with h | h
      · rw [capsuleProfile_of_le h, abs_of_nonpos (by linarith)]
        ring_nf
      · rw [capsuleProfile_of_ge h, abs_of_nonneg (by linarith)]
        ring_nf
    have h2 := sq_nonneg ‖z‖
    refine LevelSurface.mem_surface.trans ⟨fun ⟨_, h⟩ => ?_, fun ⟨h3, h⟩ => ?_⟩
    · rw [h1] at h
      have h3 : 1 / 4 ≤ 2 - |8 * t - 4| := not_lt.1 fun h3 => by linarith [oneCap_neg h3]
      rw [oneCap_of_ge (by linarith)] at h
      exact ⟨by linarith, by linarith⟩
    · have h4 : 1 / 4 ≤ 2 - |8 * t - 4| := not_lt.1 fun h4 => by
        rw [capProfile_of_le (by nlinarith)] at h
        nlinarith
      obtain ⟨h5, h6⟩ := abs_lt.1 h3
      refine ⟨⟨?_, by linarith, by linarith⟩, ?_⟩
      · nlinarith [capProfile_le_three (2 - |8 * t - 4|)]
      · rw [h1, oneCap_of_ge (by linarith)]
        linarith
  rw [image_comp, hes]
  ext ⟨z, t⟩
  rw [key]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, hq⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
    refine ⟨h1, ?_⟩
    show 4 * ‖0 + (1 / 2 : ℝ) • q.1‖ ^ 2 = capProfile (2 - |8 * q.2 - 4|)
    rw [zero_add, norm_smul, Real.norm_of_nonneg hr.le, ← h2]
    ring
  · rintro ⟨h1, h2⟩
    refine ⟨((2 : ℝ) • z, t), ⟨h1, ?_⟩, Prod.ext ?_ rfl⟩
    · show ‖(2 : ℝ) • z‖ ^ 2 = capProfile (2 - |8 * t - 4|)
      rw [norm_smul, Real.norm_of_nonneg zero_le_two, ← h2]
      ring
    · show 0 + (1 / 2 : ℝ) • (2 : ℝ) • z = z
      rw [zero_add, smul_smul]
      norm_num

/-- The capsule has a neck, and the cut capsule is the capsule in which this neck is cut. -/
theorem exists_isWindow_neck_capsule : ∃ f : ℂ × ℝ → ℂ × ℝ,
    IsWindow (ball 0 1 ×ˢ Ioo 0 1) f ∧ f ⁻¹' capsule = neck ∧ f ⁻¹' cutCapsule = caps ∧
      capsule \ range f = cutCapsule \ range f ∧ ∀ q, 3 / 8 < (f q).2 := by
  obtain ⟨w, v, he, hw1, hw2, hv1, hv2⟩ := exists_unitNeck
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hv : ∀ t, 0 < v t ∧ v t < 1 := fun t => (he.range_subset (mem_range_self (0, t))).2
  have he' : IsWindow (ball 0 1 ×ˢ Ioo 0 1)
      (place 0 (1 / 2) ∘ squeeze (1 / 4) (3 / 8) ∘ Prod.map w v) := by
    refine (he.comp (O' := ball 0 2 ×ˢ Ioo 0 1) (contDiff_squeeze _ _)
      (injective_squeeze (by norm_num) _) (bijective_fderiv_squeeze (by norm_num) _) fun q hq =>
        ⟨hq.1, ?_⟩).comp (contDiff_place 0 _) (injective_place 0 hr) (bijective_fderiv_place 0 hr)
          fun q hq => ⟨?_, hq.2⟩
    · have := hq.2.1
      have := hq.2.2
      constructor <;> simp only [squeeze] <;> linarith
    · have := mem_ball_zero_iff.1 hq.1
      rw [place, zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      linarith
  set f : ℂ × ℝ → ℂ × ℝ := place 0 (1 / 2) ∘ squeeze (1 / 4) (3 / 8) ∘ Prod.map w v with hf
  have hf1 : ∀ q, ‖(f q).1‖ = ‖w q.1‖ / 2 := fun q => by
    show ‖0 + (1 / 2 : ℝ) • w q.1‖ = _
    rw [zero_add, norm_smul, Real.norm_of_nonneg hr.le]
    ring
  have hf2 : ∀ q, (f q).2 = 1 / 4 * v q.2 + 3 / 8 := fun q => rfl
  have hw : ∀ z c, c ≤ 3 → (‖w z‖ ^ 2 = c ↔ ‖z‖ ^ 2 = c) := fun z c hc => by
    rcases le_or_gt ‖z‖ (7 / 4) with h | h
    · rw [hw1 z h]
    · exact iff_of_false (by nlinarith [hw2 z h]) (by nlinarith)
  have hmid : ∀ q, |8 * (f q).2 - 4| ≤ 3 / 2 := fun q => by
    have := hv q.2
    rw [hf2]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmem : ∀ {ρ : ℝ → ℝ} q, f q ∈ LevelSurface.surface ρ ↔ ‖w q.1‖ ^ 2 = 4 * ρ (f q).2 :=
    fun q => by
      have h1 := he'.range_subset (mem_range_self q)
      refine ⟨fun h => ?_, fun h => ⟨⟨ball_subset_closedBall h1.1, Ioo_subset_Icc_self h1.2⟩, ?_⟩⟩
      · have := h.2
        rw [hf1] at this
        linarith
      · rw [hf1]
        linarith
  refine ⟨f, he', ?_, ?_, ?_, fun q => ?_⟩
  · ext q
    refine (hmem q).trans ?_
    rw [capsuleProfile_mid (hmid q), show (4 * (1 / 4) : ℝ) = 1 by norm_num, hw _ _ (by norm_num)]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
  · ext q
    refine (hmem q).trans ?_
    have h1 : capProfile (16 * (f q).2 - 8) = capProfile q.2 := by
      rw [hf2, show 16 * (1 / 4 * v q.2 + 3 / 8) - 8 = 4 * v q.2 - 2 by ring]
      rcases le_or_gt |q.2| 1 with h | h
      · rw [hv1 _ h]
      · rw [capProfile_of_le_abs (by linarith [hv2 _ h]), capProfile_of_le_abs (by linarith)]
    rw [cutCapsuleProfile_mid (hmid q), h1, mul_div_cancel₀ _ (by norm_num)]
    exact hw _ _ (capProfile_le_three _)
  · ext ⟨z, t⟩
    refine and_congr_left fun hq => ?_
    rw [capsule, cutCapsule, LevelSurface.mem_surface, LevelSurface.mem_surface]
    refine and_congr_right fun _ => ?_
    rcases le_or_gt ‖z‖ (7 / 8) with hz | hz
    · have ht : 1 < |16 * t - 8| := by
        by_contra! ht
        refine hq ⟨((2 : ℝ) • z, 16 * t - 8), Prod.ext ?_ ?_⟩
        · show 0 + (1 / 2 : ℝ) • w ((2 : ℝ) • z) = z
          rw [hw1 _ (by rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith), zero_add,
            smul_smul]
          norm_num
        · show 1 / 4 * v (16 * t - 8) + 3 / 8 = t
          linarith [hv1 _ ht]
      rw [cutCapsuleProfile_of_ge (by linarith)]
    · refine iff_of_false (fun h => ?_) fun h => ?_
      · nlinarith [capsuleProfile_le t]
      · nlinarith [cutCapsuleProfile_le t]
  · rw [hf2]
    linarith [(hv q.2).1]

/-- The lowest point of the capsule. -/
theorem mem_capsule : ((0 : ℂ), (9 / 32 : ℝ)) ∈ capsule := by
  refine LevelSurface.mem_surface.2 ⟨by norm_num, ?_⟩
  rw [capsuleProfile_of_le (by norm_num), oneCap_of_ge (by norm_num),
    capProfile_of_le (by norm_num)]
  norm_num

end ComparisonTheorems.WehrliEmbedded
