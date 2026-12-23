/-
The rectangle of a vertex with its three arms is a disc.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Standard
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Isometry

/-!
# The rectangle with its arms

With the two upper arms leant outwards, the rectangle of a vertex and its three arms is the union
of four convex pieces round the middle, so the rays from the middle straighten it into the round
disc.

## Main definitions

* `Standardisation.leanArms`, `Standardisation.vertexGauge`: the leaning and the gauge.

## Main results

* `Standardisation.nonempty_homeomorph_image_vertexShape`: its embedded images are discs.
-/

noncomputable section

open Set Metric Complex

namespace Standardisation

/-- The upper arms leant outwards. -/
def leanArms (z : ℂ) : ℂ :=
  ⟨z.re + max (z.im - 1 / 2) 0 * max (-1) (min 1 (5 / 2 * z.re)), z.im⟩

/-- The least of the gauges of four convex pieces. -/
def vertexGauge (z : ℂ) : ℝ :=
  min (min (max (|z.re| / (3 / 5)) (|z.im| / (1 / 2)))
      (max (10 * |z.re|) (max (-z.im) (2 * z.im))))
    (min (max (10 * |z.re - z.im|) (max z.im (-2 * z.im)))
      (max (10 * |z.re + z.im|) (max z.im (-2 * z.im))))

/-- The straightening of the rectangle with its arms. -/
def straighten (z : ℂ) : ℂ := (vertexGauge (leanArms z) / ‖leanArms z‖) • leanArms z

/-- The rectangle with its three arms. -/
theorem mem_vertexShape {z : ℂ} : z ∈ stateRect ∪ ⋃ k, armRect k ↔
    (|z.re| ≤ 3 / 5 ∧ |z.im| ≤ 1 / 2) ∨ (|z.re| ≤ 1 / 10 ∧ -z.im ∈ Icc (1 / 2 : ℝ) 1) ∨
      (|z.re - 1 / 2| ≤ 1 / 10 ∧ z.im ∈ Icc (1 / 2 : ℝ) 1) ∨
      (|z.re + 1 / 2| ≤ 1 / 10 ∧ z.im ∈ Icc (1 / 2 : ℝ) 1) := by
  simp [stateRect, armRect, mem_reProdIm, abs_le, Fin.exists_fin_succ, slotX, slotSign]
  constructor <;> rintro (h | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
  all_goals first
    | exact .inl h
    | exact .inr (.inl ⟨⟨by linarith, by linarith⟩, h3⟩)
    | exact .inr (.inr (.inl ⟨⟨by linarith, by linarith⟩, h3⟩))
    | exact .inr (.inr (.inr ⟨⟨by linarith, by linarith⟩, h3⟩))

/-- The leant shape is the gauge up to `1`. -/
theorem vertexGauge_leanArms_le_one {z : ℂ} :
    vertexGauge (leanArms z) ≤ 1 ↔ z ∈ stateRect ∪ ⋃ k, armRect k := by
  rw [mem_vertexShape]
  have hten : ∀ a : ℝ, 10 * |a| ≤ 1 ↔ -(1 / 10) ≤ a ∧ a ≤ 1 / 10 := fun a => by
    rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 10), abs_le]
  simp only [vertexGauge, leanArms, hten, min_le_iff, max_le_iff,
    div_le_one (by norm_num : (0 : ℝ) < 3 / 5),
    div_le_one (by norm_num : (0 : ℝ) < 1 / 2), abs_le, mem_Icc]
  rcases le_or_gt z.im (1 / 2) with h | h
  · rw [max_eq_right (by linarith), zero_mul, add_zero]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact .inl ⟨h1, h2⟩
      · by_cases h4 : -(1 / 2) ≤ z.im
        · exact .inl ⟨⟨by linarith, by linarith⟩, h4, h⟩
        · exact .inr (.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      · exact .inl ⟨⟨by linarith, by linarith⟩, by linarith, h⟩
      · exact .inl ⟨⟨by linarith, by linarith⟩, by linarith, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact .inl (.inl ⟨h1, h2⟩)
      · exact .inl (.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      · exact .inl (.inl ⟨⟨by linarith, by linarith⟩, by linarith, h⟩)
      · exact .inl (.inl ⟨⟨by linarith, by linarith⟩, by linarith, h⟩)
  · rw [max_eq_left (by linarith : 0 ≤ z.im - 1 / 2)]
    rcases le_or_gt (2 / 5) z.re with hx | hx
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      constructor
      · rintro ((⟨-, -, h2⟩ | ⟨-, -, h3⟩) | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · linarith
        · linarith
        · exact .inr (.inr (.inl ⟨⟨by linarith, by linarith⟩, h.le, h2⟩))
        · linarith
      · rintro (⟨-, -, h2⟩ | ⟨-, h2, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, -, -⟩)
        · linarith
        · linarith
        · exact .inr (.inl ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩)
        · linarith
    rcases le_or_gt z.re (-(2 / 5)) with hx' | hx'
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      constructor
      · rintro ((⟨-, -, h2⟩ | ⟨-, -, h3⟩) | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · linarith
        · linarith
        · linarith
        · exact .inr (.inr (.inr ⟨⟨by linarith, by linarith⟩, h.le, h2⟩))
      · rintro (⟨-, -, h2⟩ | ⟨-, h2, -⟩ | ⟨h1, -, -⟩ | ⟨h1, h2, h3⟩)
        · linarith
        · linarith
        · linarith
        · exact .inr (.inr ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩)
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    constructor
    · rintro ((⟨-, -, h2⟩ | ⟨-, -, h3⟩) | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exfalso
      · linarith
      · linarith
      · nlinarith
      · nlinarith
    · rintro (⟨-, -, h2⟩ | ⟨-, h2, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩) <;> exfalso <;> linarith

/-- The gauge is homogeneous. -/
theorem vertexGauge_smul {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    vertexGauge (a • z) = a * vertexGauge z := by
  simp only [vertexGauge, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
    add_zero]
  rw [mul_min_of_nonneg _ _ ha, mul_min_of_nonneg _ _ ha, mul_min_of_nonneg _ _ ha,
    mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ ha,
    mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ ha,
    mul_max_of_nonneg _ _ ha]
  congr 2 <;>
    simp only [← mul_sub, ← mul_add, abs_mul, abs_of_nonneg ha] <;> ring_nf

/-- The gauge vanishes at the middle alone. -/
theorem vertexGauge_pos {z : ℂ} (hz : z ≠ 0) : 0 < vertexGauge z := by
  by_contra h
  simp only [not_lt, vertexGauge, min_le_iff, max_le_iff] at h
  refine hz (Complex.ext ?_ ?_) <;> simp only [zero_re, zero_im] <;>
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  all_goals
    linarith [abs_nonneg z.re, abs_nonneg z.im, le_abs_self z.re, neg_abs_le z.re,
      le_abs_self z.im, neg_abs_le z.im, le_abs_self (z.re - z.im), neg_abs_le (z.re - z.im),
      le_abs_self (z.re + z.im), neg_abs_le (z.re + z.im)]

/-- The gauge is continuous. -/
theorem continuous_vertexGauge : Continuous vertexGauge := by
  unfold vertexGauge
  fun_prop

/-- The leaning is continuous. -/
theorem continuous_leanArms : Continuous leanArms := by
  have h : leanArms = fun z : ℂ => equivRealProdCLM.symm
      (z.re + max (z.im - 1 / 2) 0 * max (-1) (min 1 (5 / 2 * z.re)), z.im) :=
    funext fun z => (Complex.ext (by simp [leanArms]) (by simp [leanArms]))
  rw [h]
  fun_prop

/-- The leaning is injective. -/
theorem injective_leanArms : Function.Injective leanArms := by
  intro z w h
  simp only [leanArms, Complex.mk.injEq] at h
  obtain ⟨hx, hy⟩ := h
  refine Complex.ext ?_ hy
  rw [hy] at hx
  rcases lt_trichotomy z.re w.re with e | e | e
  · linarith [mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl
      (by linarith : 5 / 2 * z.re ≤ 5 / 2 * w.re)) : max (-1) (min 1 (5 / 2 * z.re)) ≤ _)
      (le_max_right (w.im - 1 / 2) 0)]
  · exact e
  · linarith [mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl
      (by linarith : 5 / 2 * w.re ≤ 5 / 2 * z.re)) : max (-1) (min 1 (5 / 2 * w.re)) ≤ _)
      (le_max_right (w.im - 1 / 2) 0)]

/-- Distances under the straightening. -/
theorem norm_straighten (z : ℂ) : ‖straighten z‖ = vertexGauge (leanArms z) := by
  rcases eq_or_ne (leanArms z) 0 with h | h
  · simp [straighten, h, vertexGauge]
  · rw [straighten, norm_smul, Real.norm_of_nonneg (div_nonneg (vertexGauge_pos h).le
      (norm_nonneg _)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

/-- The straightening is continuous. -/
theorem continuous_straighten : Continuous straighten := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne (leanArms z) 0 with h | h
  · have h0 : straighten z = 0 := by simp [straighten, h]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_straighten]
    have := (continuous_vertexGauge.comp continuous_leanArms).tendsto z
    rwa [Function.comp_apply, h, show vertexGauge 0 = 0 by simp [vertexGauge]] at this
  · exact ((continuous_vertexGauge.comp continuous_leanArms).continuousAt.div
      continuous_leanArms.norm.continuousAt (norm_ne_zero_iff.2 h)).smul
      continuous_leanArms.continuousAt

/-- The straightening is injective. -/
theorem injective_straighten : Function.Injective straighten := by
  intro z w h
  refine injective_leanArms ?_
  have hn := congrArg norm h
  rw [norm_straighten, norm_straighten] at hn
  rcases eq_or_ne (leanArms z) 0 with hz | hz
  · by_contra hne
    have hw : leanArms w ≠ 0 := fun e => hne (hz.trans e.symm)
    rw [hz] at hn
    linarith [vertexGauge_pos hw, show vertexGauge 0 = 0 by simp [vertexGauge]]
  · have hw : leanArms w ≠ 0 := fun e => by
      rw [e] at hn
      linarith [vertexGauge_pos hz, show vertexGauge 0 = 0 by simp [vertexGauge]]
    have hu : leanArms z = (‖leanArms z‖ / ‖leanArms w‖) • leanArms w := by
      have h' := congrArg (fun y => (‖leanArms z‖ / vertexGauge (leanArms z)) • y) h
      simp only [straighten, smul_smul] at h'
      rwa [← hn, div_mul_div_cancel₀ (vertexGauge_pos hz).ne',
        div_self (norm_ne_zero_iff.2 hz), one_smul,
        div_mul_div_cancel₀ (vertexGauge_pos hz).ne'] at h'
    have ha : 0 ≤ ‖leanArms z‖ / ‖leanArms w‖ := by positivity
    have := congrArg vertexGauge hu
    rw [vertexGauge_smul ha, hn] at this
    rw [hu, show ‖leanArms z‖ / ‖leanArms w‖ = 1 from
      mul_right_cancel₀ (vertexGauge_pos hw).ne' (by rw [one_mul]; exact this.symm), one_smul]

/-- The straightening takes every value. -/
theorem surjective_straighten : Function.Surjective straighten := by
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · have h0 : leanArms 0 = 0 := Complex.ext (by simp [leanArms]) (by simp [leanArms])
    exact ⟨0, by simp [straighten, h0]⟩
  · set u := (‖y‖ / vertexGauge y) • y with hu
    have hx : ∀ x : ℝ, ∃ t : ℝ, t + max (u.im - 1 / 2) 0 * max (-1) (min 1 (5 / 2 * t)) = x := by
      intro x
      have hc : (0 : ℝ) ≤ max (u.im - 1 / 2) 0 := le_max_right _ _
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc
        (show x - max (u.im - 1 / 2) 0 ≤ x + max (u.im - 1 / 2) 0 by linarith)
        (f := fun t => t + max (u.im - 1 / 2) 0 * max (-1) (min 1 (5 / 2 * t))) (by fun_prop)
        (show x ∈ _ from ⟨by
            have := max_le (show (-1 : ℝ) ≤ 1 by norm_num)
              (min_le_left 1 (5 / 2 * (x - max (u.im - 1 / 2) 0)))
            nlinarith, by
            have := le_max_left (-1 : ℝ) (min 1 (5 / 2 * (x + max (u.im - 1 / 2) 0)))
            nlinarith⟩)
      exact ⟨t, ht⟩
    obtain ⟨t, ht⟩ := hx u.re
    have hl : leanArms ⟨t, u.im⟩ = u := Complex.ext ht rfl
    have hg := vertexGauge_pos hy
    refine ⟨⟨t, u.im⟩, ?_⟩
    rw [straighten, hl, hu, vertexGauge_smul (by positivity), norm_smul,
      Real.norm_of_nonneg (by positivity), smul_smul,
      show ‖y‖ / vertexGauge y * vertexGauge y / (‖y‖ / vertexGauge y * ‖y‖) *
        (‖y‖ / vertexGauge y) = 1 by
        have := norm_ne_zero_iff.2 hy
        field_simp, one_smul]

/-- **An embedded image of the rectangle with its arms is a disc.** -/
theorem nonempty_homeomorph_image_vertexShape {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℂ → X} (hf : ContinuousOn f (stateRect ∪ ⋃ k, armRect k))
    (hi : InjOn f (stateRect ∪ ⋃ k, armRect k)) :
    Nonempty (f '' (stateRect ∪ ⋃ k, armRect k) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  set S := stateRect ∪ ⋃ k, armRect k with hS
  set T := fun z => Complex.orthonormalBasisOneI.repr (straighten z) with hT
  have hTc : Continuous T := Complex.orthonormalBasisOneI.repr.continuous.comp continuous_straighten
  have hTi : Function.Injective T :=
    Complex.orthonormalBasisOneI.repr.injective.comp injective_straighten
  have himg : T '' S = closedBall 0 1 := by
    ext y
    obtain ⟨z, rfl⟩ : ∃ z, T z = y :=
      (Complex.orthonormalBasisOneI.repr.surjective.comp surjective_straighten) y
    rw [hTi.mem_set_image, mem_closedBall_zero_iff, hT, LinearIsometryEquiv.norm_map,
      norm_straighten, vertexGauge_leanArms_le_one]
  have hcpt : IsCompact S := by
    refine (isCompact_Icc.reProdIm isCompact_Icc).union (isCompact_iUnion fun k => ?_)
    refine ((isCompact_Icc (a := slotX k - 1 / 10) (b := slotX k + 1 / 10)).reProdIm
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset ?_ fun z hz => ?_
    · exact (isClosed_le (f := fun z : ℂ => |z.re - slotX k|) (by fun_prop) continuous_const).inter
        (isClosed_Icc.preimage (f := fun z : ℂ => slotSign k * z.im) (by fun_prop))
    · obtain ⟨h1, h2, h3⟩ := hz
      obtain ⟨h4, h5⟩ := abs_le.1 h1
      refine mem_reProdIm.2 ⟨⟨by linarith, by linarith⟩, ?_⟩
      fin_cases k <;> simp [slotSign] at h2 h3 <;> constructor <;> linarith
  have : CompactSpace S := isCompact_iff_compactSpace.1 hcpt
  have hTS : Function.Injective (fun z : S => T z) := hTi.comp Subtype.val_injective
  have hfS : Function.Injective (fun z : S => f z) := fun a b h => Subtype.ext (hi a.2 b.2 h)
  have eT := ((hTc.comp continuous_subtype_val).isClosedEmbedding hTS).isEmbedding.toHomeomorph
  have ef := ((continuousOn_iff_continuous_domRestrict.1 hf).isClosedEmbedding
    hfS).isEmbedding.toHomeomorph
  refine ⟨((Homeomorph.setCongr ?_).trans (ef.symm.trans eT)).trans (Homeomorph.setCongr ?_)⟩
  · exact (range_domRestrict f S).symm
  · rw [← himg]
    exact (range_comp T Subtype.val).trans (by rw [Subtype.range_coe])

end Standardisation

end
