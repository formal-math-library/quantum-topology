/-
The bands of the model state surface in the coordinates of their boxes.
-/
import Canon.Knot.StateSurface.Proofs.Model.Discs

/-!
# The bands in box coordinates

Over a point `(u, v)` of a box other than its middle, with `u v ≤ 0` and `|u| + |v| ≤ 1`, the band
is at the height `δ β (|u| + |v|) (|u| - |v|) / (|u| + |v|)`. Near the overcrossing arc it falls
strictly from the arc, near the undercrossing arc it rises strictly, and at a slope which tends
to zero towards the ends of the arc.

## Main definitions

* `SkeinStructure.StateSurface.bandHeight`

## Main results

* `SkeinStructure.StateSurface.BoxSystem.mem_band_iff`
* `SkeinStructure.StateSurface.exists_slope_bound`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.mem_surface_iff`
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- The height of a band of height `δ` over the point at distances `a` and `b` along the axes. -/
def bandHeight (δ a b : ℝ) : ℝ := δ * profile (a + b) * ((a - b) / (a + b))

/-- On the first axis a band has the height of the overcrossing arc. -/
theorem bandHeight_zero {δ a : ℝ} (ha : 0 < a) : bandHeight δ a 0 = δ * profile a := by
  simp [bandHeight, ha.ne']

/-- The two axes have opposite heights. -/
theorem bandHeight_swap (δ a b : ℝ) : bandHeight δ b a = -bandHeight δ a b := by
  rw [bandHeight, bandHeight, add_comm b a, show (b - a) = -(a - b) by ring, neg_div]
  ring

/-- On the diagonal of the corner a band is in the plane. -/
theorem bandHeight_self (δ a : ℝ) : bandHeight δ a a = 0 := by simp [bandHeight]

/-- At the corner segment a band is in the plane. -/
theorem bandHeight_eq_zero {δ a b : ℝ} (h : a + b = 1) : bandHeight δ a b = 0 := by
  simp [bandHeight, h, profile_eq_zero]

/-- Near the first axis a band is above the plane. -/
theorem bandHeight_nonneg {δ a b : ℝ} (hδ : 0 < δ) (hb : 0 ≤ b) (hab : b ≤ a) :
    0 ≤ bandHeight δ a b :=
  mul_nonneg (mul_nonneg hδ.le (profile_nonneg _))
    (div_nonneg (sub_nonneg.2 hab) (by linarith))

/-- A band is under the overcrossing arc. -/
theorem bandHeight_le {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    bandHeight δ a b ≤ δ * profile a := by
  have h1 : (a - b) / (a + b) ≤ 1 := (div_le_one hab).2 (by linarith)
  calc bandHeight δ a b ≤ δ * profile (a + b) * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hδ.le (profile_nonneg _))
    _ ≤ δ * profile a := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left
          (profile_le_of_abs_le (by rw [abs_of_nonneg ha, abs_of_nonneg hab.le]; linarith)) hδ.le

/-- The fall of a band from the first axis is strict. -/
theorem bandHeight_strictAnti {δ a b b' : ℝ} (hδ : 0 < δ) (hb : 0 ≤ b) (hbb : b < b')
    (hb' : b' ≤ a) (h1 : a + b' ≤ 1) : bandHeight δ a b' < bandHeight δ a b := by
  have hab : 0 < a + b := by linarith
  have hab' : 0 < a + b' := by linarith
  have hp : 0 < δ * profile (a + b) :=
    mul_pos hδ (profile_pos (by rw [abs_of_pos hab]; linarith))
  have hq : δ * profile (a + b') ≤ δ * profile (a + b) :=
    mul_le_mul_of_nonneg_left
      (profile_le_of_abs_le (by rw [abs_of_pos hab, abs_of_pos hab']; linarith)) hδ.le
  have hr : (a - b') / (a + b') < (a - b) / (a + b) := by
    rw [div_lt_div_iff₀ hab' hab]
    nlinarith
  calc bandHeight δ a b' ≤ δ * profile (a + b) * ((a - b') / (a + b')) :=
        mul_le_mul_of_nonneg_right hq (div_nonneg (by linarith) hab'.le)
    _ < bandHeight δ a b := mul_lt_mul_of_pos_left hr hp

/-- The rise of a band from the second axis is strict. -/
theorem bandHeight_strictMono {δ a a' b : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (haa : a < a')
    (ha' : a' ≤ b) (h1 : a' + b ≤ 1) : bandHeight δ a b < bandHeight δ a' b := by
  rw [bandHeight_swap δ b a, bandHeight_swap δ b a', neg_lt_neg_iff]
  exact bandHeight_strictAnti hδ ha haa ha' (by linarith)

/-- The height of a band is continuous off the middle. -/
theorem continuousOn_bandHeight (δ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => bandHeight δ p.1 p.2) {p | p.1 + p.2 ≠ 0} := by
  have hp : Continuous profile := contDiff_profile.continuous
  exact ((continuous_const.mul (hp.comp (continuous_fst.add continuous_snd))).continuousOn).mul
    ((continuous_fst.sub continuous_snd).continuousOn.div
      (continuous_fst.add continuous_snd).continuousOn fun _ h => h)

/-- Towards the ends of the undercrossing arc the rise of a band has as small a slope as
wanted. -/
theorem exists_slope_bound {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ ζ ∈ Ioo (0 : ℝ) (1 / 2), ∀ w a a', 1 - ζ ≤ w → 0 ≤ a → a ≤ a' → a' ≤ w → a' + w ≤ 1 →
      bandHeight δ a' w - bandHeight δ a w ≤ c * (a' - a) := by
  have hd0 : deriv profile 1 = 0 := IsLocalMin.deriv_eq_zero <| Eventually.of_forall fun u => by
    rw [profile_eq_zero (u := (1 : ℝ)) (by simp)]
    exact profile_nonneg u
  have hp0 : profile 1 = 0 := profile_eq_zero (by simp)
  have hev : ∀ᶠ u in 𝓝 (1 : ℝ), ‖deriv profile u‖ < c / (6 * δ) ∧ profile u < c / (6 * δ) :=
    ((contDiff_profile.continuous_deriv (by simp)).norm.continuousAt.eventually_lt
      continuousAt_const
      (by rw [hd0, norm_zero]; positivity)).and
    (contDiff_profile.continuous.continuousAt.eventually_lt continuousAt_const
      (by rw [hp0]; positivity))
  obtain ⟨η, hη, hsub⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (η / 2) (1 / 4), ⟨lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, fun w a a' hw ha haa ha' h1 => ?_⟩
  have hw2 : 1 / 2 < w := by linarith [min_le_right (η / 2) (1 / 4)]
  have hwη : ∀ u ∈ Icc w 1, ‖deriv profile u‖ < c / (6 * δ) ∧ profile u < c / (6 * δ) :=
    fun u hu => hsub (by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]
      linarith [hu.1, min_le_left (η / 2) (1 / 4)])
  have hlip : |profile (a' + w) - profile (a + w)| ≤ c / (6 * δ) * (a' - a) := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := profile)
      (fun u _ => (contDiff_profile.differentiable (by simp)) u) (fun u hu => (hwη u hu).1.le)
      (convex_Icc w 1) (x := a + w) (y := a' + w) ⟨by linarith, by linarith⟩
      ⟨by linarith, h1⟩
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, show a' + w - (a + w) = a' - a by ring,
      abs_of_nonneg (sub_nonneg.2 haa)] at this
  have hpw : profile (a + w) < c / (6 * δ) := (hwη _ ⟨by linarith, by linarith⟩).2
  have hr1 : (a' - w) / (a' + w) - (a - w) / (a + w) = 2 * w * (a' - a) / ((a' + w) * (a + w)) := by
    field_simp [show a' + w ≠ 0 by linarith, show a + w ≠ 0 by linarith]
    ring
  have hr2 : 2 * w * (a' - a) / ((a' + w) * (a + w)) ≤ 4 * (a' - a) := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 haa)
      (show (0 : ℝ) ≤ 4 * ((a' + w) * (a + w)) - 2 * w by nlinarith)]
  have hr3 : |(a' - w) / (a' + w)| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 (by linarith)), abs_of_nonpos (by linarith),
      abs_of_pos (by linarith)]
    linarith
  have e : bandHeight δ a' w - bandHeight δ a w =
      δ * ((profile (a' + w) - profile (a + w)) * ((a' - w) / (a' + w)) +
        profile (a + w) * ((a' - w) / (a' + w) - (a - w) / (a + w))) := by
    simp only [bandHeight]
    ring
  rw [e, hr1]
  have h2 : (profile (a' + w) - profile (a + w)) * ((a' - w) / (a' + w)) ≤
      c / (6 * δ) * (a' - a) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hr3).trans hlip
  have h3 : profile (a + w) * (2 * w * (a' - a) / ((a' + w) * (a + w))) ≤
      c / (6 * δ) * (4 * (a' - a)) :=
    mul_le_mul hpw.le hr2 (div_nonneg (by nlinarith) (by nlinarith)) (by positivity)
  calc _ ≤ δ * (c / (6 * δ) * (a' - a) + c / (6 * δ) * (4 * (a' - a))) :=
        mul_le_mul_of_nonneg_left (add_le_add h2 h3) hδ.le
    _ = 5 / 6 * (c * (a' - a)) := by field_simp; ring
    _ ≤ c * (a' - a) := by nlinarith

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D) {δ : ℝ}

/-- The band over a box in its coordinates. -/
theorem mem_band_iff (hδ : 0 < δ) (x : D.crossings) {p : ℝ × ℝ} (hp : p ∈ wide) (z : ℝ) :
    lift (X.box x p) z ∈ band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) ↔
      (p = (0, 0) ∧ |z| ≤ δ * profile 0) ∨ (p ≠ (0, 0) ∧ p.1 * p.2 ≤ 0 ∧ |p.1| + |p.2| ≤ 1 ∧
        z = bandHeight δ |p.1| |p.2|) := by
  have hw : ∀ {s τ : ℝ}, s ∈ Icc (-1 : ℝ) 1 → τ ∈ Icc (0 : ℝ) 1 →
      (((1 - τ) * s, -(τ * s)) : ℝ × ℝ) ∈ wide := fun hs hτ =>
    ⟨⟨by nlinarith [hs.1, hs.2, hτ.1, hτ.2], by nlinarith [hs.1, hs.2, hτ.1, hτ.2]⟩,
      by nlinarith [hs.1, hs.2, hτ.1, hτ.2], by nlinarith [hs.1, hs.2, hτ.1, hτ.2]⟩
  constructor
  · rintro ⟨s, hs, τ, hτ, he⟩
    obtain ⟨hq, hz⟩ := lift_inj.1 he
    have hp' := X.injOn_box x hp (hw hs hτ) hq
    subst hp'
    simp only [profile_neg] at hz
    have hz' : z = δ * profile s * (1 - 2 * τ) := by rw [hz]; ring
    rcases eq_or_ne s 0 with rfl | hs0
    · refine Or.inl ⟨by simp, ?_⟩
      rw [hz', abs_mul, abs_of_nonneg (mul_nonneg hδ.le (profile_nonneg _))]
      exact mul_le_of_le_one_right (mul_nonneg hδ.le (profile_nonneg _))
        (abs_le.2 ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    · have habs : |(1 - τ) * s| + |-(τ * s)| = |s| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hτ.2), abs_of_nonneg hτ.1]
        ring
      refine Or.inr ⟨fun h => hs0 ?_, ?_, ?_, ?_⟩
      · have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [neg_eq_zero] at h1 h2
        linear_combination h1 + h2
      · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hτ.2) hτ.1) (mul_self_nonneg s)]
      · rw [habs]
        exact abs_le.2 hs
      · rw [hz', bandHeight, habs]
        simp only [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 hτ.2), abs_of_nonneg hτ.1]
        rw [show profile |s| = profile s by
            rcases abs_choice s with e | e <;> rw [e]; exact profile_neg s]
        field_simp [abs_ne_zero.2 hs0]
        ring
  · rintro (⟨rfl, hz⟩ | ⟨hp0, hprod, hle, rfl⟩)
    · have hpos : 0 < δ * profile 0 := mul_pos hδ (profile_pos (by simp))
      obtain ⟨a, b⟩ := abs_le.1 hz
      refine ⟨0, ⟨by norm_num, by norm_num⟩, (1 - z / (δ * profile 0)) / 2, ⟨?_, ?_⟩, ?_⟩
      · linarith [(div_le_one hpos).2 b]
      · linarith [(le_div_iff₀ hpos).2 (show -1 * (δ * profile 0) ≤ z by linarith)]
      · simp only [mul_zero, neg_zero, lift_inj, true_and]
        have hz0 : z / (δ * profile 0) * (δ * profile 0) = z := div_mul_cancel₀ z hpos.ne'
        linear_combination -hz0
    · obtain ⟨u, v⟩ := p
      have hsum : |u| + |v| = |u - v| := by
        rcases abs_cases u with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases abs_cases v with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
          rcases abs_cases (u - v) with ⟨c, c'⟩ | ⟨c, c'⟩ <;> nlinarith
      have hne : u - v ≠ 0 := fun h => hp0 (by
        rw [sub_eq_zero] at h
        subst h
        have : u = 0 := mul_self_eq_zero.1 (le_antisymm hprod (mul_self_nonneg u))
        simp [this])
      set τ := -v / (u - v) with hτdef
      have hτeq : τ * (u - v) = -v := div_mul_cancel₀ _ hne
      have hτ0 : 0 ≤ τ := by
        have e : τ * ((u - v) * (u - v)) = -(u * v) + v * v := by linear_combination (u - v) * hτeq
        exact nonneg_of_mul_nonneg_left (by nlinarith) (mul_self_pos.2 hne)
      have hτ1 : τ ≤ 1 := by
        have e : (1 - τ) * ((u - v) * (u - v)) = u * u - u * v := by
          linear_combination -(u - v) * hτeq
        linarith [nonneg_of_mul_nonneg_left (b := (u - v) * (u - v)) (a := 1 - τ) (by nlinarith)
          (mul_self_pos.2 hne)]
      refine ⟨u - v, abs_le.1 (hsum ▸ hle), τ, ⟨hτ0, hτ1⟩, lift_inj.2 ⟨?_, ?_⟩⟩
      · congr 1
        ext
        · simp only []
          linear_combination hτeq
        · simp only []
          linear_combination hτeq
      · have hpe : profile |u - v| = profile (u - v) := by
          rcases abs_choice (u - v) with e | e <;> rw [e]
          exact profile_neg _
        have hu : |u| = (1 - τ) * |u - v| := by
          have hu' : u = (1 - τ) * (u - v) := by linear_combination hτeq
          conv_lhs => rw [hu', abs_mul, abs_of_nonneg (sub_nonneg.2 hτ1)]
        have hv : |v| = τ * |u - v| := by
          conv_lhs => rw [show v = -(τ * (u - v)) by linarith, abs_neg, abs_mul, abs_of_nonneg hτ0]
        simp only [bandHeight, hu, hv, profile_neg]
        rw [show (1 - τ) * |u - v| + τ * |u - v| = |u - v| by ring, hpe]
        field_simp [abs_ne_zero.2 hne]
        ring

namespace StateDiscs

variable {X} (S : X.StateDiscs)

/-- The surface over a box is its band and the discs. -/
theorem mem_surface_iff (x : D.crossings) {p : ℝ × ℝ} (hp : p ∈ wide) (z : ℝ) :
    lift (X.box x p) z ∈ S.surface δ ↔
      (∃ k, X.box x p ∈ S.disc k ∧ z = -S.depth k (X.box x p)) ∨
        lift (X.box x p) z ∈
          band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) := by
  constructor
  · rintro (h | h)
    · obtain ⟨k, w, hw⟩ := mem_iUnion.1 h
      obtain ⟨hq, hz⟩ := lift_inj.1 hw
      exact Or.inl ⟨k, hq ▸ ⟨w, w.2, rfl⟩, by rw [← hz, hq]⟩
    · obtain ⟨y, hy⟩ := mem_iUnion.1 h
      by_cases hyx : y = x
      · exact Or.inr (hyx ▸ hy)
      · obtain ⟨s, hs, τ, hτ, he⟩ := hy
        exact absurd (lift_inj.1 he).1 fun hc => disjoint_left.1 (X.disjoint_box hyx)
          ⟨_, square_subset_wide ⟨⟨by nlinarith [hs.1, hs.2, hτ.1, hτ.2],
            by nlinarith [hs.1, hs.2, hτ.1, hτ.2]⟩, by nlinarith [hs.1, hs.2, hτ.1, hτ.2],
            by nlinarith [hs.1, hs.2, hτ.1, hτ.2]⟩, rfl⟩ ⟨p, hp, hc⟩
  · rintro (⟨k, ⟨w, hw, he⟩, rfl⟩ | h)
    · exact Or.inl (mem_iUnion.2 ⟨k, ⟨w, hw⟩, by rw [discMap, he]⟩)
    · exact Or.inr (mem_iUnion.2 ⟨x, h⟩)

/-- A disc at another height, or not over the point, is away from nearby points of that height. -/
theorem eventually_off_disc (k : Fin S.count) {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (h : q ∈ S.disc k → z ≠ -S.depth k q) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 (q, z),
      p.1 ∈ S.disc k → p.2 ≠ -S.depth k p.1 := by
  by_cases hq : q ∈ S.disc k
  · have hc : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 + S.depth k p.1 :=
      continuous_snd.add ((S.continuous_depth k).comp continuous_fst)
    filter_upwards [(hc.continuousAt (x := (q, z))).eventually_ne
      (show z + S.depth k q ≠ 0 from fun e => h hq (by linarith))] with p hp _ he
    exact hp (by rw [he]; ring)
  · filter_upwards [continuous_fst.continuousAt.eventually
      ((S.isCompact_disc k).isClosed.isOpen_compl.mem_nhds hq)] with p hp hp'
    exact absurd hp' hp

end StateDiscs

end BoxSystem

end SkeinStructure.StateSurface
