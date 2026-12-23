/-
A side flow continued into the tube.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.TubeField
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Trapping
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A side flow continued into the tube

In a thin shell inside the tube the field of a side flow is changed to the field with a source and
a sink on the knot.  For a thin enough shell the two halves of the tube given by the sign trap the
orbits, and a combination of sign and height is a Lyapunov function on each.

## Main definitions and results

* `Canon.Sutured.blendField`: the continued field.
* `Canon.Sutured.exists_blend`: a shell in which it traps the orbits; its zeros.
-/

noncomputable section

open Set Filter Function Real Bridge
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1}

/-- The weight of the side: one from `-δ / 2` on and zero up to `-δ`. -/
def shellWeight (δ t : ℝ) : ℝ := smoothTransition (2 * (t + δ) / δ)

/-- The weight at the two ends of the shell. -/
theorem shellWeight_eq {δ t : ℝ} (hδ : 0 < δ) :
    (-δ / 2 ≤ t → shellWeight δ t = 1) ∧ (t ≤ -δ → shellWeight δ t = 0) :=
  ⟨fun h => smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith),
    fun h => smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)⟩

/-- The field of the side continued into the tube by the model field. -/
def blendField (T : Knot.Tube K) (X : M.carrier → E3) (h : M.carrier → ℝ) (δ : ℝ)
    (x : M.carrier) : E3 :=
  X x + (1 - shellWeight δ (h x)) • (tubeField T x - X x)

variable {T : Knot.Tube K} {X : M.carrier → E3} {h : M.carrier → ℝ} {δ : ℝ}

/-- Outside the shell the continued field is one of the two. -/
theorem blendField_eq (hδ : 0 < δ) {x : M.carrier} :
    (-δ / 2 ≤ h x → blendField T X h δ x = X x) ∧
      (h x ≤ -δ → blendField T X h δ x = tubeField T x) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [blendField, (shellWeight_eq hδ).1 hx, sub_self, zero_smul, add_zero]
  · rw [blendField, (shellWeight_eq hδ).2 hx, sub_zero, one_smul, add_sub_cancel]

/-- The rate along the continued field. -/
theorem rateAlong_blendField (u : M.carrier → ℝ) (x : M.carrier) :
    rateAlong (blendField T X h δ) u x = shellWeight δ (h x) * rateAlong X u x +
      (1 - shellWeight δ (h x)) * rateAlong (tubeField T) u x := by
  have key : ∀ (L : E3 →L[ℝ] ℝ) (v w : E3) (c : ℝ),
      L (v + (1 - c) • (w - v)) = c * L v + (1 - c) * L w := fun L v w c => by
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    ring
  exact key (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x) (X x) (tubeField T x) (shellWeight δ (h x))

namespace IsExteriorSide

variable {r : ℝ} {s : M.carrier → ℝ} (he : IsExteriorSide T r h s)
include he

/-- The continued field is smooth. -/
theorem contMDiff_blendField (hδ : 0 < δ)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier)) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, blendField T X h δ x⟩ : TangentBundle (𝓡 3) M.carrier) := by
  intro x
  by_cases hx : h x ≤ -δ / 2
  · obtain ⟨y, rfl, -⟩ := he.exists_coords (show h x ≤ 0 by linarith)
    have hw : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => 1 - shellWeight δ (h z)) (tubeParam T y) := by
      have hs : ContDiff ℝ ∞ (fun t : ℝ => 1 - shellWeight δ t) := by
        unfold shellWeight
        exact contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))
      exact (hs.contMDiff.comp he.contMDiff_height).contMDiffAt
    exact (hX _).add_section (hw.smul_section ((contMDiffAt_tubeField T y).sub_section (hX _)))
  · refine (hX x).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const he.contMDiff_height.continuous).mem_nhds
      (not_le.1 hx)] with z (hz : -δ / 2 < h z)
    rw [(blendField_eq hδ).1 hz.le]

/-- Along the model field a combination of sign and height does not decrease on either half of
the tube, and it is at rest only at the two zeros on the knot. -/
theorem rate_tubeField {κ : ℝ} (hκ : 0 < κ) {x : M.carrier} (hx : h x ≤ 0) :
    (0 ≤ s x →
      0 ≤ κ * rateAlong (tubeField T) s x - rateAlong (tubeField T) h x ∧
      (κ * rateAlong (tubeField T) s x - rateAlong (tubeField T) h x = 0 →
        x = tubeParam T (axisPoint 0) ∨ x = tubeParam T (axisPoint π))) ∧
    (s x ≤ 0 →
      0 ≤ κ * rateAlong (tubeField T) s x + rateAlong (tubeField T) h x ∧
      (κ * rateAlong (tubeField T) s x + rateAlong (tubeField T) h x = 0 →
        x = tubeParam T (axisPoint 0) ∨ x = tubeParam T (axisPoint π))) ∧
    (s x = 0 → 0 < rateAlong (tubeField T) s x) := by
  obtain ⟨y, rfl, hy, -, hs⟩ := he.exists_coords hx
  rw [he.rateAlong_tubeField_height hy, he.rateAlong_tubeField_sign hy, hs]
  have hρ : 0 ≤ radialSq y := by unfold radialSq; positivity
  have hsq := sin_sq_add_cos_sq (y 0)
  have hend : sin (y 0) = 0 → radialSq y = 0 →
      tubeParam T y = tubeParam T (axisPoint 0) ∨ tubeParam T y = tubeParam T (axisPoint π) := by
    intro h1 h2
    obtain ⟨i, k, hi, rfl⟩ := exists_periodShift_axisPoint h1 h2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl <;>
      simp [tubeParam_periodShift]
  refine ⟨fun hsx => ?_, fun hsx => ?_, fun hsx => ?_⟩
  · have h2 : 0 ≤ -cos (y 0) * radialSq y := mul_nonneg hsx hρ
    refine ⟨by nlinarith [mul_nonneg hκ.le (sq_nonneg (sin (y 0)))], fun h0 => ?_⟩
    have h1 : κ * sin (y 0) ^ 2 = 0 := by nlinarith [mul_nonneg hκ.le (sq_nonneg (sin (y 0)))]
    have hsin : sin (y 0) = 0 := by simpa [hκ.ne'] using h1
    refine hend hsin ((mul_eq_zero.1 (show cos (y 0) * radialSq y = 0 by nlinarith)).resolve_left
      fun hc => ?_)
    rw [hsin, hc] at hsq
    norm_num at hsq
  · have h2 : 0 ≤ cos (y 0) * radialSq y := mul_nonneg (by linarith) hρ
    refine ⟨by nlinarith [mul_nonneg hκ.le (sq_nonneg (sin (y 0)))], fun h0 => ?_⟩
    have h1 : κ * sin (y 0) ^ 2 = 0 := by nlinarith [mul_nonneg hκ.le (sq_nonneg (sin (y 0)))]
    have hsin : sin (y 0) = 0 := by simpa [hκ.ne'] using h1
    refine hend hsin ((mul_eq_zero.1 (show cos (y 0) * radialSq y = 0 by nlinarith)).resolve_left
      fun hc => ?_)
    rw [hsin, hc] at hsq
    norm_num at hsq
  · rw [neg_eq_zero.1 hsx] at hsq
    nlinarith

/-- Points below the level with a sign are limits of points strictly so. -/
theorem dense_halves :
    ({x | h x ≤ 0 ∧ 0 ≤ s x} ⊆ closure {x | h x < 0 ∧ 0 < s x}) ∧
      {x | h x ≤ 0 ∧ s x ≤ 0} ⊆ closure {x | h x < 0 ∧ s x < 0} := by
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ x, h x ≤ 0 → 0 ≤ σ * s x →
      x ∈ closure {z | h z < 0 ∧ 0 < σ * s z} := by
    intro σ hσ x hx hsx
    obtain ⟨y, rfl, hy, hhy, hsy⟩ := he.exists_coords hx
    set c : ℝ → E3 := fun ε =>
      WithLp.toLp 2 ![y 0 + σ * ε * sin (y 0), (1 - ε) * y 1, (1 - ε) * y 2] with hc
    have hcc : Continuous c := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
      fin_cases l <;> simp <;> fun_prop
    have hc0 : c 0 = y := by
      ext l
      fin_cases l <;> simp [hc]
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun ε => tubeParam T (c ε)) ?_ ?_
    · rw [← hc0]
      exact ((contMDiff_tubeParam T).continuous.comp hcc).continuousWithinAt
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      have hρ : radialSq (c ε) = (1 - ε) ^ 2 * radialSq y := by
        simp [hc, radialSq]
        ring
      have hρ0 : 0 ≤ radialSq y := by unfold radialSq; positivity
      have hle : radialSq y ≤ r ^ 2 := by linarith
      have h1 : radialSq (c ε) < r ^ 2 := by
        rw [hρ]
        have h2 : (1 - ε) ^ 2 < 1 := by nlinarith [hε.1, hε.2]
        have := pow_two_pos_of_ne_zero he.radius_pos.ne'
        nlinarith [mul_nonneg (sq_nonneg (1 - ε)) (sub_nonneg.2 hle),
          mul_pos (sub_pos.2 h2) this]
      have h4 : radialSq (c ε) ≤ (2 * r) ^ 2 := by nlinarith
      refine ⟨by rw [he.height_tube h4]; linarith, ?_⟩
      rw [he.sign_tube h4, show c ε 0 = y 0 + σ * ε * sin (y 0) by simp [hc]]
      rw [hsy] at hsx
      set η := ε * sin (y 0)
      have hη : |η| ≤ 1 := by
        rw [abs_mul, abs_of_pos hε.1]
        exact mul_le_one₀ hε.2.le (abs_nonneg _) (abs_sin_le_one _)
      have hη1 := abs_le.1 hη
      have hcos : 0 < cos η := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three],
        by linarith [pi_gt_three]⟩
      have hsign : 0 ≤ sin (y 0) * sin η ∧ (sin (y 0) ≠ 0 → 0 < sin (y 0) * sin η) := by
        rcases lt_trichotomy (sin (y 0)) 0 with hlt | heq | hgt
        · have : sin η < 0 := sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hε.1 hlt)
            (by linarith [pi_gt_three])
          exact ⟨(mul_pos_of_neg_of_neg hlt this).le, fun _ => mul_pos_of_neg_of_neg hlt this⟩
        · exact ⟨by simp [heq], fun h0 => absurd heq h0⟩
        · have : 0 < sin η := sin_pos_of_pos_of_lt_pi (mul_pos hε.1 hgt) (by linarith [pi_gt_three])
          exact ⟨(mul_pos hgt this).le, fun _ => mul_pos hgt this⟩
      have hval : σ * -cos (y 0 + σ * ε * sin (y 0)) =
          σ * -cos (y 0) * cos η + sin (y 0) * sin η := by
        rw [show σ * ε * sin (y 0) = σ * η by ring]
        rcases hσ with rfl | rfl
        · rw [one_mul, one_mul, cos_add, one_mul]
          ring
        · rw [neg_one_mul η, cos_add, cos_neg, sin_neg]
          ring
      rw [hval]
      rcases eq_or_ne (sin (y 0)) 0 with hs0 | hs0
      · have hne : σ * -cos (y 0) ≠ 0 := by
          have h := sin_sq_add_cos_sq (y 0)
          rw [hs0] at h
          refine mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (neg_ne_zero.2 fun hc => ?_)
          rw [hc] at h
          norm_num at h
        linarith [mul_pos (lt_of_le_of_ne hsx (Ne.symm hne)) hcos, hsign.1]
      · linarith [mul_nonneg hsx hcos.le, hsign.2 hs0]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simpa using key 1 (Or.inl rfl) x hx.1 (by simpa using hx.2)
  · simpa using key (-1) (Or.inr rfl) x hx.1 (by simpa using hx.2)

end IsExteriorSide

/-- A side flow on the outside of a tube has a continuation into the tube which traps the orbits
and whose zeros there are the two on the knot. -/
theorem exists_blend {r : ℝ} {s : M.carrier → ℝ} (he : IsExteriorSide T r h s)
    (F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s) :
    ∃ δ κ : ℝ, 0 < δ ∧ δ < r ^ 2 ∧ IsTrapping (blendField T F.field h δ) h s F.height κ ∧
      ∀ x, h x < 0 → blendField T F.field h δ x = 0 →
        x = tubeParam T (axisPoint 0) ∨ x = tubeParam T (axisPoint π) := by
  have hh := he.contMDiff_height.continuous
  have hs := he.contMDiff_sign.continuous
  set a := fun x => rateAlong F.field s x
  set b := fun x => rateAlong F.field h x
  have ha : Continuous a := continuous_differential_apply F.contMDiff_field he.contMDiff_sign
  have hb : Continuous b := continuous_differential_apply F.contMDiff_field he.contMDiff_height
  obtain ⟨c, -, hc⟩ := F.rate_edge
  -- the weight of the sign
  set κs : ℕ → ℝ := fun n => 1 / (n + 1)
  set U : ℕ → Set M.carrier := fun n =>
    ({x | s x < 0} ∪ {x | 0 < κs n * a x - b x}) ∩ ({x | 0 < s x} ∪ {x | 0 < κs n * a x + b x})
  have hUo : ∀ n, IsOpen (U n) := fun n =>
    ((isOpen_lt hs continuous_const).union
      (isOpen_lt continuous_const ((continuous_const.mul ha).sub hb))).inter
    ((isOpen_lt continuous_const hs).union
      (isOpen_lt continuous_const ((continuous_const.mul ha).add hb)))
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover (fun n => {x | h x ≠ 0} ∪ U n)
    (fun n => (isOpen_ne_fun hh continuous_const).union (hUo n))
    (fun x _ => by
      by_cases hx : h x = 0
      · obtain ⟨hcx, hbx⟩ := hc x hx
        rcases lt_trichotomy (s x) 0 with hs' | hs' | hs'
        · obtain ⟨n, hn⟩ := exists_nat_gt (|a x| / b x)
          have hb' : 0 < b x := by simp only [b, hbx]; nlinarith
          refine mem_iUnion.2 ⟨n, Or.inr ⟨Or.inl hs', Or.inr ?_⟩⟩
          rw [div_lt_iff₀ hb'] at hn
          show 0 < 1 / ((n : ℝ) + 1) * a x + b x
          rw [show 1 / ((n : ℝ) + 1) * a x + b x = (a x + ((n : ℝ) + 1) * b x) / ((n : ℝ) + 1) by
            field_simp]
          exact div_pos (by nlinarith [neg_abs_le (a x)]) (by positivity)
        · have ha' : 0 < a x := F.rate_sign x hx hs'
          have hb' : b x = 0 := by simp [b, hbx, hs']
          refine mem_iUnion.2 ⟨0, Or.inr ⟨Or.inr ?_, Or.inr ?_⟩⟩ <;> simp [κs, hb', ha']
        · obtain ⟨n, hn⟩ := exists_nat_gt (|a x| / -b x)
          have hb' : 0 < -b x := by simp only [b, hbx, neg_neg]; exact mul_pos hcx hs'
          refine mem_iUnion.2 ⟨n, Or.inr ⟨Or.inr ?_, Or.inl hs'⟩⟩
          rw [div_lt_iff₀ hb'] at hn
          show 0 < 1 / ((n : ℝ) + 1) * a x - b x
          rw [show 1 / ((n : ℝ) + 1) * a x - b x = (a x - ((n : ℝ) + 1) * b x) / ((n : ℝ) + 1) by
            field_simp]
          exact div_pos (by nlinarith [neg_abs_le (a x)]) (by positivity)
      · exact mem_iUnion.2 ⟨0, Or.inl hx⟩)
    (Monotone.directed_le fun i j hij x hx => by
      by_cases h0 : h x = 0
      · obtain hx | hx := hx
        · exact absurd h0 hx
        obtain ⟨hcx, hbx⟩ := hc x h0
        have hi : 0 < κs i := by positivity
        have hj : 0 < κs j := by positivity
        have hle : κs j ≤ κs i :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
        refine Or.inr ⟨?_, ?_⟩
        · rcases lt_or_ge (s x) 0 with hs' | hs'
          · exact Or.inl hs'
          · have hb' : 0 ≤ -b x := by simp only [b, hbx, neg_neg]; positivity
            have hp : 0 < κs i * a x - b x := hx.1.resolve_left fun hl => absurd hl (not_lt.2 hs')
            refine Or.inr (show 0 < κs j * a x - b x from pos_of_mul_pos_right ?_ hi.le)
            nlinarith [mul_pos hj hp, mul_nonneg (sub_nonneg.2 hle) hb']
        · rcases lt_or_ge 0 (s x) with hs' | hs'
          · exact Or.inl hs'
          · have hb' : 0 ≤ b x := by simp only [b, hbx]; nlinarith
            have hp : 0 < κs i * a x + b x := hx.2.resolve_left fun hl => absurd hl (not_lt.2 hs')
            refine Or.inr (show 0 < κs j * a x + b x from pos_of_mul_pos_right ?_ hi.le)
            nlinarith [mul_pos hj hp, mul_nonneg (sub_nonneg.2 hle) hb']
      · exact Or.inl h0)
  set κ := κs n with hκn
  have hκ : 0 < κ := by positivity
  -- the shell
  set C := {x | h x ≤ 0} \ U n
  have hC : IsCompact C :=
    ((isClosed_le hh continuous_const).sdiff (hUo n)).isCompact
  have hneg : ∀ x ∈ C, h x < 0 := fun x hx =>
    lt_of_le_of_ne hx.1 fun h0 => hx.2 ((hn (mem_univ x)).resolve_left fun hl => hl h0)
  obtain ⟨d, hd, hdC⟩ := hC.exists_forall_le' (f := fun x => -h x) hh.neg.continuousOn
    (a := 0) fun x hx => neg_pos.2 (hneg x hx)
  set δ := min (d / 2) (r ^ 2 / 2)
  have hr2 : 0 < r ^ 2 := pow_pos he.radius_pos 2
  have hδ : 0 < δ := lt_min (half_pos hd) (half_pos hr2)
  have hU : ∀ x, -δ ≤ h x → h x ≤ 0 → x ∈ U n := fun x h1 h2 => by
    by_contra hx
    have := hdC x ⟨h2, hx⟩
    linarith [min_le_left (d / 2) (r ^ 2 / 2)]
  set w := fun x => shellWeight δ (h x)
  have hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hw0 : ∀ x, h x ≤ 0 → w x ≠ 0 → x ∈ U n := fun x hx hne =>
    hU x (le_of_not_ge fun h' => hne ((shellWeight_eq hδ).2 h')) hx
  have hfwd : ∀ x, h x ≤ 0 → 0 ≤ s x → 0 ≤ κ * rateAlong (blendField T F.field h δ) s x -
      rateAlong (blendField T F.field h δ) h x ∧
      (κ * rateAlong (blendField T F.field h δ) s x -
        rateAlong (blendField T F.field h δ) h x = 0 →
          x = tubeParam T (axisPoint 0) ∨ x = tubeParam T (axisPoint π)) := fun x hx hsx => by
    have hP := (he.rate_tubeField hκ hx).1 hsx
    have hQ : w x ≠ 0 → 0 < κ * a x - b x := fun hne =>
      (hw0 x hx hne).1.resolve_left (show ¬ s x < 0 from not_lt.2 hsx)
    rw [rateAlong_blendField, rateAlong_blendField]
    change 0 ≤ κ * (w x * a x + (1 - w x) * _) - (w x * b x + (1 - w x) * _) ∧ _
    rcases eq_or_ne (w x) 0 with h0 | h0
    · simp only [w] at h0 ⊢
      simp only [h0, zero_mul, sub_zero, one_mul, zero_add]
      exact hP
    · have h1 := mul_pos (lt_of_le_of_ne (hw x).1 (Ne.symm h0)) (hQ h0)
      have h2 := mul_nonneg (sub_nonneg.2 (hw x).2) hP.1
      refine ⟨by nlinarith, fun e => absurd e ?_⟩
      change κ * (w x * a x + (1 - w x) * _) - (w x * b x + (1 - w x) * _) ≠ 0
      intro e
      nlinarith
  have hbwd : ∀ x, h x ≤ 0 → s x ≤ 0 → 0 ≤ κ * rateAlong (blendField T F.field h δ) s x +
      rateAlong (blendField T F.field h δ) h x ∧
      (κ * rateAlong (blendField T F.field h δ) s x +
        rateAlong (blendField T F.field h δ) h x = 0 →
          x = tubeParam T (axisPoint 0) ∨ x = tubeParam T (axisPoint π)) := fun x hx hsx => by
    have hP := (he.rate_tubeField hκ hx).2.1 hsx
    have hQ : w x ≠ 0 → 0 < κ * a x + b x := fun hne =>
      (hw0 x hx hne).2.resolve_left (show ¬ 0 < s x from not_lt.2 hsx)
    rw [rateAlong_blendField, rateAlong_blendField]
    change 0 ≤ κ * (w x * a x + (1 - w x) * _) + (w x * b x + (1 - w x) * _) ∧ _
    rcases eq_or_ne (w x) 0 with h0 | h0
    · simp only [w] at h0 ⊢
      simp only [h0, zero_mul, sub_zero, one_mul, zero_add]
      exact hP
    · have h1 := mul_pos (lt_of_le_of_ne (hw x).1 (Ne.symm h0)) (hQ h0)
      have h2 := mul_nonneg (sub_nonneg.2 (hw x).2) hP.1
      refine ⟨by nlinarith, fun e => absurd e ?_⟩
      change κ * (w x * a x + (1 - w x) * _) + (w x * b x + (1 - w x) * _) ≠ 0
      intro e
      nlinarith
  have hside : ∀ x, 0 ≤ h x → blendField T F.field h δ x = F.field x := fun x hx =>
    (blendField_eq hδ).1 (by linarith)
  have hrate : ∀ x, 0 ≤ h x → ∀ u, rateAlong (blendField T F.field h δ) u x =
      rateAlong F.field u x := fun x hx u => by rw [rateAlong, rateAlong, hside x hx]
  have hrest : ∀ x, 0 ≤ h x → F.field x = 0 → rateAlong F.field F.height x = 0 := fun x _ h0 => by
    rw [rateAlong, h0]
    exact map_zero _
  refine ⟨δ, κ, hδ, by linarith [min_le_right (d / 2) (r ^ 2 / 2)], ⟨he.contMDiff_height,
    he.contMDiff_sign, F.contMDiff_height, fun x hx => ?_, fun x hx hsx => ?_,
    fun x hx hsx => (hfwd x hx hsx).1, fun x hx hsx => (hbwd x hx hsx).1, ?_, ?_,
    fun x hx => ?_, ?_, he.dense_halves.1, he.dense_halves.2⟩, fun x hx h0 => ?_⟩
  · obtain ⟨hcx, hbx⟩ := hc x hx
    rw [hrate x hx.ge, hbx]
    exact ⟨fun hp => by nlinarith, fun hn' => by nlinarith⟩
  · by_contra! hle
    have hP := (hfwd x hx hsx.ge).1
    have hQ := (hbwd x hx hsx.le).1
    have hzero : rateAlong (blendField T F.field h δ) h x = 0 := by nlinarith
    rcases (hfwd x hx hsx.ge).2 (by nlinarith) with e | e <;>
    · subst e
      have hax : ∀ t, radialSq (axisPoint t) ≤ (2 * r) ^ 2 := fun t => by
        simp [radialSq, axisPoint_apply, sq_nonneg]
      rw [he.sign_tube (hax _)] at hsx
      simp [axisPoint_apply] at hsx
  · exact ((finite_singleton _).insert _).subset fun x hx => (hfwd x hx.1 hx.2.1).2 hx.2.2
  · exact ((finite_singleton _).insert _).subset fun x hx => (hbwd x hx.1 hx.2.1).2 hx.2.2
  · rw [hrate x hx]
    rcases eq_or_ne (F.field x) 0 with h0 | h0
    exacts [(hrest x hx h0).ge, (F.increases x hx h0).le]
  · refine ((finite_range F.low).union (finite_range F.high)).subset fun x hx => ?_
    refine F.zeros x hx.1 (by_contra fun h0 => ?_)
    have := F.increases x hx.1 h0
    rw [← hrate x hx.1] at this
    exact this.ne' hx.2
  · have hr : ∀ u, rateAlong (blendField T F.field h δ) u x = 0 := fun u => by
      rw [rateAlong, h0]
      exact map_zero _
    rcases le_total 0 (s x) with hsx | hsx
    · exact (hfwd x hx.le hsx).2 (by simp [hr])
    · exact (hbwd x hx.le hsx).2 (by simp [hr])

end Canon.Sutured

end
