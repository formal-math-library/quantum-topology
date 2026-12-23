/-
Stretching the radii of a disc.
-/
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap
import Canon.Lemmas.BarNatan.DiskCob3.Rays

/-!
# Stretching radii

A curve that is radial near the circle is carried to the same curve in a smaller disc, continued by
radial segments, by a homeomorphism of the plane that stretches radii.

## Main definitions

* `BarNatan.taper B l X`: the set `X`, made smaller by the factor `l` and continued by rays.
* `BarNatan.stretch`, `BarNatan.stretchTrack`: homeomorphisms of the plane and of the cylinder that
  stretch radii.

## Main results

* `BarNatan.image_stretch`, `BarNatan.image_stretchTrack`: the images of a set and of its curtain.
-/

open Set Metric

noncomputable section

namespace BarNatan

/-- Multiplying by a positive factor that grows with the norm is a bijection of the plane. -/
theorem bijective_stretch {c : ℝ → ℝ} (hc : Continuous c) (hm : Monotone c) {l : ℝ} (hl : 0 < l)
    (h : ∀ x, l ≤ c x) : Function.Bijective fun w : ℂ => (c ‖w‖ : ℂ) * w := by
  have hpos x : 0 < c x := hl.trans_le (h x)
  have hn (w : ℂ) : ‖(c ‖w‖ : ℂ) * w‖ = c ‖w‖ * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos _).le]
  have hlt {v w : ℂ} (hvw : ‖v‖ < ‖w‖) : c ‖v‖ * ‖v‖ < c ‖w‖ * ‖w‖ :=
    (mul_lt_mul_of_pos_left hvw (hpos _)).trans_le
      (mul_le_mul_of_nonneg_right (hm hvw.le) (norm_nonneg w))
  constructor
  · intro v w hvw
    have h1 : c ‖v‖ * ‖v‖ = c ‖w‖ * ‖w‖ := by
      rw [← hn, ← hn]
      exact congrArg norm hvw
    have h2 : ‖v‖ = ‖w‖ := by
      rcases lt_trichotomy ‖v‖ ‖w‖ with h' | h' | h'
      exacts [absurd h1 (hlt h').ne, h', absurd h1 (hlt h').ne']
    simp only [h2] at hvw
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hpos _).ne') hvw
  · intro z
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, mul_zero _⟩
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    obtain ⟨x, ⟨hx, -⟩, hx'⟩ : ∃ x ∈ Icc 0 (‖z‖ / l), c x * x = ‖z‖ :=
      intermediate_value_Icc (by positivity)
        (by fun_prop : Continuous fun x => c x * x).continuousOn
        ⟨by simp, (div_mul_cancel₀ _ hl.ne').symm.le.trans ((mul_comm _ _).trans_le
          (mul_le_mul_of_nonneg_right (h _) (by positivity)))⟩
    have h1 : ‖((x / ‖z‖ : ℝ) : ℂ) * z‖ = x := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hz'.ne']
    refine ⟨((x / ‖z‖ : ℝ) : ℂ) * z, ?_⟩
    simp only [h1]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_div_assoc, hx', div_self hz'.ne',
      Complex.ofReal_one, one_mul]

/-- A factor that is `l` up to the radius `r` and `1` near the radius one. -/
def stretchFactor (r l x : ℝ) : ℝ := max l (min 1 (2 * (x - r) / (1 - r)))

section Factor

variable {r l x : ℝ}

theorem stretchFactor_of_le (hr : r < 1) (hl : 0 ≤ l) (hx : x ≤ r) : stretchFactor r l x = l :=
  max_eq_left ((min_le_right _ _).trans
    ((div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hl))

theorem stretchFactor_of_ge (hr : r < 1) (hl : l ≤ 1) (hx : (1 + r) / 2 ≤ x) :
    stretchFactor r l x = 1 := by
  rw [stretchFactor, min_eq_left, max_eq_right hl]
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem le_stretchFactor : l ≤ stretchFactor r l x := le_max_left _ _

theorem stretchFactor_le_one (hl : l ≤ 1) : stretchFactor r l x ≤ 1 := max_le hl (min_le_left _ _)

theorem monotone_stretchFactor (hr : r < 1) : Monotone (stretchFactor r l) := fun x y h =>
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (by linarith)))

theorem continuous_stretchFactor : Continuous fun p : ℝ × ℝ => stretchFactor r p.1 p.2 := by
  unfold stretchFactor
  fun_prop

end Factor

theorem mul_mem_rays_iff {B : Set ℂ} {c : ℝ} (hc : 0 < c) {z : ℂ} :
    (c : ℂ) * z ∈ rays B ↔ z ∈ rays B := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mul_zero]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [mem_rays_iff hz, mem_rays_iff (mul_ne_zero hc' hz), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc.le, Complex.ofReal_mul, mul_div_mul_left _ _ hc']

/-- The set `X`, made smaller by the factor `l` and continued to the circle by the rays through
`B`. -/
def taper (B : Set ℂ) (l : ℝ) (X : Set ℂ) : Set ℂ :=
  {z | ‖z‖ ≤ l ∧ ((l⁻¹ : ℝ) : ℂ) * z ∈ X ∨ l < ‖z‖ ∧ ‖z‖ ≤ 1 ∧ z ∈ rays B}

/-- Stretching radii carries a set that is radial near the circle to the smaller set. -/
theorem stretch_mem_taper_iff {B X : Set ℂ} (hX : X ⊆ closedBall 0 1) {r : ℝ} (hr : r < 1)
    (h : ∀ w : ℂ, r < ‖w‖ → ‖w‖ ≤ 1 → (w ∈ X ↔ w ∈ rays B)) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1)
    (w : ℂ) : (stretchFactor r l ‖w‖ : ℂ) * w ∈ taper B l X ↔ w ∈ X := by
  have hc : l ≤ stretchFactor r l ‖w‖ := le_stretchFactor
  have hc0 := hl.trans_le hc
  have hn : ‖(stretchFactor r l ‖w‖ : ℂ) * w‖ = stretchFactor r l ‖w‖ * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  rcases le_or_gt ‖w‖ r with hw | hw
  · have h1 := stretchFactor_of_le (l := l) hr hl.le hw
    rw [taper, mem_ofPred_eq, hn, h1, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hl.ne',
      Complex.ofReal_one, one_mul, or_iff_left, and_iff_right]
    · exact mul_le_of_le_one_right hl.le (hw.trans hr.le)
    · exact fun h2 => h2.1.not_ge (mul_le_of_le_one_right hl.le (hw.trans hr.le))
  have hmem : w ∈ X ↔ ‖w‖ ≤ 1 ∧ w ∈ rays B :=
    ⟨fun hw' => have h1 := mem_closedBall_zero_iff.1 (hX hw'); ⟨h1, (h w hw h1).1 hw'⟩,
      fun h1 => (h w hw h1.1).2 h1.2⟩
  rw [hmem, taper, mem_ofPred_eq, hn, mul_mem_rays_iff hc0]
  rcases le_or_gt (stretchFactor r l ‖w‖ * ‖w‖) l with h1 | h1
  · have h2 : ‖((l⁻¹ : ℝ) : ℂ) * ((stretchFactor r l ‖w‖ : ℂ) * w)‖ =
        l⁻¹ * (stretchFactor r l ‖w‖ * ‖w‖) := by
      rw [norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hl).le]
    have h3 : ‖w‖ ≤ l⁻¹ * (stretchFactor r l ‖w‖ * ‖w‖) := by
      rw [le_inv_mul_iff₀ hl]
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg w)
    have h4 : l⁻¹ * (stretchFactor r l ‖w‖ * ‖w‖) ≤ 1 := by
      rwa [inv_mul_le_iff₀ hl, mul_one]
    rw [or_iff_left fun h' => h'.1.not_ge h1, and_iff_right h1, and_iff_right (h3.trans h4),
      h _ (h2 ▸ hw.trans_le h3) (h2 ▸ h4), mul_mem_rays_iff (inv_pos.2 hl), mul_mem_rays_iff hc0]
  · rw [or_iff_right fun h' => h'.1.not_gt h1, and_iff_right h1]
    refine and_congr_left fun _ => ⟨fun h2 => ?_, fun h2 => ?_⟩
    · by_contra h3
      rw [stretchFactor_of_ge hr hl' (by linarith), one_mul] at h2
      exact h3 h2
    · exact mul_le_one₀ (stretchFactor_le_one hl') (norm_nonneg w) h2

/-- The factor of the level `t`. -/
def levelFactor (t : ℝ) : ℝ := max 2⁻¹ (min 1 (3 / 2 * t))

theorem levelFactor_of_le {t : ℝ} (ht : t ≤ 1 / 3) : levelFactor t = 2⁻¹ :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem levelFactor_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : levelFactor t = 1 := by
  rw [levelFactor, min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem levelFactor_pos (t : ℝ) : 0 < levelFactor t :=
  (by norm_num : (0 : ℝ) < 2⁻¹).trans_le (le_max_left _ _)

theorem levelFactor_le_one (t : ℝ) : levelFactor t ≤ 1 := max_le (by norm_num) (min_le_left _ _)

/-- Stretching radii, as a homeomorphism of the plane and of the cylinder. -/
theorem exists_stretch {r : ℝ} (hr : r < 1) : ∃ (g : ℂ ≃ₜ ℂ) (G : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)),
    DiskCob3.IsTrack (Homeomorph.refl ℂ) g G ∧
    (∀ w, g w = (stretchFactor r 2⁻¹ ‖w‖ : ℂ) * w) ∧
    ∀ w t, G (w, t) = ((stretchFactor r (levelFactor t) ‖w‖ : ℂ) * w, t) := by
  have key {T : Type} [TopologicalSpace T] [T2Space T] {l : T → ℝ} (hl : Continuous l)
      (hl0 : ∀ t, 0 < l t) (hl1 : ∀ t, l t ≤ 1) : ∃ h : (ℂ × T) ≃ₜ (ℂ × T),
      ∀ w t, h (w, t) = ((stretchFactor r (l t) ‖w‖ : ℂ) * w, t) :=
    exists_homeomorph_of_family (O := ball 0 1) (K := closedBall 0 1) isOpen_ball
      (isCompact_closedBall _ _) ball_subset_closedBall
      (f := fun w t => (stretchFactor r (l t) ‖w‖ : ℂ) * w)
      ((Complex.continuous_ofReal.comp (continuous_stretchFactor.comp
        ((hl.comp continuous_snd).prodMk continuous_fst.norm))).mul continuous_fst)
      (fun t => bijective_stretch
        (continuous_stretchFactor.comp (continuous_const.prodMk continuous_id))
        (monotone_stretchFactor hr) (hl0 t) fun _ => le_stretchFactor)
      fun t w hw => by
        rw [stretchFactor_of_ge hr (hl1 t), Complex.ofReal_one, one_mul]
        rw [mem_ball_zero_iff, not_lt] at hw
        linarith
  obtain ⟨h, hh⟩ := key (T := Unit) (l := fun _ => 2⁻¹) continuous_const (by norm_num) (by norm_num)
  obtain ⟨G, hG⟩ := key (l := levelFactor) (by unfold levelFactor; fun_prop) levelFactor_pos
    levelFactor_le_one
  have hg w : ((Homeomorph.prodPUnit ℂ).symm.trans (h.trans (Homeomorph.prodPUnit ℂ))) w =
      (stretchFactor r 2⁻¹ ‖w‖ : ℂ) * w := congrArg Prod.fst (hh w ())
  refine ⟨_, G, ⟨⟨1 / 3, by norm_num, fun w t ht => ?_⟩, ⟨1 / 3, by norm_num, fun w t ht => ?_⟩,
    (1 + r) / 2, by linarith, fun w t hw => ?_⟩, hg, hG⟩
  · have h1 : levelFactor t = 1 := levelFactor_of_ge (by linarith)
    rw [hG, h1, (stretchFactor_le_one le_rfl).antisymm le_stretchFactor, Complex.ofReal_one,
      one_mul]
    rfl
  · rw [hG, hg, levelFactor_of_le ht.le]
  · rw [hG, stretchFactor_of_ge hr (levelFactor_le_one t) hw.le, Complex.ofReal_one, one_mul]

section Stretch

variable {r : ℝ} (hr : r < 1)

/-- A homeomorphism of the plane that stretches radii, halving those up to `r`. -/
def stretch : ℂ ≃ₜ ℂ := (exists_stretch hr).choose

/-- A homeomorphism of the cylinder that stretches radii, the more the lower the level. -/
def stretchTrack : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (exists_stretch hr).choose_spec.choose

theorem isTrack_stretchTrack :
    DiskCob3.IsTrack (Homeomorph.refl ℂ) (stretch hr) (stretchTrack hr) :=
  (exists_stretch hr).choose_spec.choose_spec.1

theorem stretch_apply (w : ℂ) : stretch hr w = (stretchFactor r 2⁻¹ ‖w‖ : ℂ) * w :=
  (exists_stretch hr).choose_spec.choose_spec.2.1 w

theorem stretchTrack_apply (w : ℂ) (t : ℝ) :
    stretchTrack hr (w, t) = ((stretchFactor r (levelFactor t) ‖w‖ : ℂ) * w, t) :=
  (exists_stretch hr).choose_spec.choose_spec.2.2 w t

variable {B X : Set ℂ} (hX : X ⊆ closedBall 0 1)
  (h : ∀ w : ℂ, r < ‖w‖ → ‖w‖ ≤ 1 → (w ∈ X ↔ w ∈ rays B))

include hX h

theorem image_stretch : stretch hr '' X = taper B 2⁻¹ X := by
  ext z
  obtain ⟨w, rfl⟩ := (stretch hr).surjective z
  rw [(stretch hr).injective.mem_set_image, stretch_apply,
    stretch_mem_taper_iff hX hr h (by norm_num) (by norm_num)]

theorem image_stretchTrack : stretchTrack hr '' EmbeddedCob3.curtain X =
    {p | p.1 ∈ taper B (levelFactor p.2) X ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by
  ext p
  obtain ⟨⟨w, t⟩, rfl⟩ := (stretchTrack hr).surjective p
  rw [(stretchTrack hr).injective.mem_set_image, stretchTrack_apply, EmbeddedCob3.mem_curtain,
    mem_ofPred_eq, stretch_mem_taper_iff hX hr h (levelFactor_pos t) (levelFactor_le_one t)]

end Stretch

end BarNatan
