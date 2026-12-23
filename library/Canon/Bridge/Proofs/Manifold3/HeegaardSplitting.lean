/-
The standard handlebodies and the Heegaard splittings of the two parts of the library.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Manifold3.Heegaard
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Handlebodies and Heegaard splittings in the two parts of the library

`Manifold3.handlebody g` and `Canon.standardHandlebody g` are thickened discs with `g` holes of
different sizes and positions. A homeomorphism of the plane carries the one disc with holes onto
the other: dilate and translate, so that the centres of the holes agree, inflate the holes, slide
the outer circle by a translation tapered to the identity near the holes, and shrink it.

As the manifold boundary of a closed region of space is its frontier, the two notions of Heegaard
splitting agree.

## Main results

* `Bridge.exists_planeHomeomorph_discWithHoles`: the homeomorphism of the plane.
* `Bridge.nonempty_handlebody_homeomorph_standardHandlebody`: the two handlebodies are
  homeomorphic.
* `Bridge.isHeegaardSplitting_iff_other`: the two notions of Heegaard splitting agree.
-/

open Set Metric Topology

noncomputable section

namespace Bridge

namespace HolesHomeomorph

variable {a a' b b' ρ : ℝ}

/-- The piecewise linear profile through `(a, a')` and `(b, b')`, of slope one beyond `b`. -/
def profile (a a' b b' ρ : ℝ) : ℝ :=
  a' + (b' - a') / (b - a) * (min ρ b - a) + (max ρ b - b)

/-- Below the first corner the radii are multiplied by `a' / a`, afterwards the profile is
followed. -/
def factor (a a' b b' ρ : ℝ) : ℝ :=
  profile a a' b b' (max ρ a) / max ρ a

/-- The radial map about `c` with the profile. -/
def radial (a a' b b' : ℝ) (c z : ℂ) : ℂ :=
  c + (factor a a' b b' ‖z - c‖ : ℂ) * (z - c)

/-- The radial map is continuous. -/
theorem continuous_radial (ha : 0 < a) (c : ℂ) : Continuous (radial a a' b b' c) := by
  have hm : Continuous fun z : ℂ => max ‖z - c‖ a := by fun_prop
  unfold radial factor
  refine continuous_const.add ((Complex.continuous_ofReal.comp (Continuous.div ?_ hm ?_)).mul
    (continuous_id.sub continuous_const))
  · unfold profile
    fun_prop
  · exact fun z => (lt_max_of_lt_right ha).ne'

/-- The profile at a radius beyond `a` is at least `a'`, with equality only at `a`. -/
theorem le_profile (hab : a < b) (hab' : a' < b') (hρ : a ≤ ρ) :
    a' ≤ profile a a' b b' ρ := by
  have h1 : 0 ≤ (b' - a') / (b - a) := by
    have := sub_pos.2 hab'; have := sub_pos.2 hab; positivity
  have h2 : 0 ≤ min ρ b - a := sub_nonneg.2 (le_min hρ hab.le)
  have := mul_nonneg h1 h2
  have := le_max_right ρ b
  unfold profile
  linarith

/-- The two profiles with the corners exchanged are inverse beyond the first corner. -/
theorem profile_profile (hab : a < b) (hab' : a' < b') :
    profile a' a b' b (profile a a' b b' ρ) = ρ := by
  have hd := sub_pos.2 hab
  have hd' := sub_pos.2 hab'
  rcases le_total ρ b with h | h
  · have e : profile a a' b b' ρ = a' + (b' - a') / (b - a) * (ρ - a) := by
      simp [profile, h]
    have hle : profile a a' b b' ρ ≤ b' := by
      rw [e, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ hd]
      nlinarith
    rw [profile, min_eq_left hle, max_eq_right hle, e]
    field_simp
    ring
  · have e : profile a a' b b' ρ = b' + (ρ - b) := by
      simp [profile, h]
      field_simp
      ring
    have hge : b' ≤ profile a a' b b' ρ := by linarith
    rw [profile, min_eq_right hge, max_eq_left hge, e]
    field_simp
    ring

/-- The factor is positive. -/
theorem factor_pos (ha : 0 < a) (ha' : 0 < a') (hab : a < b) (hab' : a' < b') :
    0 < factor a a' b b' ρ :=
  div_pos (ha'.trans_le (le_profile hab hab' (le_max_right _ _))) (lt_max_of_lt_right ha)

/-- The radius after the radial map. -/
theorem norm_radial_sub (ha : 0 < a) (ha' : 0 < a') (hab : a < b) (hab' : a' < b') (c z : ℂ) :
    ‖radial a a' b b' c z - c‖ = factor a a' b b' ‖z - c‖ * ‖z - c‖ := by
  rw [radial, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (factor_pos ha ha' hab hab').le]

/-- Radii beyond `a` go to radii beyond `a'` and conversely. -/
theorem factor_mul_cases (ha : 0 < a) (hab : a < b) (hab' : a' < b') :
    (a ≤ ρ → factor a a' b b' ρ * ρ = profile a a' b b' ρ ∧ a' ≤ profile a a' b b' ρ) ∧
      (ρ ≤ a → factor a a' b b' ρ = a' / a) := by
  constructor
  · intro h
    refine ⟨?_, le_profile hab hab' h⟩
    rw [factor, max_eq_left h, div_mul_cancel₀ _ (ha.trans_le h).ne']
  · intro h
    simp [factor, profile, max_eq_right h, hab.le]

/-- The radial maps with the corners exchanged are inverse. -/
theorem radial_radial (ha : 0 < a) (ha' : 0 < a') (hab : a < b) (hab' : a' < b') (c z : ℂ) :
    radial a' a b' b c (radial a a' b b' c z) = z := by
  have hn := norm_radial_sub ha ha' hab hab' c z
  rw [radial, hn, radial, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul]
  suffices factor a' a b' b (factor a a' b b' ‖z - c‖ * ‖z - c‖) *
      factor a a' b b' ‖z - c‖ = 1 by
    rw [this]; simp
  rcases le_or_gt a ‖z - c‖ with h | h
  · obtain ⟨e, hge⟩ := (factor_mul_cases ha hab hab').1 h
    have hpos : 0 < ‖z - c‖ := ha.trans_le h
    rw [e, factor, max_eq_left hge, profile_profile hab hab', factor, max_eq_left h]
    field_simp [(ha'.trans_le hge).ne']
  · rw [(factor_mul_cases ha hab hab').2 h.le, (factor_mul_cases ha' hab' hab).2 ?_]
    · field_simp
    · rw [div_mul_eq_mul_div, div_le_iff₀ ha]
      exact mul_le_mul_of_nonneg_left h.le ha'.le

/-- The radial map keeps the inequality with the first corner. -/
theorem le_norm_radial_iff (ha : 0 < a) (ha' : 0 < a') (hab : a < b) (hab' : a' < b')
    (c z : ℂ) : a' ≤ ‖radial a a' b b' c z - c‖ ↔ a ≤ ‖z - c‖ := by
  rw [norm_radial_sub ha ha' hab hab']
  rcases le_or_gt a ‖z - c‖ with h | h
  · obtain ⟨e, hge⟩ := (factor_mul_cases ha hab hab').1 h
    simp [e, hge, h]
  · rw [(factor_mul_cases ha hab hab').2 h.le]
    constructor
    · intro h'
      rw [div_mul_eq_mul_div, le_div_iff₀ ha] at h'
      exact absurd (le_of_mul_le_mul_left h' ha') h.not_ge
    · exact fun h' => absurd h' h.not_ge

/-- The radial map keeps the inequality with the second corner. -/
theorem norm_radial_le_iff (ha : 0 < a) (ha' : 0 < a') (hab : a < b) (hab' : a' < b')
    (c z : ℂ) : ‖radial a a' b b' c z - c‖ ≤ b' ↔ ‖z - c‖ ≤ b := by
  rw [norm_radial_sub ha ha' hab hab']
  have hd := sub_pos.2 hab
  have hd' := sub_pos.2 hab'
  rcases le_or_gt a ‖z - c‖ with h | h
  · obtain ⟨e, -⟩ := (factor_mul_cases ha hab hab').1 h
    rw [e]
    rcases le_or_gt ‖z - c‖ b with hb | hb
    · refine iff_of_true ?_ hb
      simp only [profile, min_eq_left hb, max_eq_right hb, sub_self, add_zero]
      rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ hd]
      nlinarith
    · refine iff_of_false ?_ hb.not_ge
      simp only [profile, min_eq_right hb.le, max_eq_left hb.le]
      rw [div_mul_cancel₀ _ hd.ne']
      linarith
  · refine iff_of_true ?_ (h.trans hab).le
    rw [(factor_mul_cases ha hab hab').2 h.le, div_mul_eq_mul_div, div_le_iff₀ ha]
    calc a' * ‖z - c‖ ≤ a' * a := mul_le_mul_of_nonneg_left h.le ha'.le
      _ ≤ b' * a := mul_le_mul_of_nonneg_right hab'.le ha.le

/-- Beyond the corners, with `b = b'`, nothing moves. -/
theorem radial_eq_self (ha : 0 < a) (hab : a < b) (_hab' : a' < b) {c z : ℂ}
    (h : b ≤ ‖z - c‖) : radial a a' b b c z = z := by
  have hp : 0 < ‖z - c‖ := ha.trans (hab.trans_le h)
  have : factor a a' b b ‖z - c‖ = 1 := by
    rw [factor, max_eq_left (hab.le.trans h), profile, min_eq_right h, max_eq_left h]
    field_simp [(sub_pos.2 hab).ne', hp.ne']
    ring
  simp [radial, this]

/-- The centre of the `i`th hole of `Canon.discWithHoles`. -/
def centre (i : ℕ) : ℂ := ((3 * ((i : ℝ) + 1) : ℝ) : ℂ)

/-- Distinct centres are three apart. -/
theorem three_le_norm_centre_sub {i j : ℕ} (h : i ≠ j) : 3 ≤ ‖centre i - centre j‖ := by
  rw [centre, centre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

/-- The inflation of all holes at once: their supports are disjoint. -/
def inflate (g : ℕ) (a a' : ℝ) (z : ℂ) : ℂ :=
  z + ∑ i : Fin g, (radial a a' (5 / 4) (5 / 4) (centre i) z - z)

/-- Near one centre the inflation is the radial map about it. -/
theorem inflate_eq_radial {g : ℕ} (ha : 0 < a) (hab : a < 5 / 4) (hab' : a' < 5 / 4) {z : ℂ}
    (i : Fin g) (h : ‖z - centre i‖ ≤ 5 / 4) :
    inflate g a a' z = radial a a' (5 / 4) (5 / 4) (centre i) z := by
  rw [inflate, Finset.sum_eq_single i, add_sub_cancel]
  · intro j _ hj
    rw [radial_eq_self ha hab hab', sub_self]
    have h1 := three_le_norm_centre_sub (fun e => hj (Fin.ext e))
    have h2 := norm_sub_le_norm_sub_add_norm_sub (centre j) z (centre i)
    rw [norm_sub_rev z (centre j)]
    linarith
  · simp

/-- Away from all centres the inflation is the identity. -/
theorem inflate_eq_self {g : ℕ} (ha : 0 < a) (hab : a < 5 / 4) (hab' : a' < 5 / 4) {z : ℂ}
    (h : ∀ i : Fin g, 5 / 4 ≤ ‖z - centre i‖) : inflate g a a' z = z := by
  simp [inflate, radial_eq_self ha hab hab' (h _)]

/-- The inflations with the radii exchanged are inverse. -/
theorem inflate_inflate {g : ℕ} (ha : 0 < a) (ha' : 0 < a') (hab : a < 5 / 4)
    (hab' : a' < 5 / 4) (z : ℂ) : inflate g a' a (inflate g a a' z) = z := by
  by_cases h : ∃ i : Fin g, ‖z - centre i‖ < 5 / 4
  · obtain ⟨i, hi⟩ := h
    rw [inflate_eq_radial ha hab hab' i hi.le, inflate_eq_radial ha' hab' hab i
      ((norm_radial_le_iff ha ha' hab hab' _ _).2 hi.le), radial_radial ha ha' hab hab']
  · push Not at h
    rw [inflate_eq_self ha hab hab' h, inflate_eq_self ha' hab' hab h]

/-- The inflation as a homeomorphism. -/
def inflateHomeomorph (g : ℕ) : ℂ ≃ₜ ℂ where
  toFun := inflate g (3 / 4) 1
  invFun := inflate g 1 (3 / 4)
  left_inv := inflate_inflate (by norm_num) one_pos (by norm_num) (by norm_num)
  right_inv := inflate_inflate one_pos (by norm_num) (by norm_num) (by norm_num)
  continuous_toFun := continuous_id.add (continuous_finsetSum _ fun i _ =>
    (continuous_radial (by norm_num) _).sub continuous_id)
  continuous_invFun := continuous_id.add (continuous_finsetSum _ fun i _ =>
    (continuous_radial one_pos _).sub continuous_id)

/-- A radial map as a homeomorphism. -/
def radialHomeomorph (ha : 0 < a) (ha' : 0 < a') (hab : a < b) (hab' : a' < b') (c : ℂ) :
    ℂ ≃ₜ ℂ where
  toFun := radial a a' b b' c
  invFun := radial a' a b' b c
  left_inv := radial_radial ha ha' hab hab' c
  right_inv := radial_radial ha' ha hab' hab c
  continuous_toFun := continuous_radial ha c
  continuous_invFun := continuous_radial ha' c

/-- The weight of the tapered translation: zero near the holes, one far from them. -/
def taper (g : ℕ) (z : ℂ) : ℝ :=
  max 0 (min 1 ((‖z - ((max 3 ((3 * g + 3) / 2) : ℝ) : ℂ)‖ - (3 * g / 2 - 1 / 4)) / (13 / 4)))

/-- The taper is Lipschitz. -/
theorem abs_taper_sub_le (g : ℕ) (z w : ℂ) : |taper g z - taper g w| ≤ 4 / 13 * ‖z - w‖ := by
  set c : ℂ := ((max 3 ((3 * g + 3) / 2) : ℝ) : ℂ)
  have h1 : ∀ x y : ℝ, |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := fun x y => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  refine (h1 _ _).trans ?_
  rw [div_sub_div_same, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 13 / 4), div_le_iff₀ (by norm_num : (0 : ℝ) < 13 / 4)]
  have h2 := abs_norm_sub_norm_le (z - c) (w - c)
  rw [sub_sub_sub_cancel_right] at h2
  linarith

/-- The tapered translation by three to the left. -/
def slide (g : ℕ) (z : ℂ) : ℂ := z - ((3 * taper g z : ℝ) : ℂ)

/-- The tapered translation is bijective: it differs from the identity by a contraction. -/
theorem bijective_slide (g : ℕ) : Function.Bijective (slide g) := by
  refine ⟨fun z w h => ?_, fun w => ?_⟩
  · have e : z - w = ((3 * taper g z - 3 * taper g w : ℝ) : ℂ) := by
      simp only [slide] at h
      push_cast at h ⊢
      linear_combination h
    have h1 := abs_taper_sub_le g z w
    have h2 : ‖z - w‖ = 3 * |taper g z - taper g w| := by
      rw [e, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos three_pos]
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))
  · have hK : ContractingWith (12 / 13) fun z : ℂ => w + ((3 * taper g z : ℝ) : ℂ) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z v => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos three_pos]
      have := abs_taper_sub_le g z v
      push_cast
      linarith
    obtain ⟨z, hz⟩ : ∃ z, Function.IsFixedPt (fun z : ℂ => w + ((3 * taper g z : ℝ) : ℂ)) z :=
      ⟨_, hK.fixedPoint_isFixedPt⟩
    refine ⟨z, ?_⟩
    rw [slide]
    nth_rw 1 [← hz]
    ring

/-- The inverse of the tapered translation is continuous. -/
theorem antilipschitz_slide (g : ℕ) : AntilipschitzWith 13 (slide g) := by
  refine AntilipschitzWith.of_le_mul_dist fun z w => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := abs_taper_sub_le g z w
  have h2 : ‖z - w‖ ≤ ‖slide g z - slide g w‖ + 3 * |taper g z - taper g w| := by
    have e : z - w = (slide g z - slide g w) +
        ((3 * taper g z - 3 * taper g w : ℝ) : ℂ) := by
      simp only [slide]; push_cast; ring
    rw [← abs_of_pos (three_pos (α := ℝ)), ← abs_mul, mul_sub, ← Real.norm_eq_abs,
      ← Complex.norm_real]
    nth_rw 1 [e]
    exact norm_add_le _ _
  push_cast
  linarith

/-- The tapered translation as a homeomorphism. -/
def slideHomeomorph (g : ℕ) : ℂ ≃ₜ ℂ :=
  (Equiv.ofBijective _ (bijective_slide g)).toHomeomorphOfIsInducing
    ((antilipschitz_slide g).isEmbedding (by unfold slide taper; fun_prop)).isInducing

/-- The tapered translation carries the disc about `3` onto the disc about `0`. -/
theorem norm_slide_le_iff (g : ℕ) (z : ℂ) :
    ‖slide g z‖ ≤ 3 * g + 3 ↔ ‖z - 3‖ ≤ 3 * g + 3 := by
  set p : ℝ := max 3 ((3 * g + 3) / 2) with hp
  set r : ℝ := 3 * g / 2 - 1 / 4 with hr
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hp3 : 3 ≤ p := le_max_left _ _
  have hbound : p + (r + 13 / 4) ≤ 3 * g + 6 ∧ p - 3 + (r + 13 / 4) ≤ 3 * g + 3 := by
    rcases le_total ((3 * g + 3 : ℝ) / 2) 3 with h | h <;>
      simp only [hp, hr, max_eq_left, max_eq_right, h] <;> constructor <;> linarith
  set t := taper g z with ht
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rcases ht1.eq_or_lt with h1 | h1
  · simp [slide, ← ht, h1]
  have hρ : ‖z - (p : ℂ)‖ - r < 13 / 4 ∧ (‖z - (p : ℂ)‖ - r) / (13 / 4) ≤ t := by
    have hlt : min 1 ((‖z - (p : ℂ)‖ - r) / (13 / 4)) < 1 := (le_max_right _ _).trans_lt h1
    have h' := (min_lt_iff.1 hlt).resolve_left (lt_irrefl _)
    refine ⟨by rwa [div_lt_one (by norm_num)] at h', ?_⟩
    rw [← min_eq_right h'.le]
    exact le_max_right _ _
  refine iff_of_true ?_ ?_
  · calc ‖slide g z‖ = ‖(z - (p : ℂ)) + ((p - 3 * t : ℝ) : ℂ)‖ := by
          rw [slide, ← ht]; push_cast; ring_nf
      _ ≤ ‖z - (p : ℂ)‖ + ‖((p - 3 * t : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖z - (p : ℂ)‖ + (p - 3 * t) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ 3 * g + 3 := by
          have := hρ.2
          rw [div_le_iff₀ (by norm_num)] at this
          linarith [hbound.1]
  · calc ‖z - 3‖ = ‖(z - (p : ℂ)) + ((p - 3 : ℝ) : ℂ)‖ := by push_cast; ring_nf
      _ ≤ ‖z - (p : ℂ)‖ + ‖((p - 3 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖z - (p : ℂ)‖ + (p - 3) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ 3 * g + 3 := by linarith [hρ.1, hbound.2]

/-- The tapered translation is the identity near every hole. -/
theorem slide_eq_self {g : ℕ} {z : ℂ} (i : Fin g) (h : ‖z - centre i‖ ≤ 5 / 4) :
    slide g z = z := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  have hg : (1 : ℝ) ≤ g := by linarith [(i : ℕ).cast_nonneg (α := ℝ)]
  have hp : max (3 : ℝ) ((3 * g + 3) / 2) = (3 * g + 3) / 2 := max_eq_right (by linarith)
  have hd : ‖z - ((max 3 ((3 * g + 3) / 2) : ℝ) : ℂ)‖ ≤ 3 * g / 2 - 1 / 4 := by
    refine (norm_sub_le_norm_sub_add_norm_sub z (centre i) _).trans ?_
    rw [hp, centre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have : |3 * ((i : ℝ) + 1) - (3 * g + 3) / 2| ≤ 3 * g / 2 - 3 / 2 := by
      rw [abs_le]; constructor <;> linarith [(i : ℕ).cast_nonneg (α := ℝ)]
    rw [centre] at h
    linarith
  have : taper g z = 0 := max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hd) (by norm_num)))
  simp [slide, this]

end HolesHomeomorph

open HolesHomeomorph

/-- A homeomorphism of the plane carries the disc with `g` holes of the one library onto that of
the other. -/
theorem exists_planeHomeomorph_discWithHoles (g : ℕ) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ z, F z ∈ Canon.discWithHoles g ↔ z ∈ Manifold3.discWithHoles g := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  set r0 : ℝ := 3 * g + 3 / 2 with hr0
  let A : ℂ ≃ₜ ℂ := (Homeomorph.addRight (1 : ℂ)).trans (Homeomorph.mulLeft₀ 3 (by norm_num))
  let R : ℂ ≃ₜ ℂ := radialHomeomorph (a := r0) (a' := r0) (b := 3 * g + 3) (b' := 3 * g + 2)
    (by positivity) (by positivity) (by linarith) (by linarith) 0
  refine ⟨((A.trans (inflateHomeomorph g)).trans (slideHomeomorph g)).trans R, fun z => ?_⟩
  show radial r0 r0 (3 * g + 3) (3 * g + 2) 0 (slide g (inflate g (3 / 4) 1 (3 * (z + 1)))) ∈ _ ↔ _
  set w : ℂ := 3 * (z + 1) with hw
  set u := inflate g (3 / 4) 1 w with hu
  have h34 : (0 : ℝ) < 3 / 4 := by norm_num
  -- the scaled and translated picture
  have hw3 : ‖w - 3‖ = 3 * ‖z‖ := by
    rw [show w - 3 = 3 * z by rw [hw]; ring, norm_mul]; norm_num
  have hwc : ∀ i : ℕ, ‖w - centre i‖ = 3 * ‖z - i‖ := fun i => by
    rw [show w - centre i = 3 * (z - i) by rw [hw, centre]; push_cast; ring, norm_mul]; norm_num
  -- inside the supports of the inflation
  have hin : ∀ (x : ℂ) (i : Fin g), ‖x - centre i‖ ≤ 5 / 4 →
      ‖x - 3‖ ≤ 3 * g + 3 ∧ ‖x‖ ≤ r0 := fun x i hx => by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have h1 := norm_sub_le_norm_sub_add_norm_sub x (centre i) 3
    have h2 := norm_le_norm_add_norm_sub' x (centre i)
    rw [centre, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [(i : ℕ).cast_nonneg (α := ℝ)])] at h1
    rw [centre, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    simp only [centre] at hx
    constructor
    · norm_num at h1 hx ⊢; linarith
    · linarith
  have hu3 : ‖u - 3‖ ≤ 3 * g + 3 ↔ ‖w - 3‖ ≤ 3 * g + 3 := by
    by_cases h : ∃ i : Fin g, ‖w - centre i‖ < 5 / 4
    · obtain ⟨i, hi⟩ := h
      refine iff_of_true (hin _ i ?_).1 (hin _ i hi.le).1
      rw [hu, inflate_eq_radial h34 (by norm_num) (by norm_num) i hi.le]
      exact (norm_radial_le_iff h34 one_pos (by norm_num) (by norm_num) _ _).2 hi.le
    · push Not at h
      rw [hu, inflate_eq_self h34 (by norm_num) (by norm_num) h]
  have hhole : ∀ i : Fin g, (1 ≤ ‖u - centre i‖ ↔ 3 / 4 ≤ ‖w - centre i‖) := fun i => by
    by_cases h : ∃ j : Fin g, ‖w - centre j‖ < 5 / 4
    · obtain ⟨j, hj⟩ := h
      rw [hu, inflate_eq_radial h34 (by norm_num) (by norm_num) j hj.le]
      rcases eq_or_ne j i with rfl | hne
      · exact le_norm_radial_iff h34 one_pos (by norm_num) (by norm_num) _ _
      · have h1 := three_le_norm_centre_sub (fun e => hne (Fin.ext e))
        have h2 := (norm_radial_le_iff h34 one_pos (by norm_num : (3 / 4 : ℝ) < 5 / 4)
          (by norm_num : (1 : ℝ) < 5 / 4) (centre j) w).2 hj.le
        have h3 := norm_sub_le_norm_sub_add_norm_sub (centre j)
          (radial (3 / 4) 1 (5 / 4) (5 / 4) (centre j) w) (centre i)
        have h4 := norm_sub_le_norm_sub_add_norm_sub (centre j) w (centre i)
        rw [norm_sub_rev (centre j) (radial _ _ _ _ _ _)] at h3
        rw [norm_sub_rev (centre j) w] at h4
        constructor <;> intro <;> linarith
    · push Not at h
      rw [hu, inflate_eq_self h34 (by norm_num) (by norm_num) h]
      constructor <;> intro <;> linarith [h i]
  -- the holes do not notice the slide and the shrinking
  have hfin : ∀ i : Fin g,
      (1 ≤ ‖radial r0 r0 (3 * g + 3) (3 * g + 2) 0 (slide g u) - centre i‖ ↔
        1 ≤ ‖u - centre i‖) := fun i => by
    have hr : ∀ x : ℂ, ‖x‖ ≤ r0 → radial r0 r0 (3 * g + 3) (3 * g + 2) 0 x = x := fun x hx => by
      rw [radial, sub_zero, (factor_mul_cases (by positivity) (by linarith) (by linarith)).2 hx,
        div_self (by positivity)]
      simp
    rcases le_or_gt ‖u - centre i‖ (5 / 4) with h | h
    · rw [slide_eq_self i h, hr u (hin _ i h).2]
    · refine iff_of_true (le_of_not_gt fun hlt => ?_) (by linarith)
      set y := radial r0 r0 (3 * g + 3) (3 * g + 2) 0 (slide g u) with hy
      have hle : ‖y - centre i‖ ≤ 5 / 4 := by linarith
      have e : radial r0 r0 (3 * g + 2) (3 * g + 3) 0 y = slide g u :=
        radial_radial (by positivity) (by positivity) (by linarith) (by linarith) 0 _
      rw [radial, sub_zero, (factor_mul_cases (by positivity) (by linarith) (by linarith)).2
        (hin _ i hle).2, div_self (by positivity)] at e
      have e' : slide g y = slide g u := (slide_eq_self i hle).trans (by simpa using e)
      rw [(bijective_slide g).1 e'] at hle
      linarith
  have houter : ‖radial r0 r0 (3 * g + 3) (3 * g + 2) 0 (slide g u)‖ ≤ 3 * g + 2 ↔
      ‖u - 3‖ ≤ 3 * g + 3 := by
    rw [← norm_slide_le_iff]
    simpa using norm_radial_le_iff (a := r0) (a' := r0) (b := 3 * g + 3) (b' := 3 * g + 2)
      (by positivity) (by positivity) (by linarith) (by linarith) 0 (slide g u)
  have hmem : ∀ x : ℂ, x ∈ Canon.discWithHoles g ↔
      ‖x‖ ≤ 3 * g + 2 ∧ ∀ i : Fin g, 1 ≤ ‖x - centre i‖ := fun x => by
    simp [Canon.discWithHoles, dist_eq_norm, centre]
  rw [hmem, houter, hu3, hw3]
  refine and_congr ⟨fun h => by linarith, fun h => by linarith⟩ ⟨fun h k hk => ?_, fun h i => ?_⟩
  · have := ((hfin ⟨k, hk⟩).trans (hhole ⟨k, hk⟩)).1 (h ⟨k, hk⟩)
    rw [hwc] at this
    linarith
  · refine ((hfin i).trans (hhole i)).2 ?_
    rw [hwc]
    linarith [h i i.2]

/-- The standard handlebodies of the two parts of the library are homeomorphic. -/
theorem nonempty_handlebody_homeomorph_standardHandlebody (g : ℕ) :
    Nonempty (Manifold3.handlebody g ≃ₜ Canon.standardHandlebody g) := by
  obtain ⟨F, hF⟩ := exists_planeHomeomorph_discWithHoles g
  exact ⟨(F.prodCongr (Homeomorph.refl ℝ)).subtype fun p => by
    simp [Manifold3.handlebody, Canon.standardHandlebody, hF]⟩

/-- Being a handlebody means the same in the two parts of the library. -/
theorem isHandlebody_iff_other {g : ℕ} {X : Type*} [TopologicalSpace X] :
    Canon.IsHandlebody g X ↔ Nonempty (X ≃ₜ Manifold3.handlebody g) := by
  obtain ⟨d⟩ := nonempty_handlebody_homeomorph_standardHandlebody g
  exact ⟨fun ⟨e⟩ => ⟨e.trans d.symm⟩, fun ⟨e⟩ => ⟨e.trans d⟩⟩

/-- A homeomorphism onto the standard handlebody carries the manifold boundary onto the
frontier. -/
theorem image_manifoldBoundary_eq_of_homeomorph_handlebody {g : ℕ} {M : Type*}
    [TopologicalSpace M] {H : Set M} (e : H ≃ₜ Manifold3.handlebody g) :
    Subtype.val '' Canon.manifoldBoundary 3 H =
      {x | ∃ hx : x ∈ H, (e ⟨x, hx⟩ : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)} := by
  have hb := Canon.image_manifoldBoundary_eq_frontier (n := 3) (by simp)
    (Manifold3.isClosed_handlebody g)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hb ▸ mem_image_of_mem _
      (Canon.image_manifoldBoundary (n := 3) e ▸ mem_image_of_mem _ hy)⟩
  · rintro ⟨hx, hf⟩
    obtain ⟨q, hq, he⟩ := hb.symm ▸ hf
    obtain ⟨y, hy, hye⟩ := (Canon.image_manifoldBoundary (n := 3) e).symm ▸ hq
    exact ⟨y, hy, congrArg Subtype.val (e.injective (hye.trans (Subtype.ext he)))⟩

/-- A Heegaard splitting of the one library is one of the other part of the library. -/
theorem isHeegaardSplitting_toOther {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} (h : Manifold3.IsHeegaardSplitting g H₁ H₂) :
    Canon.IsHeegaardSplitting g H₁ H₂ := by
  have hb : ∀ {A B : Set M} (e : A ≃ₜ Manifold3.handlebody g),
      (∀ x : A, (x : M) ∈ B ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) →
      IsClosed A ∧ Subtype.val '' Canon.manifoldBoundary 3 A = A ∩ B := fun {A B} e he => by
    have := isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody g)
    refine ⟨(isCompact_iff_compactSpace.2 e.symm.compactSpace).isClosed, ?_⟩
    rw [image_manifoldBoundary_eq_of_homeomorph_handlebody e]
    exact Set.ext fun x => ⟨fun ⟨hx, hf⟩ => ⟨hx, (he ⟨x, hx⟩).2 hf⟩,
      fun ⟨hx, hxB⟩ => ⟨hx, (he ⟨x, hx⟩).1 hxB⟩⟩
  obtain ⟨e₁, he₁⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  exact ⟨(hb e₁ he₁).1, (hb e₂ he₂).1, h.union_eq_univ, isHandlebody_iff_other.2 ⟨e₁⟩,
    isHandlebody_iff_other.2 ⟨e₂⟩, (hb e₁ he₁).2, (hb e₂ he₂).2.trans (inter_comm _ _)⟩

/-- A Heegaard splitting of the other part of the library is one of this library. -/
theorem isHeegaardSplitting_ofOther {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} (h : Canon.IsHeegaardSplitting g H₁ H₂) :
    Manifold3.IsHeegaardSplitting g H₁ H₂ := by
  have hb : ∀ {A B : Set M}, Canon.IsHandlebody g A →
      Subtype.val '' Canon.manifoldBoundary 3 A = A ∩ B →
      ∃ e : A ≃ₜ Manifold3.handlebody g,
        ∀ x : A, (x : M) ∈ B ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) :=
    fun {A B} hA he => by
      obtain ⟨e⟩ := isHandlebody_iff_other.1 hA
      refine ⟨e, fun x => ?_⟩
      have hx := Set.ext_iff.1
        ((image_manifoldBoundary_eq_of_homeomorph_handlebody e).symm.trans he)
        x.1
      exact ⟨fun hxB => (hx.2 ⟨x.2, hxB⟩).2, fun hf => (hx.1 ⟨x.2, hf⟩).2⟩
  exact ⟨h.union_eq_univ, hb h.isHandlebody_left h.inter_eq_boundary_left,
    hb h.isHandlebody_right (h.inter_eq_boundary_right.trans (inter_comm _ _))⟩

/-- The two notions of Heegaard splitting agree. -/
theorem isHeegaardSplitting_iff_other {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} :
    Manifold3.IsHeegaardSplitting g H₁ H₂ ↔ Canon.IsHeegaardSplitting g H₁ H₂ :=
  ⟨isHeegaardSplitting_toOther, isHeegaardSplitting_ofOther⟩

end Bridge
