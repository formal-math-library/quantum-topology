/-
The goals of arms: leaves about the handle curves and pairs of linked leaves.
-/
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Routes

/-!
# Goals

The leaf of a leg goes round the ellipse of its handle.  The two leaves of an edge between
vertices stand upright over a point of the front face, the second a little higher: the first is
reached from the right and the second from below, so that they are linked.

## Main results

* `FiniteTypeFoundations.Unfolding.fits_topGoal`, `fits_bottomGoal`, `fits_firstGoal`,
  `fits_secondGoal`.
* `FiniteTypeFoundations.Unfolding.route_map_riser`, `route_map_outer`: where an arm lies.
* `FiniteTypeFoundations.Unfolding.topGoal_circle`, `bottomGoal_circle`, `firstGoal_circle`,
  `secondGoal_circle`: the circles of the leaves.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations.Unfolding

open Clasper.LeafSqueeze

variable {g f : ℕ}

/-- The goal of a leg of the colour of top handle `i`. -/
def topGoal (i : Fin g) (H : ℝ) : Goal where
  height := H
  lead := 90
  turn := Real.pi / 2
  tilt := 0
  thick := 1 / 20
  middle := topCentre i
  width := 2 / (3 * ((g : ℝ) + 1))
  depth := 1 / 3
  heading := Real.pi / 2
  side := 1

/-- The goal of a leg of the colour of bottom handle `j`; the leaf is turned over. -/
def bottomGoal (j : Fin f) (H : ℝ) : Goal where
  height := H
  lead := 90
  turn := Real.pi / 2
  tilt := Real.pi
  thick := 1 / 20
  middle := bottomCentre j
  width := 1 / (8 * ((f : ℝ) + 1))
  depth := 1 / 16
  heading := -(Real.pi / 2)
  side := -1

/-- The point over which the leaves of an edge are linked. -/
def linkPoint : ℂ :=
  ⟨0, -(2 / 5)⟩

/-- The goal of the first half of an edge between vertices. -/
def firstGoal (H : ℝ) : Goal where
  height := H
  lead := 90
  turn := -(Real.pi / 2)
  tilt := Real.pi / 2
  thick := 1 / 20
  middle := linkPoint
  width := 1 / 20
  depth := 1 / 20
  heading := Real.pi
  side := 1

/-- The goal of the second half of an edge between vertices. -/
def secondGoal (H : ℝ) : Goal where
  height := H + 1 / 20
  lead := 40
  turn := -(Real.pi / 2)
  tilt := Real.pi / 2
  thick := 1 / 20
  middle := linkPoint
  width := 1 / 20
  depth := 1 / 20
  heading := Real.pi / 2
  side := 1

theorem exp_half_pi : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem exp_neg_half_pi :
    Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

theorem topGoal_spot (i : Fin g) (H : ℝ) (u : ℂ) :
    (topGoal i H).spot u =
      topCentre i + scalePlane (2 / (3 * ((g : ℝ) + 1))) (1 / 3) (Complex.I * u) := by
  have hu : tiltedOffset (tiltAngle 0 (u.re + 26 / 5)) u = u := by
    simp [tiltedOffset, tiltAngle]
  simp only [Goal.spot, topGoal, hu, exp_half_pi]

theorem bottomGoal_spot (j : Fin f) (H : ℝ) (u : ℂ) :
    (bottomGoal j H).spot u = bottomCentre j + scalePlane (1 / (8 * ((f : ℝ) + 1))) (1 / 16)
      (-Complex.I * tiltedOffset (tiltAngle Real.pi (u.re + 26 / 5)) u) := by
  simp only [Goal.spot, bottomGoal, exp_neg_half_pi]

theorem firstGoal_spot (H : ℝ) (u : ℂ) :
    (firstGoal H).spot u = (⟨-(u.re / 20),
      -(2 / 5) - u.im * Real.cos (tiltAngle (Real.pi / 2) (u.re + 26 / 5)) / 20⟩ : ℂ) := by
  simp only [Goal.spot, firstGoal, scalePlane_same, Complex.exp_pi_mul_I]
  apply Complex.ext <;> simp [tiltedOffset, linkPoint] <;> ring

theorem secondGoal_spot (H : ℝ) (u : ℂ) :
    (secondGoal H).spot u = (⟨-(u.im * Real.cos (tiltAngle (Real.pi / 2) (u.re + 26 / 5)) / 20),
      -(2 / 5) + u.re / 20⟩ : ℂ) := by
  simp only [Goal.spot, secondGoal, scalePlane_same, exp_half_pi]
  apply Complex.ext <;> simp [tiltedOffset, linkPoint] <;> ring

/-- The bounds on an offset of either kind. -/
theorem offset_bounds {u : ℂ} (h : IsLeafOffset u ∨ IsBandOffset u) :
    |u.im| ≤ 21 / 10 ∧ |u.re| ≤ 16 / 5 := by
  rcases h with ⟨-, h⟩ | ⟨h0, -, h2, h3, -⟩
  · exact ⟨(Complex.abs_im_le_norm u).trans (by linarith),
      (Complex.abs_re_le_norm u).trans (by linarith)⟩
  · exact ⟨h2, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- These bounds hold after a tilt as well. -/
theorem abs_offset_le {u : ℂ} (h : IsLeafOffset u ∨ IsBandOffset u) (Θ : ℝ) :
    |u.im * Real.cos Θ| ≤ 21 / 10 ∧ |u.re| ≤ 16 / 5 := by
  rw [abs_mul]
  exact ⟨(mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (offset_bounds h).1,
    (offset_bounds h).2⟩

theorem sq_re_ge_of_band {u : ℂ} (h : IsBandOffset u) : (4 / 5 : ℝ) ^ 2 < u.re ^ 2 := by
  obtain ⟨h0, h1, -, -, h4⟩ := h
  have hn := pow_le_pow_left₀ (by norm_num) h4 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hn
  have h5 : |u.im| ^ 2 ≤ (21 / 20 * -u.re) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h5
  nlinarith

theorem abs_sub_centre_lt {K : ℕ} {a c w y : ℝ} (ha : 1 ≤ a) (ha' : a ≤ (K : ℝ) + 1 / 4)
    (hc : c = 2 * a / ((K : ℝ) + 1) - 1) (hy : |y| * w < 3 / 2)
    (hw : 0 < w) : |c + w / ((K : ℝ) + 1) * y| < 1 := by
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hy' := abs_lt.1 (show |w * y| < 3 / 2 by rwa [abs_mul, abs_of_pos hw, mul_comm])
  rw [hc, abs_lt]
  have e : 2 * a / ((K : ℝ) + 1) - 1 + w / ((K : ℝ) + 1) * y =
      (2 * a + w * y) / ((K : ℝ) + 1) - 1 := by ring
  rw [e]
  constructor
  · linarith [show 0 < (2 * a + w * y) / ((K : ℝ) + 1) from div_pos (by linarith) hK]
  · linarith [show (2 * a + w * y) / ((K : ℝ) + 1) < 2 by rw [div_lt_iff₀ hK]; linarith]

theorem fits_topGoal (i : Fin g) {H : ℝ} (hH : 100 ≤ H) : (topGoal i H).Fits g f := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hbox : ∀ u : ℂ, |u.im| ≤ 21 / 10 → u.re < -(9 / 10) → -(16 / 5) ≤ u.re →
      topCentre i + scalePlane (2 / (3 * ((g : ℝ) + 1))) (1 / 3) (Complex.I * u) ∈ freeBox := by
    intro u h1 h2 h3
    refine ⟨abs_lt.1 ?_, ?_⟩
    · have := abs_sub_centre_lt (K := g) (a := ((i : ℕ) : ℝ) + 1) (w := 2 / 3) (y := -u.im)
        (by linarith [(i : ℕ).cast_nonneg (α := ℝ)]) (by linarith) rfl
        (by rw [abs_neg]; linarith) (by norm_num)
      refine lt_of_eq_of_lt (congrArg abs ?_) this
      have : ((g : ℝ) + 1) ≠ 0 := by positivity
      simp [topCentre, scalePlane]
      field_simp
      simp
    · simp only [topCentre, scalePlane, Complex.add_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, zero_add, mem_Ioo]
      constructor <;> linarith
  refine ⟨by norm_num [topGoal], hH, by dsimp [topGoal]; positivity, by norm_num [topGoal],
    by norm_num [topGoal], .inl rfl, fun u hu => ?_, fun u hu h => ?_⟩
  · rw [topGoal_spot]
    obtain ⟨him, hre⟩ := offset_bounds hu
    rw [abs_le] at hre
    refine ⟨?_, ?_⟩
    · have hring : 7 / 10 < ‖u‖ → ‖u‖ < 29 / 20 →
          topCentre i + scalePlane (2 / (3 * ((g : ℝ) + 1))) (1 / 3) (Complex.I * u) ∈
            topRing i := fun h1 h2 => by
        show ‖topCoord i _‖ ∈ Ioo (7 / 10 : ℝ) (29 / 20)
        rw [topCoord_topCentre, norm_mul, Complex.norm_I, one_mul]
        exact ⟨h1, h2⟩
      rcases hu with ⟨h1, h2⟩ | hband
      · exact topRing_subset i (hring (by linarith) (by linarith))
      · obtain ⟨h0, h1, h2, h3, h4⟩ := hband
        rcases lt_or_ge ‖u‖ (29 / 20) with hlt | hge
        · exact topRing_subset i (hring (by linarith) hlt)
        · refine freeBox_subset (hbox u him ?_ hre.1)
          have hn := pow_le_pow_left₀ (by norm_num) hge 2
          rw [Complex.sq_norm, Complex.normSq_apply] at hn
          have h5 : |u.im| ^ 2 ≤ (21 / 20 * -u.re) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h5
          nlinarith
    · simp [topGoal, topCentre, scalePlane]
      linarith
  · rw [topGoal_spot]
    exact hbox u hu.2.2.1 (by linarith) (by linarith [hu.2.2.2.1])

theorem fits_bottomGoal (j : Fin f) {H : ℝ} (hH : 100 ≤ H) : (bottomGoal j H).Fits g f := by
  have hj : ((j : ℕ) : ℝ) + 1 ≤ f := by exact_mod_cast j.isLt
  have hbox : ∀ u : ℂ, |u.im| ≤ 21 / 10 → u.re < -(9 / 5) → -(16 / 5) ≤ u.re →
      bottomCentre j + scalePlane (1 / (8 * ((f : ℝ) + 1))) (1 / 16) (-Complex.I * u) ∈
        freeBox := by
    intro u h1 h2 h3
    refine ⟨abs_lt.1 ?_, ?_⟩
    · have := abs_sub_centre_lt (K := f) (a := ((j : ℕ) : ℝ) + 1 + 1 / 4) (w := 1 / 8) (y := u.im)
        (by linarith [(j : ℕ).cast_nonneg (α := ℝ)]) (by linarith) rfl (by linarith)
        (by norm_num)
      refine lt_of_eq_of_lt (congrArg abs ?_) this
      have : ((f : ℝ) + 1) ≠ 0 := by positivity
      simp [bottomCentre, scalePlane]
      field_simp
      simp
    · simp only [bottomCentre, scalePlane, Complex.add_im, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero, zero_mul, zero_add, mem_Ioo]
      constructor <;> linarith
  refine ⟨by norm_num [bottomGoal], hH, by dsimp [bottomGoal]; positivity,
    by norm_num [bottomGoal], by norm_num [bottomGoal], .inr rfl, fun u hu => ?_,
    fun u hu h => ?_⟩
  · rw [bottomGoal_spot]
    obtain ⟨him, hre⟩ := offset_bounds hu
    rw [abs_le] at hre
    set Θ := tiltAngle Real.pi (u.re + 26 / 5) with hΘ
    set v := tiltedOffset Θ u with hv
    have hvre : v.re = u.re := rfl
    have hvim : |v.im| ≤ |u.im| := by
      show |u.im * Real.cos Θ| ≤ |u.im|
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hlow : (7 / 10 : ℝ) < ‖v‖ := by
      rcases hu with hleaf | hband
      · have hx := (Complex.abs_re_le_norm u).trans hleaf.2
        rw [abs_le] at hx
        have : Θ = Real.pi := by
          rw [hΘ, tiltAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
        have hvu : ‖v‖ = ‖u‖ := by
          rw [hv, this, tiltedOffset, Real.cos_pi, mul_neg_one]
          exact Complex.norm_conj u
        linarith [hleaf.1]
      · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm v)
        rw [hvre, abs_of_neg hband.1]
        nlinarith [sq_re_ge_of_band hband, hband.1]
    refine ⟨?_, ?_⟩
    · rcases lt_or_ge ‖v‖ (88 / 25) with hlt | hge
      · refine bottomRing_subset j ?_
        show ‖bottomCoord j _‖ ∈ Ioo (7 / 160 : ℝ) (11 / 50)
        rw [bottomCoord_bottomCentre, norm_mul, RCLike.norm_conj, norm_mul, norm_neg,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        exact ⟨by linarith, by linarith⟩
      · have hn := pow_le_pow_left₀ (by norm_num) hge 2
        rw [Complex.sq_norm, Complex.normSq_apply, hvre] at hn
        have hvi := pow_le_pow_left₀ (abs_nonneg _) (hvim.trans him) 2
        rw [sq_abs] at hvi
        have hneg : u.re < 0 := by
          rcases hu with hleaf | hband
          · exfalso
            have h1 := (Complex.abs_re_le_norm u).trans hleaf.2
            have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            rw [sq_abs] at h2
            nlinarith
          · exact hband.1
        exact freeBox_subset (hbox v (hvim.trans him) (by rw [hvre]; nlinarith) (hvre ▸ hre.1))
    · simp [bottomGoal, bottomCentre, scalePlane, hvre]
      linarith
  · rw [bottomGoal_spot]
    refine hbox _ ?_ (by show u.re < _; linarith) (by show _ ≤ u.re; linarith [hu.2.2.2.1])
    show |u.im * Real.cos _| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hu.2.2.1

theorem fits_firstGoal {H : ℝ} (hH : 100 ≤ H) : (firstGoal H).Fits g f := by
  have hbox : ∀ u, IsLeafOffset u ∨ IsBandOffset u →
      (firstGoal H).spot u ∈ freeBox ∧ 1 / 10 ≤ ((firstGoal H).spot u).im + 1 := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_offset_le hu (tiltAngle (Real.pi / 2) (u.re + 26 / 5))
    rw [abs_le] at h1 h2
    rw [firstGoal_spot]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith⟩
  exact ⟨by norm_num [firstGoal], hH, by norm_num [firstGoal], by norm_num [firstGoal],
    by norm_num [firstGoal], .inl rfl,
    fun u hu => ⟨freeBox_subset (hbox u hu).1, by rw [show (firstGoal H).side = 1 from rfl, one_mul]
                                                  exact (hbox u hu).2⟩,
    fun u hu _ => (hbox u (.inr hu)).1⟩

theorem fits_secondGoal {H : ℝ} (hH : 100 ≤ H) : (secondGoal H).Fits g f := by
  have hbox : ∀ u, IsLeafOffset u ∨ IsBandOffset u →
      (secondGoal H).spot u ∈ freeBox ∧ 1 / 10 ≤ ((secondGoal H).spot u).im + 1 := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_offset_le hu (tiltAngle (Real.pi / 2) (u.re + 26 / 5))
    rw [abs_le] at h1 h2
    rw [secondGoal_spot]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith⟩
  exact ⟨by norm_num [secondGoal], by dsimp [secondGoal]; linarith, by norm_num [secondGoal],
    by norm_num [secondGoal], by norm_num [secondGoal], .inl rfl,
    fun u hu => ⟨freeBox_subset (hbox u hu).1,
      by rw [show (secondGoal H).side = 1 from rfl, one_mul]
         exact (hbox u hu).2⟩,
    fun u hu _ => (hbox u (.inr hu)).1⟩

/-! ### The points of an arm -/

variable {N : ℂ} {s : ℝ} {k : Fin 3} {G : Goal}

/-- A point of the riser. -/
theorem route_map_riser {q u : ℂ} (hu : u = squeezeLeaf G.turn q - (26 / 5 : ℝ))
    (hx : u.re + 26 / 5 ≤ 103 / 50) :
    (route N s k G).map (0, q) = (riser G.height (u.re + 26 / 5),
      riserSpot (route N s k G) (riser G.height (u.re + 26 / 5))
        (u + ((26 / 5 - 203 / 100 : ℝ) : ℂ))) := by
  rw [((route N s k G).map_surface (show u = squeezeLeaf (route N s k G).turn q - _ from hu)).1 hx]
  refine Prod.ext rfl ?_
  show _ + scalePlane _ _ _ = _
  rw [riserSpot, Complex.ofReal_sub, ← add_sub_assoc]
  rfl

/-- A riser which has arrived is placed as at the goal. -/
theorem route_arrived (hG : G.Fits g f) {z : ℝ} (hz : G.height - G.lead + 20 ≤ z) :
    (route N s k G).centre z = G.last ∧ (route N s k G).width z = G.width ∧
      (route N s k G).depth z = G.depth ∧ (route N s k G).heading z = G.heading := by
  obtain ⟨a, b⟩ := transition_high (z := z) (by linarith [four_le_start hG])
  have c : Real.smoothTransition ((z - (G.height - G.lead)) / 10) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have d : Real.smoothTransition ((z - (G.height - G.lead) - 10) / 10) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp only [route, a, b, c, d, one_smul, one_mul]
  refine ⟨by abel, by ring, by ring, by ring⟩

/-- The band and the leaf are lifted from their height by a small amount. -/
theorem Goal.Fits.abs_lift_le (hG : G.Fits g f) {u : ℂ} (hk : IsLeafOffset u ∨ IsBandOffset u) :
    |G.thick * u.im * Real.sin (tiltAngle G.tilt (u.re + 26 / 5))| ≤ 21 / 100 := by
  have him := (offset_bounds hk).1
  rw [abs_mul, abs_mul, abs_of_pos hG.thick_mem.1]
  calc G.thick * |u.im| * |Real.sin _| ≤ 1 / 10 * (21 / 10) * 1 := by
        gcongr
        · exact hG.thick_mem.2
        · exact Real.abs_sin_le_one _
    _ = 21 / 100 := by norm_num

/-- A point of the band beyond the riser, or of the leaf. -/
theorem route_map_outer (hG : G.Fits g f) {q u : ℂ}
    (hu : u = squeezeLeaf G.turn q - (26 / 5 : ℝ)) (hk : IsLeafOffset u ∨ IsBandOffset u)
    (hx : 103 / 50 ≤ u.re + 26 / 5) :
    (route N s k G).map (0, q) =
      (G.height + G.thick * u.im * Real.sin (tiltAngle G.tilt (u.re + 26 / 5)), G.spot u) := by
  have hsmall := hG.abs_lift_le hk
  rw [((route N s k G).map_surface (show u = squeezeLeaf (route N s k G).turn q - _ from hu)).2 hx]
  obtain ⟨e1, e2, e3, e4⟩ := route_arrived (N := N) (s := s) (k := k) hG
    (z := G.height + G.thick * u.im * Real.sin (tiltAngle G.tilt (u.re + 26 / 5)))
    (by linarith [(abs_le.1 hsmall).1, hG.lead_mem.1])
  refine Prod.ext rfl ?_
  show (route N s k G).centre (G.height + G.thick * u.im *
      Real.sin (tiltAngle G.tilt (u.re + 26 / 5))) + scalePlane _ _ _ = G.spot u
  rw [show (route N s k G).height = G.height from rfl,
      show (route N s k G).thick = G.thick from rfl,
    show (route N s k G).tilt = G.tilt from rfl, e1, e2, e3, e4]
  simp only [Goal.spot, Goal.last]
  apply Complex.ext <;>
    simp [scalePlane, tiltedOffset, Complex.mul_re, Complex.mul_im, -Complex.ofReal_div] <;>
    ring

/-- The squeezed offset of a point of the circle of radius `r` of a leaf. -/
theorem squeeze_circle (α : ℝ) {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 3 / 2) (t : ℝ) :
    squeezeLeaf α ((26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I)) - (26 / 5 : ℝ) =
      -(((4 / 5 + r / 5 : ℝ) : ℂ) * Complex.exp ((t + α : ℝ) * Complex.I)) := by
  have hn : ‖((26 / 5 : ℝ) : ℂ) - (r : ℂ) * Complex.exp (t * Complex.I) - (26 / 5 : ℝ)‖ = r := by
    rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [squeezeLeaf, add_sub_cancel_left, radialTurn_inner α (by rw [hn]; linarith) (by rwa [hn]),
    hn, sub_sub_cancel_left, Complex.ofReal_add t α, add_mul, Complex.exp_add]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
  push_cast
  field_simp

theorem circle_isLeafOffset {c : ℝ} (h : 1 ≤ c) (h' : c ≤ 11 / 10) (θ : ℝ) :
    IsLeafOffset (-((c : ℂ) * Complex.exp (θ * Complex.I))) := by
  rw [IsLeafOffset, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  constructor <;> linarith

theorem route_map_circle (hG : G.Fits g f) {r c : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 3 / 2)
    (hc : c = 4 / 5 + r / 5) (t : ℝ) :
    (route N s k G).map (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I)) =
      (G.height + G.thick * -(c * Real.sin (t + G.turn)) * Real.sin G.tilt,
        G.middle + scalePlane G.width G.depth (Complex.exp (G.heading * Complex.I) *
          tiltedOffset G.tilt (-((c : ℂ) * Complex.exp ((t + G.turn : ℝ) * Complex.I))))) := by
  set u : ℂ := -((c : ℂ) * Complex.exp ((t + G.turn : ℝ) * Complex.I)) with hu
  have hleaf : IsLeafOffset u := circle_isLeafOffset (by linarith) (by linarith) _
  have hx := abs_le.1 ((Complex.abs_re_le_norm u).trans hleaf.2)
  have hΘ : tiltAngle G.tilt (u.re + 26 / 5) = G.tilt := by
    rw [tiltAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have e := (squeeze_circle G.turn hr hr' t).symm
  rw [← hc] at e
  rw [route_map_outer hG e (.inl hleaf) (by linarith), Goal.spot, hΘ]
  refine Prod.ext ?_ rfl
  show G.height + G.thick * u.im * Real.sin G.tilt = _
  rw [hu, Complex.neg_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem topGoal_circle (i : Fin g) {H : ℝ} (hH : 100 ≤ H) {r c : ℝ} (hr : 1 ≤ r)
    (hr' : r ≤ 3 / 2) (hc : c = 4 / 5 + r / 5) (t : ℝ) :
    (route N s k (topGoal i H)).map (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I)) =
      (H, topCentre i + scalePlane (2 / (3 * ((g : ℝ) + 1))) (1 / 3)
        ((c : ℂ) * Complex.exp (t * Complex.I))) := by
  rw [route_map_circle (fits_topGoal (f := 0) i hH) hr hr' hc]
  refine Prod.ext (by simp [topGoal]) ?_
  simp only [topGoal, exp_half_pi]
  congr 2
  apply Complex.ext <;>
    simp [tiltedOffset, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, -Complex.ofReal_add]

theorem bottomGoal_circle (j : Fin f) {H : ℝ} (hH : 100 ≤ H) {r c : ℝ} (hr : 1 ≤ r)
    (hr' : r ≤ 3 / 2) (hc : c = 4 / 5 + r / 5) (t : ℝ) :
    (route N s k (bottomGoal j H)).map
        (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I)) =
      (H, bottomCentre j + scalePlane (1 / (8 * ((f : ℝ) + 1))) (1 / 16)
        ((c : ℂ) * Complex.exp (-t * Complex.I))) := by
  rw [route_map_circle (fits_bottomGoal (g := 0) j hH) hr hr' hc]
  refine Prod.ext (by simp [bottomGoal]) ?_
  simp only [bottomGoal, exp_neg_half_pi]
  congr 2
  rw [← Complex.ofReal_neg]
  apply Complex.ext <;>
    simp [tiltedOffset, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, -Complex.ofReal_add, -Complex.ofReal_neg]

theorem firstGoal_circle {H : ℝ} (hH : 100 ≤ H) {r c : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 3 / 2)
    (hc : c = 4 / 5 + r / 5) (t : ℝ) :
    (route N s k (firstGoal H)).map (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I)) =
      (H + c * Real.cos t / 20, (⟨c * Real.sin t / 20, -(2 / 5)⟩ : ℂ)) := by
  rw [route_map_circle (fits_firstGoal (g := 0) (f := 0) hH) hr hr' hc]
  simp only [firstGoal, scalePlane_same, ← sub_eq_add_neg, Real.sin_sub_pi_div_two,
    Complex.exp_pi_mul_I]
  refine Prod.ext (by simp; ring) ?_
  apply Complex.ext <;>
    simp [tiltedOffset, linkPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_sub_pi_div_two, -Complex.ofReal_sub]
  ring

theorem secondGoal_circle {H : ℝ} (hH : 100 ≤ H) {r c : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 3 / 2)
    (hc : c = 4 / 5 + r / 5) (t : ℝ) :
    (route N s k (secondGoal H)).map (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I)) =
      (H + (1 + c * Real.cos t) / 20, (⟨0, -(2 / 5) - c * Real.sin t / 20⟩ : ℂ)) := by
  rw [route_map_circle (fits_secondGoal (g := 0) (f := 0) hH) hr hr' hc]
  simp only [secondGoal, scalePlane_same, ← sub_eq_add_neg, Real.sin_sub_pi_div_two, exp_half_pi]
  refine Prod.ext (by simp; ring) ?_
  apply Complex.ext <;>
    simp [tiltedOffset, linkPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_sub_pi_div_two, -Complex.ofReal_sub]
  ring

end FiniteTypeFoundations.Unfolding
