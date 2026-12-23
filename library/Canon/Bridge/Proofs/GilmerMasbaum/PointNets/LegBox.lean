/-
The lines of a lower tangle in the box at two neighbouring strands.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.BottomCut
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LegCoordinates
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LowerBands
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Sides
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarMatchings

/-!
# Lower lines in a box at two strands

The lines of the lower part of a picture with legs are its bottom, the petals and the legs.  Read
in the plane coordinates of a box at two neighbouring strands they are, below the seam, the bottom
cut below the holes and straight tails over the places of the row.  Above the holes only the tails
of the two strands are left.

## Main results

* `Canon.BHMVPlanar.mem_lowerLines_cases`
* `Canon.BHMVPlanar.LegCoordinates.mem_lowerLines_iff`
-/

noncomputable section

open Set Function Real
open Canon.PlanarMatching (petalSize bundleSize)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open GilmerMasbaum (sectorHeight rimRadius abs_sectorHeight_sub_lt)

namespace Canon.BHMVPlanar

variable {g n : ℕ} {a : Fin g → ℕ} {c : Fin n → ℕ}
  {D : PlanarMatching 0 (petalSize a + bundleSize c)} {x : ℝ × ℝ}

/-! ### The lines of the lower part -/

/-- A point of the picture below the lower row, or low and left of the legs, is on a lower line. -/
theorem mem_lowerLines_of_pictureSet (hx : x ∈ pictureSet D D)
    (h : x.2 < 0 ∨ x.2 ≤ 3 / 2 ∧ x.1 < 3 * g + 6 / 5) : x ∈ lowerLines D := by
  rw [← iUnion_track] at hx
  obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hx
  have hY := four_le_netHeight g
  rcases tilt_cases p with ht | ⟨q, rfl⟩
  · rcases p with i | i
    · exact .inl (mem_iUnion₂.2 ⟨i, ht, mem_image_of_mem _ hu⟩)
    · have := le_snd_track_inr D D i ht hu
      rcases h with h | h <;> [skip; replace h := h.1] <;> linarith
  · exfalso
    rw [track_legStart] at h
    set t := legTime c q u
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      simp only [t, legTime]
      split_ifs
      exacts [⟨by linarith [hu.2], by linarith [hu.1]⟩, hu]
    obtain ⟨e0, -⟩ := legRise_zero_one g (petalSize a) (petalSize a)
    rcases h with h | ⟨-, h⟩
    · have := (strictMono_legRise g (petalSize a) (petalSize a)).monotone ht.1
      rw [e0] at this
      exact absurd h (not_lt.2 this)
    · obtain ⟨h1, h2⟩ := legSlope_mem (g := g) c q
      exact absurd h (not_lt.2 (leg_mem ⟨h1.le, h2.le⟩ _).1.le)

/-- The bottom lies on the lower lines. -/
theorem mem_lowerLines_of_mem_pictureBottom (hx : x ∈ pictureBottom a c D) :
    x ∈ lowerLines D :=
  mem_lowerLines_of_pictureSet (.inl (.inl hx))
    (.inl ((snd_mem_of_mem_pictureBottom hx).2.trans_lt (by norm_num)))

/-- The legs from the cut below the lower row to the upper row lie on the lower lines. -/
theorem mem_lowerLines_of_leg (q : Fin (bundleSize c)) (hy : x.2 ∈ Icc (-(4 / 5)) (netHeight g))
    (hx : x.1 = legSlope g c q * legLevel g x.2) : x ∈ lowerLines D := by
  rcases le_or_gt 0 x.2 with h | h
  · exact .inr ⟨q, ⟨h, hy.2⟩, hx⟩
  · exact mem_lowerLines_of_pictureSet (.inr (.inr (mem_iUnion.2 ⟨q, Skein.mem_graphPiece.2
      ⟨⟨hy.1, by linarith [hy.2]⟩, hx⟩⟩))) (.inl h)

/-- The petals lie left of the legs and above the cut below the lower row. -/
theorem petalStrand_bounds (hx : x ∈ ⋃ j, ⋃ i, petalStrand a j i) :
    x.1 < 3 * (g : ℝ) + 6 / 5 ∧ x.2 ∈ Icc (-(4 / 5) : ℝ) (3 / 2) := by
  obtain ⟨-, h1, h2, -⟩ := mem_petalNet_bounds (D := PlanarMatching.petalNest a)
    (by rw [petalNet_eq]; exact .inr hx)
  refine ⟨h1, ?_, (abs_le.1 h2).2⟩
  rw [← iUnion_petalStrand] at hx
  rcases hx with ⟨q, hq, rfl⟩ | ⟨-, h⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain ⟨t, ht, rfl⟩ := hi
    obtain ⟨⟨hH, -⟩, -⟩ := Skein.Encircling.capHeight_bounds (u := (1 / 6 : ℝ)) le_rfl i
      ((PlanarMatching.rowMap (PlanarMatching.petalNest a)) i) ht
    have := (strictMono_petalProfile (petalSize a)).monotone
      (show (1 : ℝ) ≤ Skein.Encircling.capHeight (Skein.Encircling.capDepth i
        ((PlanarMatching.rowMap (PlanarMatching.petalNest a)) i)) t by linarith)
    rw [(petalProfile_spec (petalSize a)).2.2.2.1] at this
    simp only [profileMap, Skein.Encircling.capCurve, one_mul]
    linarith
  · exact h.1

/-- The petals lie on the lower lines. -/
theorem mem_lowerLines_of_petal (hx : x ∈ ⋃ j, ⋃ i, petalStrand a j i) : x ∈ lowerLines D :=
  mem_lowerLines_of_pictureSet (.inr (.inl (.inl hx)))
    (.inr ⟨(petalStrand_bounds hx).2.2, (petalStrand_bounds hx).1⟩)

/-- **The lower lines** are the bottom, the petals and the legs. -/
theorem mem_lowerLines_cases (hx : x ∈ lowerLines D) :
    x ∈ pictureBottom a c D ∨ x ∈ (⋃ j, ⋃ i, petalStrand a j i) ∨
      ∃ q, x.2 ∈ Icc (-(4 / 5)) (netHeight g) ∧ x.1 = legSlope g c q * legLevel g x.2 := by
  have hY := four_le_netHeight g
  rcases hx with hx | ⟨q, hy, hx⟩
  · obtain ⟨i, hi, u, hu, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨-, hy⟩ := abs_le.1 (abs_snd_track_inl_le D D i hi hu)
    have hmem : track D D (.inl i) u ∈ pictureSet D D :=
      iUnion_track D D ▸ mem_iUnion.2 ⟨_, mem_image_of_mem _ hu⟩
    rcases hmem with (h | ⟨q, hq, e⟩) | (h | ⟨q, hq, e⟩) | h
    · exact .inl h
    · exfalso
      rw [← e] at hy
      simp only [mirror] at hy
      linarith [(snd_mem_of_mem_pictureBottom hq).2]
    · exact .inr (.inl h)
    · exfalso
      rw [← e] at hy
      simp only [mirror] at hy
      have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      have := (petalStrand_bounds hq).2.2
      simp only [netHeight] at hy
      linarith
    · obtain ⟨q, hq⟩ := mem_iUnion.1 h
      obtain ⟨⟨h1, -⟩, h2⟩ := Skein.mem_graphPiece.1 hq
      exact .inr (.inr ⟨q, ⟨h1, by linarith⟩, h2⟩)
  · exact .inr (.inr ⟨q, ⟨by linarith [hy.1], hy.2⟩, hx⟩)

/-! ### In the coordinates of a box at two strands -/

variable {ε w : ℝ} {i : Fin n} {k k' : Fin (c i)}

/-- The places of the row lie between `0` and the largest position of a leg. -/
theorem legRowOf_mem (r : Fin (petalSize a + bundleSize c)) :
    legRowOf a c r ∈ Icc 0 ((slopeBase g + slopeSpan g) * crossHeight g) := by
  have hb := slopeBase_mul_crossHeight g
  have hy := crossHeight_pos g
  have hs := mul_pos (slopeSpan_mem g).1 hy
  simp only [crossPosition] at hb
  induction r using Fin.addCases with
  | left r =>
    obtain ⟨h1, h2, -⟩ := petalRow_clear a r
    rw [legRowOf, Fin.append_left, add_mul, hb]
    exact ⟨h1.le, by linarith⟩
  | right q =>
    obtain ⟨h1, h2⟩ := legSlope_mem (g := g) c q
    rw [legRowOf, Fin.append_right]
    exact ⟨mul_nonneg ((slopeBase_pos g).trans h1).le hy.le,
      mul_le_mul_of_nonneg_right h2.le hy.le⟩

/-- A point of the bottom lies over the span of the row. -/
theorem fst_mem_of_mem_pictureBottom (hx : x ∈ pictureBottom a c D) :
    x.1 ∈ Icc 0 ((slopeBase g + slopeSpan g) * crossHeight g) := by
  obtain ⟨r, H, -, -, ⟨h1, h2⟩, -⟩ := mem_capsBelow hx
  exact ⟨(le_min (legRowOf_mem r).1 (legRowOf_mem _).1).trans h1,
    h2.trans (max_le (legRowOf_mem r).2 (legRowOf_mem _).2)⟩

namespace LegCoordinates

variable (L : LegCoordinates g c ε i k k')

/-- The slopes increase. -/
theorem strictMono_slope : StrictMono L.slope := strictMono_of_deriv_pos L.deriv_slope_pos

/-- The times increase. -/
theorem strictMono_time (X : ℝ) : StrictMono (L.time X) :=
  strictMono_of_deriv_pos (L.deriv_time_pos X)

/-- A coordinate with the slope of a place is the coordinate of the place. -/
theorem eq_place {X y : ℝ} (hy : y ∈ Icc 0 ((slopeBase g + slopeSpan g) * crossHeight g))
    (h : L.slope X = y / crossHeight g) : X = L.place y :=
  L.strictMono_slope.injective (h.trans (L.slope_place y hy).1.symm)

/-- **The cut bottom is the bottom below the holes.** -/
theorem legPlane_bottomChart (hx : x ∈ pictureBottom a c D) (h : x.2 ≤ -(51 / 50)) :
    legPlane g w (L.slope (bottomChart L.place x).1)
      (L.time (bottomChart L.place x).1 (bottomChart L.place x).2) = x := by
  have hy := (crossHeight_pos g).ne'
  have hlo := (snd_mem_of_mem_pictureBottom hx).1
  simp only [bottomChart, (L.slope_place _ (fst_mem_of_mem_pictureBottom hx)).1,
    L.time_of_le _ _ (show 2 * x.2 + 76 / 25 ∈ Icc (1 / 25 : ℝ) 1 from
      ⟨by linarith, by linarith⟩), legPlane, planeHeight_of_le
        (show 2 * x.2 + 76 / 25 - 2 ≤ -(9 / 10) by linarith)]
  rw [show (2 * x.2 + 76 / 25 - 2) / 2 - 13 / 25 = x.2 by ring,
    legLevel_of_le (.inl (by linarith)), div_mul_cancel₀ _ hy]

/-- Above the holes the height is above `-101 / 100`, and in the window. -/
theorem of_lt_time (hε : IsThin g c ε) (hk : (k : ℕ) + 1 = k') {X Y : ℝ} (hY : Y < 2)
    (ht : -(49 / 50) < L.time X Y) :
    L.slope X ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g) ∧
      L.slope X ∈ Ioo (capLow g c ε i k' - ε) (capHigh g c ε i k + ε) ∧
      -(101 / 100) < planeHeight g w (L.slope X) (L.time X Y) ∧
      planeHeight g w (L.slope X) (L.time X Y) < sectorHeight g w (L.slope X) ∧ 1 < Y := by
  obtain ⟨h1, -, h3⟩ := capWindow_mem (g := g) hε hk
  have hwin : L.slope X ∈ Ioo (capLow g c ε i k' - ε) (capHigh g c ε i k + ε) := by
    by_contra hn
    linarith [L.time_lt X hn Y]
  have htn := L.time_neg X Y hY
  refine ⟨⟨by linarith [hwin.1], by linarith [hwin.2]⟩, hwin, ?_, ?_, ?_⟩
  · have := strictMonoOn_planeHeight (g := g) (w := w) (s := L.slope X)
      (mem_Iic.2 (show -(49 / 50 : ℝ) ≤ 1 by norm_num))
      (mem_Iic.2 (show L.time X Y ≤ 1 by linarith)) ht
    rw [planeHeight_of_le (show -(49 / 50 : ℝ) ≤ -(9 / 10) by norm_num)] at this
    linarith
  · have := strictMonoOn_planeHeight (g := g) (w := w) (s := L.slope X)
      (mem_Iic.2 (show L.time X Y ≤ 1 by linarith)) (mem_Iic.2 zero_le_one) htn
    rwa [planeHeight_of_ge (t := 0) (by norm_num), sub_zero] at this
  · by_contra hY1
    have := (L.strictMono_time X).monotone (not_lt.1 hY1)
    rw [L.time_of_le X 1 (by norm_num)] at this
    linarith

/-- **Above the holes only the two strands are left**: there a lower line is the tail of one of
them. -/
theorem exists_cap_leg (hε : IsThin g c ε) (hk : (k : ℕ) + 1 = k') {X Y : ℝ} (hY : Y < 2)
    (ht : -(49 / 50) < L.time X Y)
    (h : legPlane g w (L.slope X) (L.time X Y) ∈ lowerLines D) :
    ∃ q, (q = legPlace c i k ∨ q = legPlace c i k') ∧ L.slope X = legSlope g c q ∧
      X = L.place (legRowOf a c (Fin.natAdd _ q)) ∧ 1 < Y := by
  obtain ⟨hs, hwin, hlo, -, hY1⟩ := L.of_lt_time (w := w) hε hk hY ht
  set s := L.slope X
  set y := planeHeight g w s (L.time X Y)
  have hq : ∃ q, s = legSlope g c q := by
    have hx := (leg_mem hs y).1
    rcases mem_lowerLines_cases h with h | h | ⟨q, -, e⟩
    · obtain ⟨r, hr⟩ := exists_row_of_mem_pictureBottom h
        (show -(21 / 20 : ℝ) < y by linarith)
      induction r using Fin.addCases with
      | left r =>
        exfalso
        simp only [legRowOf, Fin.append_left, legPlane] at hr
        linarith [(petalRow_clear a r).2.1]
      | right q =>
        refine ⟨q, ?_⟩
        have hy2 : y ≤ -(4 / 5) := (snd_mem_of_mem_pictureBottom h).2
        simp only [legRowOf, Fin.append_right, legPlane] at hr
        rw [legLevel_of_le (.inl (show y ≤ 4 / 5 by linarith))] at hr
        exact mul_right_cancel₀ (crossHeight_pos g).ne' hr
    · exact absurd (petalStrand_bounds h).1 (not_lt.2 hx.le)
    · exact ⟨q, mul_right_cancel₀ (legLevel_pos g y).ne' e⟩
  obtain ⟨q, hq⟩ := hq
  refine ⟨q, ?_, hq, L.eq_place (legRowOf_mem _) ?_, hY1⟩
  · by_contra hne
    obtain ⟨h1, h2⟩ := not_or.1 hne
    exact legSlope_notMem_capWindow hε hk h1 h2 (hq ▸ Ioo_subset_Icc_self hwin)
  · rw [legRowOf, Fin.append_right, mul_div_cancel_right₀ _ (crossHeight_pos g).ne']
    exact hq

/-- **The lower lines in the box**: the cut bottom and the tails over the places of the row. -/
theorem mem_lowerLines_iff (hε : IsThin g c ε) (hk : (k : ℕ) + 1 = k')
    (hw : (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g w ^ 2) {p : ℝ × ℝ} (hp : p.2 < 2) :
    legPlane g w (L.slope p.1) (L.time p.1 p.2) ∈ lowerLines D ↔
      p ∈ cutBottom L.place a c D ∪ stripTails Fin.elim0 (L.place ∘ legRowOf a c) := by
  have hy := crossHeight_pos g
  constructor
  · intro h
    rcases lt_or_ge (-(49 / 50)) (L.time p.1 p.2) with ht | ht
    · obtain ⟨q, -, -, hX, hY⟩ := L.exists_cap_leg hε hk hp ht h
      exact .inr (.inr ⟨hY.le, _, hX⟩)
    have ht0 := (L.time_mem p.1 p.2).1
    have hh : planeHeight g w (L.slope p.1) (L.time p.1 p.2) =
        L.time p.1 p.2 / 2 - 13 / 25 := planeHeight_of_le (by linarith)
    set y := planeHeight g w (L.slope p.1) (L.time p.1 p.2)
    have hbot : legPlane g w (L.slope p.1) (L.time p.1 p.2) ∈ pictureBottom a c D := by
      rcases mem_lowerLines_cases h with h | h | ⟨q, h', -⟩
      · exact h
      · exfalso
        have : -(4 / 5) ≤ y := (petalStrand_bounds h).2.1
        linarith
      · exfalso
        have : -(4 / 5) ≤ y := h'.1
        linarith
    have hlo : -(3 / 2) < y := (snd_mem_of_mem_pictureBottom hbot).1
    have e0 : legPlane g w (L.slope p.1) (L.time p.1 p.2) = (L.slope p.1 * crossHeight g, y) :=
      Prod.ext (congrArg (L.slope p.1 * ·)
        (legLevel_of_le (.inl (show y ≤ 4 / 5 by linarith)))) rfl
    rw [e0] at hbot
    have hX : p.1 = L.place (L.slope p.1 * crossHeight g) :=
      L.eq_place (fst_mem_of_mem_pictureBottom hbot) (by rw [mul_div_cancel_right₀ _ hy.ne'])
    rcases le_or_gt (L.time p.1 p.2) (-1) with h1 | h1
    · refine .inl ⟨_, ⟨hbot, show y ≤ -(51 / 50) by linarith⟩, Prod.ext hX.symm ?_⟩
      have e := L.time_of_le p.1 (L.time p.1 p.2 + 2) ⟨by linarith, by linarith⟩
      rw [add_sub_cancel_right] at e
      show 2 * y + 76 / 25 = p.2
      linarith [(L.strictMono_time p.1).injective e]
    · obtain ⟨r, hr⟩ := exists_row_of_mem_pictureBottom hbot (show -(21 / 20) < y by linarith)
      refine .inr (.inr ⟨?_, r, hX.trans (congrArg L.place hr)⟩)
      by_contra hY
      have := (L.strictMono_time p.1).monotone (not_le.1 hY).le
      rw [L.time_of_le p.1 1 (by norm_num)] at this
      linarith
  · rintro (⟨x, ⟨hx, hx'⟩, rfl⟩ | ⟨-, l, -⟩ | ⟨hY, r, hX⟩)
    · rw [L.legPlane_bottomChart hx hx']
      exact mem_lowerLines_of_mem_pictureBottom hx
    · exact l.elim0
    have hr := legRowOf_mem (a := a) (c := c) r
    have hs : L.slope p.1 = legRowOf a c r / crossHeight g := hX ▸ (L.slope_place _ hr).1
    have htn := L.time_neg p.1 p.2 hp
    have ht1 : -1 ≤ L.time p.1 p.2 := by
      have := (L.strictMono_time p.1).monotone hY
      rwa [L.time_of_le p.1 1 (by norm_num), show (1 : ℝ) - 2 = -1 by norm_num] at this
    have hrow : ∀ y, y ≤ 4 / 5 → L.slope p.1 * legLevel g y = legRowOf a c r := fun y hy' => by
      rw [hs, legLevel_of_le (.inl hy'), div_mul_cancel₀ _ hy.ne']
    rcases le_or_gt (L.time p.1 p.2) (-(49 / 50)) with ht | ht
    · have hh : planeHeight g w (L.slope p.1) (L.time p.1 p.2) =
          L.time p.1 p.2 / 2 - 13 / 25 := planeHeight_of_le (by linarith)
      refine mem_lowerLines_of_mem_pictureBottom ?_
      rw [legPlane, hh, hrow _ (by linarith)]
      exact row_mem_pictureBottom r ⟨by linarith, by linarith⟩
    · obtain ⟨hsm, -, hlo, hhi, -⟩ := L.of_lt_time (w := w) hε hk hp ht
      set y := planeHeight g w (L.slope p.1) (L.time p.1 p.2)
      rcases le_or_gt y (-(4 / 5)) with h5 | h5
      · refine mem_lowerLines_of_mem_pictureBottom ?_
        show (L.slope p.1 * legLevel g y, y) ∈ _
        rw [hrow _ (by linarith)]
        exact row_mem_pictureBottom r ⟨by linarith, h5⟩
      induction r using Fin.addCases with
      | left r =>
        exfalso
        have h2 := (petalRow_clear a r).2.1
        have hb := slopeBase_mul_crossHeight g
        simp only [crossPosition] at hb
        rw [eq_div_iff hy.ne', legRowOf, Fin.append_left] at hs
        nlinarith [mul_le_mul_of_nonneg_right hsm.1 hy.le]
      | right q =>
        refine mem_lowerLines_of_leg q ⟨show -(4 / 5) ≤ y from h5.le, show y ≤ _ from ?_⟩ ?_
        · have := abs_lt.1 (abs_sectorHeight_sub_lt hsm hw)
          have := crossHeight_mem g
          have := (crossWindow_mem g).2
          simp only [netHeight, mem_Ioo] at *
          linarith
        · show L.slope p.1 * legLevel g y = legSlope g c q * legLevel g y
          rw [hs, legRowOf, Fin.append_right, mul_div_cancel_right₀ _ hy.ne']

/-- A lower line outside the box is one for every matching. -/
theorem mem_lowerLines_or_exists_cutBottom (D' : PlanarMatching 0 (petalSize a + bundleSize c))
    (h : x ∈ lowerLines D) :
    x ∈ lowerLines D' ∨
      ∃ p ∈ cutBottom L.place a c D,
        p.2 < 2 ∧ legPlane g w (L.slope p.1) (L.time p.1 p.2) = x := by
  rcases mem_lowerLines_cases h with h | h | ⟨q, hy, e⟩
  · rcases le_or_gt x.2 (-(51 / 50)) with h1 | h1
    · exact .inr ⟨_, mem_image_of_mem _ ⟨h, h1⟩,
        show 2 * x.2 + 76 / 25 < 2 by linarith, L.legPlane_bottomChart h h1⟩
    · obtain ⟨r, hr⟩ := exists_row_of_mem_pictureBottom h (by linarith)
      refine .inl (mem_lowerLines_of_mem_pictureBottom ?_)
      rw [show x = (legRowOf a c r, x.2) from Prod.ext hr rfl]
      exact row_mem_pictureBottom r ⟨by linarith, (snd_mem_of_mem_pictureBottom h).2⟩
  · exact .inl (mem_lowerLines_of_petal h)
  · exact .inl (mem_lowerLines_of_leg q hy e)

end LegCoordinates

end Canon.BHMVPlanar

end
