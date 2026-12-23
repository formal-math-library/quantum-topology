/-
The two sides of the rim of a picture with legs and of its thin ribbons.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Nets
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Pieces
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Ribbons
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalLinks

/-!
# Sides of the rim

The pieces of a picture at the lower row lie inside the rim and those at the upper row outside it,
and so do thin ribbons along them.  The ribbon of a leg is a family of graphs over the height, which
lie inside below the window of the crossing and outside above it.

## Main definitions

* `Canon.BHMVPlanar.legRibbonPoint`: the points of the ribbons of the legs.

## Main results

* `Canon.BHMVPlanar.isInner_track_inl`, `Canon.BHMVPlanar.isOuter_track_inr`
* `Canon.BHMVPlanar.ribbonPoint_legStart`
-/

noncomputable section

open Set Function Real Bundle
open Canon.PlanarMatching (petalSize petalNest bundleSize rowMap)
open Canon.Skein.LineKink (Space framed)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ}

/-- A point of the plane inside the handlebody, away from the rim by a margin. -/
def IsInner (g : ℕ) (w : ℝ) (q : ℝ × ℝ) : Prop :=
  q.1 ^ 2 + q.2 ^ 2 < (3 * (g : ℝ) + 2) ^ 2 - w ∧
    ∀ k : Fin g, 1 < (q.1 - petalCentre k) ^ 2 + q.2 ^ 2

/-- A point of the plane outside the rim by a margin. -/
def IsOuter (g : ℕ) (w : ℝ) (q : ℝ × ℝ) : Prop :=
  (3 * (g : ℝ) + 2) ^ 2 + w < q.1 ^ 2 + q.2 ^ 2

/-- A point right of the petals is clear of the holes. -/
theorem one_lt_sq_sub_petalCentre {x : ℝ} (hx : 3 * (g : ℝ) + 6 / 5 < x) (k : Fin g) (y : ℝ) :
    1 < (x - petalCentre k) ^ 2 + y ^ 2 := by
  have : (k : ℝ) + 1 ≤ g := by exact_mod_cast (show (k : ℕ) + 1 ≤ g from k.2)
  have h : 1 < x - petalCentre k := by rw [petalCentre]; linarith
  nlinarith [sq_nonneg y]

/-- The bottom lies inside. -/
theorem isInner_of_mem_pictureBottom {a : Fin g → ℕ} {c : Fin n → ℕ}
    {D : PlanarMatching 0 (petalSize a + bundleSize c)} {q : ℝ × ℝ}
    (hq : q ∈ pictureBottom a c D) : IsInner g (crossWindow g) q := by
  obtain ⟨i, H, e, hH, hX, -, hend⟩ := mem_capsBelow hq
  obtain ⟨hy, hdeep⟩ := deepLevel_bounds (petalSize a) (show -H ≤ -1 by linarith [hH.1])
  have hrow : ∀ r, 0 < legRowOf a c r ∧ legRowOf a c r ≤ 3 * g + 5 / 4 + 1 / 1000 ∧
      ∀ k : Fin g, 21 / 20 < |legRowOf a c r - petalCentre k| := by
    intro r
    induction r using Fin.addCases with
    | left r =>
      simp only [legRowOf, Fin.append_left]
      obtain ⟨h1, h2, h3⟩ := petalRow_clear a r
      exact ⟨h1, by linarith, h3⟩
    | right l =>
      simp only [legRowOf, Fin.append_right]
      obtain ⟨h1, h2⟩ := legSlope_mem (g := g) c l
      obtain ⟨h3, -⟩ := leg_base_mem g c l
      refine ⟨lt_trans (by positivity) h3, ?_, fun k => ?_⟩
      · have hb := slopeBase_mul_crossHeight g
        have hy0 := crossHeight_mem g
        have hs : slopeSpan g * crossHeight g ≤ 1 / 1000 := by
          have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
          rw [slopeSpan, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have := mul_le_mul (crossWindow_mem g).2 hy0.2.le (crossHeight_pos g).le (by norm_num)
          linarith
        simp only [crossPosition] at hb
        nlinarith [mul_le_mul_of_nonneg_right h2.le (crossHeight_pos g).le]
      · have hk : (k : ℝ) + 1 ≤ g := by exact_mod_cast (show (k : ℕ) + 1 ≤ g from k.2)
        rw [petalCentre]
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  rw [← e] at hy hdeep
  obtain ⟨hX₁, hX₂⟩ := hX
  have x0 : 0 < q.1 := (lt_min (hrow i).1 (hrow _).1).trans_le hX₁
  have x1 : q.1 ≤ 3 * g + 5 / 4 + 1 / 1000 := hX₂.trans (max_le (hrow i).2.1 (hrow _).2.1)
  have hsq : ∀ u : ℝ, 21 / 20 ≤ |u| → 1 < u ^ 2 := fun u hu =>
    (one_lt_sq_iff_one_lt_abs u).2 (by linarith)
  refine ⟨?_, fun k => ?_⟩
  · nlinarith [hy.1, hy.2, (crossWindow_mem g).2, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  · rcases hend with h | h | h
    · rw [h]
      nlinarith [hsq _ ((hrow i).2.2 k).le, sq_nonneg q.2]
    · rw [h]
      nlinarith [hsq _ ((hrow (rowMap D i)).2.2 k).le, sq_nonneg q.2]
    · have h7 : 7 ≤ H := by
        have := five_le_capDepth (i := i) (k := rowMap D i) (PlanarMatching.rowMap_ne D i).symm
        linarith
      have h1 := hdeep (by linarith)
      nlinarith [hsq q.2 (le_abs.2 (.inr (by linarith))), sq_nonneg (q.1 - petalCentre k)]

/-- The strands of petals lie inside. -/
theorem isInner_of_mem_petalStrand {a : Fin g → ℕ} {q : ℝ × ℝ}
    (hq : q ∈ ⋃ j, ⋃ i, petalStrand a j i) : IsInner g (crossWindow g) q := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_petalNet_bounds (D := petalNest a)
    (by rw [petalNet_eq]; exact .inr hq)
  refine ⟨?_, h4⟩
  nlinarith [(crossWindow_mem g).2, sq_abs q.2, abs_nonneg q.2,
    (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]

/-- Whatever lies over the cut of the upper row lies outside. -/
theorem isOuter_of_le {q : ℝ × ℝ} (hq : netHeight g - 3 / 2 ≤ q.2) :
    IsOuter g (crossWindow g) q := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  simp only [netHeight] at hq
  rw [IsOuter]
  nlinarith [(crossWindow_mem g).2, sq_nonneg q.1]

variable {a b : Fin g → ℕ} {c : Fin n → ℕ} (D : PlanarMatching 0 (petalSize a + bundleSize c))
  (E : PlanarMatching 0 (petalSize b + bundleSize c))

/-- A piece at the lower row other than a leg keeps within `3/2` of it. -/
theorem abs_snd_track_inl_le (i : Fin (petalSize a + bundleSize c))
    (h : tilt (.inl i : Place a b c) = 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |(track D E (.inl i : Place a b c) u).2| ≤ 3 / 2 := by
  have hcl : IsClosed {u | |(track D E (.inl i : Place a b c) u).2| ≤ 3 / 2} :=
    isClosed_le (contDiff_track D E _).continuous.snd.abs continuous_const
  refine hcl.closure_subset_iff.2 (fun v hv => ?_)
    (by rwa [closure_Ioo (zero_ne_one (α := ℝ))] : u ∈ closure (Ioo (0 : ℝ) 1))
  obtain ⟨hz, hz'⟩ := track_zone D E (.inl i : Place a b c) hv
  by_cases ho : IsOutward (.inl i : Place a b c)
  · obtain ⟨h1, h2⟩ := hz ho
    exact abs_le.2 ⟨h1.le, by linarith⟩
  · induction i using Fin.addCases with
    | left r =>
      have h1 := hz' ho
      simp only [Sum.elim_inl, Fin.append_left, mem_Ioc] at h1
      exact abs_le.2 ⟨by linarith [h1.2.1], h1.2.2⟩
    | right q => simp [tilt, ho] at h

/-- A piece at the upper row other than a leg keeps within `3/2` of it. -/
theorem le_snd_track_inr (i : Fin (petalSize b + bundleSize c))
    (h : tilt (.inr i : Place a b c) = 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    netHeight g - 3 / 2 ≤ (track D E (.inr i : Place a b c) u).2 := by
  have hcl : IsClosed {u | netHeight g - 3 / 2 ≤ (track D E (.inr i : Place a b c) u).2} :=
    isClosed_le continuous_const (contDiff_track D E _).continuous.snd
  refine hcl.closure_subset_iff.2 (fun v hv => ?_)
    (by rwa [closure_Ioo (zero_ne_one (α := ℝ))] : u ∈ closure (Ioo (0 : ℝ) 1))
  obtain ⟨hz, hz'⟩ := track_zone D E (.inr i : Place a b c) hv
  show netHeight g - 3 / 2 ≤ _
  by_cases ho : IsOutward (.inr i : Place a b c)
  · obtain ⟨h1, -⟩ := hz ho
    linarith
  · induction i using Fin.addCases with
    | left r =>
      have h1 := hz' ho
      simp only [Sum.elim_inr, Fin.append_left, mem_Ico] at h1
      exact h1.2.1
    | right q => simp [tilt, ho] at h

/-- **The lower side.**  The pieces at the lower row other than legs lie inside. -/
theorem isInner_track_inl (i : Fin (petalSize a + bundleSize c))
    (h : tilt (.inl i : Place a b c) = 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsInner g (crossWindow g) (track D E (.inl i : Place a b c) u) := by
  obtain ⟨hy0, hy1⟩ := abs_le.1 (abs_snd_track_inl_le D E i h hu)
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hY : netHeight g = 3 * g + 4 := rfl
  have hmem : track D E (.inl i : Place a b c) u ∈ pictureSet D E :=
    iUnion_track D E ▸ mem_iUnion.2 ⟨_, mem_image_of_mem _ hu⟩
  rcases hmem with (h | ⟨q, hq, e⟩) | (h | ⟨q, hq, e⟩) | h
  · exact isInner_of_mem_pictureBottom h
  · rw [← e] at hy1
    have := ((isPlanarTangle_pictureBottom (a := b) (c := c) E).level_mem hq).2
    simp only [mirror] at hy1
    linarith
  · exact isInner_of_mem_petalStrand h
  · rw [← e] at hy1
    obtain ⟨-, -, h3, -⟩ := mem_petalNet_bounds (D := petalNest b)
      (by rw [petalNet_eq]; exact .inr hq)
    simp only [mirror] at hy1
    linarith [(abs_le.1 h3).2]
  · obtain ⟨r, hr⟩ := mem_iUnion.1 h
    obtain ⟨hy, e⟩ := Skein.mem_graphPiece.1 hr
    obtain ⟨h1, h2⟩ := legSlope_mem (g := g) c r
    refine ⟨?_, fun k => one_lt_sq_sub_petalCentre (e ▸ (leg_mem ⟨h1.le, h2.le⟩ _).1) k _⟩
    rw [e]
    refine sq_leg_lt ⟨h1.le, h2.le⟩ hy.1 (hy1.trans ?_)
    have hX := sq_crossHeight g
    simp only [crossPosition] at hX
    nlinarith [crossHeight_pos g, (crossWindow_mem g).2]

/-- **The upper side.**  The pieces at the upper row other than legs lie outside. -/
theorem isOuter_track_inr (i : Fin (petalSize b + bundleSize c))
    (h : tilt (.inr i : Place a b c) = 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsOuter g (crossWindow g) (track D E (.inr i : Place a b c) u) :=
  isOuter_of_le (le_snd_track_inr D E i h hu)

/-- The ribbon point of a piece in space. -/
theorem ribbonPoint_framedPiece (p : Place a b c) (ε u t : ℝ) :
    ribbonPoint ε (framedPiece D E p (0, u)) t =
      !₂[(track D E p u).1 + ε * t * (sideVector D E p u).1,
        (track D E p u).2 + ε * t * (sideVector D E p u).2, 1 / 2] := by
  have h : ∀ (q : ℝ × ℝ) (v : Space), (framed (𝓡 3) (slabMap id)
      (Skein.BoxAlgebra.flatPt q, v)).2 = (!₂[v 0, v 1, 2 * v 2] : Space) := fun q v => by
    show mfderiv (𝓡 3) (𝓡 3) (slabMap id) (Skein.BoxAlgebra.flatPt q) v = _
    rw [mfderiv_eq_fderiv]
    exact (fderiv_slabMap contDiff_id _ v).trans (by simp [fderiv_id])
  rw [ribbonPoint, proj_framedPiece]
  show _ + (ε * t) • (show Space from (framedPiece D E p (0, u)).2) = _
  rw [show (framedPiece D E p (0, u)).2 = _ from h _ _]
  ext i
  fin_cases i <;> simp

/-- The point at height `y` of the segment at `t` of the ribbon of a leg of half width `ε`. -/
def legRibbonPoint (g : ℕ) (c : Fin n → ℕ) (q : Fin (bundleSize c)) (ε t y : ℝ) : Space :=
  !₂[legSlope g c q * legLevel g y + legSign c q * ε * t * sideWidth g y, y, 1 / 2]

/-- The ribbon of a leg depends only on the heights. -/
theorem ribbonPoint_legStart (q : Fin (bundleSize c)) (ε t u : ℝ) :
    ribbonPoint ε (framedPiece D E (legStart a b c q) (0, u)) t =
      legRibbonPoint g c q ε t (track D E (legStart a b c q) u).2 := by
  rw [ribbonPoint_framedPiece, sideVector_legStart_eq D E q u, legRibbonPoint]
  have e : (track D E (legStart a b c q) u).1 =
      legSlope g c q * legLevel g (track D E (legStart a b c q) u).2 := by
    rw [track_legStart]
    rfl
  rw [e]
  ext i
  fin_cases i <;> simp; ring

/-- In the window the ribbon of a leg is a sector. -/
theorem legRibbonPoint_of_abs_le (q : Fin (bundleSize c)) (ε t : ℝ) {y : ℝ}
    (h : |y - crossHeight g| ≤ crossWindow g) :
    legRibbonPoint g c q ε t y = !₂[(legSlope g c q + legSign c q * ε * t) * y, y, 1 / 2] := by
  obtain ⟨w0, w1⟩ := crossWindow_mem g
  obtain ⟨y0, y1⟩ := crossHeight_mem g
  obtain ⟨u0, u1⟩ := abs_le.1 h
  rw [legRibbonPoint, sideWidth, middleWindow_eq_one (by rw [netHeight]; constructor <;> linarith),
    legLevel_of_abs_le h, one_pow, sub_self, zero_add, one_mul, ← add_mul]

end Canon.BHMVPlanar

end
