/-
The tetrahedra of a layer read in the fan box along a band.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerScreen
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.BandMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RayFrame
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RegionBlock

/-!
# A layer read in the fan box

Over the flat part the band is vertical, so a tetrahedron of a layer at a moved height is seen in
the box of the reference slab in three functions of its screen `(D, P, W)`.  The depth is affine in
`D` and `P`.  High over or deep under the line of the slots the place across in the ray frame
depends only on `P / (1 ± D)`: the line through the pole cuts that line at a fractional linear
function of it, since the slits rise a little, and this is tilted.  The time depends on `W` alone,
by the signed root of the edge less the level.

## Main definitions

* `FieldTheoryResults.Orbifold.layerFoot`: the straight point of a screen.
* `FieldTheoryResults.Orbifold.layerRay`, `layerTilted`: the cut on the line of the slots and the tilted cut.
* `FieldTheoryResults.Orbifold.layerTime`: the time.

## Main results

* `FieldTheoryResults.Orbifold.fanBox_bandMap_chart`: a chart of a layer in the fan box.
* `FieldTheoryResults.Orbifold.fanBox_rayPath_chart`: the three functions in the ray frame.
* `FieldTheoryResults.Orbifold.exists_hasDerivAt_layerTilted`, `exists_hasDerivAt_layerTime`: their signs.
-/

open Set Filter Function RibbonGraphB DefectTQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (mid peak halfWide hexSize slitDir one_lt_peak
  halfWide_pos)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightPoint)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale openHexagon)
open Canon.HandlebodyProfile (edge edge_pos)
open Canon.StandardSurface (lift sign)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ}

/-! ### The weights of a point of the screen -/

/-- The new vertex has a quarter more than the third coordinate of the screen. -/
theorem bary_layerFresh (b : Bool) (p : ℝ × ℝ × ℝ) :
    DualModel.bary p (freshPosition (!b) (poleIdx b)) = 1 / 4 + (layerScreen b p).2.2 := by
  cases b <;>
    simp [freshPosition, poleIdx, layerScreen_apply, DualModel.bary, outward] <;> ring

/-- **The collapsed weights on the screen**: the pole, the left end and the right end. -/
theorem collapse_layerScreen (b : Bool) {p : ℝ × ℝ × ℝ}
    (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)) :
    stdSimplex.map (poleIdx b).predAbove ⟨_, hp⟩ (poleIdx b) =
        (1 - outward b * (layerScreen b p).1) / 2 ∧
      stdSimplex.map (poleIdx b).predAbove ⟨_, hp⟩ (leftIdx b) =
        ((1 + outward b * (layerScreen b p).1) / 2 - (layerScreen b p).2.1) / 2 ∧
      stdSimplex.map (poleIdx b).predAbove ⟨_, hp⟩ (rightIdx b) =
        ((1 + outward b * (layerScreen b p).1) / 2 + (layerScreen b p).2.1) / 2 := by
  have e : ∀ i, (⟨DualModel.bary p, hp⟩ : stdSimplex ℝ (Fin 4)) i = DualModel.bary p i :=
    fun i => rfl
  rw [map_coord, map_coord, map_coord, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [predAbove_apply, e]
  cases b <;> simp [poleIdx, leftIdx, rightIdx, layerScreen_apply, DualModel.bary, outward] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The difference of the ends is at most their sum, and the depth at most one. -/
theorem layerScreen_bounds (b : Bool) {p : ℝ × ℝ × ℝ}
    (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)) :
    outward b * (layerScreen b p).1 ≤ 1 ∧
      |(layerScreen b p).2.1| ≤ (1 + outward b * (layerScreen b p).1) / 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := collapse_layerScreen b hp
  have n₀ := stdSimplex.zero_le (stdSimplex.map (poleIdx b).predAbove ⟨_, hp⟩) (poleIdx b)
  have n₁ := stdSimplex.zero_le (stdSimplex.map (poleIdx b).predAbove ⟨_, hp⟩) (leftIdx b)
  have n₂ := stdSimplex.zero_le (stdSimplex.map (poleIdx b).predAbove ⟨_, hp⟩) (rightIdx b)
  rw [h₀] at n₀
  rw [h₁] at n₁
  rw [h₂] at n₂
  exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! ### The straight point -/

/-- **The straight point of a screen.** -/
def layerFoot (x : RegionIndex g) (q : ℝ × ℝ × ℝ) : ℂ :=
  ⟨(layerBase x + layerFrame x q).1, (layerBase x + layerFrame x q).2.1⟩

/-- The straight point in the depth and the difference of the ends. -/
theorem layerFoot_apply (x : RegionIndex g) (q : ℝ × ℝ × ℝ) :
    (layerFoot x q).re - mid (g + 2) =
        (layerMiddle x - mid (g + 2)) * ((1 + outward (regionAbove x) * q.1) / 2) +
          q.2.1 * layerAcross x ∧
      (layerFoot x q).im = outward (regionAbove x) * peak (g + 2) *
        ((1 - outward (regionAbove x) * q.1) / 2) + q.2.1 * (slitDir.im / 20) := by
  simp only [layerFoot, layerBase, layerFrame_apply, Prod.fst_add, Prod.snd_add]
  cases regionAbove x <;> simp [outward] <;> constructor <;> ring

/-- **It is the straight point of the collapsed weights.** -/
theorem regionPoint_layerFoot (x : RegionIndex g) {p : ℝ × ℝ × ℝ}
    (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)) :
    regionPoint (reference_le g) x (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩) =
      layerFoot x (layerScreen (regionAbove x) p) := by
  have h := (sum_layerVertex_simplex x (!regionAbove x) (poleIdx (regionAbove x))
    ⟨_, hp⟩).symm.trans (sum_bary_layerVertex x p)
  simp only [Cell.toSpace, Prod.ext_iff] at h
  exact Complex.ext h.1 h.2.1

/-- **The depth in the box is affine.** -/
theorem pagePlace_layerFoot_fst (x : RegionIndex g) (q : ℝ × ℝ × ℝ) :
    (pagePlace (g + 2) (layerFoot x q)).1 = 1 / 2 - outward (regionAbove x) / 16 + q.1 / 16 -
      straightScale (g + 2) * (slitDir.im / 20) * q.2.1 := by
  have hp : peak (g + 2) ≠ 0 := by linarith [one_lt_peak (g + 2)]
  simp only [pagePlace, (layerFoot_apply x q).2, straightScale]
  cases regionAbove x <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
    field_simp <;> ring

/-- The middle across and the step across of a triangle are in the row. -/
theorem layerMiddle_bound (x : RegionIndex g) :
    |layerMiddle x - mid (g + 2)| ≤ ((g : ℝ) + 2) / 2 ∧ |layerAcross x| ≤ 1 / 2 := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩
  · have hk : (k : ℝ) + 1 ≤ g := by exact_mod_cast k.2
    have h0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    simp [layerMiddle, layerAcross, leftGap, rightGap, mid, slitDir, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num <;> linarith
  · have hk : ((k : ℕ) : ℝ) ≤ g := by exact_mod_cast Fin.is_le k
    have h0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    simp [layerMiddle, layerAcross, leftGap, rightGap, mid, slitDir, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num <;> linarith

/-- Off the pole the straight point is in the hexagon. -/
theorem layerFoot_mem_openHexagon (x : RegionIndex g) {q : ℝ × ℝ × ℝ}
    (h₀ : -1 < outward (regionAbove x) * q.1) (h₁ : outward (regionAbove x) * q.1 ≤ 1)
    (hP : |q.2.1| ≤ (1 + outward (regionAbove x) * q.1) / 2) :
    layerFoot x q ∈ openHexagon (g + 2) := by
  obtain ⟨hre, him⟩ := layerFoot_apply x q
  obtain ⟨hv, hA⟩ := layerMiddle_bound x
  set a := (1 + outward (regionAbove x) * q.1) / 2 with ha
  have ha0 : 0 < a := by linarith
  have ha1 : 0 ≤ 1 - a := by linarith
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hp : 1000 * ((g : ℝ) + 3) = peak (g + 2) := by simp [peak]; ring
  have hp0 : 0 < peak (g + 2) := by linarith
  have hw := halfWide_pos (g + 2)
  have hw' : ((g : ℝ) + 5) / 2 = halfWide (g + 2) := by simp [halfWide]; ring
  have hre' : |(layerFoot x q).re - mid (g + 2)| ≤ a * (((g : ℝ) + 3) / 2) := by
    rw [hre]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos ha0]
    nlinarith [mul_le_mul_of_nonneg_right hv ha0.le,
      mul_le_mul hP hA (abs_nonneg _) ha0.le]
  have him' : |(layerFoot x q).im| ≤ peak (g + 2) * (1 - a) + a / 1000 := by
    rw [him]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have e : (1 - outward (regionAbove x) * q.1) / 2 = 1 - a := by rw [ha]; ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg ha1, abs_of_pos hp0,
        show |outward (regionAbove x)| = 1 by cases regionAbove x <;> simp [outward], one_mul]
    · rw [abs_mul, show |slitDir.im / 20| = 10 / 10001 by norm_num [slitDir]]
      nlinarith [abs_nonneg q.2.1]
  show hexSize (g + 2) (layerFoot x q - (mid (g + 2) : ℂ)) < 1
  simp only [hexSize, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero]
  refine max_lt ?_ ?_
  · rw [div_lt_one hw]
    refine hre'.trans_lt ?_
    rw [← hw']
    nlinarith
  · have h₂ : |(layerFoot x q).im| / peak (g + 2) ≤ 1 - a + a / (1000 * peak (g + 2)) := by
      rw [div_le_iff₀ hp0]
      refine him'.trans (le_of_eq ?_)
      field_simp
    have h₃ : |(layerFoot x q).re - mid (g + 2)| * ((1 - 1 / peak (g + 2)) / halfWide (g + 2)) ≤
        a * ((g + 3) / (g + 5)) := by
      refine (mul_le_mul hre' (div_le_div_of_nonneg_right (b := 1) (by
        have := one_div_pos.2 hp0
        linarith) hw.le) ?_ (by positivity)).trans (le_of_eq ?_)
      · refine div_nonneg ?_ hw.le
        rw [sub_nonneg, div_le_one hp0]
        linarith
      · rw [← hw']
        field_simp
    have h₄ : a / (1000 * peak (g + 2)) + a * ((g + 3) / (g + 5)) < a := by
      rw [← hp]
      field_simp
      nlinarith
    linarith

/-- High over the line of the slots, deep under it for a pole below, when the depth is small. -/
theorem layerFoot_high (x : RegionIndex g) {q : ℝ × ℝ × ℝ}
    (hD : outward (regionAbove x) * q.1 ≤ 19 / 50) (hP : |q.2.1| ≤ 1) :
    300 * (((g + 2 : ℕ) : ℝ) + 1) ≤ outward (regionAbove x) * (layerFoot x q).im := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  rw [(layerFoot_apply x q).2]
  obtain ⟨p₁, p₂⟩ := abs_le.1 hP
  cases hb : regionAbove x <;> simp [hb, outward, peak, slitDir] at hD ⊢ <;>
    nlinarith [mul_nonneg (sub_nonneg.2 hD) (show (0 : ℝ) ≤ g + 3 by linarith)]

/-! ### The place across -/

/-- **Where the line through the pole cuts the line of the slots**, by the ray `P / (1 ± D)`. -/
def layerRay (x : RegionIndex g) (r : ℝ) : ℝ :=
  mid (g + 2) + (layerMiddle x - mid (g + 2) + 2 * r * layerAcross x) /
    (1 - outward (regionAbove x) * r * (slitDir.im / (10 * peak (g + 2))))

/-- **The place across in the ray frame.** -/
def layerTilted (x : RegionIndex g) (r : ℝ) : ℝ :=
  layerRay x r + outward (regionAbove x) / 210 * sweepWeight (g + 2) (layerRay x r)

/-- **In the ray frame a straight point high over the line keeps its ray alone.** -/
theorem fanRay_layerFoot (x : RegionIndex g) {q : ℝ × ℝ × ℝ}
    (h₀ : -1 < outward (regionAbove x) * q.1)
    (h : 300 * (((g + 2 : ℕ) : ℝ) + 1) ≤ outward (regionAbove x) * (layerFoot x q).im) :
    fanRay (g + 2) (layerFoot x q) =
      layerTilted x (q.2.1 / (1 + outward (regionAbove x) * q.1)) := by
  have hp : peak (g + 2) ≠ 0 := by linarith [one_lt_peak (g + 2)]
  have h300 : (0 : ℝ) < 300 * (((g + 2 : ℕ) : ℝ) + 1) := by positivity
  have habs : |(layerFoot x q).im| = outward (regionAbove x) * (layerFoot x q).im := by
    cases hb : regionAbove x <;> simp [hb, outward] at h ⊢ <;> linarith
  suffices hu : mid (g + 2) + ((layerFoot x q).re - mid (g + 2)) /
      (1 - |(layerFoot x q).im| / peak (g + 2)) =
        layerRay x (q.2.1 / (1 + outward (regionAbove x) * q.1)) by
    rw [fanRay_of_high _ h, hu]
    rfl
  obtain ⟨hre, him⟩ := layerFoot_apply x q
  have ha : 1 + outward (regionAbove x) * q.1 ≠ 0 := by linarith
  have hσ : outward (regionAbove x) * outward (regionAbove x) = 1 := by
    cases regionAbove x <;> simp [outward]
  rw [habs, hre, him, layerRay]
  congr 1
  rw [show (1 : ℝ) - outward (regionAbove x) * (outward (regionAbove x) * peak (g + 2) *
      ((1 - outward (regionAbove x) * q.1) / 2) + q.2.1 * (slitDir.im / 20)) / peak (g + 2) =
    (1 + outward (regionAbove x) * q.1) / 2 * (1 - outward (regionAbove x) *
      (q.2.1 / (1 + outward (regionAbove x) * q.1)) * (slitDir.im / (10 * peak (g + 2)))) by
      field_simp
      linear_combination (-200 * peak (g + 2) * (1 - outward (regionAbove x) * q.1)) * hσ]
  rw [show (layerMiddle x - mid (g + 2)) * ((1 + outward (regionAbove x) * q.1) / 2) +
      q.2.1 * layerAcross x = (1 + outward (regionAbove x) * q.1) / 2 *
        (layerMiddle x - mid (g + 2) + 2 * (q.2.1 / (1 + outward (regionAbove x) * q.1)) *
          layerAcross x) by field_simp]
  exact mul_div_mul_left _ _ (div_ne_zero ha two_ne_zero)

/-- The denominator of the cut is positive on the rays of a triangle. -/
theorem layerRay_den_pos (x : RegionIndex g) {r : ℝ} (hr : |r| ≤ 1) :
    0 < 1 - outward (regionAbove x) * r * (slitDir.im / (10 * peak (g + 2))) := by
  have hp := one_lt_peak (g + 2)
  have h : |outward (regionAbove x) * r * (slitDir.im / (10 * peak (g + 2)))| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul,
      show |outward (regionAbove x)| = 1 by cases regionAbove x <;> simp [outward], one_mul]
    refine (mul_le_mul hr ?_ (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    rw [abs_div, abs_of_pos (show 0 < 10 * peak (g + 2) by linarith),
      div_le_iff₀ (show 0 < 10 * peak (g + 2) by linarith)]
    norm_num [slitDir]
    linarith
  linarith [(abs_le.1 h).2]

/-- **The place across follows the ray**, forwards at a slot and backwards at a gap. -/
theorem exists_hasDerivAt_layerTilted (x : RegionIndex g) {r : ℝ} (hr : |r| ≤ 1) :
    ∃ d, HasDerivAt (layerTilted x) d r ∧ 0 < outward x.isLeft * d := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  obtain ⟨hv, -⟩ := layerMiddle_bound x
  set v := layerMiddle x - mid (g + 2) with hvdef
  set σ := outward (regionAbove x) with hσdef
  set k := slitDir.im / (10 * peak (g + 2)) with hkdef
  have hσ : |σ| = 1 := by cases h : regionAbove x <;> simp [σ, h, outward]
  have hk : |v * σ * k| ≤ 1 / 10000 := by
    have hk0 : |k| = 20 / 10001 / peak (g + 2) := by
      have : 0 < peak (g + 2) := by linarith [one_lt_peak (g + 2)]
      rw [hkdef, abs_div, abs_of_pos (show 0 < 10 * peak (g + 2) by linarith)]
      norm_num [slitDir]
      field_simp
      norm_num
    have hp : 1000 * ((g : ℝ) + 3) = peak (g + 2) := by simp [peak]; ring
    rw [abs_mul, abs_mul, hσ, hk0, ← hp, mul_one]
    calc |v| * (20 / 10001 / (1000 * ((g : ℝ) + 3))) ≤
        ((g : ℝ) + 2) / 2 * (20 / 10001 / (1000 * ((g : ℝ) + 3))) :=
          mul_le_mul_of_nonneg_right hv (by positivity)
      _ ≤ 1 / 10000 := by field_simp; linarith
  have hden : (1 : ℝ) - σ * r * k ≠ 0 := (layerRay_den_pos x hr).ne'
  have hray : HasDerivAt (layerRay x)
      ((2 * layerAcross x + v * σ * k) / (1 - σ * r * k) ^ 2) r := by
    have h₁ : HasDerivAt (fun r => v + 2 * r * layerAcross x) (2 * layerAcross x) r := by
      simpa using ((((hasDerivAt_id r).const_mul 2).mul_const (layerAcross x)).const_add v)
    have h₂ : HasDerivAt (fun r => 1 - σ * r * k) (-(σ * k)) r := by
      simpa using ((((hasDerivAt_id r).const_mul σ).mul_const k).const_sub 1)
    exact ((h₁.div h₂ hden).const_add (mid (g + 2))).congr_deriv (by ring)
  have hsq : 0 < (1 - σ * r * k) ^ 2 := pow_two_pos_of_ne_zero hden
  have hsign : 0 < outward x.isLeft * ((2 * layerAcross x + v * σ * k) / (1 - σ * r * k) ^ 2) := by
    rw [mul_div_assoc']
    refine div_pos ?_ hsq
    obtain ⟨k₁, k₂⟩ := abs_le.1 hk
    rcases x with ⟨j, b⟩ | ⟨j, b⟩ <;>
      simp [layerAcross, leftGap, rightGap, outward, slitDir] <;> linarith
  set w := deriv (sweepWeight (g + 2)) (layerRay x r)
  have hw : |w| ≤ 15 := by
    have hlip : LipschitzWith 15 (sweepWeight (g + 2)) := LipschitzWith.of_dist_le_mul
      fun u v => by simpa [Real.dist_eq] using abs_sweepWeight_sub_le (g + 2) u v
    simpa using norm_deriv_le_of_lipschitz (x₀ := layerRay x r) hlip
  have hw' := ((contDiff_sweepWeight (g + 2)).differentiable (by simp) (layerRay x r)).hasDerivAt
  refine ⟨_, hray.add ((hw'.comp r hray).const_mul (σ / 210)), ?_⟩
  have hpos : 0 < 1 + σ / 210 * w := by
    have hb : |σ / 210 * w| ≤ 15 / 210 := by
      rw [abs_mul, abs_div, hσ, abs_of_pos (show (0 : ℝ) < 210 by norm_num)]
      linarith
    linarith [(abs_le.1 hb).1]
  rw [show ∀ d : ℝ, d + σ / 210 * (w * d) = (1 + σ / 210 * w) * d from fun d => by ring,
    mul_left_comm]
  exact mul_pos hpos hsign

/-- The place across is smooth on the rays of a triangle. -/
theorem contDiffAt_layerTilted (x : RegionIndex g) {r : ℝ} (hr : |r| ≤ 1) :
    ContDiffAt ℝ ∞ (layerTilted x) r := by
  have h : ContDiffAt ℝ ∞ (layerRay x) r :=
    contDiffAt_const.add ((contDiffAt_const.add ((contDiffAt_const.mul contDiffAt_id).mul
      contDiffAt_const)).div (contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).mul
        contDiffAt_const)) (layerRay_den_pos x hr).ne')
  exact h.add (contDiffAt_const.mul ((contDiff_sweepWeight (g + 2)).contDiffAt.comp r h))

/-- At one depth the place across follows the difference of the ends with the same sign. -/
theorem exists_hasDerivAt_layerTilted_ray (x : RegionIndex g) {D P : ℝ}
    (h₀ : -1 < outward (regionAbove x) * D)
    (hP : |P| ≤ (1 + outward (regionAbove x) * D) / 2) :
    ∃ d, HasDerivAt (fun P => layerTilted x (P / (1 + outward (regionAbove x) * D))) d P ∧
      0 < outward x.isLeft * d := by
  have ha : 0 < 1 + outward (regionAbove x) * D := by linarith
  obtain ⟨d, hd, hpos⟩ := exists_hasDerivAt_layerTilted x
    (r := P / (1 + outward (regionAbove x) * D))
    (by rw [abs_div, abs_of_pos ha, div_le_one ha]; linarith)
  refine ⟨_, hd.comp (h := fun P => P / (1 + outward (regionAbove x) * D)) P
    ((hasDerivAt_id P).div_const _), ?_⟩
  rw [← mul_assoc]
  exact mul_pos hpos (one_div_pos.2 ha)

/-! ### The time -/

/-- **The time of a screen** on the sheet `b`, at the height moved by `f` along the level `c`. -/
def layerTime (f c : ℝ → ℝ) (b : Bool) (W : ℝ) : ℝ :=
  1 / 2 + sign b * √(edge - c (f (7 / 8 - W / 2))) / (2 * √edge)

/-- The levels of a band stay under the edge. -/
theorem IsBandLevel.lt_edge {m : ℝ} {c : ℝ → ℝ} (hc : IsBandLevel g m c) {h : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) : c h < edge :=
  (hc.mem_Icc hh).2.trans_lt (SkeinStructure.GraphBasis.Model.level_half_lt_edge g)

/-- **The time falls with `W` on the upper sheet and rises on the lower.** -/
theorem exists_hasDerivAt_layerTime {m : ℝ} {c f : ℝ → ℝ} (hc : IsBandLevel g m c) (b : Bool)
    {W f' : ℝ} (hf : HasDerivAt f f' (7 / 8 - W / 2)) (hf' : 0 < f')
    (hh : f (7 / 8 - W / 2) ∈ Icc (0 : ℝ) 1) :
    ∃ d, HasDerivAt (layerTime f c b) d W ∧ sign b * d < 0 := by
  set h := f (7 / 8 - W / 2)
  have hin : HasDerivAt (fun W : ℝ => 7 / 8 - W / 2) (-(1 / 2)) W := by
    simpa using ((hasDerivAt_id W).div_const 2).const_sub (7 / 8 : ℝ)
  have hcd := ((hc.contDiffAt h hh).differentiableAt (by simp)).hasDerivAt
  have hpos : 0 < edge - c h := sub_pos.2 (hc.lt_edge hh)
  have hroot := ((hcd.comp W (hf.comp W hin)).const_sub edge).sqrt hpos.ne'
  refine ⟨_, ((hroot.const_mul (sign b)).div_const (2 * √edge)).const_add (1 / 2), ?_⟩
  rw [mul_div_assoc', ← mul_assoc, show sign b * sign b = 1 by cases b <;> simp [sign], one_mul]
  refine div_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_ ?_) ?_
  · nlinarith [mul_pos hf' (neg_pos.2 (hc.deriv_neg h hh))]
  · exact mul_pos two_pos (Real.sqrt_pos.2 hpos)
  · exact mul_pos two_pos (Real.sqrt_pos.2 edge_pos)

/-- The time is smooth. -/
theorem contDiffAt_layerTime {m : ℝ} {c f : ℝ → ℝ} (hc : IsBandLevel g m c) (b : Bool) {W : ℝ}
    (hf : ContDiffAt ℝ ∞ f (7 / 8 - W / 2)) (hh : f (7 / 8 - W / 2) ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (layerTime f c b) W := by
  have hin : ContDiffAt ℝ ∞ (fun W : ℝ => f (7 / 8 - W / 2)) W :=
    hf.comp W (contDiffAt_const.sub (contDiffAt_id.div_const 2))
  exact contDiffAt_const.add ((contDiffAt_const.mul
    ((contDiffAt_const.sub ((hc.contDiffAt _ hh).comp W hin)).sqrt
      (sub_pos.2 (hc.lt_edge hh)).ne')).div_const _)

/-! ### The chart in the fan box -/

/-- The fan box after the lens keeps the chart, and its time is affine in the height. -/
theorem fanBox_lensPlace (n : ℕ) (Pf : ℝ → ℝ × ℝ → ℝ × ℝ) (K : ℝ × ℝ × ℝ → ℂ) {t m : ℝ}
    (ht : t < m) (p : ℝ × ℝ × ℝ) :
    fanBox n Pf t m (lensPlace K t m p) =
      ((Pf 1 (pagePlace n (K p))).1, (Pf 1 (pagePlace n (K p))).2,
        1 / 2 + p.2.2 / (2 * √edge)) := by
  have hs : (√edge : ℝ) ≠ 0 := (Real.sqrt_pos.2 edge_pos).ne'
  have hm : m - t ≠ 0 := (sub_pos.2 ht).ne'
  rw [fanBox, show straightPoint (lensPlace K t m p) = K p from Complex.ext rfl rfl]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [lensPlace, slabTime]
  field_simp
  ring

section Chart

variable {N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K)
  (hN : ∀ x q, δ x q = referenceTriangle g N x q)
  {T : TetraSystem (BordismB.cylinder (atomSurface g).surface).carrier
    ((modelWithCornersEuclideanHalfSpace (2 + 1)).boundary
      (BordismB.cylinder (atomSurface g).surface).carrier)}
  {t : Fin T.card} {x : RegionIndex g} {c : Bool}
  (hcell : ∀ y, T.cell t y = (doublePattern hδ hK).layerPoint (!regionAbove x)
    (doubleIndex g (x, c), poleIdx (regionAbove x)) y)
include hN hcell

/-- The height and the foot of a point of a layer. -/
theorem cylinderDiffeomorph_layerChart {p : ℝ × ℝ × ℝ}
    (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)) :
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface (T.chart t p)).1 : ℝ) =
        7 / 8 - (layerScreen (regionAbove x) p).2.2 / 2 ∧
      (BordismB.cylinderDiffeomorph (atomSurface g).surface (T.chart t p)).2 =
        lift g c (referenceTriangle g N x
          (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)) := by
  rw [T.chart_of_mem hp, hcell]
  obtain ⟨e₁, e₂⟩ := (doublePattern hδ hK).cylinderDiffeomorph_layerPoint (!regionAbove x)
    (doubleIndex g (x, c), poleIdx (regionAbove x)) ⟨_, hp⟩
  rw [e₁, e₂, doublePattern_tri, hN]
  refine ⟨?_, rfl⟩
  show 1 - DualModel.bary p (freshPosition (!regionAbove x) (poleIdx (regionAbove x))) / 2 = _
  rw [bary_layerFresh]
  ring

variable {m : ℝ} {cl f : ℝ → ℝ} (hc : IsBandLevel g m cl) {p : ℝ × ℝ × ℝ}
  (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4))
  {z : (BordismB.cylinder (atomSurface g).surface).carrier}
  (hfoot : (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 =
    (BordismB.cylinderDiffeomorph (atomSurface g).surface (T.chart t p)).2)
  (hheight : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) =
    f ((BordismB.cylinderDiffeomorph (atomSurface g).surface (T.chart t p)).1 : ℝ))
  (hflat : ∀ᶠ u in 𝓝 (referenceTriangle g N x
    (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
  {t₂ m₂ : ℝ} (ht : t₂ < m₂)
include hfoot hheight hflat ht

/-- **A chart of a layer in the fan box**: over the flat part, at the height moved by `f`, it is
the place of the straight point of the screen and the time of its third coordinate. -/
theorem fanBox_bandMap_chart (Pf : ℝ → ℝ × ℝ → ℝ × ℝ) :
    fanBox (g + 2) Pf t₂ m₂ (lensPlace (referenceChart g N) t₂ m₂ (bandMap hc z).1) =
      ((Pf 1 (pagePlace (g + 2) (layerFoot x (layerScreen (regionAbove x) p)))).1,
        (Pf 1 (pagePlace (g + 2) (layerFoot x (layerScreen (regionAbove x) p)))).2,
        layerTime f cl c (layerScreen (regionAbove x) p).2.2) := by
  obtain ⟨e₁, e₂⟩ := cylinderDiffeomorph_layerChart hδ hK hN hcell hp
  set u := referenceTriangle g N x (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)
  have hz : (bandMap hc z).1 = (u.1, u.2, sign c *
      √(edge - cl (f (7 / 8 - (layerScreen (regionAbove x) p).2.2 / 2)))) := by
    show bandPoint g (_, cl _) = _
    rw [hfoot, e₂, hheight, e₁]
    refine bandPoint_lift c hflat (hc.mem_Ico ?_)
    rw [← e₁, ← hheight]
    exact Subtype.coe_prop _
  rw [fanBox_lensPlace _ _ _ ht, hz, referenceChart_triangle, regionPoint_layerFoot x hp,
    layerTime]

/-- **The three functions of the ray frame**: near the coupon the depth is affine, the place
across is that of the ray and the time that of the third coordinate. -/
theorem fanBox_rayPath_chart {R : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
      ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w)))
    (h₀ : -1 < outward (regionAbove x) * (layerScreen (regionAbove x) p).1)
    (hD : outward (regionAbove x) * (layerScreen (regionAbove x) p).1 ≤ 19 / 50) :
    fanBox (g + 2) R t₂ m₂ (lensPlace (referenceChart g N) t₂ m₂ (bandMap hc z).1) =
      (1 / 2 - outward (regionAbove x) / 16 + (layerScreen (regionAbove x) p).1 / 16 -
          straightScale (g + 2) * (slitDir.im / 20) * (layerScreen (regionAbove x) p).2.1,
        fanHeight (g + 2) (layerTilted x ((layerScreen (regionAbove x) p).2.1 /
          (1 + outward (regionAbove x) * (layerScreen (regionAbove x) p).1))),
        layerTime f cl c (layerScreen (regionAbove x) p).2.2) := by
  obtain ⟨b₁, b₂⟩ := layerScreen_bounds (regionAbove x) hp
  rw [fanBox_bandMap_chart hδ hK hN hcell hc hp hfoot hheight hflat ht,
    hR _ (layerFoot_mem_openHexagon x h₀ b₁ b₂), pagePlace_layerFoot_fst,
    fanRay_layerFoot x h₀ (layerFoot_high x hD (by linarith))]

end Chart

end FieldTheoryResults.Orbifold

end
