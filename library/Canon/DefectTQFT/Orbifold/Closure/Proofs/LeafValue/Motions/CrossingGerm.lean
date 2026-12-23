/-
The screen of a crossing in the ray frame near its centre.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.GermMotion

/-!
# The screen of a crossing near its centre

The screen of a triangle of a layer, read in the ray frame with the time of the screen, has its
centre at the place of the strand of the triangle.  It is smooth there with a differential that
keeps the direction of the depth, and one small motion near the centres makes all the screens of a
region affine there.

## Main definitions

* `FurtherProofs.Orbifold.raySlope`: the rate across of the screen at a centre.
* `FurtherProofs.Orbifold.crossingCentre`: the centre.
* `FurtherProofs.Orbifold.crossingLinear`: the differential at the centre.

## Main results

* `FurtherProofs.Orbifold.rayPlace_eq_tilted`: the centre is at the place of the strand.
* `FurtherProofs.Orbifold.pairwise_rayPlace`: the order of the places.
* `FurtherProofs.Orbifold.hasFDerivAt_screenPoint`: the differential.
* `FurtherProofs.Orbifold.eventually_exists_crossingGerm`: the motion that makes screens affine.
-/

open Set Filter Function Topology Metric RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (position mid peak slitDir one_lt_peak)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath slots)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-- The rate across of the screen of a triangle at its centre. -/
def raySlope (x : RegionIndex g) : ℝ :=
  deriv (fun r => fanHeight (g + 2) (layerTilted x r)) 0

/-- The centre of the screen of a triangle, at the time zero of the screen. -/
def crossingCentre (x : RegionIndex g) : ℝ × ℝ × ℝ :=
  (1 / 2 - outward (regionAbove x) / 16, rayPlace (.inl x), 0)

/-- The differential of the screen of a triangle at its centre. -/
def crossingLinear (x : RegionIndex g) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((1 / 16 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      (straightScale (g + 2) * (slitDir.im / 20)) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((raySlope x • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem crossingLinear_apply (x : RegionIndex g) (q : ℝ × ℝ × ℝ) :
    crossingLinear x q = (q.1 / 16 - straightScale (g + 2) * (slitDir.im / 20) * q.2.1,
      raySlope x * q.2.1, q.2.2) := by
  simp [crossingLinear]
  ring

/-- **The place of the strand of a triangle is the middle of its ray frame.** -/
theorem rayPlace_eq_tilted (x : RegionIndex g) :
    rayPlace (.inl x) = fanHeight (g + 2) (layerTilted x 0) := by
  set b := regionAbove x with hb
  set z := restPath (g + 2) (regionEmb (reference_le g) (.inl x))
  have hp := one_lt_peak (g + 2)
  have e : z.re - mid (g + 2) = 2 / 3 * (layerMiddle x - mid (g + 2)) ∧
      z.im = outward b * peak (g + 2) / 3 := by
    simp only [z, restPath, regionEmb, Sum.map_inl, Sum.elim_inl, Cell.centroid,
      rowTable_regionCorner, Fin.sum_univ_three, regionCorner, layerMiddle, hb]
    cases regionAbove x <;>
      simp [endCorners, position, slots, outward, Complex.real_smul] <;>
      constructor <;> ring
  obtain ⟨hre, him⟩ := e
  have habs : |z.im| = peak (g + 2) / 3 := by
    rw [him, abs_div, abs_mul, abs_of_pos (show 0 < peak (g + 2) by linarith)]
    cases b <;> simp [outward]
  have hhigh : 300 * (((g + 2 : ℕ) : ℝ) + 1) ≤ outward b * z.im := by
    have : outward b * z.im = peak (g + 2) / 3 := by
      rw [him]
      cases b <;> norm_num [outward, neg_div]
    rw [this, peak]
    linarith [((g + 2 : ℕ).cast_nonneg : (0 : ℝ) ≤ ((g + 2 : ℕ) : ℝ))]
  have hu : mid (g + 2) + (z.re - mid (g + 2)) / (1 - |z.im| / peak (g + 2)) =
      layerRay x 0 := by
    rw [hre, habs, layerRay]
    field_simp
    ring
  show fanHeight (g + 2) (fanRay (g + 2) z) = _
  rw [fanRay_of_high b hhigh, hu]
  rfl

/-- The place across follows the ray at the centre, forwards at a slot and backwards at a gap. -/
theorem raySlope_pos (x : RegionIndex g) :
    0 < outward x.isLeft * raySlope x ∧
      HasDerivAt (fun r => fanHeight (g + 2) (layerTilted x r)) (raySlope x) 0 := by
  obtain ⟨d, hd, hpos⟩ := exists_hasDerivAt_layerTilted x (r := 0) (by simp)
  have h : HasDerivAt (fun r => fanHeight (g + 2) (layerTilted x r))
      (4 / 3 * (straightScale (g + 2) * d)) 0 :=
    ((hd.sub_const _).const_mul (straightScale (g + 2))).const_mul (4 / 3) |>.add_const _
  rw [raySlope, h.deriv]
  refine ⟨?_, h⟩
  rw [show outward x.isLeft * (4 / 3 * (straightScale (g + 2) * d)) =
    4 / 3 * straightScale (g + 2) * (outward x.isLeft * d) by ring]
  exact mul_pos (mul_pos (by norm_num) (straightScale_pos _)) hpos

/-- The screen is smooth where the ray is that of the triangle. -/
theorem contDiffAt_screenPoint (x : RegionIndex g) {q : ℝ × ℝ × ℝ}
    (h : |q.2.1| < 1 + outward (regionAbove x) * q.1) :
    ContDiffAt ℝ ∞ (screenPoint x id) q := by
  have h0 : 0 < 1 + outward (regionAbove x) * q.1 := (abs_nonneg _).trans_lt h
  have hr : |q.2.1 / (1 + outward (regionAbove x) * q.1)| ≤ 1 := by
    rw [abs_div, abs_of_pos h0, div_le_one h0]
    exact h.le
  refine ((contDiffAt_const.add (contDiffAt_fst.div_const _)).sub (contDiffAt_const.mul
    (contDiffAt_fst.comp q contDiffAt_snd))).prodMk (ContDiffAt.prodMk ?_
      (contDiffAt_snd.comp q contDiffAt_snd))
  exact ((contDiffAt_const.mul ((((contDiffAt_layerTilted x hr).comp q
    ((contDiffAt_fst.comp q contDiffAt_snd).div
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)) h0.ne')).sub
        contDiffAt_const) |> (contDiffAt_const.mul ·))).add contDiffAt_const)

/-- **The differential of the screen at its centre.** -/
theorem hasFDerivAt_screenPoint (x : RegionIndex g) :
    screenPoint x id 0 = crossingCentre x ∧
      HasFDerivAt (screenPoint x id) (crossingLinear x) 0 := by
  set σ := outward (regionAbove x)
  refine ⟨by simp [screenPoint, crossingCentre, rayPlace_eq_tilted], ?_⟩
  have hden : HasFDerivAt (fun q : ℝ × ℝ × ℝ => 1 + σ * q.1) _ 0 :=
    ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul σ).const_add 1
  have hP : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1) _ 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ × ℝ))).fst
  have hray : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1 / (1 + σ * q.1))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 := by
    refine (hP.mul ((hasDerivAt_inv (x := 1 + σ * (0 : ℝ × ℝ × ℝ).1) (by simp)).comp_hasFDerivAt
      (0 : ℝ × ℝ × ℝ) hden)).congr_fderiv ?_
    ext <;> simp
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ × ℝ))).mul_const (1 / 16 : ℝ)).const_add
    (1 / 2 - σ / 16) |>.sub (hP.const_mul (straightScale (g + 2) * (slitDir.im / 20)))
  have hu : HasFDerivAt
      (fun q : ℝ × ℝ × ℝ => fanHeight (g + 2) (layerTilted x (q.2.1 / (1 + σ * q.1)))) _ 0 :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun r => fanHeight (g + 2) (layerTilted x r))
      (0 : ℝ × ℝ × ℝ) (by simpa using (raySlope_pos x).2) hray
  refine ((hd.prodMk (hu.prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ × ℝ))).snd))).congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · simp [screenPoint, σ]
    ring
  · ext <;> simp [crossingLinear]

/-- The differential is bijective and keeps the direction of the depth. -/
theorem bijective_crossingLinear (x : RegionIndex g) : Bijective (crossingLinear x) := by
  have h : raySlope x ≠ 0 := fun h => by simpa [h] using (raySlope_pos x).1
  have hi : Injective (crossingLinear x) := (injective_iff_map_eq_zero _).2 fun q hq => by
    simp only [crossingLinear_apply, Prod.mk_eq_zero, mul_eq_zero, h, false_or] at hq
    obtain ⟨h₁, h₂, h₃⟩ := hq
    rw [h₂, mul_zero, sub_zero] at h₁
    exact Prod.ext (by simpa using h₁) (Prod.ext h₂ h₃)
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (crossingLinear x).toLinearMap)).1 hi⟩

/-- **The places of the strands increase in the order of the sweep.** -/
theorem pairwise_rayPlace : (regionOrder g).Pairwise fun y y' => rayPlace y < rayPlace y' :=
  (List.pairwise_map.1 (pairwise_regionOrder (reference_le g))).imp fun {_ _} e =>
    strictMono_fanHeight (fanRay_restPath_lt e)

/-- The places of the strands are apart. -/
theorem rayPlace_injective : Injective (rayPlace (g := g)) := fun y y' e => by
  by_contra hne
  have : Std.Symm fun y y' : RegionStrand g => rayPlace y ≠ rayPlace y' :=
    ⟨fun _ _ e => e.symm⟩
  exact (pairwise_rayPlace.imp fun {_ _} h => h.ne).forall (mem_regionOrder y)
    (mem_regionOrder y') hne e

/-- The centres are apart. -/
theorem crossingCentre_injective : Injective (crossingCentre (g := g)) := fun _ _ h => by
  simp only [crossingCentre, Prod.mk.injEq] at h
  exact Sum.inl_injective (rayPlace_injective h.2.1)

/-- **One small motion makes all screens affine near their centres**, inside small boxes about
them. -/
theorem eventually_exists_crossingGerm (g : ℕ) {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧
      K ⊆ ⋃ x : RegionIndex g, ball (crossingCentre x) w ∧
      (∀ y, G 0 y = y) ∧ (∀ t, ∀ y ∉ K, G t y = y) ∧ (∀ t, Injective (G t)) ∧
      (∀ t y, 0 < det3 (fderiv ℝ (G t) y (1, 0, 0)) (fderiv ℝ (G t) y (0, 1, 0))
        (fderiv ℝ (G t) y (0, 0, 1))) ∧
      (∀ t y, ‖G t y - y‖ ≤ ε ∧
        ‖fderiv ℝ (G t) y - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ ≤ ε) ∧
      (∀ t, ∀ x : RegionIndex g, G t (crossingCentre x) = crossingCentre x) ∧
      ∀ x : RegionIndex g, ∀ q ∈ closedBall (0 : ℝ × ℝ × ℝ) ρ,
        G 1 (screenPoint x id q) = crossingCentre x + crossingLinear x q := by
  have h0 : ∀ x : RegionIndex g, screenPoint x id 0 = crossingCentre x :=
    fun x => (hasFDerivAt_screenPoint x).1
  have hd : ∀ x : RegionIndex g, fderiv ℝ (screenPoint x id) 0 = crossingLinear x :=
    fun x => (hasFDerivAt_screenPoint x).2.fderiv
  have hsm : ∀ x : RegionIndex g, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ × ℝ),
      ContDiffAt ℝ ∞ (screenPoint x id) q := fun x => by
    filter_upwards [(continuous_fst.comp continuous_snd).abs.continuousAt.eventually_lt
      (continuous_const.add (continuous_const.mul continuous_fst)).continuousAt
      (show |((0 : ℝ × ℝ × ℝ).2.1)| < 1 + outward (regionAbove x) * (0 : ℝ × ℝ × ℝ).1 by simp)]
      with q hq using contDiffAt_screenPoint x hq
  filter_upwards [eventually_exists_germMotion (f := fun x : RegionIndex g => screenPoint x id) hsm
    (fun x => by rw [hd]; exact bijective_crossingLinear x)
    (by simpa only [h0] using crossingCentre_injective)
    (V := ⋃ x : RegionIndex g, ball (crossingCentre x) w)
    (fun x => by
      rw [h0]
      exact mem_of_superset (ball_mem_nhds _ hw)
        (subset_iUnion (fun x : RegionIndex g => ball (crossingCentre x) w) x)) hε]
    with ρ ⟨G, K, hG, hKc, hK, hz, hid, hi, hdet, hsmall, hfix, haff⟩
  exact ⟨G, K, hG, hKc, hK, hz, hid, hi, hdet, hsmall, fun t x => by simpa [h0] using hfix t x,
    fun x q hq => by rw [haff x q hq, h0, hd]⟩

end FurtherProofs.Orbifold

end
