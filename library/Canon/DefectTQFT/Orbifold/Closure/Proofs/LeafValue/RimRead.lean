/-
The band over the end of a side leg at a rim, read in the ray frame.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.FlatScreen
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.FrameExcess
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.SideScreen

/-!
# The band at a rim

Near the middle of an outer edge the depth and the difference of the ends are coordinates of the
disc up to the rim, since the map onto the disc is regular there.  So the reading of the band in
the ray frame continues smoothly across the level zero: there it is the straight reading with the
time of the surface.  Where the profile is the edge the band is vertical and the time exact.

This file is a lemma library.

## Main definitions

* `FurtherProofs.Orbifold.screenDisc`, `screenRead`: the place in the disc and in the frame.
* `FurtherProofs.Orbifold.sideRoom`: the screens near the middle of the edge at an end.
* `FurtherProofs.Orbifold.bandRead`, `bandEnd`: the reading along the band, and its last levels.

## Main results

* `FurtherProofs.Orbifold.exists_bandRead`: the reading is smooth up to the rim.
* `FurtherProofs.Orbifold.eventually_deriv_neg_of_mixed`: a sign from the mixed derivative.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir peak mid)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos openHexagon)
open BordismB (collarProfile collarProfileInv)
open Canon.HandlebodyProfile (Surface edge edge_pos rounded)
open Canon.StandardCollar (normalMap)
open Canon.StandardSurface (lift plane sign)
open Canon.RegularFunction (incl)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-! ### The screens at an end -/

/-- The place in the disc of the screen with depth `q.1` and difference of the ends `q.2`. -/
def screenDisc (g N : ℕ) (x : RegionIndex g) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((discMap g N (layerFoot x (q.1, q.2, 0) - 1)).re,
    (discMap g N (layerFoot x (q.1, q.2, 0) - 1)).im)

/-- Its depth and place across in the ray frame. -/
def screenRead (x : RegionIndex g) (q : ℝ × ℝ) : ℝ × ℝ :=
  planeRead g (layerBase x + layerFrame x (q.1, q.2, 0))

/-- The corner at the end `right` and the other one. -/
def sideCorners (above right : Bool) : Fin 3 × Fin 3 :=
  bif right then (leftIdx above, rightIdx above) else (rightIdx above, leftIdx above)

/-- The weights of these corners on the screen. -/
def sideWeights (x : RegionIndex g) (right : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  (((1 + outward (regionAbove x) * q.1) / 2 - outward right * q.2) / 2,
    ((1 + outward (regionAbove x) * q.1) / 2 + outward right * q.2) / 2)

/-- The screens near the middle of the edge at an end. -/
def sideRoom (x : RegionIndex g) (right : Bool) : Set (ℝ × ℝ) :=
  {q | (sideWeights x right q).1 ∈ Icc (0 : ℝ) (1 / 50) ∧
    (sideWeights x right q).2 ∈ Icc (3 / 10 : ℝ) (7 / 20)}

/-- **A straight point with weight at the pole goes to the disc as its screen.** -/
theorem referenceTriangle_eq_screenDisc {N : ℕ} (x : RegionIndex g) {q : stdSimplex ℝ (Fin 3)}
    (h : 31 / 100 ≤ q (poleIdx (regionAbove x))) :
    referenceTriangle g N x q = screenDisc g N x
      (outward (regionAbove x) * (1 - 2 * q (poleIdx (regionAbove x))),
        q (rightIdx (regionAbove x)) - q (leftIdx (regionAbove x))) := by
  set b := regionAbove x
  let ι : Fin 3 → Fin 4 := fun i =>
    if i = poleIdx b then oldPosition (!b) (poleIdx b) else liftPosition (poleIdx b) i
  have hι : (poleIdx b).predAbove ∘ ι = id := by
    funext i
    show (poleIdx b).predAbove (if i = poleIdx b then _ else _) = i
    revert i
    cases b <;> decide
  obtain ⟨p, hp, hy⟩ := MoveBall.exists_bary_eq (stdSimplex.map ι q)
  have e : stdSimplex.map (poleIdx b).predAbove ⟨_, hp⟩ = q := by
    rw [← hy, stdSimplex.map_comp_apply, hι, stdSimplex.map_id_apply]
  obtain ⟨h₀, h₁, h₂⟩ := collapse_layerScreen b hp
  have hfoot := regionPoint_layerFoot x hp
  rw [e] at h₀ h₁ h₂ hfoot
  have hD : (layerScreen b p).1 = outward b * (1 - 2 * q (poleIdx b)) := by
    rw [h₀]
    cases b <;> simp [outward] <;> ring
  have hP : (layerScreen b p).2.1 = q (rightIdx b) - q (leftIdx b) := by
    rw [h₁, h₂]
    ring
  have hlf : layerFoot x (layerScreen b p) =
      layerFoot x (outward b * (1 - 2 * q (poleIdx b)), q (rightIdx b) - q (leftIdx b), 0) := by
    simp only [layerFoot, Prod.fst_add, Prod.snd_add, layerFrame_apply, hD, hP]
  rw [regionPoint_reference, hlf] at hfoot
  rw [referenceTriangle, unfold_eq_of_high _ (referencePoint_mem x q)
    (le_abs_im_referencePoint x q h), screenDisc, ← hfoot, add_sub_cancel_right]

/-- **The straight point of a screen of the room**: a simplex point with these weights. -/
theorem exists_simplex_of_mem_sideRoom {x : RegionIndex g} {right : Bool} {q : ℝ × ℝ}
    (hq : q ∈ sideRoom x right) :
    ∃ s : stdSimplex ℝ (Fin 3),
      s (sideCorners (regionAbove x) right).1 = (sideWeights x right q).1 ∧
      s (sideCorners (regionAbove x) right).2 = (sideWeights x right q).2 ∧
      63 / 100 ≤ s (poleIdx (regionAbove x)) ∧
      layerFoot x (q.1, q.2, 0) = regionPoint (reference_le g) x s := by
  obtain ⟨⟨e₀, e₁⟩, o₀, o₁⟩ := hq
  obtain ⟨b, hb⟩ : ∃ b, regionAbove x = b := ⟨_, rfl⟩
  simp only [hb]
  set w := sideWeights x right q with hw
  set k := poleIdx b
  let ι : Fin 3 → Fin 4 := fun i =>
    if i = k then oldPosition (!b) k else liftPosition k i
  let f : Fin 3 → ℝ := fun i =>
    if i = (sideCorners b right).1 then w.1 else
      if i = (sideCorners b right).2 then w.2 else 1 - w.1 - w.2
  have hf : f ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [f]; split_ifs <;> linarith
    · rw [Fin.sum_univ_three]
      cases b <;> cases right <;> simp [f, sideCorners, leftIdx, rightIdx] <;> ring
  have hk : f k = 1 - w.1 - w.2 := by
    cases b <;> cases right <;> simp [f, k, sideCorners, leftIdx, rightIdx, poleIdx]
  refine ⟨⟨f, hf⟩, if_pos rfl, ?_, by show 63 / 100 ≤ f k; linarith, ?_⟩
  · show f _ = _
    cases b <;> cases right <;> simp [f, sideCorners, leftIdx, rightIdx]
  have hι : k.predAbove ∘ ι = id := by
    funext i
    show (poleIdx b).predAbove (if i = poleIdx b then oldPosition (!b) (poleIdx b) else
      liftPosition (poleIdx b) i) = i
    revert i
    cases b <;> decide
  obtain ⟨p, hp, hy⟩ := MoveBall.exists_bary_eq (stdSimplex.map ι ⟨f, hf⟩)
  have e : stdSimplex.map k.predAbove ⟨_, hp⟩ = ⟨f, hf⟩ := by
    rw [← hy, stdSimplex.map_comp_apply, hι, stdSimplex.map_id_apply]
  obtain ⟨h₀, h₁, h₂⟩ := collapse_layerScreen b hp
  have hfoot := regionPoint_layerFoot x hp
  rw [hb] at hfoot
  rw [← e, hfoot]
  rw [e] at h₀ h₁ h₂
  replace h₀ : 1 - w.1 - w.2 = (1 - outward b * (layerScreen b p).1) / 2 := hk.symm.trans h₀
  have hD : (layerScreen b p).1 = q.1 ∧ (layerScreen b p).2.1 = q.2 := by
    change f _ = _ at h₁ h₂
    cases b <;> cases right <;>
      simp [f, hw, sideWeights, sideCorners, leftIdx, rightIdx, outward, hb] at h₀ h₁ h₂ ⊢ <;>
      constructor <;> linarith
  simp only [layerFoot, Prod.fst_add, Prod.snd_add, layerFrame_apply, hD.1, hD.2]

/-- The bounds of the screens of the room. -/
theorem sideRoom_bounds {x : RegionIndex g} {right : Bool} {q : ℝ × ℝ} (hq : q ∈ sideRoom x right) :
    outward (regionAbove x) * q.1 ∈ Icc (-(2 / 5) : ℝ) (-(13 / 50)) ∧
      outward right * q.2 ∈ Icc (7 / 25 : ℝ) (7 / 20) := by
  obtain ⟨⟨e₀, e₁⟩, o₀, o₁⟩ := hq
  simp only [sideWeights] at e₀ e₁ o₀ o₁
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Near the room the screens are high and inside the cone of the pole. -/
theorem eventually_sideCone {x : RegionIndex g} {right : Bool} {q : ℝ × ℝ}
    (hq : q ∈ sideRoom x right) :
    ∀ᶠ p in 𝓝 q, -(1 / 2) < outward (regionAbove x) * p.1 ∧
      outward (regionAbove x) * p.1 < 0 ∧ |p.2| < 1 / 2 ∧
      |p.2 / (1 + outward (regionAbove x) * p.1)| ≤ 1 := by
  obtain ⟨⟨d₀, d₁⟩, p₀, p₁⟩ := sideRoom_bounds hq
  have hc : Continuous fun p : ℝ × ℝ => outward (regionAbove x) * p.1 := by fun_prop
  have hP : |q.2| ≤ 7 / 20 := by
    rw [show |q.2| = |outward right * q.2| by rw [abs_mul, DualModel.abs_outward, one_mul], abs_le]
    constructor <;> linarith
  filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds (show (-(9 / 20) : ℝ) < _ by linarith)
    (show _ < (-(1 / 5) : ℝ) by linarith)),
    continuous_snd.abs.continuousAt.eventually (Iio_mem_nhds (show |q.2| < 2 / 5 by linarith))]
    with p hd (hp : |p.2| < 2 / 5)
  refine ⟨by linarith [hd.1], by linarith [hd.2], by linarith, ?_⟩
  rw [abs_div, abs_of_pos (show 0 < 1 + outward (regionAbove x) * p.1 by linarith [hd.1]),
    div_le_one (by linarith [hd.1])]
  linarith [hd.1]

/-- **The reading is smooth near the room.** -/
theorem contDiffAt_screenRead {x : RegionIndex g} {right : Bool} {q : ℝ × ℝ}
    (hq : q ∈ sideRoom x right) : ContDiffAt ℝ ∞ (screenRead x) q := by
  obtain ⟨-, -, -, hr⟩ := (eventually_sideCone hq).self_of_nhds
  have ht : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      layerTilted x (p.2 / (1 + outward (regionAbove x) * p.1))) q := by
    refine (contDiffAt_layerTilted x hr).comp q (contDiffAt_snd.div
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)) ?_)
    linarith [(eventually_sideCone hq).self_of_nhds.1]
  have hf : ContDiff ℝ ∞ (fanHeight (g + 2)) :=
    (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const))).add contDiff_const
  refine ((show ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 1 / 2 - outward (regionAbove x) / 16 + p.1 / 16 -
      straightScale (g + 2) * (slitDir.im / 20) * p.2) q by fun_prop).prodMk
    (hf.contDiffAt.comp q ht)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_sideCone hq] with p ⟨h₀, h₁, hP, _⟩
  refine Prod.ext (pagePlace_layerFoot_fst x (p.1, p.2, 0)) (congrArg (fanHeight (g + 2)) ?_)
  exact fanRay_layerFoot x (q := (p.1, p.2, 0)) (by simp only; linarith)
    (layerFoot_high x (by simp only; linarith) (by simp only; linarith))

/-- The depth of a reading is that of the layer. -/
theorem screenRead_depth {x : RegionIndex g} {right : Bool} {q : ℝ × ℝ}
    (hq : q ∈ sideRoom x right) :
    layerSide (layerOf x) * (1 / 2 - (screenRead x q).1) ∈ Ioo (1 / 32 : ℝ) (1 / 10) := by
  obtain ⟨⟨d₀, d₁⟩, p₀, p₁⟩ := sideRoom_bounds hq
  have hside : layerSide (layerOf x) = outward (regionAbove x) := by
    cases hb : regionAbove x <;> simp [layerOf, layerSide, hb, outward]
  have hκ : |straightScale (g + 2) * (slitDir.im / 20) * q.2| ≤ 1 / 10000 := by
    have hP : |q.2| ≤ 1 := by
      rw [show |q.2| = |outward right * q.2| by rw [abs_mul, DualModel.abs_outward, one_mul],
        abs_le]
      constructor <;> linarith
    have hp : 1000 * ((g : ℝ) + 3) = peak (g + 2) := by simp [peak]; ring
    have hs : straightScale (g + 2) ≤ 1 / 24000 := by
      rw [straightScale, ← hp]
      gcongr
      linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
    rw [abs_mul, abs_mul, abs_of_pos (straightScale_pos _),
      show |slitDir.im / 20| = 10 / 10001 by norm_num [slitDir]]
    calc straightScale (g + 2) * (10 / 10001) * |q.2| ≤ 1 / 24000 * (10 / 10001) * 1 := by
          gcongr
      _ ≤ 1 / 10000 := by norm_num
  obtain ⟨k₀, k₁⟩ := abs_le.1 hκ
  rw [hside, show (screenRead x q).1 = _ from pagePlace_layerFoot_fst x (q.1, q.2, 0)]
  cases hb : regionAbove x <;> simp [hb, outward] at d₀ d₁ ⊢ <;> constructor <;> linarith

/-- **At an outer edge the reading is across from every strand.** -/
theorem screenRead_across {x : RegionIndex g} {right : Bool} {q : ℝ × ℝ}
    (hx : regionAcross x (sideCorners (regionAbove x) right).1 = none)
    (hq : q ∈ sideRoom x right) (s : RegionStrand g) :
    |rayPlace s - 1 / 2| + straightScale (g + 2) / 10 <
      outward (right == x.isLeft) * ((screenRead x q).2 - 1 / 2) := by
  obtain ⟨⟨d₀, d₁⟩, p₀, p₁⟩ := sideRoom_bounds hq
  obtain ⟨h₀, h₁, hP, hr⟩ := (eventually_sideCone hq).self_of_nhds
  set σ := outward (regionAbove x)
  set ε := outward right
  set r := q.2 / (1 + σ * q.1)
  have hread : (screenRead x q).2 = fanHeight (g + 2) (layerTilted x r) :=
    congrArg (fanHeight (g + 2)) (fanRay_layerFoot x (q := (q.1, q.2, 0))
      (by simp only; linarith) (layerFoot_high x (by simp only; linarith)
        (by simp only; linarith)))
  -- the strands are near the middle
  have hs : |fanRay (g + 2) (Stages.restPath (g + 2) (regionEmb (reference_le g) s)) - mid (g + 2)|
      ≤ (g : ℝ) / 2 + 1 / 20 := by
    have h := abs_le.1 (abs_fanRay_restPath_le (regionEmb (reference_le g) s))
    have hmid : mid (g + 2) = ((g : ℝ) + 1) / 2 := by simp [mid]; ring
    suffices key : segPlace (g + 2) (regionEmb (reference_le g) s) ∈
        Icc (19 / 40 : ℝ) (g + 21 / 40) by
      rw [abs_le, hmid]
      constructor <;> linarith [key.1, key.2]
    rcases s with (⟨k, b⟩ | ⟨k, b⟩) | k
    · have e := abs_le.1 ((segPlace_slot (n := g + 2) ⟨1 + k, by omega⟩).2.2.2 b)
      have : (k : ℝ) + 1 ≤ g := by exact_mod_cast k.2
      have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      constructor <;> simp [regionEmb, regionTri] at e ⊢ <;> linarith [e.1, e.2]
    · have e := abs_le.1 ((segPlace_gap (n := g + 2) ⟨1 + k, by omega⟩).2 b)
      obtain ⟨-, -, l₀, l₁⟩ := baseMiddle_gap (n := g + 2) ⟨1 + k, by omega⟩ false
      have l₀' := l₀ (by simp)
      have l₁' := l₁ (by simp; omega)
      have : (k : ℝ) ≤ g := by exact_mod_cast Fin.is_le k
      have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      constructor <;> simp [regionEmb, regionTri] at e l₀' l₁' ⊢ <;> linarith [e.1, e.2]
    · show ((1 + k : ℕ) : ℝ) ∈ _
      have : (k : ℝ) + 1 ≤ g := by exact_mod_cast k.2
      have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      push_cast
      constructor <;> linarith
  have hray : rayPlace s - 1 / 2 = 4 / 3 * straightScale (g + 2) *
      (fanRay (g + 2) (Stages.restPath (g + 2) (regionEmb (reference_le g) s)) - mid (g + 2)) := by
    simp [rayPlace, fanHeight]; ring
  have hsc := straightScale_pos (g + 2)
  -- the leg is beyond them
  suffices key : (g : ℝ) / 2 + 1 / 5 ≤
      outward (right == x.isLeft) * (layerTilted x r - mid (g + 2)) by
    rw [hray, hread, abs_mul, abs_of_pos (by positivity : 0 < 4 / 3 * straightScale (g + 2))]
    simp only [fanHeight]
    rw [add_sub_cancel_right, show outward (right == x.isLeft) *
      (4 / 3 * (straightScale (g + 2) * (layerTilted x r - mid (g + 2)))) =
      4 / 3 * straightScale (g + 2) *
        (outward (right == x.isLeft) * (layerTilted x r - mid (g + 2))) by ring]
    nlinarith [mul_le_mul_of_nonneg_left (hs.trans (show (g : ℝ) / 2 + 1 / 20 ≤
      outward (right == x.isLeft) * (layerTilted x r - mid (g + 2)) - 3 / 20 by linarith))
      (show 0 ≤ 4 / 3 * straightScale (g + 2) by positivity)]
  have hden := layerRay_den_pos x hr
  set δ := outward (regionAbove x) * r * (slitDir.im / (10 * peak (g + 2)))
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hgd : |((g : ℝ) / 2 + 3 / 10) * δ| ≤ 1 / 100000 := by
    rw [abs_mul, abs_mul, abs_mul, DualModel.abs_outward, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ (g : ℝ) / 2 + 3 / 10)]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hr)
      (by positivity)).trans ?_
    rw [show |slitDir.im / (10 * peak (g + 2))| = 200 / 10001 / (10000 * ((g : ℝ) + 3)) by
      rw [abs_div, show |slitDir.im| = 200 / 10001 by norm_num [slitDir],
        show peak (g + 2) = 1000 * ((g : ℝ) + 3) by simp [peak]; ring, abs_of_pos (by positivity)]
      ring, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hw := abs_le.1 (abs_sweepWeight_le (g + 2) (layerRay x r))
  have hrr : ε * r ∈ Icc (37 / 100 : ℝ) 1 := by
    have h := (abs_le.1 hr)
    refine ⟨?_, ?_⟩
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
      linarith
    · cases right <;> simp [ε, outward] <;> linarith
  rcases x with ⟨k, b⟩ | ⟨k, b⟩
  · exfalso
    cases b <;> cases right <;>
      simp [regionAcross, regionAbove, sideCorners, poleIdx, leftIdx, rightIdx] at hx
  have hk : (k : ℕ) = if right then 0 else g := by
    have := Fin.is_le k
    cases b <;> cases right <;>
      simp [regionAcross, regionAbove, sideCorners, poleIdx, leftIdx, rightIdx] at hx <;>
      simp <;> omega
  have hk' : ((k : ℕ) : ℝ) = if right then 0 else (g : ℝ) := by
    rw [hk]; split_ifs <;> simp
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hW : |σ / 210 * sweepWeight (g + 2) (layerRay (Sum.inr (k, b)) r)| ≤ 1 / 40 := by
    rw [abs_mul, abs_div, DualModel.abs_outward, abs_of_pos (show (0 : ℝ) < 210 by norm_num)]
    linarith [abs_sweepWeight_le (g + 2) (layerRay (Sum.inr (k, b)) r)]
  obtain ⟨W₀, W₁⟩ := abs_le.1 hW
  -- the cut is beyond the strands
  have hcut : (g : ℝ) / 2 + 3 / 10 ≤
      outward (right == (Sum.inr (k, b) : RegionIndex g).isLeft) *
        (layerRay (Sum.inr (k, b)) r - mid (g + 2)) := by
    simp only [layerRay, add_sub_cancel_left]
    rw [mul_div_assoc', le_div_iff₀ hden]
    rw [show (1 : ℝ) - outward (regionAbove (Sum.inr (k, b) : RegionIndex g)) * r *
      (slitDir.im / (10 * peak (g + 2))) = 1 - δ from rfl]
    obtain ⟨g₀, g₁⟩ := abs_le.1 hgd
    simp only [layerMiddle, layerAcross, leftGap, rightGap, mid, hk', Sum.isLeft_inr]
    push_cast
    rw [show slitDir.re = 9999 / 10001 from rfl]
    cases right <;> simp [outward, ε] at hrr ⊢ <;> nlinarith [hrr.1, hrr.2, g₀, g₁]
  simp only [layerTilted]
  generalize outward (regionAbove (Sum.inr (k, b) : RegionIndex g)) / 210 *
    sweepWeight (g + 2) (layerRay (Sum.inr (k, b)) r) = W at W₀ W₁ ⊢
  cases right <;> simp [outward] at hcut ⊢ <;> linarith

/-! ### The disc at the room -/

/-- The straight points of the screens are affine coordinates of the plane. -/
theorem exists_footEquiv (x : RegionIndex g) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ, ∀ p : ℝ × ℝ, layerFoot x (p.1, p.2, 0) = L p + layerFoot x 0 := by
  let F : ℝ × ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun p => ⟨(layerFrame x (p.1, p.2, 0)).1, (layerFrame x (p.1, p.2, 0)).2.1⟩
      map_add' := fun p q => by apply Complex.ext <;> simp [layerFrame_apply] <;> ring
      map_smul' := fun c p => by apply Complex.ext <;> simp [layerFrame_apply] <;> ring }
  have hF : Injective F := (injective_iff_map_eq_zero F).2 fun v hv => by
    have hne := (layerFrame_orientation x).ne
    simp [Complex.ext_iff, F, layerFrame_apply] at hv
    simp [det3, layerFrame_apply] at hne
    obtain ⟨h₁, h₂⟩ := hv
    obtain ⟨v₁, v₂⟩ := v
    dsimp only at h₁ h₂
    refine Prod.ext ?_ ?_ <;> by_contra hv0
    · refine hne.2 (mul_left_cancel₀ hv0 ?_)
      linear_combination -(slitDir.im / 40) * h₁ + layerAcross x / 2 * h₂
    · refine hne.2 (mul_left_cancel₀ hv0 ?_)
      linear_combination -(peak (g + 2) / 4) * h₁ -
        (outward (regionAbove x) * (layerMiddle x - mid (g + 2)) / 4) * h₂
  refine ⟨(F.linearEquivOfInjective hF (by simp [Complex.finrank_real_complex])
    ).toContinuousLinearEquiv, fun p => ?_⟩
  apply Complex.ext <;> simp [F, layerFoot, layerFrame_apply] <;> ring

variable {N : ℕ}

/-- **The room is mapped regularly into the disc**, up to the outer edge. -/
theorem isRegularAt_screenDisc {x : RegionIndex g} {right : Bool}
    (hx : regionAcross x (sideCorners (regionAbove x) right).1 = none) {q : ℝ × ℝ}
    (hq : q ∈ sideRoom x right) : Port.IsRegularAt (screenDisc g N x) q := by
  obtain ⟨s, hse, hso, hsp, hfoot⟩ := exists_simplex_of_mem_sideRoom hq
  set e := (sideCorners (regionAbove x) right).1 with he
  have hsub : layerFoot x (q.1, q.2, 0) - 1 = referencePoint g x s := by
    rw [hfoot, regionPoint_reference, add_sub_cancel_right]
  have hel : e ≠ poleIdx (regionAbove x) := by
    cases right <;> simp [e, sideCorners, idx_ne]
  have hpos : ∀ i, i ≠ e → 0 < s i := fun i hi => by
    rcases idx_cases (regionAbove x) i with rfl | rfl | rfl
    · linarith
    all_goals
      cases right <;> (simp [e, sideCorners] at hi hso ⊢; try linarith [hq.2.1])
  have hdet : 0 < (fderiv ℝ (discMap g N) (referencePoint g x s)).det := by
    rcases hq.1.1.lt_or_eq with h | h
    · refine det_fderiv_discMap_pos (referencePoint_mem_domain x fun i => ?_).1
      by_cases hi : i = e
      · rw [hi, hse]; exact h
      · exact hpos i hi
    · obtain ⟨hside, hoff⟩ := side_of_outer hx hel (hse.trans h.symm)
      exact det_fderiv_discMap_pos_side hside (hoff hpos).1 (hoff hpos).2
  have hdisc : Port.IsRegularAt (discMap g N) (layerFoot x (q.1, q.2, 0) - 1) := by
    refine .of_injective rfl (contDiff_discMap g N).1.contDiffAt ?_
    rw [hsub]
    exact (LinearMap.equivOfDetNeZero
      (fderiv ℝ (discMap g N) (referencePoint g x s)).toLinearMap hdet.ne').injective
  obtain ⟨L, hL⟩ := exists_footEquiv x
  have hreg : Port.IsRegularAt (fun p : ℝ × ℝ => layerFoot x (p.1, p.2, 0) - 1) q := by
    refine Port.IsRegularAt.of_hasFDerivAt (A := (L : ℝ × ℝ →L[ℝ] ℂ)) ?_ ?_ L.bijective
    · simp only [hL]
      exact ((L.contDiff.add contDiff_const).sub contDiff_const).contDiffAt
    · simp only [hL]
      exact (L.hasFDerivAt.add_const _).sub_const _
  exact (Port.IsRegularAt.of_hasFDerivAt Complex.equivRealProdCLM.contDiff.contDiffAt
    Complex.equivRealProdCLM.hasFDerivAt Complex.equivRealProdCLM.bijective).comp
      (Port.IsRegularAt.comp (f := fun p : ℝ × ℝ => layerFoot x (p.1, p.2, 0) - 1) hdisc hreg)

/-- **The straight point near the room in the screen**, by a smooth inverse up to the rim. -/
theorem exists_screenInverse {x : RegionIndex g} {right : Bool}
    (hx : regionAcross x (sideCorners (regionAbove x) right).1 = none) {q : ℝ × ℝ}
    (hq : q ∈ sideRoom x right) :
    ∃ G : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ G (screenDisc g N x q) ∧
      (∀ᶠ p in 𝓝 q, G (screenDisc g N x p) = p) ∧ G (screenDisc g N x q) = q ∧
      ∀ᶠ u in 𝓝 (screenDisc g N x q),
        (∀ k : Fin g, 3 / 2 ≤ ‖planePoint u - 3 * ((k.val : ℂ) + 1)‖ ^ 2) ∧
        ∀ T, T ^ 2 < planeProfile g u →
          referenceChart g N (u.1, u.2, T) = layerFoot x ((G u).1, (G u).2, 0) := by
  obtain ⟨G, hG, hG₀, hleft, hright⟩ := (isRegularAt_screenDisc (N := N) hx hq).exists_inverse
  obtain ⟨s, -, -, hsp, hfoot⟩ := exists_simplex_of_mem_sideRoom hq
  set z₀ := referencePoint g x s
  have hzq : z₀ ∈ referenceQuad g := referencePoint_mem x s
  have hz₀ : layerFoot x (q.1, q.2, 0) - 1 = z₀ := by
    rw [hfoot, regionPoint_reference, add_sub_cancel_right]
  have hy : 300 * ((g : ℝ) + 3) ≤ |z₀.im| := le_abs_im_referencePoint x s (by linarith)
  have hy' : 300 * ((g : ℝ) + 3) < |z₀.im| := by
    obtain ⟨⟨d₀, d₁⟩, p₀, p₁⟩ := sideRoom_bounds hq
    have h := (layerFoot_apply x (q.1, q.2, 0)).2
    have hg : (0 : ℝ) ≤ g := g.cast_nonneg
    rw [← hz₀, Complex.sub_im, Complex.one_im, sub_zero, h]
    cases hb : regionAbove x <;> cases hr : right <;>
      simp [hb, hr, outward, peak, slitDir, lt_abs] at d₀ d₁ p₀ p₁ ⊢ <;>
      first | (left; nlinarith) | (right; nlinarith)
  refine ⟨G, hG.contDiffAt, hleft, hG₀, ?_⟩
  have hU₀ : planePoint (screenDisc g N x q) = discMap g N z₀ := by
    rw [screenDisc, hz₀]
    exact Complex.eta _
  have hp : Continuous planePoint := Complex.equivRealProdCLM.symm.continuous
  have hfar : ∀ᶠ u in 𝓝 (screenDisc g N x q),
      ∀ k : Fin g, 3 / 2 ≤ ‖planePoint u - 3 * ((k.val : ℂ) + 1)‖ ^ 2 :=
    eventually_all.2 fun k => (((hp.sub continuous_const).norm.pow 2).continuousAt.eventually
      (eventually_gt_nhds (by simpa [hU₀] using lt_sq_norm_discMap_sub (N := N) hzq hy k))).mono
        fun u hu => hu.le
  -- a point of the disc near the place has its straight point near `z₀`
  have hcont : Tendsto (fun u => discInverse g N (planePoint u))
      (𝓝[planePoint ⁻¹' Metric.closedBall 0 (discRadius g)] screenDisc g N x q) (𝓝 z₀) := by
    have h := ((continuousOn_discInverse g N) (planePoint (screenDisc g N x q))
      (hU₀ ▸ mem_closedBall_zero_iff.2 (norm_discMap hzq).1)).tendsto
    rw [show discInverse g N (planePoint (screenDisc g N x q)) = z₀ by
      rw [hU₀, discInverse_discMap hzq]] at h
    exact h.comp (hp.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ _))
  obtain ⟨L, hL⟩ := exists_footEquiv x
  let M : ℂ → ℝ × ℝ := fun z => L.symm (z + 1 - layerFoot x 0)
  have hM : Continuous M := L.symm.continuous.comp (by fun_prop)
  have hMeq : ∀ z, layerFoot x ((M z).1, (M z).2, 0) - 1 = z := fun z => by
    simp only [hL, M, ContinuousLinearEquiv.apply_symm_apply]
    ring
  have hMq : M z₀ = q := by
    simp [M, ← hz₀, hL]
  have hnear : ∀ᶠ z in 𝓝 z₀, 300 * ((g : ℝ) + 3) ≤ |z.im| ∧
      G (screenDisc g N x (M z)) = M z :=
    ((Complex.continuous_im.abs.continuousAt.eventually (eventually_gt_nhds hy')).mono
      fun _ h => h.le).and ((hM.tendsto' z₀ q hMq).eventually hleft)
  filter_upwards [hfar, eventually_nhdsWithin_iff.1 (hcont.eventually hnear)] with u hu hz
  refine ⟨hu, fun T hT => ?_⟩
  have hpos : 0 < planeProfile g u := (sq_nonneg T).trans_lt hT
  have hR := ((planeProfile_iff u).2.1 hpos).1
  obtain ⟨hh, hGz⟩ := hz (mem_closedBall_zero_iff.2 hR.le)
  obtain ⟨hmem, hW⟩ := discInverse_spec (N := N) hR.le
  set z := discInverse g N (planePoint u)
  have hu' : screenDisc g N x (M z) = u := by
    rw [screenDisc, hMeq, hW]
    rfl
  rw [hu'] at hGz
  have hfold : referenceFold g z = z := by
    conv_lhs => rw [← unfold_eq_of_high false hmem hh]
    exact referenceFold_unfold false hmem
  rw [referenceChart, hfold, hGz]
  exact eq_add_of_sub_eq' (hMeq z) ▸ add_comm _ _

/-! ### The band -/

/-- The reading of the point of the band over `a` at the level `v`. -/
def bandRead (x : RegionIndex g) (G : ℝ × ℝ → ℝ × ℝ) (y : Surface g × ℝ) : ℝ × ℝ × ℝ :=
  ((screenRead x (G ((bandPoint g y).1, (bandPoint g y).2.1))).1,
    (screenRead x (G ((bandPoint g y).1, (bandPoint g y).2.1))).2,
    1 / 2 + (bandPoint g y).2.2 / (2 * √edge))

/-- **The band near the room is read smoothly up to the surface**: there by the screen and the
time of the surface, above by the frame. -/
theorem exists_bandRead {x : RegionIndex g} {right : Bool}
    (hx : regionAcross x (sideCorners (regionAbove x) right).1 = none) {q : ℝ × ℝ}
    (hq : q ∈ sideRoom x right) {a : Surface g} (ha : plane a = screenDisc g N x q) :
    ∃ G : ℝ × ℝ → ℝ × ℝ, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (bandRead x G) (a, 0) ∧
      (∀ᶠ p in 𝓝 q, G (screenDisc g N x p) = p) ∧ G (screenDisc g N x q) = q ∧
      ∀ᶠ y in 𝓝 ((a, 0) : Surface g × ℝ),
        ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {R : ℝ → ℝ × ℝ → ℝ × ℝ},
          IsRegionChart (reference_le g) δ (referenceChart g N) →
          (∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
            ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w))) →
          ∀ {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) z,
            (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 = y.1 →
            cl (BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 = y.2 →
            ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 1 →
            frameRead N (R 1) hc z = bandRead x G y ∧
              HasExcess (R 1) g N (frameRead N (R 1) hc z) (· = y.2) := by
  obtain ⟨G, hG, hleft, hG₀, hnear⟩ := exists_screenInverse (N := N) hx hq
  have hlev : (0 : ℝ) ∈ Ico 0 (Canon.StandardCollar.level g) :=
    ⟨le_rfl, (Canon.StandardCollar.level_spec g).1⟩
  have hb := contMDiffAt_bandPoint (p := (a, (0 : ℝ))) hlev
  have hb0 : ((bandPoint g (a, 0)).1, (bandPoint g (a, 0)).2.1) = screenDisc g N x q := by
    rw [bandPoint_zero, ← ha]
    simp [Knot.coords3, plane]
  have hF : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((screenRead x (G (p.1, p.2.1))).1,
      (screenRead x (G (p.1, p.2.1))).2, 1 / 2 + p.2.2 / (2 * √edge))) (bandPoint g (a, 0)) := by
    have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => screenRead x (G (p.1, p.2.1)))
        (bandPoint g (a, 0)) := by
      refine ContDiffAt.comp (g := screenRead x) (f := fun p : ℝ × ℝ × ℝ => G (p.1, p.2.1)) _ ?_ ?_
      · rw [hb0, hG₀]; exact contDiffAt_screenRead hq
      · exact (hb0 ▸ hG).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (bandPoint g (a, 0))
          (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    exact hs.fst.prodMk (hs.snd.prodMk (contDiffAt_const.add (contDiffAt_snd.snd.div_const _)))
  refine ⟨G, hF.contMDiffAt.comp _ hb, hleft, hG₀, ?_⟩
  have ht : Tendsto (fun y => ((bandPoint g y).1, (bandPoint g y).2.1)) (𝓝 (a, 0))
      (𝓝 (screenDisc g N x q)) := by
    rw [← hb0]
    exact ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.comp
      hb.continuousAt)
  filter_upwards [ht.eventually hnear] with y hy δ R hK hR μ cl hc z hfoot hlev hlt
  have hz : (bandMap hc z).1 = bandPoint g y := by
    show bandPoint g (_, cl _) = _
    rw [hfoot, hlev]
  obtain ⟨hin, hhex⟩ := referenceChart_mem_openHexagon hK hc hlt
  rw [hz] at hin hhex
  have hch := hy.2 (bandPoint g y).2.2 hin
  rw [show ((bandPoint g y).1, (bandPoint g y).2.1, (bandPoint g y).2.2) = bandPoint g y from rfl]
    at hch
  refine ⟨?_, hlev ▸ hasExcess_frameRead_of_far hK (R 1) hc hlt (by rw [hz]; exact hy.1)⟩
  simp only [frameRead, hz, hR _ hhex]
  rw [hch]
  rfl

/-- The last levels of a band, shrunk by `e`. -/
def bandEnd (cl : ℝ → ℝ) (e h : ℝ) : ℝ :=
  cl (1 - collarProfile (e * collarProfileInv (1 - h)))

/-- They are smooth at the level zero. -/
theorem contDiffAt_bandEnd {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) {h : ℝ}
    (hh : 1 / 2 < h) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => bandEnd cl q.1 q.2) (0, h) ∧ bandEnd cl 0 h = 0 := by
  have h0 : bandEnd cl 0 h = 0 := by simp [bandEnd, BordismB.collarProfile_zero, hc.one]
  refine ⟨?_, h0⟩
  have hk : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1 * collarProfileInv (1 - q.2)) (0, h) :=
    contDiffAt_fst.mul ((BordismB.contDiffOn_collarProfileInv.contDiffAt
      (Iio_mem_nhds (show 1 - h < 1 / 2 by linarith))).comp (0, h)
        (f := fun q : ℝ × ℝ => 1 - q.2) (contDiffAt_const.sub contDiffAt_snd))
  refine ContDiffAt.comp ((0 : ℝ), h) (g := cl)
    (f := fun q : ℝ × ℝ => 1 - collarProfile (q.1 * collarProfileInv (1 - q.2))) ?_
    (contDiffAt_const.sub (ContDiffAt.comp ((0 : ℝ), h) (g := collarProfile)
      (f := fun q : ℝ × ℝ => q.1 * collarProfileInv (1 - q.2))
      (BordismB.contDiffOn_collarProfile.contDiffAt (Ioi_mem_nhds (by simp))) hk))
  simpa [BordismB.collarProfile_zero] using hc.contDiffAt 1 (right_mem_Icc.2 zero_le_one)

/-- **The speed of the last levels in the height is `e` times a negative number**, in the limit. -/
theorem exists_hasDerivAt_bandEnd {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) {h : ℝ}
    (hh : 1 / 2 < h) :
    ∃ A : ℝ → ℝ, ContinuousAt A 0 ∧ A 0 < 0 ∧
      ∀ᶠ e in 𝓝 (0 : ℝ), HasDerivAt (bandEnd cl e) (e * A e) h := by
  set k := collarProfileInv (1 - h)
  set D := 1 / (1 - 2 * (1 - h)) ^ 2
  let H : ℝ → ℝ := fun e => 1 - collarProfile (e * k)
  let A : ℝ → ℝ := fun e => deriv cl (H e) * (1 / (1 + 2 * (e * k)) ^ 2) * D
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hH0 : H 0 = 1 := by simp [H, BordismB.collarProfile_zero]
  have hH : ContinuousAt H 0 := by
    refine continuousAt_const.sub (ContinuousAt.comp_of_eq
      (BordismB.contDiffOn_collarProfile.contDiffAt
      (Ioi_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num))).continuousAt
        (continuousAt_id.mul continuousAt_const) (by simp))
  have hder : ∀ᶠ y in 𝓝 (1 : ℝ), DifferentiableAt ℝ cl y :=
    ((hc.contDiffAt 1 h1).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
      |>.mono fun y hy => hy.differentiableAt (by simp)
  refine ⟨A, ?_, ?_, ?_⟩
  · refine ((ContinuousAt.comp_of_eq (g := deriv cl) ?_ hH hH0).mul
      (continuousAt_const.div (by fun_prop) (by norm_num))).mul continuousAt_const
    exact (((hc.contDiffAt 1 h1).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const :)
  · have : 0 < D := by
      have : 1 - 2 * (1 - h) ≠ 0 := by linarith
      positivity
    simp only [A, hH0, zero_mul, mul_zero, add_zero, one_pow, div_one, mul_one]
    exact mul_neg_of_neg_of_pos (hc.deriv_neg 1 h1) this
  · have hs : ∀ᶠ e in 𝓝 (0 : ℝ), -(1 / 2) < e * k :=
      (continuous_id.mul continuous_const).continuousAt.eventually
        (eventually_gt_nhds (by norm_num))
    filter_upwards [(hH.tendsto).eventually (hH0.symm ▸ hder), hs] with e he hk
    have hi : HasDerivAt (fun y => collarProfileInv (1 - y)) (D * -1) h :=
      (BordismB.hasDerivAt_collarProfileInv (show 1 - h < 1 / 2 by linarith)).comp h
        ((hasDerivAt_id h).const_sub 1)
    have := he.hasDerivAt.comp h (((BordismB.hasDerivAt_collarProfile hk).comp h
      (hi.const_mul e)).const_sub 1)
    refine this.congr_deriv ?_
    simp only [A, H]
    ring

/-- **Over a point where the profile is the edge the band is vertical**, away from the holes. -/
theorem bandPoint_lift_of_edge (c : Bool) {u : ℝ × ℝ}
    (hfar : ∀ k : Fin g, 3 / 2 < ‖planePoint u - 3 * ((k.val : ℂ) + 1)‖ ^ 2)
    (he : planeProfile g u = edge) {v : ℝ} (hv : v ∈ Ico 0 (Canon.StandardCollar.level g)) :
    bandPoint g (lift g c u, v) = (u.1, u.2, sign c * √(edge - v)) := by
  have hc : ContinuousAt (fun k : ℝ => bandPoint g (lift g c (k • u), v)) 1 := by
    refine ContinuousAt.comp_of_eq (g := bandPoint g) (y := (lift g c u, v))
      (contMDiffAt_bandPoint hv).continuousAt
      (((contMDiffAt_sheet (he.symm ▸ edge_pos)).continuousAt.comp_of_eq
        (continuous_id.smul continuous_const).continuousAt (one_smul ℝ u)).prodMk
          continuousAt_const) (by simp)
  have hp : Continuous planePoint := Complex.equivRealProdCLM.symm.continuous
  have hu : 1 - 2 * (discRadius g ^ 2 - ‖planePoint u‖ ^ 2) ≤ 0 := by
    by_contra h
    have := Canon.HandlebodyProfile.bump_pos (not_le.1 h)
    rw [planeProfile_eq_of_far fun k => (hfar k).le] at he
    linarith
  have hflat : ∀ᶠ k in 𝓝[<] (1 : ℝ),
      bandPoint g (lift g c (k • u), v) = ((k • u).1, (k • u).2, sign c * √(edge - v)) := by
    have hfar' : ∀ᶠ k in 𝓝 (1 : ℝ), ∀ i : Fin g,
        3 / 2 < ‖planePoint (k • u) - 3 * ((i.val : ℂ) + 1)‖ ^ 2 := eventually_all.2 fun i =>
      (((hp.comp (continuous_id.smul continuous_const)).sub continuous_const).norm.pow 2
        ).continuousAt.eventually (eventually_gt_nhds (by simpa using hfar i))
    filter_upwards [nhdsWithin_le_nhds hfar', Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)]
      with k hk hk1
    refine bandPoint_lift c ?_ hv
    have hlt : 1 - 2 * (discRadius g ^ 2 - ‖planePoint (k • u)‖ ^ 2) < 0 := by
      rw [show planePoint (k • u) = k • planePoint u from
        Complex.equivRealProdCLM.symm.map_smul k u, norm_smul, Real.norm_eq_abs,
        abs_of_pos hk1.1, mul_pow]
      have hR : 1 < 2 * discRadius g ^ 2 := by
        simp only [discRadius]
        nlinarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
      rcases eq_or_ne (‖planePoint u‖ ^ 2) 0 with h0 | h0
      · rw [h0]; linarith
      · have := mul_lt_of_lt_one_left ((sq_nonneg _).lt_of_ne h0.symm)
          (pow_lt_one₀ hk1.1.le hk1.2 two_ne_zero)
        linarith
    filter_upwards [eventually_all.2 fun i : Fin g => ((hp.sub continuous_const).norm.pow 2
        ).continuousAt.eventually (eventually_gt_nhds (hk i)),
      (show Continuous fun w => 1 - 2 * (discRadius g ^ 2 - ‖planePoint w‖ ^ 2) by
        fun_prop).continuousAt.eventually (eventually_lt_nhds hlt)] with w hw hw'
    rw [planeProfile_eq_of_far fun i => (hw i).le,
      Canon.HandlebodyProfile.bump_of_nonpos hw'.le, sub_zero]
  have hlim : Tendsto (fun k : ℝ => ((k • u).1, (k • u).2, sign c * √(edge - v))) (𝓝[<] 1)
      (𝓝 (u.1, u.2, sign c * √(edge - v))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h := (tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (hlim.congr' (hflat.mono fun k hk => hk.symm)))
  simpa using h

/-- **On the plane of symmetry the band keeps to it.** -/
theorem bandPoint_snd_snd_of_zero {a : Surface g} (ha : incl a 2 = 0) {v : ℝ}
    (hv : v ∈ Ico 0 (Canon.StandardCollar.level g)) : (bandPoint g (a, v)).2.2 = 0 := by
  obtain ⟨-, he⟩ := Canon.DoubleModel.sink_spec_of_mem_Ico (p := (a, v)) hv
  have h1 : (Canon.StandardCollar.sink g (a, v)).1 = a := congrArg Prod.fst he
  have hgrad : Canon.StandardCollar.gradient g (incl a) 2 = 0 := by
    set q := incl a
    have hline : HasDerivAt (fun s : ℝ => q + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (2 : Fin 3) 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add q
    have hd := ((Canon.HandlebodyProfile.contDiff_rounded g).differentiable (by simp)
      q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hev : HasDerivAt (fun s : ℝ =>
        rounded g (q + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 0 0 := by
      have e : ∀ s : ℝ, rounded g (q + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
          Canon.HandlebodyProfile.profile g q - s ^ 2 := fun s => by
        rw [rounded, Canon.HandlebodyProfile.profile_congr (q' := q) (by simp) (by simp)]
        simp [q, ha]
      simp only [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_sub _
    show fderiv ℝ (rounded g) q _ = 0
    exact hd.unique hev
  rw [bandPoint]
  simp only [Knot.coords3, normalMap, h1]
  simp [ha, hgrad]

/-- **A sign from the mixed derivative**: where the slope at the parameter `0` has sign `o` weakly
and at `T` is `e * B e` with `o * B 0 < 0`, it has it strictly for small positive parameters. -/
theorem eventually_deriv_neg_of_mixed {ψ : ℝ × ℝ → ℝ} {T o : ℝ} {s : Set ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (0, T))
    (h0 : ∀ᶠ t in 𝓝 T, t ∈ s → o * deriv (fun r => ψ (0, r)) t ≤ 0) {B : ℝ → ℝ}
    (hB : ContinuousAt B 0) (hb : o * B 0 < 0)
    (hM : ∀ᶠ e in 𝓝 (0 : ℝ), 0 ≤ e → deriv (fun r => ψ (e, r)) T = e * B e) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), T), 0 < q.1 → q.2 ∈ s → o * deriv (fun r => ψ (q.1, r)) q.2 < 0 := by
  set M : ℝ × ℝ → ℝ := fun q => fderiv ℝ ψ q (0, 1)
  have hMs : ContDiffAt ℝ 1 M (0, T) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hslice : ∀ᶠ q in 𝓝 ((0 : ℝ), T), deriv (fun r => ψ (q.1, r)) q.2 = M q := by
    filter_upwards [hψ.eventually (by simp)] with q hq
    exact ((show HasFDerivAt ψ (fderiv ℝ ψ q) (q.1, id q.2) from
      (hq.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
  have hcur : Tendsto (fun e : ℝ => (e, T)) (𝓝 0) (𝓝 (0, T)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have hge : ∀ᶠ e in 𝓝[≥] (0 : ℝ), M (e, T) = e * B e := by
    filter_upwards [nhdsWithin_le_nhds (hM.and (hcur.eventually hslice)), self_mem_nhdsWithin]
      with e ⟨he, he'⟩ h
    rw [← he', he h]
  have hM0 : M (0, T) = 0 := by
    simpa using hge.self_of_nhdsWithin (mem_Ici.2 le_rfl)
  -- the mixed derivative
  have hmix : fderiv ℝ M (0, T) (1, 0) = B 0 := by
    have h1 : HasDerivWithinAt (fun e => M (e, T)) (fderiv ℝ M (0, T) (1, 0)) (Ici 0) 0 :=
      (((hMs.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 T)) rfl).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun e => e * B e) (B 0) (Ici 0) 0 := by
      refine HasDerivAt.hasDerivWithinAt ?_
      rw [hasDerivAt_iff_tendsto_slope]
      refine (hB.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with e (he : e ≠ 0)
      simp [slope_def_field, he]
    exact (uniqueDiffWithinAt_Ici 0).eq_deriv _
      (h1.congr_of_eventuallyEq (hge.mono fun e he => he.symm) (by simp [hM0])) h2
  have hneg : ∀ᶠ q in 𝓝 ((0 : ℝ), T), DifferentiableAt ℝ M q ∧ o * fderiv ℝ M q (1, 0) < 0 := by
    refine ((hMs.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp)).and ?_
    exact (continuousAt_const.mul ((hMs.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const)).eventually (eventually_lt_nhds (by simpa [hmix] using hb))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((hneg.and hslice).and (continuous_snd.continuousAt.eventually h0))
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun q hq hq1 hq2 => ?_⟩
  obtain ⟨⟨-, hqs⟩, -⟩ := hball hq
  have hball' : ∀ e ∈ Icc 0 q.1, dist (e, q.2) ((0 : ℝ), T) < r := fun e he => by
    refine lt_of_le_of_lt ?_ hq
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le_max (by rw [abs_of_nonneg he.1, abs_of_pos hq1]; exact he.2) le_rfl
  have hd : ∀ e ∈ Icc 0 q.1, HasDerivAt (fun e => o * M (e, q.2))
      (o * fderiv ℝ M (e, q.2) (1, 0)) e := fun e he =>
    ((hball (hball' e he)).1.1.1.hasFDerivAt.comp_hasDerivAt_of_eq e
      ((hasDerivAt_id e).prodMk (hasDerivAt_const e q.2)) rfl).const_mul o
  have hanti : StrictAntiOn (fun e => o * M (e, q.2)) (Icc 0 q.1) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (fun e he => (hd e he).continuousAt.continuousWithinAt)
      (fun e he => (hd e (interior_subset he)).hasDerivWithinAt)
      fun e he => (hball (hball' e (interior_subset he))).1.1.2
  have hlt := hanti (left_mem_Icc.2 hq1.le) (right_mem_Icc.2 hq1.le) hq1
  obtain ⟨⟨-, h0s⟩, h00⟩ := hball (hball' 0 (left_mem_Icc.2 hq1.le))
  have hz := h00 hq2
  rw [show deriv (fun r => ψ (0, r)) q.2 = M (0, q.2) from h0s] at hz
  rw [hqs]
  exact hlt.trans_le hz

end FurtherProofs.Orbifold

end
