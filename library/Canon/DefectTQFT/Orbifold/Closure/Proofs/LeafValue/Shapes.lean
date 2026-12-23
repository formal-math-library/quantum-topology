/-
The geometric shape of two layers round a region, before and after their squash.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightTwist
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CoreContraction
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingBand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingTurn
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerSweep

/-!
# The picture of two layers

The figure of a leaf in the fan box shows, off a middle band of times, the two layers as legs of
their tetrahedra and the strands of the region as lines in time.  Once the runs of the layers are
squashed onto staircases each band of a staircase has one event.

## Main definitions

* `FurtherProofs.Orbifold.ShowsPath`: a stretch of ribbon along a path, framed to the viewer.
* `FurtherProofs.Orbifold.LegPicture`: the picture before the squash.
* `FurtherProofs.Orbifold.StairPicture`: the picture after it.
* `FurtherProofs.Orbifold.StairPicture.IsDeep`, `IsNested`, `IsStripped`: what the motions of the
  middle need and reach.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightPoint)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale openHexagon)
open Canon.HandlebodyProfile (edge)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}

/-- A framing `ν` of a velocity `τ` is on the side of the viewer. -/
def IsToViewer (τ ν : ℝ × ℝ × ℝ) : Prop :=
  ν.2.1 * τ.2.2 = ν.2.2 * τ.2.1 → 0 < viewerPart τ ν

/-- **The path `γ` shows a ribbon of the colour `X`** on `I`: it is smooth, is seen immersed from
the front, and the figure has the ribbon through each of its points, along it (`d`) or against it,
framed to the viewer. -/
def ShowsPath (F : Figure C) (X : C) (d : Bool) (γ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ ∞ γ t ∧ (deriv γ t).2 ≠ 0 ∧
    ∃ ν, IsToViewer (deriv γ t) ν ∧ (γ t, outward d • deriv γ t, ν, X) ∈ F.1

/-- A path over the heights of `I` that shows a ribbon. -/
def ShowsThread (F : Figure C) (c : C × Bool) (γ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  ShowsPath F c.1 c.2 γ I ∧ ∀ z ∈ I, (γ z).2.2 = z

/-- The layer through whose pole a triangle reaches: `0` below, `1` above. -/
def layerOf (x : RegionIndex g) : Fin 2 :=
  bif regionAbove x then 1 else 0

/-- The side of the viewer on which a layer runs. -/
def layerSide (i : Fin 2) : ℝ :=
  ![-1, 1] i

/-- The side of a layer is the outward sign of its pole. -/
theorem layerSide_layerOf (x : RegionIndex g) :
    layerSide (layerOf x) = outward (regionAbove x) := by
  cases h : regionAbove x <;> simp [layerSide, layerOf, h, outward]

/-- **The place in the ray frame of a point of the screen**, the time being read by `τ`. -/
def screenPoint (x : RegionIndex g) (τ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - outward (regionAbove x) / 16 + q.1 / 16 -
      straightScale (g + 2) * (Model.slitDir.im / 20) * q.2.1,
    fanHeight (g + 2) (layerTilted x (q.2.1 / (1 + outward (regionAbove x) * q.1))),
    τ q.2.2)

/-- The place across of a strand of the region in the ray frame. -/
def rayPlace (s : RegionStrand g) : ℝ :=
  fanHeight (g + 2) (fanRay (g + 2) (restPath (g + 2) (regionEmb (reference_le g) s)))

/-- The leg of a tetrahedron of a layer towards the left (`false`) or the right end. -/
def sideLeg (x : RegionIndex g) (right : Bool) : Fin 4 :=
  liftPosition (poleIdx (regionAbove x))
    (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))

/-- The leg towards the roof under the layer. -/
def oldLeg (x : RegionIndex g) : Fin 4 :=
  oldPosition (!regionAbove x) (poleIdx (regionAbove x))

/-- The leg towards the end of the cylinder. -/
def freshLeg (x : RegionIndex g) : Fin 4 :=
  freshPosition (!regionAbove x) (poleIdx (regionAbove x))

/-- The figure of the turned straight coupon of a crossing on a sheet. -/
def couponPlace (x : RegionIndex g) (τ : ℝ → ℝ) (R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    Set (ℝ × ℝ × ℝ) :=
  (fun a => screenPoint x τ (layerScreen (regionAbove x) (R (DualModel.square a)))) '' unitSquare

/-- **A point over the straight point of the quadrilateral**, which is counted from the slot before
the region, `R` being the map to the frame, with the excess of the profile over the square of its
time. -/
def HasExcess (R : ℝ × ℝ → ℝ × ℝ) (g N : ℕ) (y : ℝ × ℝ × ℝ) (P : ℝ → Prop) : Prop :=
  ∃ w : ℂ, |quadAcross g w| + |quadUp g w| < 1 ∧
    ((y.1, y.2.1) : ℝ × ℝ) = R (pagePlace (g + 2) (w + 1)) ∧
      P (rimProfile g N w - (2 * √edge * (y.2.2 - 1 / 2)) ^ 2)

/-- The signed distance of a time from the middle on a sheet. -/
def sheetTime (c : Bool) (T : ℝ) : ℝ :=
  outward c * (T - 1 / 2)

/-- The signed distance from the middle is the distance up to sign. -/
theorem abs_sheetTime (c : Bool) (T : ℝ) : |sheetTime c T| = |T - 1 / 2| := by
  rw [sheetTime, abs_mul, DualModel.abs_outward, one_mul]

/-- A sheet time gives the time. -/
theorem sheetTime_half_add (c : Bool) (z : ℝ) : sheetTime c (1 / 2 + outward c * z) = z := by
  cases c <;> simp [sheetTime, outward]

/-- **The picture of two layers before the squash.**  `R` is the plane map to the ray frame.  Off
the times `|T - 1/2| < lev` the figure consists of the legs, the stems below the old legs, and the
lines over the slots; in the band of the squash `|T - 1/2| ∈ [p, q]` lie all coupons of the
layers. -/
structure LegPicture (E : Figure C) (T : C) (sl : Fin g → C) (R : ℝ × ℝ → ℝ × ℝ) (N : ℕ)
    (coupon : RegionIndex g → Bool → Arrow C) where
  /-- Under this distance from the middle time anything may be. -/
  lev : ℝ
  /-- The bands of the runs. -/
  p : ℝ
  /-- The far ends of the bands. -/
  q : ℝ
  /-- The excess of the profile in the core. -/
  η : ℝ
  lev_pos : 0 < lev
  lev_lt : lev < p
  p_lt : p < q
  q_lt : q < 1 / 2
  η_pos : 0 < η
  /-- The described times end this far from the middle, short of the recentred ends. -/
  fin : ℝ
  q_lt_fin : q < fin
  fin_lt : fin < 1 / 2
  /-- The time of the third coordinate of the screen on a sheet. -/
  time : Bool → ℝ → ℝ
  time_smooth : ∀ c, ∀ W ∈ Icc (-(1 / 4) : ℝ) (1 / 12), ContDiffAt ℝ ∞ (time c) W
  time_deriv : ∀ c, ∀ W ∈ Icc (-(1 / 4) : ℝ) (1 / 12), outward c * deriv (time c) W < 0
  /-- The stagger of the crossings. -/
  K : ℝ
  /-- The radius of the turnings. -/
  r : ℝ
  /-- The sizes of the coupons. -/
  lam : RegionIndex g → ℝ
  /-- The turnings of the crossings. -/
  twist : RegionIndex g → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  one_le_K : 1 ≤ K
  r_pos : 0 < r
  isTwist : ∀ x, IsUprightTwist (regionAbove x) x.isLeft K r (lam x) (twist x)
  coupon_mem : ∀ x c, ∃ w ∈ E.2, w.2 = coupon x c ∧ ∀ a, w.1 a = screenPoint x (time c)
    (layerScreen (regionAbove x) (twist x (DualModel.square (a.1.1,
      if layerPositive x c then a.1.2 else 1 - a.1.2))))
  time_band : ∀ c, p < sheetTime c (time c (1 / 24)) ∧ sheetTime c (time c (-(1 / 24))) < q
  /-- Up to here the legs are turned straight legs. -/
  tip : ℝ
  tip_mem : tip ∈ Ico (19 / 20 : ℝ) 1
  /-- The legs. -/
  leg : RegionIndex g → Bool → Fin 4 → ℝ → ℝ × ℝ × ℝ
  leg_eq : ∀ x c j, ∀ t ∈ Icc 0 tip, leg x c j =ᶠ[𝓝 t] fun s =>
    screenPoint x (time c) (layerScreen (regionAbove x) (twist x (DualModel.leg j s)))
  leg_shows : ∀ x c j, ShowsPath E T
    (layerPositive x c == DualModel.isUpper j) (leg x c j) (Icc 0 1 ∩ {t | (leg x c j t).2.2 ∈
      Icc (1 / 2 - fin) (1 / 2 + fin)})
  /-- The legs run at the depth of their layer. -/
  leg_depth : ∀ x c j, ∀ t ∈ Icc (0 : ℝ) 1,
    layerSide (layerOf x) * (1 / 2 - (leg x c j t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)
  /-- A width about the places of the strands. -/
  gap : ℝ
  gap_sep : ∀ s s' : RegionStrand g, s ≠ s' → 3 * gap < |rayPlace s - rayPlace s'|
  /-- A small width about the places of the triangles. -/
  room : ℝ
  room_pos : 0 < room
  room_lt : room < gap
  /-- The framing of a turned leg is that of the model. -/
  leg_framed : ∀ x c j, ∀ t ∈ Icc 0 tip,
    (leg x c j t, outward (layerPositive x c == DualModel.isUpper j) • deriv (leg x c j) t,
      fderiv ℝ (fun y => screenPoint x (time c) (layerScreen (regionAbove x) (twist x y)))
        (DualModel.leg j t) (DualModel.legFraming j t), T) ∈ E.1
  /-- Neighbours in a layer share the ends of their side legs. -/
  side_join : ∀ x c right x' l, regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = some (x', l) →
    leg x c (sideLeg x right) 1 = leg x' c (sideLeg x' right) 1
  /-- Beyond its tip a side leg has left its own place and reaches no other of its layer. -/
  side_own : ∀ x c right, ∀ t ∈ Icc tip 1, 2 * room <
    outward (right == x.isLeft) * ((leg x c (sideLeg x right) t).2.1 - rayPlace (.inl x))
  side_other : ∀ x c right x', layerOf x' = layerOf x → x' ≠ x → ∀ t ∈ Icc tip 1,
    2 * room < |(leg x c (sideLeg x right) t).2.1 - rayPlace (.inl x')| ∧
      ((leg x c (sideLeg x right) t).2.1 < rayPlace (.inl x') ↔
        rayPlace (.inl x) < rayPlace (.inl x'))
  /-- A side leg keeps moving across, or is at a rim. -/
  side_across : ∀ x c right, ∀ t ∈ Icc tip 1,
    (regionAcross x (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))).isSome →
      0 < outward (right == x.isLeft) * (deriv (leg x c (sideLeg x right)) t).2.1 ∧
        sheetTime c (leg x c (sideLeg x right) t).2.2 ∈ Icc p q
  /-- At a rim it falls to the middle time, beyond every strand. -/
  side_rim : ∀ x c right, ∀ t ∈ Icc tip 1,
    regionAcross x (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none →
      outward c * (deriv (leg x c (sideLeg x right)) t).2.2 < 0 ∧
        ∀ s : RegionStrand g, |rayPlace s - 1 / 2| + gap + straightScale (g + 2) / 15 <
          outward (right == x.isLeft) * ((leg x c (sideLeg x right) t).2.1 - 1 / 2)
  side_meet : ∀ x right, regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none →
    leg x false (sideLeg x right) 1 = leg x true (sideLeg x right) 1 ∧
      (leg x true (sideLeg x right) 1).2.2 = 1 / 2
  /-- Coupons and the turned parts are in the band of the squash. -/
  middle_band : ∀ x c j, ∀ t ∈ Icc 0 tip, j ≠ freshLeg x →
    sheetTime c (leg x c j t).2.2 ∈ Ioo p q
  fresh_rises : ∀ x c, ∀ t ∈ Icc tip 1,
    0 < outward c * (deriv (leg x c (freshLeg x)) t).2.2
  old_falls : ∀ x c, ∀ t ∈ Icc tip 1,
    outward c * (deriv (leg x c (oldLeg x)) t).2.2 < 0
  /-- The stems under the old legs, over the times down to the core. -/
  stem : RegionIndex g → Bool → ℝ → ℝ × ℝ × ℝ
  stem_shows : ∀ x c, ShowsThread E (regionFactor T sl (.inl x)) (stem x c)
    {z | sheetTime c z ∈ Icc lev (sheetTime c (leg x c (oldLeg x) 1).2.2)}
  stem_top : ∀ x c, stem x c (leg x c (oldLeg x) 1).2.2 = leg x c (oldLeg x) 1
  /-- The lines over the slots. -/
  slot : Fin g → ℝ → ℝ × ℝ × ℝ
  slot_shows : ∀ k, ShowsThread E (regionFactor T sl (.inr k)) (slot k)
    (Icc (1 / 2 - fin) (1 / 2 + fin))
  slot_eq : ∀ k z, slot k z = (1 / 2, rayPlace (.inr k), z)
  stem_place : ∀ x c, ∀ z, sheetTime c z ∈ Icc lev (sheetTime c (leg x c (oldLeg x) 1).2.2) →
    |(stem x c z).2.1 - rayPlace (.inl x)| < room
  lev_lt_top : ∀ x c, lev < sheetTime c (leg x c (oldLeg x) 1).2.2
  stem_depth : ∀ x c, ∀ z, sheetTime c z ∈ Icc lev (sheetTime c (leg x c (oldLeg x) 1).2.2) →
    layerSide (layerOf x) * (1 / 2 - (stem x c z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)
  leg_place : ∀ x c j, j = oldLeg x ∨ j = freshLeg x → ∀ t ∈ Icc (0 : ℝ) 1,
    |(leg x c j t).2.1 - rayPlace (.inl x)| < room
  /-- The lines near the ends, recentred. -/
  endLine : RegionStrand g → Bool → ℝ → ℝ × ℝ × ℝ
  end_shows : ∀ s h, ShowsThread E (regionFactor T sl s) (endLine s h)
    {z | sheetTime h z ∈ Ico fin (1 / 2)}
  end_place : ∀ s h, ∀ z, sheetTime h z ∈ Ico fin (1 / 2) → |(endLine s h z).2.1 - rayPlace s| < gap
  /-- The recentred lines go on the fresh legs and the lines over the slots. -/
  end_join : ∀ x c, ∃ t ∈ Icc (0 : ℝ) 1, sheetTime c (leg x c (freshLeg x) t).2.2 = fin ∧
    endLine (.inl x) c (leg x c (freshLeg x) t).2.2 = leg x c (freshLeg x) t
  slot_join : ∀ k h, endLine (.inr k) h (1 / 2 + outward h * fin) =
    slot k (1 / 2 + outward h * fin)
  /-- Off the middle times there is nothing else. -/
  covered : ∀ z ∈ E.1, lev ≤ |z.1.2.2 - 1 / 2| → z.1.2.2 ∈ Ioo (0 : ℝ) 1 →
    (∃ s h, fin ≤ sheetTime h z.1.2.2 ∧ z.1 = endLine s h z.1.2.2) ∨
    (∃ x c j, z.1 ∈ leg x c j '' (Icc 0 1 ∩
      {t | (leg x c j t).2.2 ∈ Icc (1 / 2 - fin) (1 / 2 + fin)})) ∨
    (∃ x c, sheetTime c z.1.2.2 ∈ Icc lev (sheetTime c (leg x c (oldLeg x) 1).2.2) ∧
      z.1 = stem x c z.1.2.2) ∨
      ∃ k, z.1.2.2 ∈ Icc (1 / 2 - fin) (1 / 2 + fin) ∧ z.1 = slot k z.1.2.2
  coupons : ∀ w ∈ E.2, (∀ a, |(w.1 a).2.2 - 1 / 2| < lev) ∨ ∃ x c, w.2 = coupon x c ∧
    range w.1 = couponPlace x (time c) (twist x)
  /-- Under the bands the rims are not deep under the surface. -/
  core_rim : ∀ x c right, regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none →
    ∀ t ∈ Icc tip 1, |(leg x c (sideLeg x right) t).2.2 - 1 / 2| ≤ p →
      HasExcess R g N (leg x c (sideLeg x right) t) (· < η / 2)
  /-- Under the bands all else is deep under the surface. -/
  core : ∀ y, ((∃ z ∈ E.1, z.1 = y) ∨ ∃ w ∈ E.2, ∃ a, w.1 a = y) → |y.2.2 - 1 / 2| ≤ p →
    (∃ x c right, regionAcross x
        (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none ∧
        y ∈ leg x c (sideLeg x right) '' Icc tip 1) ∨
      HasExcess R g N y (η ≤ ·)

/-- The legs that turn at the crossing of a triangle by its layer on the side `h` of the middle:
none at an upward letter, one diagonal at a downward one. -/
def cornerBent (T : C) (sl : Fin g → C) (h : Bool) (x : RegionIndex g) (k : Bool × Bool) : Bool :=
  !(regionFactor T sl (.inl x)).2 && turnBent (!h) k

/-- The direction in time of a run: below the middle it is read downwards, above it upwards. -/
def runTime (h : Bool) (a b : ℝ) : Set ℝ :=
  bif h then Icc a b else Icc b a

/-- The times of a strand of a region on a side of the middle: a triangle leaves out the band of
its own crossing. -/
def threadSpan (cut : Fin 4 → ℝ) (step : Bool → Fin 2 → ℕ → ℝ) (s : RegionStrand g) (h : Bool) :
    Set ℝ :=
  {z | z ∈ runTime h (cut (bif h then 2 else 1)) (bif h then 1 else 0) ∩ Ioo 0 1 ∧
    ∀ x, s = .inl x → ∀ m : ℕ, ∀ hm : m < (regionOrder g).length, (regionOrder g)[m] = s →
      z ∉ Ioo (min (step h (layerOf x) m) (step h (layerOf x) (m + 1)))
        (max (step h (layerOf x) m) (step h (layerOf x) (m + 1)))}

/-- The times of the left or right side of a layer: between the nearest or the farthest levels of
its two runs. -/
def sideSpan (step : Bool → Fin 2 → ℕ → ℝ) (g : ℕ) (i : Fin 2) (right : Bool) : Set ℝ :=
  let m := bif right then (regionOrder g).length else 0
  Icc (step false i m) (step true i m)

/-- The place across at a level of a run where the left line stands, `m` strands passed. -/
def levelEnd (point : ℕ → ℝ × ℝ × ℝ) (m : ℕ) (out : Bool) : ℝ × ℝ × ℝ :=
  point (bif out then m + 1 else m)

/-- **The picture of two layers after the squash.**  The run of a layer `i` on the side `h` of the
middle time has the levels `step h i m`, counted away from the middle; between two consecutive
levels it passes one strand of the region, by a coupon at a triangle of its own and as a line
otherwise, and beyond the last it turns.  The upper layer has the farther levels. -/
structure StairPicture (E : Figure C) (T : C) (sl : Fin g → C)
    (coupon : RegionIndex g → Bool → Arrow C) where
  /-- The levels between the pieces. -/
  cut : Fin 4 → ℝ
  cut_mono : StrictMono cut
  cut_mem : ∀ m, cut m ∈ Ioo (0 : ℝ) 1
  cut_middle : cut 1 < 1 / 2 ∧ 1 / 2 < cut 2
  /-- The levels of the runs. -/
  step : Bool → Fin 2 → ℕ → ℝ
  step_zero : ∀ h i, step h i 0 = cut (bif h then ![2, 3] i else ![1, 0] i)
  step_lt : ∀ h i, ∀ m < (regionOrder g).length,
    outward h * step h i m < outward h * step h i (m + 1)
  step_last : ∀ h i, outward h * step h i (regionOrder g).length <
    outward h * (bif h then ![cut 3, 1] i else ![cut 0, 0] i)
  /-- The places of the strands across. -/
  place : RegionStrand g → ℝ
  /-- The width about them. -/
  gap : ℝ
  gap_pos : 0 < gap
  place_apart : ∀ m m' : Fin (regionOrder g).length, m < m' →
    place (regionOrder g)[m] + 3 * gap < place (regionOrder g)[m']
  /-- The strands as lines in time on a side of the middle. -/
  thread : RegionStrand g → Bool → ℝ → ℝ × ℝ × ℝ
  thread_shows : ∀ s h, ShowsThread E (regionFactor T sl s) (thread s h) (threadSpan cut step s h)
  thread_place : ∀ s h, ∀ z ∈ threadSpan cut step s h, |(thread s h z).2.1 - place s| < gap
  thread_depth : ∀ s h, ∀ z ∈ threadSpan cut step s h,
    z ∈ sideSpan step g 1 true →
      (∀ x, s = .inl x →
        layerSide (layerOf x) * (1 / 2 - (thread s h z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)) ∧
      ∀ k, s = .inr k → (thread s h z).1 = 1 / 2
  /-- The two sides of a layer. -/
  side : Fin 2 → Bool → ℝ → ℝ × ℝ × ℝ
  side_shows : ∀ i right, ShowsThread E (T, !right) (side i right) (sideSpan step g i right)
  side_beyond : ∀ i right, ∀ z ∈ sideSpan step g i right, ∀ s,
    gap < outward right * ((side i right z).2.1 - place s)
  side_depth : ∀ i right, ∀ z ∈ sideSpan step g i right,
    layerSide i * (1 / 2 - (side i right z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)
  /-- The moving line of a run at its levels. -/
  point : Bool → Fin 2 → ℕ → ℝ × ℝ × ℝ
  side_ends : ∀ h i, side i false (step h i 0) = point h i 0
  /-- A run at a strand not of its own. -/
  runner : Bool → Fin 2 → Fin (regionOrder g).length → ℝ → ℝ × ℝ × ℝ
  runner_shows : ∀ h i m,
    (∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) →
      ShowsThread E (T, true) (runner h i m) (runTime h (step h i m) (step h i (m + 1)))
  runner_crosses : ∀ h i m, (∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) →
    ((runner h i m (step h i m)).2.1 + gap < place (regionOrder g)[m] ∧
      place (regionOrder g)[m] + gap < (runner h i m (step h i (m + 1))).2.1) ∧
    ∀ z ∈ runTime h (step h i m) (step h i (m + 1)),
      layerSide i * (1 / 2 - (runner h i m z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
      (runner h i m z).2.1 < (side i true z).2.1 ∧
      (∀ m' : Fin (regionOrder g).length, m' < m →
        place (regionOrder g)[m'] + gap < (runner h i m z).2.1) ∧
      ∀ m' : Fin (regionOrder g).length, m < m' →
        (runner h i m z).2.1 + gap < place (regionOrder g)[m']
  runner_ends : ∀ h i m, (∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) →
    runner h i m (step h i m) = levelEnd (point h i) m false ∧
      runner h i m (step h i (m + 1)) = levelEnd (point h i) m true
  /-- The four legs at a coupon, upper or lower and right or left, from the coupon outwards. -/
  corner : Bool → RegionIndex g → Bool × Bool → ℝ → ℝ × ℝ × ℝ
  /-- One rectangle carries the attachments and is the only coupon in its band. -/
  box_mem : ∀ h x, ∀ m : Fin (regionOrder g).length, (regionOrder g)[m] = .inl x →
    let slo := min (step h (layerOf x) m) (step h (layerOf x) (m + 1))
    let sup := max (step h (layerOf x) m) (step h (layerOf x) (m + 1))
    ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      Icc l r ⊆ Ioo (place (.inl x) - gap) (place (.inl x) + gap) ∧ Icc lo hi ⊆ Ioo slo sup ∧
      let b : (unitSquare → ℝ × ℝ × ℝ) × Arrow C :=
        ((fun a => (((1 : ℝ) / 2 : ℝ), l + (r - l) * a.1.1, lo + (hi - lo) * a.1.2)), coupon x h)
      b ∈ E.2 ∧ (∀ w ∈ E.2, (∃ a, (w.1 a).2.2 ∈ Icc slo sup) → w = b) ∧
        ∀ k : Bool × Bool, (∃ u ∈ Ioo l r, corner h x k 0 = (1 / 2, u, bif k.1 then hi else lo)) ∧
          ∀ t ∈ Ioc (0 : ℝ) 1, (corner h x k t).2 ∉ Icc l r ×ˢ Icc lo hi
  corner_shows : ∀ h x k, ShowsPath E T k.1 (corner h x k) (Icc 0 1)
  corner_shape : ∀ h x, ∀ m : Fin (regionOrder g).length, (regionOrder g)[m] = .inl x →
    let lo := min (step h (layerOf x) m) (step h (layerOf x) (m + 1))
    let up := max (step h (layerOf x) m) (step h (layerOf x) (m + 1))
    (∀ k, (corner h x k 0).2.2 ∈ Ioo lo up ∧
      (corner h x k 1).2.2 = (if k.1 == cornerBent T sl h x k then lo else up)) ∧
    (∀ k, cornerBent T sl h x k = false → ∀ t ∈ Icc (0 : ℝ) 1,
      0 < outward k.1 * (deriv (corner h x k) t).2.2) ∧
    (∀ k, cornerBent T sl h x k = true → ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      (∀ t ∈ Ico 0 t₀, 0 < outward k.1 * (deriv (corner h x k) t).2.2) ∧
      (∀ t ∈ Ioc t₀ 1, outward k.1 * (deriv (corner h x k) t).2.2 < 0) ∧
      iteratedDeriv 2 (fun t => (corner h x k t).2.2) t₀ ≠ 0 ∧
      ∀ k', k'.2 = k.2 → ∀ t ∈ Ioc t₀ 1,
        ∀ t' ∈ Icc 0 (if k' = k then t₀ else 1),
          (corner h x k' t').2.2 = (corner h x k t).2.2 →
            outward k.2 * (corner h x k' t').2.1 < outward k.2 * (corner h x k t).2.1) ∧
    (∀ k k', k.2 = false → k'.2 = true → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (corner h x k t).2.2 = (corner h x k' t').2.2 →
        (corner h x k t).2.1 < (corner h x k' t').2.1) ∧
    ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (corner h x k t).2.2 ∈ Icc lo up ∧
      (t < 1 → (corner h x k t).2.2 ∈ Ioo lo up) ∧
      (corner h x k t).2.1 < (side (layerOf x) true (corner h x k t).2.2).2.1 ∧
      (gap ≤ |(corner h x k t).2.1 - place (.inl x)| →
        layerSide (layerOf x) * (1 / 2 - (corner h x k t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)) ∧
      (∀ m' : Fin (regionOrder g).length, m' < m →
        place (regionOrder g)[m'] + gap < (corner h x k t).2.1) ∧
      ∀ m' : Fin (regionOrder g).length, m < m' →
        (corner h x k t).2.1 + gap < place (regionOrder g)[m']
  /-- The two legs of the line, the one before and the one after the strand: they go straight to
  the levels, on the side of the strand or across from it beside a leg that turns. -/
  corner_ends : ∀ h x, ∀ m : Fin (regionOrder g).length, (regionOrder g)[m] = .inl x →
    ∀ out, ∃ k : Bool × Bool, k.1 = (out == h) ∧ cornerBent T sl h x k = false ∧
      (k.2 = out ∨ cornerBent T sl h x (k.1, out) = true) ∧
      corner h x k 1 = levelEnd (point h (layerOf x)) m out
  /-- At the nearest level of its layer a leg is the line of the run or goes on as the strand. -/
  corner_line : ∀ h x k, (corner h x k 1).2.2 = step h (layerOf x) 0 →
    corner h x k 1 = point h (layerOf x) 0 ∨
      corner h x k 1 = thread (.inl x) h (step h (layerOf x) 0)
  /-- The turns. -/
  apex : Bool → Fin 2 → ℝ → ℝ × ℝ × ℝ
  apex_shows : ∀ h i, ShowsPath E T h (apex h i) (Icc 0 1)
  apex_shape : ∀ h i, let top := step h i (regionOrder g).length
    apex h i 0 = point h i (regionOrder g).length ∧ apex h i 1 = side i true top ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < (deriv (apex h i) t).2.1 ∧
      (∀ s, place s + gap < (apex h i t).2.1) ∧
      layerSide i * (1 / 2 - (apex h i t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
      outward h * (apex h i t).2.2 < outward h * (bif h then ![cut 3, 1] i else ![cut 0, 0] i)) ∧
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 (fun t => (apex h i t).2.2) t₀ ≠ 0 ∧
      (∀ t ∈ Ico 0 t₀, 0 < outward h * (deriv (apex h i) t).2.2) ∧
      ∀ t ∈ Ioc t₀ 1, outward h * (deriv (apex h i) t).2.2 < 0
  /-- Outside the middle piece there is nothing else. -/
  covered : ∀ z ∈ E.1, z.1.2.2 ∈ Ioc 0 (cut 1) ∪ Ico (cut 2) 1 →
    (∃ s h, z.1.2.2 ∈ threadSpan cut step s h ∧ z.1 = thread s h z.1.2.2) ∨
    (∃ i right, z.1.2.2 ∈ sideSpan step g i right ∧ z.1 = side i right z.1.2.2) ∨
    (∃ h i, ∃ m : Fin (regionOrder g).length, (∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) ∧
      z.1.2.2 ∈ runTime h (step h i m) (step h i (m + 1)) ∧ z.1 = runner h i m z.1.2.2) ∨
    (∃ h x k, z.1 ∈ corner h x k '' Icc 0 1) ∨ ∃ h i, z.1 ∈ apex h i '' Icc 0 1
  boxes : ∀ w ∈ E.2, (∀ a, (w.1 a).2.2 ∈ Ioo (cut 1) (cut 2)) ∨
    ∃ h x, ∃ m : Fin (regionOrder g).length,
    (regionOrder g)[m] = .inl x ∧ w.2 = coupon x h ∧ ∀ a, (w.1 a).1 = 1 / 2 ∧
      |(w.1 a).2.1 - place (.inl x)| < gap ∧
      (w.1 a).2.2 ∈ Ioo (min (step h (layerOf x) m) (step h (layerOf x) (m + 1)))
        (max (step h (layerOf x) m) (step h (layerOf x) (m + 1)))


/-- **The lower layer runs inside the sides of the upper one.** -/
structure StairPicture.IsNested {E : Figure C} {T : C} {sl : Fin g → C}
    {coupon : RegionIndex g → Bool → Arrow C} (P : StairPicture E T sl coupon) : Prop where
  side : ∀ right, ∀ z ∈ sideSpan P.step g 1 right, z ∈ sideSpan P.step g 0 right →
    0 < outward right * ((P.side 1 right z).2.1 - (P.side 0 right z).2.1)
  runner : ∀ h (m : Fin (regionOrder g).length) right,
    (∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ 0) →
    ∀ z ∈ runTime h (P.step h 0 m) (P.step h 0 (m + 1)), z ∈ sideSpan P.step g 1 right →
      0 < outward right * ((P.side 1 right z).2.1 - (P.runner h 0 m z).2.1)
  corner : ∀ h x k right, layerOf x = 0 → ∀ t ∈ Icc (0 : ℝ) 1,
    (P.corner h x k t).2.2 ∈ sideSpan P.step g 1 right →
      0 < outward right * ((P.side 1 right (P.corner h x k t).2.2).2.1 - (P.corner h x k t).2.1)
  apex : ∀ h, ∀ t ∈ Icc (0 : ℝ) 1, (P.apex h 0 t).2.2 ∈ sideSpan P.step g 1 true →
    (P.apex h 0 t).2.1 < (P.side 1 true (P.apex h 0 t).2.2).2.1

/-- **Between the middle levels all but the sides is deep under the surface**, and the sides are
not; near these levels it is inside a width about the middle that the sides leave free, by more
than a tilt moves. -/
def StairPicture.IsDeep {E : Figure C} {T : C} {sl : Fin g → C}
    {coupon : RegionIndex g → Bool → Arrow C} (P : StairPicture E T sl coupon)
    (R : ℝ × ℝ → ℝ × ℝ) (N : ℕ) (η : ℝ) : Prop :=
  0 < η ∧ ∃ a b ρ : ℝ, P.cut 1 < a ∧ a < b ∧ b < P.cut 2 ∧ straightScale (g + 2) / 15 < ρ ∧
    (∀ i right, ∀ z ∈ Icc (P.cut 1) (P.cut 2),
      ρ < outward right * ((P.side i right z).2.1 - 1 / 2) ∧
      HasExcess R g N (P.side i right z) (· < η / 2)) ∧
    ∀ y, ((∃ z ∈ E.1, z.1 = y) ∨ ∃ w ∈ E.2, ∃ a, w.1 a = y) →
      y.2.2 ∈ Icc (P.cut 1) (P.cut 2) →
        (∃ i right, y = P.side i right y.2.2) ∨ HasExcess R g N y (η ≤ ·) ∧
          (y.2.2 ∈ Icc a b ∨ |y.2.1 - 1 / 2| + straightScale (g + 2) / 15 ≤ ρ)

/-- **Between the middle levels all but the sides is strictly inside the sides of the lower
layer.** -/
def StairPicture.IsStripped {E : Figure C} {T : C} {sl : Fin g → C}
    {coupon : RegionIndex g → Bool → Arrow C} (P : StairPicture E T sl coupon) : Prop :=
  ∀ y, ((∃ z ∈ E.1, z.1 = y) ∨ ∃ w ∈ E.2, ∃ a, w.1 a = y) →
    y.2.2 ∈ Icc (P.cut 1) (P.cut 2) →
      (∃ i right, y = P.side i right y.2.2) ∨
        (P.side 0 false y.2.2).2.1 < y.2.1 ∧ y.2.1 < (P.side 0 true y.2.2).2.1

end FurtherProofs.Orbifold

end
