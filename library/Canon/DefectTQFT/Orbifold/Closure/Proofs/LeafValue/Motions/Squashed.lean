/-
The picture of two layers after the motions of the squash, leg by leg.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes

/-!
# Two layers pressed onto stairs, leg by leg

After the motions of the squash the side legs of a layer rise from one strand to the next, past
the first place across to the last, where the run turns; the legs at the strand of a triangle stay
within a small width about it and turn as the word of its letter says.  The levels of a stair are
then read at places between the strands.

## Main definitions

* `FurtherProofs.Orbifold.legCorner`: the corner of a leg at the coupon in the picture.
* `FurtherProofs.Orbifold.outLeg`: the side leg of a triangle towards a side of the picture.
* `FurtherProofs.Orbifold.SquashedPicture`: the picture of the legs after the squash.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}

/-- The corner of a leg at the coupon in the picture: upper or lower, right or left. -/
def legCorner (x : RegionIndex g) (c : Bool) (j : Fin 4) : Bool × Bool :=
  (layerPositive x c == DualModel.isUpper j, isRight j)

/-- The leg of a triangle that runs to the side `out` of the picture. -/
def outLeg (x : RegionIndex g) (out : Bool) : Fin 4 :=
  sideLeg x (out == x.isLeft)

/-- Whether a triangle is at the rim towards the side `out` of the picture. -/
def IsRim (x : RegionIndex g) (out : Bool) : Prop :=
  regionAcross x
    (bif out == x.isLeft then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none

/-- **The picture of two layers pressed onto stairs.**  `first` and `last` are places across
outside all strands; the layer `i` runs in the times `Ioo (low i) (high i)` between them. -/
structure SquashedPicture (E : Figure C) (T : C) (sl : Fin g → C) (R : ℝ × ℝ → ℝ × ℝ) (N : ℕ)
    (coupon : RegionIndex g → Bool → Arrow C) where
  /-- The width about the places of the strands. -/
  gap : ℝ
  /-- The width of the legs at the strand of their triangle. -/
  room : ℝ
  /-- The place before all strands where the runs begin. -/
  first : ℝ
  /-- The place beyond all strands where the levels end. -/
  last : ℝ
  gap_pos : 0 < gap
  gap_sep : ∀ s s' : RegionStrand g, s ≠ s' → 3 * gap < |rayPlace s - rayPlace s'|
  room_pos : 0 < room
  room_lt : room < gap
  first_lt : ∀ s : RegionStrand g, first + gap < rayPlace s
  lt_last : ∀ s : RegionStrand g, rayPlace s + gap < last
  /-- Under this distance from the middle time anything may be. -/
  lev : ℝ
  /-- The described times end this far from the middle. -/
  fin : ℝ
  /-- The excess of the profile in the core. -/
  η : ℝ
  /-- The distances from the middle of the cuts, the nearer one in the core. -/
  cutTime : Fin 2 → ℝ
  /-- The times of the two runs. -/
  low : Fin 2 → ℝ
  /-- The ends of the times of the two runs. -/
  high : Fin 2 → ℝ
  /-- The rims are farther across than this. -/
  reach : ℝ
  scale_lt_reach : straightScale (g + 2) / 15 < reach
  η_pos : 0 < η
  lev_pos : 0 < lev
  lev_lt : lev < cutTime 0
  fin_lt : fin < 1 / 2
  times : ∀ i, cutTime i < low i ∧ low i < high i ∧ high i < fin
  high_lt : high 0 < cutTime 1
  /-- The legs. -/
  leg : RegionIndex g → Bool → Fin 4 → ℝ → ℝ × ℝ × ℝ
  leg_continuous : ∀ x c j, ContinuousOn (leg x c j) (Icc 0 1)
  leg_shows : ∀ x c j, ShowsPath E T (legCorner x c j).1 (leg x c j)
    (Icc 0 1 ∩ {t | (leg x c j t).2.2 ∈ Icc (1 / 2 - fin) (1 / 2 + fin)})
  /-- The stems under the old legs. -/
  stem : RegionIndex g → Bool → ℝ → ℝ × ℝ × ℝ
  stem_shows : ∀ x c, ShowsThread E (regionFactor T sl (.inl x)) (stem x c)
    {z | sheetTime c z ∈ Icc lev (sheetTime c (leg x c (oldLeg x) 1).2.2)}
  stem_top : ∀ x c, stem x c (leg x c (oldLeg x) 1).2.2 = leg x c (oldLeg x) 1
  lev_lt_top : ∀ x c, lev < sheetTime c (leg x c (oldLeg x) 1).2.2
  stem_place : ∀ x c z, sheetTime c z ∈ Icc lev (sheetTime c (leg x c (oldLeg x) 1).2.2) →
    |(stem x c z).2.1 - rayPlace (.inl x)| < room ∧
      layerSide (layerOf x) * (1 / 2 - (stem x c z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)
  /-- The stem is nearer the middle than all else at its strand. -/
  stem_inner : ∀ x c j, j ≠ oldLeg x → ∀ t ∈ Icc (0 : ℝ) 1,
    |(leg x c j t).2.1 - rayPlace (.inl x)| ≤ room →
      sheetTime c (leg x c (oldLeg x) 1).2.2 < sheetTime c (leg x c j t).2.2
  /-- The lines over the slots. -/
  slot : Fin g → ℝ → ℝ × ℝ × ℝ
  slot_shows : ∀ k, ShowsThread E (regionFactor T sl (.inr k)) (slot k)
    (Icc (1 / 2 - fin) (1 / 2 + fin))
  slot_eq : ∀ k z, slot k z = (1 / 2, rayPlace (.inr k), z)
  /-- The lines near the ends. -/
  endLine : RegionStrand g → Bool → ℝ → ℝ × ℝ × ℝ
  end_shows : ∀ s h, ShowsThread E (regionFactor T sl s) (endLine s h)
    {z | sheetTime h z ∈ Ico fin (1 / 2)}
  end_place : ∀ s h z, sheetTime h z ∈ Ico fin (1 / 2) → |(endLine s h z).2.1 - rayPlace s| < gap
  end_join : ∀ x c, ∃ t ∈ Icc (0 : ℝ) 1, sheetTime c (leg x c (freshLeg x) t).2.2 = fin ∧
    endLine (.inl x) c (leg x c (freshLeg x) t).2.2 = leg x c (freshLeg x) t
  slot_join : ∀ k h, endLine (.inr k) h (1 / 2 + outward h * fin) =
    slot k (1 / 2 + outward h * fin)
  /-- The coupons of the layers. -/
  box : RegionIndex g → Bool → unitSquare → ℝ × ℝ × ℝ
  /-- One upright rectangle carries the attachments. -/
  box_mem : ∀ x c, (box x c, coupon x c) ∈ E.2 ∧ ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
    Icc l r ⊆ Ioo (rayPlace (.inl x) - room) (rayPlace (.inl x) + room) ∧
    (box x c = fun a => (((1 : ℝ) / 2 : ℝ), l + (r - l) * a.1.1, lo + (hi - lo) * a.1.2)) ∧
      ∀ j, (∃ u ∈ Ioo l r, leg x c j 0 = (1 / 2, u, bif (legCorner x c j).1 then hi else lo)) ∧
        ∀ t ∈ Ioc (0 : ℝ) 1, (leg x c j t).2 ∉ Icc l r ×ˢ Icc lo hi
  /-- A leg at its strand stays there. -/
  vertical_place : ∀ x c j, j = oldLeg x ∨ j = freshLeg x → ∀ t ∈ Icc (0 : ℝ) 1,
    |(leg x c j t).2.1 - rayPlace (.inl x)| < room
  /-- A point of a leg is at the depth of its layer, or at the crossing: within the room and
  between the two sides of the run. -/
  leg_depth : ∀ x c j, ∀ t ∈ Icc (0 : ℝ) 1,
    layerSide (layerOf x) * (1 / 2 - (leg x c j t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∨
      |(leg x c j t).2.1 - rayPlace (.inl x)| < room ∧ ∀ out, ∀ t' ∈ Icc (0 : ℝ) 1,
        (leg x c (outLeg x out) t').2.1 ∈ Icc first last →
        room ≤ |(leg x c (outLeg x out) t').2.1 - rayPlace (.inl x)| →
          0 < outward out * outward c *
            ((leg x c (outLeg x out) t').2.2 - (leg x c j t).2.2)
  /-- An unbent leg at the strand goes straight up or down. -/
  vertical_straight : ∀ x c j, j = oldLeg x ∨ j = freshLeg x →
    cornerBent T sl c x (legCorner x c j) = false → ∀ t ∈ Icc (0 : ℝ) 1,
      0 < outward (legCorner x c j).1 * (deriv (leg x c j) t).2.2
  /-- A bent one turns once, at the crossing. -/
  vertical_bent : ∀ x c j, j = oldLeg x ∨ j = freshLeg x →
    cornerBent T sl c x (legCorner x c j) = true → ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      (∀ t ∈ Ico 0 t₀, 0 < outward (legCorner x c j).1 * (deriv (leg x c j) t).2.2) ∧
      (∀ t ∈ Ioc t₀ 1, outward (legCorner x c j).1 * (deriv (leg x c j) t).2.2 < 0) ∧
      iteratedDeriv 2 (fun t => (leg x c j t).2.2) t₀ ≠ 0 ∧
      (∀ t ∈ Icc 0 t₀, ∀ out, ∀ t' ∈ Icc (0 : ℝ) 1,
        (leg x c (outLeg x out) t').2.1 ∈ Icc first last →
        room ≤ |(leg x c (outLeg x out) t').2.1 - rayPlace (.inl x)| →
          0 < outward out * outward c *
            ((leg x c (outLeg x out) t').2.2 - (leg x c j t).2.2)) ∧
      ∀ j', (legCorner x c j').2 = (legCorner x c j).2 → ∀ t ∈ Ioc t₀ 1,
        ∀ t' ∈ Icc 0 (if j' = j then t₀ else 1), (leg x c j' t').2.1 ∈ Icc first last →
          (leg x c j' t').2.2 = (leg x c j t).2.2 →
            outward (legCorner x c j).2 * (leg x c j' t').2.1 <
              outward (legCorner x c j).2 * (leg x c j t).2.1
  /-- A left corner is left of a right one at each height. -/
  leg_left : ∀ x c j j', (legCorner x c j).2 = false → (legCorner x c j').2 = true →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (leg x c j t).2.1 ∈ Icc first last →
      (leg x c j' t').2.1 ∈ Icc first last → (leg x c j t).2.2 = (leg x c j' t').2.2 →
        (leg x c j t).2.1 < (leg x c j' t').2.1
  /-- An inner side leg climbs to its neighbour, within the times of its layer; it moves across
  where it has left the room. -/
  side_climbs : ∀ x c out, ¬ IsRim x out → ∀ t ∈ Icc (0 : ℝ) 1,
    (|(leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)| < room ∨
      room ≤ outward out * ((leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)) ∧
        0 < outward out * (deriv (leg x c (outLeg x out)) t).2.1) ∧
      0 < outward out * outward c * (deriv (leg x c (outLeg x out)) t).2.2
  side_time : ∀ x c out, ∀ t ∈ Icc (0 : ℝ) 1, (leg x c (outLeg x out) t).2.1 ∈ Icc first last →
    sheetTime c (leg x c (outLeg x out) t).2.2 ∈ Ioo (low (layerOf x)) (high (layerOf x))
  /-- Neighbours share the ends of their side legs, strictly between their strands. -/
  side_join : ∀ x c out x' l, regionAcross x
      (bif out == x.isLeft then leftIdx (regionAbove x) else rightIdx (regionAbove x)) =
        some (x', l) →
    leg x c (outLeg x out) 1 = leg x' c (outLeg x' !out) 1 ∧
      room < outward out * ((leg x c (outLeg x out) 1).2.1 - rayPlace (.inl x)) ∧
      room < outward out * (rayPlace (.inl x') - (leg x c (outLeg x out) 1).2.1)
  /-- A side leg leaves its strand at once for the places of its side. -/
  side_start : ∀ x c out, room ≤ |(leg x c (outLeg x out) 1).2.1 - rayPlace (.inl x)| ∧
    |(leg x c (outLeg x out) 0).2.1 - rayPlace (.inl x)| < room
  /-- A rim leg climbs beyond the strands; on the right it turns there once and has come down
  under the level at `last` while still moving across; then it falls to the middle time. -/
  rim_shape : ∀ x c out, IsRim x out → ∃ s₁ ∈ Ioo (0 : ℝ) 1,
    (∀ t ∈ Icc 0 s₁, |(leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)| < room ∨
      room ≤ outward out * ((leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)) ∧
        0 < outward out * (deriv (leg x c (outLeg x out)) t).2.1) ∧
    (∀ t ∈ Icc s₁ 1, if out then last < (leg x c (outLeg x out) t).2.1
      else (leg x c (outLeg x out) t).2.1 < first) ∧
    if out then ∃ t₀ ∈ Ioo 0 s₁,
      last < (leg x c (outLeg x out) t₀).2.1 ∧
      sheetTime c (leg x c (outLeg x out) t₀).2.2 < high (layerOf x) ∧
      (∀ t ∈ Ico 0 t₀, 0 < outward c * (deriv (leg x c (outLeg x out)) t).2.2) ∧
      (∀ t ∈ Ioc t₀ 1, outward c * (deriv (leg x c (outLeg x out)) t).2.2 < 0) ∧
      iteratedDeriv 2 (fun t => (leg x c (outLeg x out) t).2.2) t₀ ≠ 0 ∧
      ∀ t ∈ Icc 0 t₀, (leg x c (outLeg x out) t).2.1 = last →
        sheetTime c (leg x c (outLeg x out) s₁).2.2 < sheetTime c (leg x c (outLeg x out) t).2.2
    else ∀ t ∈ Icc (0 : ℝ) 1, outward c * (deriv (leg x c (outLeg x out)) t).2.2 < 0
  rim_meet : ∀ x out, IsRim x out →
    leg x false (outLeg x out) 1 = leg x true (outLeg x out) 1 ∧
      (leg x true (outLeg x out) 1).2.2 = 1 / 2
  /-- Off the middle times there is nothing else. -/
  covered : ∀ z ∈ E.1, lev ≤ |z.1.2.2 - 1 / 2| → z.1.2.2 ∈ Ioo (0 : ℝ) 1 →
    (∃ s h, fin ≤ sheetTime h z.1.2.2 ∧ z.1 = endLine s h z.1.2.2) ∨
    (∃ x c j, z.1 ∈ leg x c j '' (Icc 0 1 ∩
      {t | (leg x c j t).2.2 ∈ Icc (1 / 2 - fin) (1 / 2 + fin)})) ∨
    (∃ x c, sheetTime c z.1.2.2 ∈ Icc lev (sheetTime c (leg x c (oldLeg x) 1).2.2) ∧
      z.1 = stem x c z.1.2.2) ∨
    ∃ k, z.1.2.2 ∈ Icc (1 / 2 - fin) (1 / 2 + fin) ∧ z.1 = slot k z.1.2.2
  coupons : ∀ w ∈ E.2, (∀ a, |(w.1 a).2.2 - 1 / 2| < lev) ∨
    ∃ x c, w = (box x c, coupon x c)
  /-- Under the first cut the rims are not deep under the surface, and far across. -/
  core_rim : ∀ x c out, IsRim x out → ∀ t ∈ Icc (0 : ℝ) 1,
    |(leg x c (outLeg x out) t).2.2 - 1 / 2| ≤ cutTime 0 →
      HasExcess R g N (leg x c (outLeg x out) t) (· < η / 2) ∧
        reach < outward out * ((leg x c (outLeg x out) t).2.1 - 1 / 2)
  /-- All else there is deep under the surface, and next to the middle or near across. -/
  core : ∀ y, ((∃ z ∈ E.1, z.1 = y) ∨ ∃ w ∈ E.2, ∃ a, w.1 a = y) →
    |y.2.2 - 1 / 2| ≤ cutTime 0 →
      (∃ x c out, IsRim x out ∧ y ∈ leg x c (outLeg x out) '' Icc 0 1) ∨
        HasExcess R g N y (η ≤ ·) ∧
          (|y.2.2 - 1 / 2| < lev ∨ |y.2.1 - 1 / 2| + straightScale (g + 2) / 15 ≤ reach)

end FurtherProofs.Orbifold

end
