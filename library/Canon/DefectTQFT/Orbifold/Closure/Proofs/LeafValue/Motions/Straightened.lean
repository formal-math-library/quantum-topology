/-
The picture of two layers with straight times and straightened crossings.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingShape
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Squashed

/-!
# Two layers with straightened crossings

After the first motion of the squash the time of the screen is affine about the crossings of each
sheet and the legs have on it the shape of a crossing: about its strand a leg has the time of its
level.  The squash onto the runs starts from this picture.

## Main definitions

* `FurtherProofs.Orbifold.straightBox`: the upright rectangle of a coupon.
* `FurtherProofs.Orbifold.StraightenedPicture`: the picture.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}

/-- The coupon of a triangle of size `lam` where the screen is affine and its time is straight in
the band `[p, q]`: upright, and tilted in depth with the place across. -/
def straightBox (x : RegionIndex g) (c : Bool) (lam p q : ℝ) (a : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let U := |raySlope x| * lam * (3 * Real.sqrt 2 / 5) * (a.1 - 1 / 2)
  ((crossingCentre x).1 - straightScale (g + 2) * (slitDir.im / 20) * (U / raySlope x),
    rayPlace (.inl x) + U,
    1 / 2 + outward c * ((p + q) / 2) + (q - p) * (lam / 10) * (a.2 - 1 / 2))

/-- **The picture of two layers with straightened crossings.**  `G` is the motion near the
centres; the level of a crossing is read as a time of the sheet by `level`. -/
structure StraightenedPicture (E : Figure C) (T : C) (sl : Fin g → C) (R : ℝ × ℝ → ℝ × ℝ) (N : ℕ)
    (coupon : RegionIndex g → Bool → Arrow C) where
  /-- Under this distance from the middle time anything may be. -/
  lev : ℝ
  /-- The bands of the runs. -/
  p : ℝ
  /-- The far ends of the bands. -/
  q : ℝ
  /-- The excess of the profile in the core. -/
  η : ℝ
  /-- The described times end this far from the middle. -/
  fin : ℝ
  lev_pos : 0 < lev
  lev_lt : lev < p
  p_lt : p < q
  q_lt_fin : q < fin
  fin_lt : fin < 1 / 2
  η_pos : 0 < η
  /-- The stagger of the crossings. -/
  K : ℝ
  /-- A width about the places of the strands. -/
  gap : ℝ
  gap_sep : ∀ s s' : RegionStrand g, s ≠ s' → 3 * gap < |rayPlace s - rayPlace s'|
  /-- A small width about the places of the triangles. -/
  room : ℝ
  room_pos : 0 < room
  room_lt : room < gap
  /-- The bound of the levels of the turns. -/
  m : ℝ
  m_pos : 0 < m
  m_le : m ≤ 1 / 24
  slope : ∀ x : RegionIndex g, |staggerSlope x K| * (2 * room) ≤ 1 / 50
  /-- The sizes of the coupons. -/
  lam : RegionIndex g → ℝ
  lam_pos : ∀ x, 0 < lam x
  /-- The turnings of the crossings. -/
  twist : RegionIndex g → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The motion near the centres. -/
  G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  shape : ∀ x, IsCrossingShape x K room m (lam x) G (twist x)
  /-- Up to here the legs are read on the screen. -/
  tip : ℝ
  tip_mem : tip ∈ Ico (19 / 20 : ℝ) 1
  /-- The time of a sheet at a level. -/
  level : Bool → ℝ → ℝ
  level_smooth : ∀ c, ∀ S ∈ Icc (-(1 / 4) : ℝ) (1 / 12), ContDiffAt ℝ ∞ (level c) S
  level_deriv : ∀ c, ∀ S ∈ Icc (-(1 / 4) : ℝ) (1 / 12), deriv (level c) S < 0
  level_eq : ∀ c, ∀ S ∈ Icc (-(1 / 24) : ℝ) (1 / 24), level c S = (p + q) / 2 - (q - p) * S
  /-- The legs. -/
  leg : RegionIndex g → Bool → Fin 4 → ℝ → ℝ × ℝ × ℝ
  leg_differentiable : ∀ x c j, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (leg x c j) t
  leg_smooth : ∀ x c j, ∀ t ∈ Icc 0 tip, ContDiffAt ℝ ∞ (leg x c j) t
  leg_shows : ∀ x c j, ShowsPath E T (legCorner x c j).1 (leg x c j)
    (Icc 0 1 ∩ {t | (leg x c j t).2.2 ∈ Icc (1 / 2 - fin) (1 / 2 + fin)})
  leg_depth : ∀ x c j, ∀ t ∈ Icc (0 : ℝ) 1,
    layerSide (layerOf x) * (1 / 2 - (leg x c j t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)
  /-- Up to the tip the place is that on the moved screen. -/
  leg_across : ∀ x c j, ∀ t ∈ Icc 0 tip, (fun s => (leg x c j s).2.1) =ᶠ[𝓝 t]
    fun s => rayPlace (.inl x) + crossingAcross x G (twist x) j s
  /-- About its strand the time is that of the level. -/
  leg_level : ∀ x c j, ∀ t ∈ Icc 0 tip, |crossingAcross x G (twist x) j t| ≤ 2 * room →
    crossingLevel x G (twist x) K j t ∈ Icc (-(1 / 4) : ℝ) (1 / 12) ∧
      (fun s => sheetTime c (leg x c j s).2.2) =ᶠ[𝓝 t]
        fun s => level c (crossingLevel x G (twist x) K j s)
  /-- A leg starts at the edge of its coupon. -/
  leg_start : ∀ x c j, ∃ a ∈ Ioo (0 : ℝ) 1, leg x c j 0 =
    straightBox x c (lam x) p q (a, if (legCorner x c j).1 then 1 else 0)
  /-- Coupons and the turned parts are in the band of the squash. -/
  middle_band : ∀ x c j, j ≠ freshLeg x → ∀ t ∈ Icc 0 tip,
    sheetTime c (leg x c j t).2.2 ∈ Ioo p q
  /-- Where a side has left every crossing it falls on the screen. -/
  side_fall : ∀ x c out, ∀ t ∈ Icc 0 tip, room ≤ |crossingAcross x G (twist x) (outLeg x out) t| →
    (∀ x' : RegionIndex g, 4 * room < |(leg x c (outLeg x out) t).2.1 - rayPlace (.inl x')|) →
      deriv (fun s => sheetTime c (leg x c (outLeg x out) s).2.2) t < 0
  /-- At the tip the strands have left the levels. -/
  strand_tip : ∀ x, 1 / 24 < crossingLevel x G (twist x) K (oldLeg x) tip ∧
    crossingLevel x G (twist x) K (freshLeg x) tip < -(1 / 24)
  strand_place : ∀ x c j, j = oldLeg x ∨ j = freshLeg x → ∀ t ∈ Icc (0 : ℝ) 1,
    |(leg x c j t).2.1 - rayPlace (.inl x)| < room
  fresh_rises : ∀ x c, ∀ t ∈ Icc tip 1,
    0 < deriv (fun s => sheetTime c (leg x c (freshLeg x) s).2.2) t
  old_falls : ∀ x c, ∀ t ∈ Icc tip 1,
    deriv (fun s => sheetTime c (leg x c (oldLeg x) s).2.2) t < 0
  /-- Beyond its tip a side leg has left its own place and reaches no other of its layer. -/
  side_own : ∀ x c out, ∀ t ∈ Icc tip 1,
    2 * room < outward out * ((leg x c (outLeg x out) t).2.1 - rayPlace (.inl x))
  side_other : ∀ x c out x', layerOf x' = layerOf x → x' ≠ x → ∀ t ∈ Icc tip 1,
    2 * room < |(leg x c (outLeg x out) t).2.1 - rayPlace (.inl x')| ∧
      ((leg x c (outLeg x out) t).2.1 < rayPlace (.inl x') ↔
        rayPlace (.inl x) < rayPlace (.inl x'))
  /-- An inner side keeps moving across in the band. -/
  side_across : ∀ x c out, ¬ IsRim x out → ∀ t ∈ Icc tip 1,
    0 < outward out * (deriv (leg x c (outLeg x out)) t).2.1 ∧
      sheetTime c (leg x c (outLeg x out) t).2.2 ∈ Icc p q
  /-- At a rim it falls to the middle time, beyond every strand. -/
  side_rim : ∀ x c out, IsRim x out → ∀ t ∈ Icc tip 1,
    deriv (fun s => sheetTime c (leg x c (outLeg x out) s).2.2) t < 0 ∧
      ∀ s : RegionStrand g, |rayPlace s - 1 / 2| + gap + straightScale (g + 2) / 15 <
        outward out * ((leg x c (outLeg x out) t).2.1 - 1 / 2)
  side_join : ∀ x c out x' l, regionAcross x
      (bif out == x.isLeft then leftIdx (regionAbove x) else rightIdx (regionAbove x)) =
        some (x', l) →
    leg x c (outLeg x out) 1 = leg x' c (outLeg x' !out) 1
  rim_meet : ∀ x out, IsRim x out →
    leg x false (outLeg x out) 1 = leg x true (outLeg x out) 1 ∧
      (leg x true (outLeg x out) 1).2.2 = 1 / 2
  /-- The coupons of the layers. -/
  box : RegionIndex g → Bool → unitSquare → ℝ × ℝ × ℝ
  box_mem : ∀ x c, (box x c, coupon x c) ∈ E.2 ∧
    box x c = fun a : unitSquare => straightBox x c (lam x) p q a.1
  coupons : ∀ w ∈ E.2, (∀ a, |(w.1 a).2.2 - 1 / 2| < lev) ∨
    ∃ x c, w = (box x c, coupon x c)
  /-- The stems under the old legs, over the times down to the core. -/
  stem : RegionIndex g → Bool → ℝ → ℝ × ℝ × ℝ
  stem_shows : ∀ x c, ShowsThread E (regionFactor T sl (.inl x)) (stem x c)
    {z | sheetTime c z ∈ Icc lev (sheetTime c (leg x c (oldLeg x) 1).2.2)}
  stem_top : ∀ x c, stem x c (leg x c (oldLeg x) 1).2.2 = leg x c (oldLeg x) 1
  lev_lt_top : ∀ x c, lev < sheetTime c (leg x c (oldLeg x) 1).2.2
  stem_place : ∀ x c z, sheetTime c z ∈ Icc lev (sheetTime c (leg x c (oldLeg x) 1).2.2) →
    |(stem x c z).2.1 - rayPlace (.inl x)| < room ∧
      layerSide (layerOf x) * (1 / 2 - (stem x c z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)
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
  /-- Off the middle times there is nothing else. -/
  covered : ∀ z ∈ E.1, lev ≤ |z.1.2.2 - 1 / 2| → z.1.2.2 ∈ Ioo (0 : ℝ) 1 →
    (∃ s h, fin ≤ sheetTime h z.1.2.2 ∧ z.1 = endLine s h z.1.2.2) ∨
    (∃ x c j, z.1 ∈ leg x c j '' (Icc 0 1 ∩
      {t | (leg x c j t).2.2 ∈ Icc (1 / 2 - fin) (1 / 2 + fin)})) ∨
    (∃ x c, sheetTime c z.1.2.2 ∈ Icc lev (sheetTime c (leg x c (oldLeg x) 1).2.2) ∧
      z.1 = stem x c z.1.2.2) ∨
      ∃ k, z.1.2.2 ∈ Icc (1 / 2 - fin) (1 / 2 + fin) ∧ z.1 = slot k z.1.2.2
  /-- Under the bands the rims are not deep under the surface. -/
  core_rim : ∀ x c out, IsRim x out → ∀ t ∈ Icc tip 1,
    |(leg x c (outLeg x out) t).2.2 - 1 / 2| ≤ p →
      HasExcess R g N (leg x c (outLeg x out) t) (· < η / 2)
  /-- Under the bands all else is deep under the surface. -/
  core : ∀ y, ((∃ z ∈ E.1, z.1 = y) ∨ ∃ w ∈ E.2, ∃ a, w.1 a = y) → |y.2.2 - 1 / 2| ≤ p →
    (∃ x c out, IsRim x out ∧ y ∈ leg x c (outLeg x out) '' Icc tip 1) ∨
      HasExcess R g N y (η ≤ ·)

end FurtherProofs.Orbifold

end
