/-
The data of the squash of a picture with straightened crossings onto its runs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunMotion
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunProfile
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Straightened

/-!
# The data of the squash onto the runs

A picture with straightened crossings is squashed by the motion of the runs for profiles of its
two layers, with a margin about the bands, a scale for the times in them and a radius about the
crossings that holds the coupons and is small against the turns.

## Main definitions

* `FurtherProofs.Orbifold.RunSetting`: these data.
* `FurtherProofs.Orbifold.RunSetting.move`: the motion at its end.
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
  {E : Figure C} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

/-- **The data of the squash** of a picture with straightened crossings. -/
structure RunSetting (P : StraightenedPicture E T sl R N coupon) where
  /-- All strands are this near the middle across. -/
  bound : ℝ
  /-- Where the runs begin to climb. -/
  start : ℝ
  /-- The place before all strands. -/
  first : ℝ
  /-- The place beyond all strands. -/
  last : ℝ
  /-- The top of the runs. -/
  top : ℝ
  /-- Where the runs have come down. -/
  stop : ℝ
  /-- The profiles. -/
  φ : Fin 2 → ℝ → ℝ
  profile : IsRunProfile g P.room P.gap bound start first last top stop φ
  /-- The margin about the bands. -/
  δ : ℝ
  δ_pos : 0 < δ
  lev_lt : P.lev < P.p - δ
  lt_fin : P.q + δ < P.fin
  /-- The places of the picture are this far from the faces. -/
  e : ℝ
  place_mem : ∀ x c j, ∀ t ∈ Icc (0 : ℝ) 1, (P.leg x c j t).2.1 ∈ Icc e (1 - e)
  near_mem : ∀ x : RegionIndex g,
    Icc (rayPlace (.inl x) - P.room) (rayPlace (.inl x) + P.room) ⊆ Icc e (1 - e)
  /-- The radius about the crossings. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  ρ_room : 2 * ρ < P.room
  ρ_turn : 2 * ρ < P.m
  coupon_fits : ∀ x, |raySlope x| * P.lam x ≤ ρ ∧ P.lam x ≤ ρ ∧
    |straightScale (g + 2) * (slitDir.im / 20)| * P.lam x ≤ ρ
  coupon_room : ∀ x, |raySlope x| * P.lam x < P.room
  /-- The scale of the times in the bands. -/
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : 20 * ε * (P.q - P.p + 2 * δ) ≤ P.q - P.p
  /-- The motion. -/
  motion : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- Its support. -/
  support : Set (ℝ × ℝ × ℝ)
  motion_smooth : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => motion z.1 z.2
  support_compact : IsCompact support ∧ support ⊆ openCube
  motion_zero : ∀ y, motion 0 y = y
  motion_off : ∀ t, ∀ y ∉ support, motion t y = y
  motion_injective : ∀ t, Function.Injective (motion t)
  motion_det : ∀ t y, 0 < det3 (fderiv ℝ (motion t) y (1, 0, 0))
    (fderiv ℝ (motion t) y (0, 1, 0)) (fderiv ℝ (motion t) y (0, 0, 1))
  run : IsRunMotion g P.p P.q δ ε e ρ φ (motion 1)

namespace RunSetting

variable {P : StraightenedPicture E T sl R N coupon} (S : RunSetting P)

/-- The map at the end of the motion. -/
def move : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  S.motion 1

/-- The legs after the squash. -/
def leg (x : RegionIndex g) (c : Bool) (j : Fin 4) : ℝ → ℝ × ℝ × ℝ :=
  S.move ∘ P.leg x c j

/-- The coupons after the squash. -/
def box (x : RegionIndex g) (c : Bool) : unitSquare → ℝ × ℝ × ℝ :=
  S.move ∘ P.box x c

/-- The cuts: one in the core and one between the two runs. -/
def cutTime : Fin 2 → ℝ :=
  ![(P.lev + (P.p - S.δ)) / 2, (P.p + P.q) / 2]

/-- The beginnings of the times of the two runs. -/
def low (_S : RunSetting P) : Fin 2 → ℝ :=
  fun i => P.p + (P.q - P.p) * ![1 / 8, 5 / 8] i

/-- The ends of the times of the two runs. -/
def high (_S : RunSetting P) : Fin 2 → ℝ :=
  fun i => P.p + (P.q - P.p) * ![3 / 8, 7 / 8] i

/-- The rims are farther across than this. -/
def reach : ℝ :=
  S.bound + P.gap + straightScale (g + 2) / 15

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A leg runs over the places of its layer. -/
theorem leg_box (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((P.leg x c j t).1, (P.leg x c j t).2.1) ∈ layerBox (layerOf x) S.e := by
  obtain ⟨h₁, h₂⟩ := P.leg_depth x c j t ht
  exact ⟨⟨by linarith, by linarith⟩, S.place_mem x c j t ht⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A stem runs over the places of its layer. -/
theorem stem_box (x : RegionIndex g) (c : Bool) {z : ℝ}
    (hz : sheetTime c z ∈ Icc P.lev (sheetTime c (P.leg x c (oldLeg x) 1).2.2)) :
    ((P.stem x c z).1, (P.stem x c z).2.1) ∈ layerBox (layerOf x) S.e := by
  obtain ⟨h, h₁, h₂⟩ := P.stem_place x c z hz
  obtain ⟨h₃, h₄⟩ := abs_lt.1 h
  exact ⟨⟨by linarith, by linarith⟩, S.near_mem x ⟨by linarith, by linarith⟩⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The centre of a crossing is over the places of its layer. -/
theorem centre_box (x : RegionIndex g) :
    ((crossingCentre x).1, rayPlace (.inl x)) ∈ layerBox (layerOf x) S.e := by
  refine ⟨?_, S.near_mem x ⟨by linarith [P.room_pos], by linarith [P.room_pos]⟩⟩
  cases hb : regionAbove x <;>
    simp [crossingCentre, layerOf, layerSide, hb, outward] <;> norm_num

end RunSetting

end FurtherProofs.Orbifold

end
