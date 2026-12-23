/-
The defect data with two walls and two regions, both walls inside the first region.
-/
import Canon.DefectTQFT.Bord.Spheres
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# Two walls in one of two regions

Data in which the labels of a slab, of its sides and of the wall replacing it can all differ.

## Main definitions

* `DefectTQFT.RTDefect.twoWallData`: two labels of walls, both with the first of two regions on
  either side, and no labels of lines and points.
-/

noncomputable section

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- The labels: two in each dimension from two up. -/
abbrev TwoWallLabel : Fin 4 → Type :=
  fun i => {_b : Bool // 2 ≤ i}

/-- The sphere around either wall for each sign. -/
def twoWallAdjacency (i : Fin 3) (x : TwoWallLabel i.castSucc) (ε : ℤˣ) :
    Class TwoWallLabel (i + 1) :=
  match i, x with
  | 2, _ =>
    if ε = 1 then
      Class.mk (twoPointSphere (L := TwoWallLabel) ⟨false, by decide⟩ ⟨false, by decide⟩)
    else Class.mk (twoPointSphere (L := TwoWallLabel) ⟨false, by decide⟩
      ⟨false, by decide⟩).reverse
  | 1, x => absurd x.2 (by decide)
  | 0, x => absurd x.2 (by decide)

/-- The defect data with two walls inside one of two regions. -/
def twoWallData : DefectData.{0} 3 where
  Label := TwoWallLabel
  adjacency := twoWallAdjacency
  adjacency_neg i x :=
    match i, x with
    | 2, _ => rfl
    | 1, x => absurd x.2 (by decide)
    | 0, x => absurd x.2 (by decide)
  exists_isDefectSphere i x ε :=
    match i, x with
    | 2, _ => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨twoPointSphere ⟨false, by decide⟩ ⟨false, by decide⟩, rfl,
          isDefectSphere_twoPointSphere (L := TwoWallLabel) _ _ _⟩
      · exact ⟨(twoPointSphere ⟨false, by decide⟩ ⟨false, by decide⟩).reverse, rfl,
          (isDefectSphere_twoPointSphere (L := TwoWallLabel) _ _ _).reverse⟩
    | 1, x => absurd x.2 (by decide)
    | 0, x => absurd x.2 (by decide)

/-- The wall `b`. -/
abbrev twoWallData.wall (b : Bool) : twoWallData.Label 2 :=
  ⟨b, le_refl _⟩

/-- The region `b`. -/
abbrev twoWallData.region (b : Bool) : twoWallData.Label 3 :=
  ⟨b, by decide⟩

/-- Both sides of both walls are the first region. -/
theorem twoWallData.adjacency_wall (b : Bool) :
    twoWallData.adjacency 2 (twoWallData.wall b) 1 =
      Class.mk (twoPointSphere (twoWallData.region false) (twoWallData.region false)) :=
  rfl

end DefectTQFT.RTDefect

end
