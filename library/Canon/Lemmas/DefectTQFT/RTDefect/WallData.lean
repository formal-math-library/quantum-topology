/-
The defect data with one wall between two sides of one region.
-/
import Canon.DefectTQFT.Bord.Spheres
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# One wall and one region

## Main definitions

* `DefectTQFT.RTDefect.wallData`: the defect data with a single label of walls, with both sides in
  the single region, and no labels of lines and points.
-/

noncomputable section

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- The labels: one in each dimension from two up. -/
abbrev WallDataLabel : Fin 4 → Type :=
  fun i => {_u : Unit // 2 ≤ i}

/-- The sphere around the wall for each sign. -/
def wallDataAdjacency (i : Fin 3) (x : WallDataLabel i.castSucc) (ε : ℤˣ) :
    Class WallDataLabel (i + 1) :=
  match i, x with
  | 2, _ =>
    if ε = 1 then Class.mk (twoPointSphere (L := WallDataLabel) ⟨(), by decide⟩ ⟨(), by decide⟩)
    else Class.mk (twoPointSphere (L := WallDataLabel) ⟨(), by decide⟩ ⟨(), by decide⟩).reverse
  | 1, x => absurd x.2 (by decide)
  | 0, x => absurd x.2 (by decide)

/-- The defect data with one wall between two sides of one region. -/
def wallData : DefectData.{0} 3 where
  Label := WallDataLabel
  adjacency := wallDataAdjacency
  adjacency_neg i x :=
    match i, x with
    | 2, _ => rfl
    | 1, x => absurd x.2 (by decide)
    | 0, x => absurd x.2 (by decide)
  exists_isDefectSphere i x ε :=
    match i, x with
    | 2, _ => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨twoPointSphere ⟨(), by decide⟩ ⟨(), by decide⟩, rfl,
          isDefectSphere_twoPointSphere (L := WallDataLabel) _ _ _⟩
      · exact ⟨(twoPointSphere ⟨(), by decide⟩ ⟨(), by decide⟩).reverse, rfl,
          (isDefectSphere_twoPointSphere (L := WallDataLabel) _ _ _).reverse⟩
    | 1, x => absurd x.2 (by decide)
    | 0, x => absurd x.2 (by decide)

/-- The label of the wall. -/
abbrev wallData.wall : wallData.Label 2 :=
  ⟨(), le_refl _⟩

/-- The label of the region. -/
abbrev wallData.region : wallData.Label 3 :=
  ⟨(), by decide⟩

/-- Both sides of the wall are the region. -/
theorem wallData.adjacency_wall :
    wallData.adjacency 2 wallData.wall 1 =
      Class.mk (twoPointSphere wallData.region wallData.region) :=
  rfl

end DefectTQFT.RTDefect

end
