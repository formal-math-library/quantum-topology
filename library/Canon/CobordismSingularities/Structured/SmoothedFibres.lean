import Canon.CobordismSingularities.Structured.Datum
import Canon.CobordismSingularities.Structured.Slots

/-!
# Moved fibres read through frames

Along a family of frames of the bundle of the greatest codimension, graphs that say where the
points and vectors of the fibres are moved give, read through the frames, families of strata and
of identifications of walls of the shorter datum.

## Main definitions

* `CobordismSingularities.StructuredSingularityDatum.smoothedCylinder`: a stratum of moved fibres.
* `CobordismSingularities.StructuredSingularityDatum.smoothedWalls`: their identifications of
  walls.
-/

open Bundle HigherBord

namespace CobordismSingularities

variable {n k l l' : ℕ}

/-- The graphs of a smoothing along a family of fibres of codimension `k + 1`, one for every
stratum: a parameter, a point and vector of the stratum of the fibre, and the point and vector to
which they are moved. -/
abbrev SmoothingGraph (k l : ℕ) : Type :=
  Fin (k + 1) → Set ((ExtSimplex l × PointVector) × PointVector)

/-- The graphs of a smoothing along a map of extended simplices. -/
def SmoothingGraph.spatial (f : Fin (l' + 1) → Fin (l + 1)) (S : SmoothingGraph k l) :
    SmoothingGraph k l' :=
  fun j => {w | ((ExtSimplex.map f w.1.1, w.1.2), w.2) ∈ S j}

/-- Restriction along the identity changes nothing. -/
theorem SmoothingGraph.spatial_id (S : SmoothingGraph k l) : S.spatial id = S := by
  funext j
  ext w
  simp [SmoothingGraph.spatial, ExtSimplex.map_id]

/-- Restriction along a composite is restriction in two steps. -/
theorem SmoothingGraph.spatial_comp {l'' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (g : Fin (l'' + 1) → Fin (l' + 1)) (S : SmoothingGraph k l) :
    S.spatial (f ∘ g) = (S.spatial f).spatial g := by
  funext j
  ext w
  simp [SmoothingGraph.spatial, ExtSimplex.map_comp]

namespace StructuredSingularityDatum

variable (X : StructuredSingularityDatum n (k + 1))

/-- The bundle of the greatest codimension of a datum. -/
abbrev topBundle : StratumBundle (n - (k + 1)) := X.bundle (Fin.last (k + 1))

/-- The orthonormal frames of the bundle of the greatest codimension. -/
abbrev TopFrame : Type := OrthonormalFrameB (n - (k + 1)) X.topBundle.Fiber

/-- The intervals of a link of codimension `k + 1`, constant over the extended simplex. -/
noncomputable def linkIntervalsOver (n k l : ℕ) (d : Fin n) :
    IntSimplex (morphismIndex n k d).len l :=
  (linkIntervals n k d).spatial fun _ => 0

/-- The stratum `j` of the moved fibres read through a family of frames: over a parameter, at the
times `1/2` of the first `k` directions and any other times of the box of a link; a vector with
box component `linkDirection n k b v` has the image that the fibre gives at the radial component
`b` and the vector of frame coordinates `v`. -/
def smoothedCylinder (α : ExtSimplex l → X.TopFrame) (S : SmoothingGraph k l) (j : Fin (k + 1)) :
    Set (X.below.toStructuredShape.Graph j l) :=
  {z | z.1.1.2 ∈ boxFamily (linkIntervalsOver n k l) ∧
    (∀ d : Fin n, (d : ℕ) < k → z.1.1.2.1 d = 1 / 2) ∧
    ∃ e : PointVector, ((z.1.1.2.2, e), (z.1.1.1, z.1.2.1)) ∈ S j ∧
      ∃ b v, z.1.2.2 = linkDirection n k b v ∧
        ((e, (b, (⟨(α z.1.1.2.2).proj, (α z.1.1.2.2).basis.repr.symm v⟩ : X.topBundle.Total))),
          z.2) ∈ X.link (Fin.last k) j}

/-- The identifications of the walls inside the moved fibres: those inside the fibres, moved. -/
def smoothedWalls (α : ExtSimplex l → X.TopFrame) (S : SmoothingGraph k l) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) : Set (WallGraph n l) :=
  {w | w.1.1.1.2 ∈ boxFamily (linkIntervalsOver n k l) ∧
    (∀ d : Fin n, (d : ℕ) < k → w.1.1.1.2.1 d = 1 / 2 ∧ w.1.1.2.2 d = 0) ∧
    ∃ eS e : PointVector, ((w.1.1.1.2.2, eS), (w.1.1.1.1, w.1.1.2.1)) ∈ S i.succ ∧
      ((((α w.1.1.1.2.2).proj, eS), w.1.2), e) ∈ X.linkWall (Fin.last k) i j ∧
      ((w.1.1.1.2.2, e), w.2) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le))}

end StructuredSingularityDatum

end CobordismSingularities
