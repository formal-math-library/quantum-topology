import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismGeneral.Generation.Proofs.Slots.CentredStep
import Canon.CobordismGeneral.Sites.Proofs.Patches.Coordinates
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Coordinates
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.MorseAttached

/-!
# The notions of every dimension at dimension two

The labelled bordisms, patches, intervals, faces and slots of `CobordismGeneral` extend the
corresponding notions of the plane in `CobordismLow` to every dimension, and at dimension two are
those notions.

## Main results

* `CobordismGeneral.labelType_two`: the labelled frames of the plane.
* `CobordismGeneral.Sites.isPatchOf_two_iff`, `gridOf_two`: patches and intervals of the plane.
* `CobordismGeneral.Generation.colour_two`, `faceGrid_two`: faces of configurations of the plane.
* `CobordismGeneral.Generation.isBetweenAll_two`, `slotAt_two`, `isSiteMarking_two_iff`,
  `isNewPoint_two`: slots of points of the plane.
-/

open Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral

/-- Frames of the plane with a pair as label are the labelled frames of dimension two. -/
theorem labelType_two : labelType 2 (ℝ × ℝ) = CobordismLow.DimensionTwo.Framed.labelType :=
  rfl

namespace Sites

/-- In the plane patches are the patches of dimension two. -/
theorem isPatchOf_two_iff {l N : ℕ} {M W : Set (Point 2 l)}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ)} :
    IsPatchOf M W dom φ ↔ CobordismLow.Sites.IsPatchOf M W dom φ :=
  ⟨fun h ↦ { h with }, fun h ↦ { h with }⟩

/-- In the plane the moving intervals of an interval grid are those of dimension two. -/
theorem gridOf_two {l : ℕ} {k : Fin 2 → ℕ} (I : IntervalGrid k l) :
    gridOf I = CobordismLow.Sites.gridOf I :=
  rfl

end Sites

namespace Generation

variable {k : Fin 2 → SimplexCategory} {d : Local.Index 2} (z : Local.Index.mk 1 k ⟶ d)

/-- In the plane the colour of a face is that of dimension two. -/
theorem colour_two : colour z = CobordismLow.Sites.colour z :=
  rfl

/-- In the plane the intervals of a face are those of dimension two. -/
theorem faceGrid_two {P : Type} [TopologicalSpace P] (D : MovingGrid P fun r ↦ (k r).len) :
    faceGrid D z = CobordismLow.Sites.faceGrid D z :=
  rfl

section Slots

open Opens (fieldBord)

variable {D : FieldType 2} {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}

/-- In the plane the points between all intervals are those of dimension two. -/
theorem isBetweenAll_two (z : ((fieldBord D).obj d).obj L) :
    IsBetweenAll z = CobordismLow.Sites.IsBetweenAll z :=
  rfl

/-- In the plane the map of a point out of the cube is that out of the unit cell. -/
theorem slotAt_two (z : ((fieldBord D).obj d).obj L) (p : (family z).total) :
    slotAt z p = CobordismLow.Sites.slotAt z p :=
  rfl

/-- In the plane markings of sites are those of dimension two. -/
theorem isSiteMarking_two_iff {X : ((fieldBord D).obj d).Subcomplex}
    {Q : ∀ (L : SimplexCategoryᵒᵖ), ((fieldBord D).obj d).obj L → Point 2 L.unop.len → Prop} :
    IsSiteMarking X Q ↔ CobordismLow.Sites.IsSiteMarking X Q :=
  ⟨fun h ↦ { h with }, fun h ↦ { h with }⟩

/-- In the plane new points are those of dimension two. -/
theorem isNewPoint_two (G₀ : Tower.PointProperty D) :
    @IsNewPoint 2 D G₀ d = @CobordismLow.Sites.IsNewPoint D G₀ d :=
  rfl

end Slots

end Generation

end CobordismGeneral
