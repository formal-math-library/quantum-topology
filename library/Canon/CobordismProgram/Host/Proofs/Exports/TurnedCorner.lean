import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedCorner
import Canon.CobordismProgram.Host.Proofs.Exports.TurnedMap

/-!
# The corner of a pair of indices zero and one, turned round, in a host

The turning moves the intervals of the pair in the direction before the last, so that on all faces
of the corner over the cube they are those of turned corners. This gives a map of the corner into
the bordisms of index zero for every turning. This is shown here in the classes of a host, for
models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism CobordismLow

open CobordismLow.Local (Index part pairIndex pairCorner vertexMap)

open CobordismLow.Sites (pairGrid pairProfile)

open CobordismLow.Opens (fieldBord)

open scoped unitInterval

noncomputable section

open CobordismGeneral CobordismGeneral.Generation

namespace CobordismProgram.Host

variable [Host]

variable {P : Type} [TopologicalSpace P] (c : C(P, ℝ)) (hc : ∀ s, c s ∈ Icc (-1 : ℝ) 1)

variable (j : ℕ)

variable [T2Space P] {B : C(P, FramingSpace 1 (j + 2))} (hB : IsLevelFraming B)
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The corner turned round**, in the bordisms of index zero. -/
def turnedCornerMap :
    (part (cubeCorner j)).toDiagram ⋙ tensorRight S ⟶ (filtration (j + 1) 1).toDiagram :=
  turnedMap (D := prefixGrid (turnedGrid c hc) j) c (part (cubeCorner j)).ι
    (fun x ↦ isTurnedFace_cubeCorner c hc j x.1 x.2) Rd hB

end CobordismProgram.Host
