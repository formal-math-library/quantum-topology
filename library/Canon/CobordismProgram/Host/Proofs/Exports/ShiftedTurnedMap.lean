import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedTurnedMap
import Canon.CobordismProgram.Host.Proofs.Exports.TurnedCorner
import Canon.CobordismProgram.Host.Proofs.LevelLabels

/-!
# The turned corner of a shifted birth as a map, in a host

On the faces of the corner over the cube the turned profiles, with the square of the time before,
have the minimum as their only critical point, of index the number `c` of the negative vectors
whatever the next label is. So they give a map of the corner into the bordisms of index at most `c`.
This is shown here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat

open CobordismLow

open CobordismLow.Local (Index part)

open CobordismLow.Opens (fieldBord)

noncomputable section

open CobordismGeneral CobordismGeneral.Generation

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {P : Type} [TopologicalSpace P] (f : C(P, ℝ))
  (hf : ∀ s, f s ∈ Icc (-1 : ℝ) 1) (hc : c ≤ j + 1)
  (B : C(P, FramingSpace (c + 2) (j + 3))) (w : C(P, Coord 2))

variable [T2Space P] (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0)
  (hBl : IsLevelFraming B)

variable {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The turned corner as a map**, into the bordisms of index at most `c`. -/
def shiftedTurnedMap :
    (part (cubeCorner (j + 1))).toDiagram ⋙ tensorRight S ⟶
      (filtration (j + 2) (c + 1)).toDiagram :=
  Local.Sub.lift
    (profileMap (saddleLabel B w) (part (cubeCorner (j + 1))).ι
      (fun x ↦ isProfileModel_shiftedTurned f hf hc B x.1 x.2) Rd)
    (filtration (j + 2) (c + 1))
    fun y ↦ Host.profile _ hBl (hBl.isLevelLabel_saddleLabel w) (Rd.read y.2)
      (hasCriticalPointsIn_shiftedTurned f hf hc B w hB y.1.1 y.1.2 (Rd.read y.2))

end CobordismProgram.Host
