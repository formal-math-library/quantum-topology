import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedMap
import Canon.CobordismProgram.Host.Proofs.Basic

/-!
# Maps into the minima given by turned corners, in a host

Faces of turned corners on the intervals of an index give a map of a diagram over it, with the
vector of the parameter as first row and a multiple of it as label. All its critical points are
minima, so it lies in the bordisms of index zero whatever the label. This is shown here in the
classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism CobordismLow

open CobordismLow.Opens (fieldBord)

noncomputable section

open CobordismGeneral

namespace CobordismProgram.Host

variable [Host]

open Generation

open CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] (B : C(P, FramingSpace 1 (j + 2)))
  (c : C(P, ℝ))

variable [T2Space P] {k : Fin (j + 2) → ℕ} {D : MovingGrid P k} {o : Option (Fin m)}

variable {k : Fin (j + 2) → SimplexCategory} {D : MovingGrid P fun r ↦ (k r).len}
  {X : Local.Diagram (j + 2)} (ρ : X ⟶ Local.corep (Local.Index.mk 1 k))
  (hρ : ∀ {d : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    IsTurnedFace (faceGrid (k := k) D ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)) c
      (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)))
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

variable {B} (hB : IsLevelFraming B)

/-- **The map of turned corners, into the bordisms of index zero.** -/
def turnedMap : X ⋙ tensorRight S ⟶ (filtration (j + 1) 1).toDiagram :=
  Local.Sub.lift
    (profileMap (turnedLabel B c) ρ
      (fun x ↦ (hρ x).isBirthModel.isProfileModel_standardFrame B le_rfl (by omega)) Rd)
    (filtration (j + 1) 1)
    fun y ↦ Host.profile _ hB (hB.isLevelLabel_framingLabel.of_smul c fun _ _ ↦ rfl) (Rd.read y.2)
      ((hρ y.1).hasCriticalPointsIn B c (Rd.read y.2))

end CobordismProgram.Host
