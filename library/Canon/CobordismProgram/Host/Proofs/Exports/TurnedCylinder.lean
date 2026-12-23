import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedCylinder
import Canon.CobordismProgram.Host.Proofs.Exports.TurnedCorner

/-!
# Turning the corner round along an interval of parameters, in a host

Over the product of the parameters with the interval the turning runs from one to minus one. Where
it is one the turned corner is the corner of the pair, member by member. This is shown here in the
classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat

open CobordismLow

open CobordismLow.Local (Index part pairIndex vertexMap)

open CobordismLow.Sites (pairGrid pairProfile)

noncomputable section

open CobordismGeneral CobordismGeneral.Generation

namespace CobordismProgram.Host

variable [Host]

variable {j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] [T2Space P] [T2Space Q]
  (c : C(P, ℝ)) (hc : ∀ s, c s ∈ Icc (-1 : ℝ) 1)

variable (P)

variable {P} (j) (B : C(P, FramingSpace 1 (j + 2))) (hB : IsLevelFraming B) {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P)

/-- **The corner turned round along the interval**, in the bordisms of index zero. -/
def turnedCylinder : ((part (cubeCorner j)).toDiagram ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶
    (filtration (j + 1) 1).toDiagram :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (tensorRightTensor S Δ[1]).inv ≫
    turnedCornerMap (turning P) (turning_mem P) j
      (B := cylinderFraming B) (fun p ↦ hB p.1) Rd.cylinder

/-- A simplex of the cylinder. -/
theorem turnedCylinder_app {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (y : ((((part (cubeCorner j)).toDiagram ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l) :
    ((((turnedCylinder j B hB Rd).app d).app l y).1 :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      ((isTurnedFace_cubeCorner (turning P) (turning_mem P) j y.1.1.1
          y.1.1.2).isBirthModel.isProfileModel_standardFrame (cylinderFraming B) le_rfl
          (by omega)).family (turnedLabel (cylinderFraming B) (turning P)).continuous.continuousOn
        ((Rd.read y.1.2).prodMk (edgeParam y.2)) (a := l.unop) :=
  rfl

end CobordismProgram.Host
