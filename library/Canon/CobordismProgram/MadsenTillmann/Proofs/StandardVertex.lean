import Canon.CobordismProgram.MadsenTillmann.Proofs.BaseCase
import Canon.CobordismProgram.MadsenTillmann.Proofs.StandardModel

/-!
# The unit at a standard point in the family of the parts

The unit at a standard point is the image of the centre of the part over the point, with no
suspension, under the identification of the member of the family with the Γ-space of the part.

## Main results

* `CobordismProgram.MadsenTillmann.thomFamilyIso_app_eq_centreVertex`
* `CobordismProgram.MadsenTillmann.isGroupLocal_elementMap_centreVertex_of`
-/

open CategoryTheory Limits Simplicial Opposite CobordismLow CobordismProgram.Excision
  CobordismProgram.Stages CobordismProgram.Collapse
open CobordismLow.Slices (elementMap)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.MadsenTillmann

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}
  {x₀ : X} (hx : IsStandardAt θ x₀)

/-- The centre with no suspension goes to the unit at the standard point. -/
theorem thomFamilyIso_app_eq_centreVertex
    (g : loopStage ((smashFiniteSet (standardPart θ x₀)).obj (1 : ℕ)) 0)
    (hg : ∀ y, (g : GenLoop _ _ _) y = Quot.mk _ (centre hx, 1)) :
    ((thomFamilyIso θ d {x₀}).hom.app (objectIndex 0)).app (op ⦋0⦌)
      ((colimit.ι (loopSystem ((smashFiniteSet (standardPart θ x₀)).obj (1 : ℕ))) 0).app _
        (TopCat.toSSetObj₀Equiv.symm g)) = centreVertex hx := by
  refine Subtype.ext ((infiniteLoop_map_ι _ _).trans (congrArg _ ?_))
  refine ((loopStage _ 0).toSSetObjEquiv (op ⦋0⦌)).injective
    (ContinuousMap.ext fun s ↦ GenLoop.ext _ _ fun y ↦ ?_)
  refine (congrArg _ (hg y)).trans (congrArg (fun z ↦ Quot.mk _ (ThomSpace.mk θ z, 1)) ?_)
  refine Subtype.ext (Prod.ext rfl ?_)
  refine PiLp.ext fun i ↦ ?_
  exact ((congrArg (raisedVector 0 y) (show i = Fin.castAdd 0 ⟨i, i.2⟩ from rfl)).trans
    (raisedVector_castAdd 0 y _)).symm

/-- If the centre generates the Γ-space of the part over the point, the unit at the standard point
generates the member of the family. -/
theorem isGroupLocal_elementMap_centreVertex_of
    (g : loopStage ((smashFiniteSet (standardPart θ x₀)).obj (1 : ℕ)) 0)
    (hg : ∀ y, (g : GenLoop _ _ _) y = Quot.mk _ (centre hx, 1))
    (h : IsGroupLocal (elementMap (F := gammaDiagram (standardPart θ x₀)) (d := objectIndex 0)
      ((colimit.ι (loopSystem ((smashFiniteSet (standardPart θ x₀)).obj (1 : ℕ))) 0).app _
        (TopCat.toSSetObj₀Equiv.symm g)))) :
    IsGroupLocal (elementMap (centreVertex hx)) := by
  rw [← thomFamilyIso_app_eq_centreVertex hx g hg]
  exact (congrArg IsGroupLocal (CobordismGeneral.Slices.elementMap_comp _ _)).mp
    (h.comp (isGroupLocal_of_isLocal (Local.isLocal_of_isIso (thomFamilyIso θ d {x₀}).hom)))

end CobordismProgram.MadsenTillmann
