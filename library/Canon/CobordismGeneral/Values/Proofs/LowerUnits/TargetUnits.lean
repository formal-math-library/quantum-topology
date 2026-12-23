import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.CobordismGeneral.Values.Proofs.Forced.FirstBirths
import Canon.CobordismGeneral.Values.Proofs.Targets.Adjointable
import Canon.CobordismGeneral.Values.Proofs.Targets.Truncation

/-!
# The lower units in a target with adjoints

A member of a cancelling pair without critical points has, up to paths, boxes degenerate in the
second of its two directions.  Read in the first two of the last three directions with zero as the
last index, such a member and a mirrored one with the same corner give, under every map to the
model of a complete target with adjoints, a unit configuration.  With regular bordisms as the
diagram these are the two lower units of the exchange.

## Main definitions

* `CobordismGeneral.Values.degenerateBoxes Y`: the values degenerate in the second direction.

## Main results

* `CobordismGeneral.Values.isAdjointable_truncatedTwo`
* `CobordismGeneral.Values.π₀_mk_mem_unitConfigurations_of_degenerateBoxes`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- The values at zero of the second index, mapped to those which are degenerate there. -/
abbrev degenerateBoxes (Y : Local.Diagram 2) :
    Slices.forgetLast 1 ⋙ Slices.appendLast 1 ⋙ Y ⟶ Y :=
  Functor.whiskerRight (Slices.appendLastAdjunction 1).counit Y

/-- The values at zero of the second index do not change in the second direction. -/
theorem isConstantLast_forgetLast {m : ℕ} (W : Local.Diagram m) :
    IsConstantLast (Slices.forgetLast m ⋙ W) :=
  .of_forgetLast (𝟙 _) fun _ ↦ Canon.IsWeakEquivalence.of_isIso _

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **All morphisms are adjointable in the first two of the last three directions** of a target
with adjoints, the last index being zero. -/
theorem isAdjointable_truncatedTwo (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ)))
    (f : levelPoint (diagramCells (truncatedTwo j (Local.model C))) 1) :
    IsAdjointable (diagramCells (truncatedTwo j (Local.model C))) f := by
  have e : diagramCells (truncatedTwo j (Local.model C)) = NUpleSimplicialSpace.cells 1
      ((Functor.curry.obj (lastThree j ⋙ Local.model C)).obj (1 : ℕ)) :=
    (congrArg (fun D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 =>
        NUpleSimplicialSpace.cells 1 (D.obj (1 : ℕ)))
      (curry_appendLast (lastThree j ⋙ Local.model C))).trans
      (Slices.cells_truncation (by decide) _)
  revert f
  rw [e]
  exact isAdjointable_lastThree hC hA one_pos (by decide)

variable {W : Local.Diagram (j + 3)}
  {v : (Local.part Local.pairRegion).toDiagram ⟶ truncatedTwo j W}
  {v' : (Local.part mirrorRegion).toDiagram ⟶ truncatedTwo j W}

/-- **Members with degenerate boxes give units in the target.**  When a member and a mirrored one
have degenerate regular and long boxes, idle bottom and top and the same corner up to components,
the old data of the member become a unit configuration under every map to the model of a complete
target with adjoints. -/
theorem π₀_mk_mem_unitConfigurations_of_degenerateBoxes (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) (hv : IsBirthMember v (degenerateBoxes _))
    (hv' : IsMirroredMember v' (degenerateBoxes _))
    (e : SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ v')) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))) ≫ v)))
    (φ : W ⟶ Local.model C) :
    SSet.π₀.mk (oldPart ((mapSpace.precomp v (truncatedTwo j (Local.model C))).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (Slices.appendLast 2)
          (Functor.whiskerLeft (lastThree j) φ))))) ∈
      unitConfigurations (isSymmetricMonoidalComplete_truncatedTwo_model hC) :=
  ⟨_, rfl, isUnitConfiguration_of_mirrored
    (isInjectivelyFibrant_truncatedTwo
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)))
    (isSymmetricMonoidalComplete_truncatedTwo_model hC) (isAdjointable_truncatedTwo hC hA)
    (isConstantLast_forgetLast _) hv hv' e _⟩

end CobordismGeneral.Values

end
