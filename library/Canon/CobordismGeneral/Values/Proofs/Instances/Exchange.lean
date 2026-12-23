import Canon.CobordismGeneral.Values.Proofs.Configuration.Classes
import Canon.CobordismGeneral.Values.Proofs.Instances.Steps

/-!
# The standard member of a later family carries a unit

In `j + 3` directions let old data with the boundary of the cube have regular boxes.  If for every
theory the corner, read in the edge of the last three directions, is in the component of a corner
with a unit, as it is when two members of an exchange lie over it, then every theory has a unit on
the cube times the old data.

## Main results

* `CobordismGeneral.Values.mk_mem_capClasses_of_isUnitCorner`
* `CobordismGeneral.Values.classesOver_cubeSide_unitClasses_eq_univ_of_exchange`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Generation (cubeOld cubeCorner cubeCorner_le_old)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- Units in corners do not depend on how the two directions are named. -/
theorem isUnitCorner_corner_of_eq {N : ℕ} {Z : Local.Diagram N}
    {F G : Local.Index 2 ⥤ Local.Index N} (e : F = G)
    {o : (mapSpace (Local.part Local.pairCorner).toDiagram (F ⋙ Z)) _⦋0⦌}
    {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj (F ⋙ Z))}
    {hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj (G ⋙ Z))}
    (h : IsUnitCorner ((eqToHom (congrArg (fun F : Local.Index 2 ⥤ Local.Index N =>
      mapSpace (Local.part Local.pairCorner).toDiagram (F ⋙ Z)) e)).app (op ⦋0⦌) o) hZ') :
    IsUnitCorner o hZ := by
  subst e
  exact h

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **A unit in the edge of the last three directions is a universal cap.** -/
theorem mk_mem_capClasses_of_isUnitCorner (hC : IsSymmetricMonoidalComplete C)
    (y : (mapSpace (cubePart (j + 1) Local.pairCorner) (Local.model C)) _⦋0⦌)
    (hy : IsUnitCorner ((readEdge j _ (Local.model C)).app (op ⦋0⦌) y)
      (isSymmetricMonoidalComplete_edge_model hC)) :
    SSet.π₀.mk y ∈ capClasses hC :=
  (mk_mem_capClasses_iff hC y).2 (isUnitCorner_corner_of_eq (fixIndex_comp_lastThree j).symm hy)

/-- **Old data whose corners are units in the last three directions carry units.** -/
theorem classesOver_cubeSide_unitClasses_eq_univ_of_exchange
    (hC : IsSymmetricMonoidalComplete C) {R Y : Local.Diagram (j + 3)} {g : R ⟶ Y}
    (hR : IsConstantLast R) (u : (Local.part (cubeOld (j + 1))).toDiagram ⟶ Y)
    (hregular : HasRegularBoxes
      (toLastTwo (j + 1) (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) (j + 1) ≫ u))
      (Functor.whiskerLeft (lastTwo (j + 1)) g))
    (hcorner : ∀ y : (mapSpace Y (Local.model C)) _⦋0⦌,
      ∃ y' : (mapSpace (cubePart (j + 1) Local.pairCorner) (Local.model C)) _⦋0⦌,
        IsUnitCorner ((readEdge j _ (Local.model C)).app (op ⦋0⦌) y')
            (isSymmetricMonoidalComplete_edge_model hC) ∧
          SSet.π₀.mk y' = SSet.π₀.mk ((mapSpace.precomp (cubeAll Local.pairCorner (j + 1) ≫
            Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old (j + 1))) ≫ u)
              (Local.model C)).app (op ⦋0⦌) y)) :
    Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) (j + 1) ≫ u)
      (unitClasses hC) = Set.univ := by
  refine classesOver_unitClasses_eq_univ_of_corner hC hR hregular
    (Set.eq_univ_of_forall fun c ↦ ?_)
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨y', hy', e⟩ := hcorner y
  refine (congrArg (fun f ↦ SSet.π₀.mk y ∈ Local.classesOver f (capClasses hC))
    ((Category.assoc _ _ u).symm.trans ((congrArg (· ≫ u)
      (cubePartMap_cubeSide_corner (j + 1))).trans (Category.assoc _ _ u)))).mpr ?_
  rw [Local.mk_mem_classesOver, ← e]
  exact mk_mem_capClasses_of_isUnitCorner hC y' hy'

end CobordismGeneral.Values
