import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeStandard
import Canon.CobordismProgram.Host.Proofs.Instances.Steps
import Canon.CobordismProgram.Host.Proofs.Classes.PairBoxes
import Canon.CobordismProgram.Host.Proofs.StepPath.PairCorner

/-!
# The standard member of a later family, by a corner joined to it, in a host

In `j + 3` directions the standard member of the old data of the step of index `k + 1` has regular
boxes. So every theory has a unit on it as soon as some map out of the cube times the corner, joined
to its corner among the bordisms, has a unit in the edge of the last three directions under every
theory. This is shown here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow

open CobordismLow.DimensionTwo.DualPart

open CobordismGeneral.Generation (cubeCorner cubeCorner_le_old)

open Canon (mapSpace)

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host] [IsConstantHost]

variable {j k : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **Units on the standard member of a later family**, from a corner joined to its corner. -/
theorem classesOver_pairOldMap_eq_univ_of_corner (hC : IsSymmetricMonoidalComplete C)
    (hk : k + 1 ≤ j + 2)
    (e : (Local.part (cubeCorner (j + 1))).toDiagram ⟶ (filtration (j + 2) (k + 1)).toDiagram)
    (he : SSet.π₀.mk (mapSpace.ofHom e) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old (j + 1))) ≫
        Local.insertParam _ (coordinateFraming hk) ≫ pairOldMap (j + 1) k)))
    (hunit : ∀ f : (filtration (j + 2) (k + 1)).toDiagram ⟶ Local.model C, IsUnitCorner
      ((mapSpace.precomp (toEdge j (cubeAll Local.pairCorner (j + 1) ≫ e)) _).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f))))
      (isSymmetricMonoidalComplete_edge_model hC)) :
    Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) (j + 1) ≫
      Local.insertParam _ (coordinateFraming hk) ≫ pairOldMap (j + 1) k) (unitClasses hC) =
        Set.univ :=
  classesOver_cubeSide_unitClasses_eq_univ_of_joined hC (isConstantLast_filtration_zero (j + 2)) _
    (hasRegularBoxes_pairOldMap (j + 1) k _) _ (π₀_mk_toEdge_congr _ he) hunit

/-- **Units on the standard member of a later family**, from the box of the exchange at minus
one. -/
theorem classesOver_pairOldMap_eq_univ_of_exchangeCorner (hC : IsSymmetricMonoidalComplete C)
    {c : ℕ} (hk : c + 2 ≤ j + 2) (hc : c ≤ j + 1)
    (hunit : ∀ f : (filtration (j + 2) (c + 2)).toDiagram ⟶ Local.model C, IsUnitCorner
      ((mapSpace.precomp (toEdge j (cubeAll Local.pairCorner (j + 1) ≫ exchangeCorner hk hc))
        _).app (op ⦋0⦌) (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f))))
      (isSymmetricMonoidalComplete_edge_model hC)) :
    Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) (j + 1) ≫
      Local.insertParam _ (coordinateFraming (show c + 1 + 1 ≤ j + 2 by omega)) ≫
        pairOldMap (j + 1) (c + 1)) (unitClasses hC) = Set.univ :=
  classesOver_pairOldMap_eq_univ_of_corner hC (k := c + 1) _ _
    (π₀_mk_exchangeCorner_eq_pairOldMap hk hc) hunit

/-- **Units on the standard members of all later families**, from the boxes of the exchanges. -/
theorem classesOver_pairOldMap_eq_univ_of_exchangeCorners (hC : IsSymmetricMonoidalComplete C)
    (hunit : ∀ c, ∀ (hk : c + 2 ≤ j + 2) (hc : c ≤ j + 1)
      (f : (filtration (j + 2) (c + 2)).toDiagram ⟶ Local.model C), IsUnitCorner
      ((mapSpace.precomp (toEdge j (cubeAll Local.pairCorner (j + 1) ≫ exchangeCorner hk hc))
        _).app (op ⦋0⦌) (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f))))
      (isSymmetricMonoidalComplete_edge_model hC))
    (k : ℕ) (hk₁ : 1 ≤ k) (hk : k + 1 ≤ j + 2) :
    Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) (j + 1) ≫
      Local.insertParam _ (coordinateFraming hk) ≫ pairOldMap (j + 1) k) (unitClasses hC) =
        Set.univ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hk₁
  exact classesOver_pairOldMap_eq_univ_of_exchangeCorner hC _ (by omega)
    (hunit c (show c + 2 ≤ j + 2 by omega) (by omega))

end CobordismProgram.Host
