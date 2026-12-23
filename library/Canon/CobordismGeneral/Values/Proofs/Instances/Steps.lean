import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubeCorner
import Canon.CobordismGeneral.Values.Proofs.Classes.FirstFamily
import Canon.CobordismGeneral.Values.Proofs.Classes.RegularConstant
import Canon.CobordismGeneral.Values.Proofs.Configuration.Boundary
import Canon.CobordismGeneral.Values.Proofs.Instances.Families

/-!
# The chosen components on the steps of the filtration

In `j + 2` directions let a step of the filtration be given by a family, over framings, of old data
of a pair with the boundary of the cube, the chosen components being those with a unit on the cube
times the old data. If the first family has regular boxes its chosen components are those with a
universal cap on the corner of the standard member, and every map has them on all members of a
family as soon as it has them on the standard member, up to one symmetry in the top index.

## Main results

* `CobordismGeneral.Values.cubePartMap_cubeSide_corner`: the corner in the old data.
* `CobordismGeneral.Values.classesOver_boundaryUnitClasses_eq_caps`: the first family.
* `CobordismGeneral.Values.mk_mem_classesOver_boundaryUnitClasses_minimum`: units on the first
  family after the births of index one.
* `CobordismGeneral.Values.mk_mem_classesOver_boundaryUnitClasses_of_standardMembers`: units on
  the later families.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open CobordismGeneral.Generation (filtration monotone_filtration framingSimplices cubeFaces
  cubeWith cubeFaces_le_cubeWith cubeOld cubeCorner cubeCorner_le_old)

noncomputable section

namespace CobordismGeneral.Values

/-- Among the relative faces, the cube times a part of `s'` consists of faces over that part. -/
theorem cubePartMap_cubeSide {t s s' : LowerSet (Local.Face 1 Local.pairIndex)} (h : s ≤ s')
    (hst : s' ≤ t) (j : ℕ) (hle : cubeFaces j s ≤ cubeWith j t s') :
    cubePartMap j h ≫ cubeSide hst j = cubeAll s j ≫ Local.Sub.homOfLE (Local.part_mono hle) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (extrude (.mk 1) (j + 2)).map (cubePartMap j h) ≫
        (extrude (.mk 1) (j + 2)).map (cubeSide hst j) ≫ edgeSideWith j t s' =
      ((extrude (.mk 1) (j + 2)).map (cubeAll s j) ≫ consPart j s) ≫ _
    rw [← Functor.map_comp_assoc, ih fun _ hG ↦ ⟨(h.trans hst) hG, Or.inl (h hG)⟩,
      Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((cancel_mono (Local.part (cubeWith (j + 1) t s')).ι).1 rfl)

/-- The corner in the old data of a pair with the boundary of the cube. -/
theorem cubePartMap_cubeSide_corner (j : ℕ) :
    cubePartMap j Local.pairCorner_le_old ≫
        cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j =
      cubeAll Local.pairCorner j ≫ Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old j)) :=
  cubePartMap_cubeSide _ _ j (cubeCorner_le_old j)

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- **The chosen components of the first family are those of the caps.** -/
theorem classesOver_boundaryUnitClasses_eq_caps (hC : IsSymmetricMonoidalComplete C)
    (w : (Local.part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices 1 (j + 2)) ⟶
      (filtration (j + 1) 1).toDiagram)
    (hregular : ∀ t, HasRegularBoxes
      (toLastTwo j (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
        Local.insertParam _ t ≫ w))
      (Functor.whiskerLeft (lastTwo j) (Local.Sub.homOfLE (monotone_filtration (Nat.zero_le 1))))) :
    Local.classesOver w (Local.pointClasses (boundaryUnitClasses hC) (framingSimplices 1 (j + 2))) =
      Local.classesOver (Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old j)) ≫
          Local.insertParam _ (coordinateFraming (Nat.le_add_left 1 (j + 1))) ≫ w)
        (Local.classesOver (cubeAll Local.pairCorner j) (capClasses hC)) :=
  classesOver_units_eq_caps hC (cubePartMap_cubeSide_corner j)
    (isConstantLast_filtration_zero (j + 1)) hregular
    (fun s t ↦ (π₀_mk_framing_of_lt (Nat.lt_add_left _ Nat.one_lt_two) s).symm.trans
      (π₀_mk_framing_of_lt (Nat.lt_add_left _ Nat.one_lt_two) t)) _

/-- **Units on the first family after the births of index one**, from its standard member. -/
theorem mk_mem_classesOver_boundaryUnitClasses_minimum (hC : IsSymmetricMonoidalComplete C)
    (w : (Local.part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices 1 (j + 2)) ⟶
      (filtration (j + 1) 1).toDiagram)
    (hforced : Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
      Local.insertParam _ (coordinateFraming (Nat.le_add_left 1 (j + 1))) ≫ w ≫
        Local.Sub.homOfLE (monotone_filtration (Nat.le_succ 1))) (unitClasses hC) = Set.univ)
    (z : (mapSpace (filtration (j + 1) 2).toDiagram (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk z ∈ Local.classesOver (w ≫ Local.Sub.homOfLE (monotone_filtration (Nat.le_succ 1)))
      (Local.pointClasses (boundaryUnitClasses hC) (framingSimplices 1 (j + 2))) :=
  mk_mem_classesOver_sideUnitClasses_of_lt hC (Nat.lt_add_left _ Nat.one_lt_two) _ hforced z

/-- **Units on the later families**, from their standard members and, in the top index, a symmetry
exchanging the orientations. -/
theorem mk_mem_classesOver_boundaryUnitClasses_of_standardMembers
    (hC : IsSymmetricMonoidalComplete C)
    (w : ∀ k, (Local.part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 2)) ⟶
      (filtration (j + 1) (k + 1)).toDiagram)
    (hexchange : ∀ k, 1 ≤ k → ∀ hk : k + 1 ≤ j + 2, Local.classesOver
      (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
        Local.insertParam _ (coordinateFraming hk) ≫ w k) (unitClasses hC) = Set.univ)
    (hreflection : ∃ (i₀ : Fin (j + 2)) (φ : (filtration (j + 1) (j + 2)).toDiagram ⟶
        (filtration (j + 1) (j + 2)).toDiagram),
      cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
          Local.insertParam _ (reflectedFraming i₀) ≫ w (j + 1) =
        (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
          Local.insertParam _ (coordinateFraming le_rfl) ≫ w (j + 1)) ≫ φ)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ j + 1)
    (z : (mapSpace (filtration (j + 1) (k + 1)).toDiagram (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk z ∈ Local.classesOver (w k)
      (Local.pointClasses (boundaryUnitClasses hC) (framingSimplices (k + 1) (j + 2))) := by
  rcases hkn.lt_or_eq with h | rfl
  · exact mk_mem_classesOver_sideUnitClasses_of_lt hC (Nat.succ_lt_succ h) _
      (hexchange k hk (Nat.succ_le_succ hkn)) z
  · obtain ⟨i₀, φ, hφ⟩ := hreflection
    exact mk_mem_classesOver_sideUnitClasses_of_reflection hC i₀ _ φ hφ
      (hexchange _ hk le_rfl) z

end CobordismGeneral.Values
