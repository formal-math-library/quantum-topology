import Canon.CobordismGeneral.Values.Proofs.Instances.Steps
import Canon.CobordismProgram.Host.Proofs.Classes.RegularConstant

/-!
# The chosen components on the steps of the filtration, in a host

In `j + 2` directions let a step of the filtration be given by a family, over framings, of old data
of a pair with the boundary of the cube, the chosen components being those with a unit on the cube
times the old data. If the first family has regular boxes its chosen components are those with a
universal cap on the corner of the standard member, and every map has them on all members of a
family as soon as it has them on the standard member, up to one symmetry in the top index. This is
shown here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow

open CobordismLow.DimensionTwo.DualPart

open Canon (mapSpace)

open CobordismGeneral.Generation (framingSimplices cubeFaces cubeWith cubeFaces_le_cubeWith cubeOld
    cubeCorner cubeCorner_le_old)

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host] [IsConstantHost]

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- **The chosen components of the first family are those of the caps.** -/
theorem classesOver_boundaryUnitClasses_eq_caps (hj : 0 < j) (hC : IsSymmetricMonoidalComplete C)
    (w : (Local.part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices 1 (j + 1)) ⟶
      (filtration (j + 1) 1).toDiagram)
    (hregular : ∀ t, HasRegularBoxes
      (toLastTwo j (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
        Local.insertParam _ t ≫ w))
      (Functor.whiskerLeft (lastTwo j) (Local.Sub.homOfLE (monotone_filtration (Nat.zero_le 1))))) :
    Local.classesOver w (Local.pointClasses (boundaryUnitClasses hC) (framingSimplices 1 (j + 1))) =
      Local.classesOver (Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old j)) ≫
          Local.insertParam _ (coordinateFraming (Nat.le_add_left 1 j)) ≫ w)
        (Local.classesOver (cubeAll Local.pairCorner j) (capClasses hC)) :=
  classesOver_units_eq_caps hC (cubePartMap_cubeSide_corner j)
    (isConstantLast_filtration_zero (j + 1)) hregular
    (fun s t ↦ (π₀_mk_framing_of_lt (Nat.succ_lt_succ hj) s).symm.trans
      (π₀_mk_framing_of_lt (Nat.succ_lt_succ hj) t)) _

omit [IsConstantHost] in
/-- **Units on the first family after the births of index one**, from its standard member. -/
theorem mk_mem_classesOver_boundaryUnitClasses_minimum (hj : 0 < j) (hC :
    IsSymmetricMonoidalComplete C)
    (w : (Local.part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices 1 (j + 1)) ⟶
      (filtration (j + 1) 1).toDiagram)
    (hforced : Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
      Local.insertParam _ (coordinateFraming (Nat.le_add_left 1 j)) ≫ w ≫
        Local.Sub.homOfLE (monotone_filtration (Nat.le_succ 1))) (unitClasses hC) = Set.univ)
    (z : (mapSpace (filtration (j + 1) 2).toDiagram (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk z ∈ Local.classesOver (w ≫ Local.Sub.homOfLE (monotone_filtration (Nat.le_succ 1)))
      (Local.pointClasses (boundaryUnitClasses hC) (framingSimplices 1 (j + 1))) :=
  mk_mem_classesOver_sideUnitClasses_of_lt hC (Nat.succ_lt_succ hj) _ hforced z

omit [IsConstantHost] in
/-- **Units on the later families**, from their standard members and, in the top index, a symmetry
exchanging the orientations. -/
theorem mk_mem_classesOver_boundaryUnitClasses_of_standardMembers
    (hC : IsSymmetricMonoidalComplete C)
    (w : ∀ k, (Local.part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 1)) ⟶
      (filtration (j + 1) (k + 1)).toDiagram)
    (hexchange : ∀ k, 1 ≤ k → ∀ hk : k + 1 ≤ j + 1, Local.classesOver
      (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
        Local.insertParam _ (coordinateFraming hk) ≫ w k) (unitClasses hC) = Set.univ)
    (hreflection : ∃ (i₀ : Fin (j + 1)) (φ : (filtration (j + 1) (j + 1)).toDiagram ⟶
        (filtration (j + 1) (j + 1)).toDiagram),
      cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
          Local.insertParam _ (reflectedFraming i₀) ≫ w j =
        (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
          Local.insertParam _ (coordinateFraming le_rfl) ≫ w j) ≫ φ)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ j)
    (z : (mapSpace (filtration (j + 1) (k + 1)).toDiagram (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk z ∈ Local.classesOver (w k)
      (Local.pointClasses (boundaryUnitClasses hC) (framingSimplices (k + 1) (j + 1))) := by
  rcases hkn.lt_or_eq with h | rfl
  · exact mk_mem_classesOver_sideUnitClasses_of_lt hC (Nat.succ_lt_succ h) _
      (hexchange k hk (Nat.succ_le_succ hkn)) z
  · obtain ⟨i₀, φ, hφ⟩ := hreflection
    exact mk_mem_classesOver_sideUnitClasses_of_reflection hC i₀ _ φ hφ
      (hexchange _ hk le_rfl) z

end CobordismProgram.Host
