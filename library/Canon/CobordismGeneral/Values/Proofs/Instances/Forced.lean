import Canon.CobordismGeneral.Values.Proofs.Classes.RegularConstant
import Canon.CobordismGeneral.Values.Proofs.Configuration.Boundary
import Canon.CobordismGeneral.Values.Proofs.Forced.FirstBirths
import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredMember

/-!
# The standard member of the first family carries a unit

Let old data with the boundary of the cube be those of a configuration whose regular boxes and long
box are without critical points up to components and whose bottom and top are idle, and let a
configuration read backwards in the first of the last two directions, of the same kind, have the
same corner up to components. Then every theory has a unit on the cube times the old data.

## Main results

* `CobordismGeneral.Values.classesOver_cubeSide_unitClasses_eq_univ_of_mirrored`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open Canon (mapSpace)
open CobordismGeneral.Generation (filtration monotone_filtration cubeRegion cubeOld
  cubeOld_le_long cubeLong_le)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- **Two configurations with one corner force a unit on the cube times the old data.** -/
theorem classesOver_cubeSide_unitClasses_eq_univ_of_mirrored (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) {m : ℕ}
    {u : (Local.part (cubeOld j)).toDiagram ⟶ (filtration (j + 1) m).toDiagram}
    (v : (Local.part (cubeRegion j)).toDiagram ⟶ (filtration (j + 1) m).toDiagram)
    (hold : Local.Sub.homOfLE (Local.part_mono ((cubeOld_le_long j).trans (cubeLong_le j))) ≫ v = u)
    (v' : cubePart j Local.pairRegion ⟶
      revIndex (⟨j, by omega⟩ : Fin (j + 2)) ⋙ (filtration (j + 1) m).toDiagram)
    (hv : IsBirthMember (toLastTwo j (cubeAll Local.pairRegion j ≫ v))
      (Functor.whiskerLeft (lastTwo j) (Local.Sub.homOfLE (monotone_filtration (Nat.zero_le m)))))
    (hv' : IsBirthMember (toLastTwo j v') (Functor.whiskerLeft (lastTwo j)
      (Functor.whiskerLeft (revIndex (⟨j, by omega⟩ : Fin (j + 2)))
        (Local.Sub.homOfLE (monotone_filtration (Nat.zero_le m))))))
    (e : SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ mirroredReading v')) =
      SSet.π₀.mk (mapSpace.ofHom (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))) ≫
          toLastTwo j (cubeAll Local.pairRegion j ≫ v)))) :
    Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫ u)
      (unitClasses hC) = Set.univ := by
  subst hold
  refine Set.eq_univ_of_forall fun c ↦ ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  have h : cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
      Local.Sub.homOfLE (Local.part_mono ((cubeOld_le_long j).trans (cubeLong_le j))) =
        cubePartMap j (Local.pairOld_le.trans Local.pairCell_le) ≫ cubeAll Local.pairRegion j :=
    cubeSide_cubeAll _ j
  exact (congrArg (fun f ↦ SSet.π₀.mk y ∈ Local.classesOver f (unitClasses hC))
    (((Category.assoc _ _ v).symm.trans (congrArg (· ≫ v) h)).trans (Category.assoc _ _ v))).mpr
    (mk_mem_classesOver_unitClasses_of_mirrored hC hA (isConstantLast_filtration_zero (j + 1))
      hv (isMirroredMember_mirroredReading hv') e y)

end CobordismGeneral.Values
