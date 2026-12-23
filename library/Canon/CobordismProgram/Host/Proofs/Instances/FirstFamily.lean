import Canon.CobordismGeneral.Values.Proofs.Instances.FirstFamily
import Canon.CobordismProgram.Host.Proofs.Exports.ReversedClasses
import Canon.CobordismProgram.Host.Proofs.Forced.PairMember
import Canon.CobordismProgram.Host.Proofs.Exports.MirroredPair
import Canon.CobordismProgram.Host.Proofs.Instances.Forced

/-!
# The members of the first family, in a host

A configuration of a pair with the time before the last reversed is a member of a birth in the
bordisms read backwards, as reversing that time keeps the filtration. With the configuration itself
it forces every theory to put a unit on the first family of old data. This is shown here in the
classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

open CobordismLow

open CobordismLow.DimensionTwo.DualPart

open Canon (mapSpace)

open CobordismGeneral.Generation (cubeRegion framingSimplices pairFamilies
    pairFamilies_mem_beforeBirths reversedCritical cubeOld_le_long cubeLong_le oppositeParam)

open CobordismGeneral.CriticalData (isSlopeFree_isInFiltration)

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j : ℕ}

omit [Host] in
/-- The opposite parameter of the hyperplane is the opposite one of the space. -/
theorem levelSimplices_oppositeParam (t : (framingSimplices 1 (j + 1)) _⦋0⦌) :
    (levelSimplices 1 (j + 1)).app (op ⦋0⦌) (oppositeParam t) =
      oppositeParam ((levelSimplices 1 (j + 1)).app _ t) := by
  refine TopCat.toSSetObj₀Equiv.injective (Subtype.ext (funext fun i ↦ ?_))
  change Fin.snoc (-(TopCat.toSSetObj₀Equiv t).1 i) 0 =
    -(Fin.snoc ((TopCat.toSSetObj₀Equiv t).1 i) 0 : Fin (j + 2) → ℝ)
  funext a
  induction a using Fin.lastCases <;> simp

/-- The configuration of index one at a parameter, among the bordisms of index at most one. -/
def firstMember (t : (framingSimplices 1 (j + 1)) _⦋0⦌) :
    (Local.part (cubeRegion j)).toDiagram ⟶ (filtration (j + 1) 2).toDiagram :=
  Local.Sub.lift (Local.insertParam _ ((levelSimplices 1 (j + 1)).app _ t) ≫
      pairFamilies j 0 (Nat.le_add_left 1 (j + 1))) _
    fun {d l} z ↦ pairFamilies_mem j 0 (Nat.le_add_left 1 (j + 1))
      (((Local.insertParam (L := framingSimplices 1 (j + 2))
          (Local.part (cubeRegion j)).toDiagram ((levelSimplices 1 (j + 1)).app _ t)).app d).app l
              z)
      (fun _ i ↦ appendZero_apply_last _ i)
      (criticalSub_mono (fun J h ↦ (CriticalData.isInFiltration_succ J).2 h.isAllowed) _
        (pairFamilies_mem_beforeBirths j 0 (Nat.le_add_left 1 (j + 1))
          (((Local.insertParam (L := framingSimplices 1 (j + 2))
            (Local.part (cubeRegion j)).toDiagram ((levelSimplices 1 (j + 1)).app _ t)).app d).app l
              z)))

/-- The configuration is its families. -/
theorem firstMember_ι (t : (framingSimplices 1 (j + 1)) _⦋0⦌) :
    firstMember t ≫ (filtration (j + 1) 2).ι =
      Local.insertParam _ ((levelSimplices 1 (j + 1)).app _ t) ≫
        pairFamilies j 0 (Nat.le_add_left 1 (j + 1)) :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The configuration with the time before the last reversed, read backwards. -/
def firstReversed (t : (framingSimplices 1 (j + 1)) _⦋0⦌) :
    cubePart j Local.pairRegion ⟶
      revIndex (⟨j, by omega⟩ : Fin (j + 2)) ⋙ (filtration (j + 1) 2).toDiagram :=
  cubeAll Local.pairRegion j ≫ firstMember t ≫
    reversedCritical (n := j + 1) (i := ⟨j, by omega⟩) (by simp [Fin.ext_iff]) (Q := 2)

/-- **The configurations with the time before the last reversed are members of births.** -/
theorem isBirthMember_reversed_pairFamilies (t : (framingSimplices 1 (j + 1)) _⦋0⦌) :
    IsBirthMember (toLastTwo j (firstReversed t)) (Functor.whiskerLeft (lastTwo j)
      (Functor.whiskerLeft (revIndex (⟨j, by omega⟩ : Fin (j + 2)))
        (Local.Sub.homOfLE (monotone_filtration (Nat.zero_le 2))))) :=
  (isBirthMember_pairFamilies (k := 0) le_rfl t (firstMember t) (firstMember_ι t)).comp
    (φ := Functor.whiskerLeft (lastTwo j) (reversedCritical (n := j + 1) (i := ⟨j, by omega⟩) (by
        simp [Fin.ext_iff]) (Q := 2)))
    (r := Functor.whiskerLeft (lastTwo j) (reversedCritical (n := j + 1) (i := ⟨j, by omega⟩) (by
        simp [Fin.ext_iff]) (Q := 0)))
    (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      Subtype.ext rfl))

/-- **The old data are those of the configuration.** -/
theorem old_firstMember (t : (framingSimplices 1 (j + 1)) _⦋0⦌) :
    Local.Sub.homOfLE (Local.part_mono ((cubeOld_le_long j).trans (cubeLong_le j))) ≫
        firstMember t =
      Local.insertParam _ t ≫ pairOldMap j 0 ≫
        Local.Sub.homOfLE (monotone_filtration (n := j + 1) (Nat.le_succ 1)) :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext
    rfl)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- **The first family is forced**: every theory has a unit on each of its old data. -/
theorem classesOver_unitClasses_eq_univ_pairOldMap [IsConstantHost] (hC :
    IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) (t : (framingSimplices 1 (j + 1)) _⦋0⦌) :
    Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
      Local.insertParam _ t ≫ pairOldMap j 0 ≫
        Local.Sub.homOfLE (monotone_filtration (n := j + 1) (Nat.le_succ 1))) (unitClasses hC) =
      Set.univ :=
  classesOver_cubeSide_unitClasses_eq_univ_of_mirrored hC hA (firstMember t) (old_firstMember t)
    (firstReversed (oppositeParam t)) (isBirthMember_pairFamilies (k := 0) le_rfl t (firstMember t)
      (firstMember_ι t)) (isBirthMember_reversed_pairFamilies (oppositeParam t))
    (π₀_cornerShift_mirroredReading (levelSimplices_oppositeParam t) (firstMember t) (firstMember_ι
        t)
      (firstMember (oppositeParam t) ≫
        reversedCritical (n := j + 1) (i := ⟨j, by omega⟩) (by simp [Fin.ext_iff]) (Q := 2))
      (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)))

end CobordismProgram.Host

end
