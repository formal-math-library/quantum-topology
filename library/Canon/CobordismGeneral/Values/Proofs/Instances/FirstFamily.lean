import Canon.CobordismGeneral.Generation.Proofs.Exports.MirroredPair
import Canon.CobordismGeneral.Generation.Proofs.Exports.ReversedClasses
import Canon.CobordismGeneral.Generation.Proofs.Models.PairClasses
import Canon.CobordismGeneral.Values.Proofs.Forced.PairMember
import Canon.CobordismGeneral.Values.Proofs.Instances.Forced

/-!
# The members of the first family

A configuration of a pair with the time before the last reversed is a member of a birth in the
bordisms read backwards, as reversing that time keeps the filtration.  With the configuration
itself it forces every theory to put a unit on the first family of old data.

## Main results

* `CobordismGeneral.Values.IsBirthMember.comp`: members go to members along maps of classes.
* `CobordismGeneral.Values.isBirthMember_reversed_pairFamilies`: **the reversed configurations.**
* `CobordismGeneral.Values.classesOver_unitClasses_eq_univ_pairOldMap`: the first family.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open CobordismGeneral.Generation (filtration monotone_filtration cubeRegion framingSimplices
  pairFamilies pairFamilies_mem_beforeBirths pairOldMap reversedCritical cubeOld_le_long
  cubeLong_le oppositeParam)
open CobordismGeneral.CriticalData (isSlopeFree_isInFiltration)

noncomputable section

namespace CobordismGeneral.Values

section

variable {R R' Y Y' : Local.Diagram 2} {v : (Local.part Local.pairRegion).toDiagram ⟶ Y}

/-- Idle edges stay idle along maps of diagrams. -/
theorem HasIdleEdge.comp {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌} {h} (hv : HasIdleEdge v α β h)
    (φ : Y ⟶ Y') : HasIdleEdge (v ≫ φ) α β h := by
  obtain ⟨x, hx⟩ := hv
  refine ⟨(φ.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) x, ?_⟩
  have e := congrArg (SSet.mapπ₀ (φ.app _)) hx
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e.trans (congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _) (op ⦋0⦌)) x))

/-- **Members go to members** along maps compatible with the smaller classes. -/
theorem IsBirthMember.comp {g : R ⟶ Y} (hv : IsBirthMember v g) {φ : Y ⟶ Y'} {r : R ⟶ R'}
    {g' : R' ⟶ Y'} (h : g ≫ φ = r ≫ g') : IsBirthMember (v ≫ φ) g' := by
  have box : ∀ {x : (Y.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌},
      (∃ z, SSet.π₀.mk x =
        SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z)) →
      ∃ z, SSet.π₀.mk ((φ.app _).app (op ⦋0⦌) x) =
        SSet.π₀.mk ((g'.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) :=
    fun ⟨z, hz⟩ ↦ by
      have e := congrArg (SSet.mapπ₀ (φ.app _)) hz
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
      exact ⟨_, e.trans (congrArg SSet.π₀.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h _) (op ⦋0⦌)) z))⟩
  exact ⟨box hv.left, box hv.right, box hv.long, hv.bottom.comp φ, hv.top.comp φ⟩

end

variable {j : ℕ}

/-- The configuration of index one at a parameter, among the bordisms of index at most one. -/
def firstMember (t : (framingSimplices 1 (j + 2)) _⦋0⦌) :
    (Local.part (cubeRegion j)).toDiagram ⟶ (filtration (j + 1) 2).toDiagram :=
  Local.Sub.lift (Local.insertParam _ t ≫ pairFamilies j 0 (Nat.le_add_left 1 (j + 1))) _
    fun {d l} z ↦ criticalSub_mono
      (fun J h ↦ (CriticalData.isInFiltration_succ J).2 h.isAllowed) _
      (pairFamilies_mem_beforeBirths j 0 (Nat.le_add_left 1 (j + 1))
        (((Local.insertParam (L := framingSimplices 1 (j + 2))
          (Local.part (cubeRegion j)).toDiagram t).app d).app l z))

/-- The configuration is its families. -/
theorem firstMember_ι (t : (framingSimplices 1 (j + 2)) _⦋0⦌) :
    firstMember t ≫ (filtration (j + 1) 2).ι =
      Local.insertParam _ t ≫ pairFamilies j 0 (Nat.le_add_left 1 (j + 1)) :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The configuration with the time before the last reversed, read backwards. -/
def firstReversed (t : (framingSimplices 1 (j + 2)) _⦋0⦌) :
    cubePart j Local.pairRegion ⟶
      revIndex (⟨j, by omega⟩ : Fin (j + 2)) ⋙ (filtration (j + 1) 2).toDiagram :=
  cubeAll Local.pairRegion j ≫ firstMember t ≫
    reversedCritical (by simp [Fin.ext_iff]) (isSlopeFree_isInFiltration 2)

/-- **The configurations with the time before the last reversed are members of births.** -/
theorem isBirthMember_reversed_pairFamilies (t : (framingSimplices 1 (j + 2)) _⦋0⦌) :
    IsBirthMember (toLastTwo j (firstReversed t)) (Functor.whiskerLeft (lastTwo j)
      (Functor.whiskerLeft (revIndex (⟨j, by omega⟩ : Fin (j + 2)))
        (Local.Sub.homOfLE (monotone_filtration (Nat.zero_le 2))))) :=
  (isBirthMember_pairFamilies (k := 0) le_rfl t (firstMember t) (firstMember_ι t)).comp
    (φ := Functor.whiskerLeft (lastTwo j) (reversedCritical (by simp [Fin.ext_iff])
      (isSlopeFree_isInFiltration 2)))
    (r := Functor.whiskerLeft (lastTwo j) (reversedCritical (by simp [Fin.ext_iff])
      (isSlopeFree_isInFiltration 0)))
    (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      Subtype.ext rfl))

/-- **The old data are those of the configuration.** -/
theorem old_firstMember (t : (framingSimplices 1 (j + 2)) _⦋0⦌) :
    Local.Sub.homOfLE (Local.part_mono ((cubeOld_le_long j).trans (cubeLong_le j))) ≫
        firstMember t =
      Local.insertParam _ t ≫ pairOldMap j 0 ≫
        Local.Sub.homOfLE (monotone_filtration (n := j + 1) (Nat.le_succ 1)) :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext
    rfl)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- **The first family is forced**: every theory has a unit on each of its old data. -/
theorem classesOver_unitClasses_eq_univ_pairOldMap (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) (t : (framingSimplices 1 (j + 2)) _⦋0⦌) :
    Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
      Local.insertParam _ t ≫ pairOldMap j 0 ≫
        Local.Sub.homOfLE (monotone_filtration (n := j + 1) (Nat.le_succ 1))) (unitClasses hC) =
      Set.univ :=
  classesOver_cubeSide_unitClasses_eq_univ_of_mirrored hC hA (firstMember t) (old_firstMember t)
    (firstReversed (oppositeParam t)) (isBirthMember_pairFamilies (k := 0) le_rfl t (firstMember t)
      (firstMember_ι t)) (isBirthMember_reversed_pairFamilies (oppositeParam t))
    (π₀_cornerShift_mirroredReading rfl (firstMember t) (firstMember_ι t)
      (firstMember (oppositeParam t) ≫
        reversedCritical (by simp [Fin.ext_iff]) (isSlopeFree_isInFiltration 2))
      (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)))

end CobordismGeneral.Values

end
