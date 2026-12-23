import Canon.CobordismGeneral.Values.Proofs.Instances.Reflection
import Canon.CobordismProgram.Host.Proofs.FrameChange.Members
import Canon.CobordismProgram.Host.Proofs.Models.PairClasses

/-!
# The top family at a reflected framing, in a host

The pair configurations are equivariant in the framing, with intervals and profile independent of
it. So in the top index the member of their old data at the framing with one vector reversed is the
standard one followed by the reflection of labelled bordisms. This is shown here in the classes of a
host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow

open CobordismGeneral.Generation (framingSimplices cubeRegion cubeOld cubeOld_le_long cubeLong_le
    pairFamilies pairFraming pairCubeGrid_eq isBirthModel_pairFamilies oldInclusion)

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j : ℕ}

omit [Host] in
/-- The reflected framing of the hyperplane is the coordinate framing of the space reflected. -/
theorem levelSimplices_reflectedFraming (i₀ : Fin (j + 1)) :
    (levelSimplices (j + 1) (j + 1)).app (op ⦋0⦌) (reflectedFraming i₀) =
      flippedFraming i₀.castSucc (j + 1).le_succ := by
  refine TopCat.toSSetObj₀Equiv.injective (Subtype.ext (funext fun i ↦ funext fun a ↦ ?_))
  rw [flippedFraming, Equiv.apply_symm_apply]
  change (Fin.snoc (Function.update (coordinateTuple le_rfl) i₀ (-coordinateTuple le_rfl i₀) i) 0 :
      Fin (j + 2) → ℝ) a =
    flipCoord i₀.castSucc (coordinateTuple (j + 1).le_succ i) a
  rw [flipCoord_apply]
  induction a using Fin.lastCases with
  | last => simp [coordinateTuple, Fin.ext_iff, (i.2).ne']
  | cast a =>
    rcases eq_or_ne i i₀ with rfl | h <;> rcases eq_or_ne a i with rfl | h' <;>
      simp_all [coordinateTuple, timeSign, Fin.ext_iff, Pi.single_apply]

/-- **The top family at a reflected framing of the hyperplane is the standard member reflected.** -/
theorem exists_reflection_of_pairFamilies
    (w : (Local.part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (j + 1) (j + 1)) ⟶
      (filtration (j + 1) (j + 1)).toDiagram)
    (hw : w ≫ (filtration (j + 1) (j + 1)).ι =
      levelOld j j ≫ oldInclusion j j ≫ pairFamilies j j (j + 1).le_succ) :
    ∃ (i₀ : Fin (j + 1)) (φ : (filtration (j + 1) (j + 1)).toDiagram ⟶
        (filtration (j + 1) (j + 1)).toDiagram),
      cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
          Local.insertParam _ (reflectedFraming i₀) ≫ w =
        (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
          Local.insertParam _ (coordinateFraming le_rfl) ≫ w) ≫ φ := by
  let r : Fin (j + 1 + 1) := (0 : Fin (j + 1)).castSucc
  have hr : r ≠ Fin.last (j + 1) := (Fin.castSucc_lt_last _).ne
  have hj : (r : ℕ) + 1 ≠ j + 1 + 1 := fun h ↦ hr (Fin.ext (Nat.succ.inj h))
  refine ⟨0, criticalReflection ((r : ℕ) + 1) r hj hr, ?_⟩
  have hle : cubeOld j ≤ cubeRegion j := (cubeOld_le_long j).trans (cubeLong_le j)
  have h := insertParam_profileMap_reflect (pairFraming j j) (Local.part (cubeOld j)).ι
    (fun x ↦ (isBirthModel_pairFamilies j j (l := _)
      ⟨x.1, hle x.2⟩).isProfileModel_standardFrame _ j.succ_pos (j + 1).le_succ)
    (Sites.singReading _) r
    (s := coordinateFraming (j + 1).le_succ) (s' := flippedFraming r (j + 1).le_succ) default
    (orthLast_flipFraming _ _)
    (fun i x ↦ (pairCubeGrid_eq _ _ j i x).1) (fun i x ↦ (pairCubeGrid_eq _ _ j i x).2)
    fun _ ↦ rfl
  rw [← levelSimplices_coordinateFraming le_rfl, ← levelSimplices_reflectedFraming,
    ← insertParam_levelOld j j, ← insertParam_levelOld j j, Category.assoc] at h
  have h' := insertParam_reflect_of_comp_ι r hj hr hw h
  exact (congrArg (cubeSide _ j ≫ ·) h').trans (Category.assoc _ _ _).symm

end CobordismProgram.Host
