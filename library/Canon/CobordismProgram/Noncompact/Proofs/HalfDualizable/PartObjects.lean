import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.AdjointReflect
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.AdjointReversed
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.Adjunctions
import Canon.CobordismProgram.Noncompact.Proofs.DualObjects.Part
import Canon.Lemmas.CobordismLow.DimensionOne.HoDiagram

/-!
# Half dualizable objects as objects of the part read backwards

Let `D` be the part on the dualizable objects of a target read backwards in the last direction.
The objects of `D` with a cap are sent onto the half dualizable objects of the target.

## Main results

* `CobordismProgram.Noncompact.isHalfDualizable_iff_isDualizable_and_hasCap`
* `CobordismProgram.Noncompact.π₀_mk_mem_image_iff_isHalfDualizable`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismGeneral.Values (revTarget revDirections revDirections_map_toZero
  isSymmetricMonoidalComplete_revTarget)
open CobordismLow CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismProgram.Noncompact

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- The target read backwards has the same dualizable objects. -/
theorem isDualizable_revTarget_iff
    (z : (((revTarget (1 : Fin 2)).obj C ⋙ truncation 1 1).obj (1 : ℕ)).Obj) :
    IsDualizable (Slices.isSymmetricMonoidalComplete_truncation
        (isSymmetricMonoidalComplete_revTarget 1 hC)).1 z ↔
      IsDualizable (isSymmetricMonoidal_truncationOne hC.1)
        (objMap ((truncRevIso C).hom.app (1 : ℕ)) z) := by
  refine ⟨isDualizable_objMap _ _ (truncRevIso C).hom, fun h ↦ ?_⟩
  have h' := isDualizable_objMap (isSymmetricMonoidal_truncationOne hC.1)
    (Slices.isSymmetricMonoidalComplete_truncation
      (isSymmetricMonoidalComplete_revTarget 1 hC)).1 (truncRevIso C).inv h
  exact h'

/-- An object gives one object of the truncation, read either way. -/
theorem truncObj_revTarget (x : (C.obj (1 : ℕ)).Obj) :
    truncObj (T := (revTarget (1 : Fin 2)).obj C) (m := (1 : ℕ)) x =
      toTruncObj (C.obj (1 : ℕ)) x :=
  congrArg (fun t ↦ ((C.obj (1 : ℕ)).map (Quiver.Hom.op t)).app (op ⦋0⦌) x)
    (revDirections_map_toZero (1 : Fin 2) truncIndex)

include hC in
/-- **Half dualizability is a dual and a cap in the target read backwards.** -/
theorem isHalfDualizable_iff_isDualizable_and_hasCap (x : (C.obj (1 : ℕ)).Obj) :
    IsHalfDualizable hC x ↔
      IsDualizable (isSymmetricMonoidal_truncationOne hC.1) (toTruncObj (C.obj (1 : ℕ)) x) ∧
        HasCap (isSymmetricMonoidalComplete_revTarget 1 hC)
          (hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)) :=
  isHalfDualizable_iff_hasCap hC (isRightAdjointHom_iff _) (adjHom_revTarget_iff hC _) x

/-- **The half dualizable objects are the images of the objects with a cap.** -/
theorem π₀_mk_mem_image_iff_isHalfDualizable
    {ι : D ⟶ (revTarget (1 : Fin 2)).obj C}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        ∀ v : zeroIndex 2 ⟶ K.unop, ((((revTarget (1 : Fin 2)).obj C).obj m).map v.op).app
          (op ⦋0⦌) z ∈ dualizableObjects (isSymmetricMonoidalComplete_revTarget 1 hC) m)
    (hD : IsSymmetricMonoidalComplete D) (hT' : HasDuals (D ⋙ truncation 1 1))
    {H : Set (SSet.π₀ (D.obj (1 : ℕ)).core)}
    (hH : ∀ o : (D.obj (1 : ℕ)).Obj, SSet.π₀.mk o ∈ H ↔ HasCap hD (hoCat.mk (truncObj o)))
    (x : (C.obj (1 : ℕ)).Obj) :
    SSet.π₀.mk x ∈ SSet.mapπ₀ (X := (D.obj (1 : ℕ)).core) (Y := (C.obj (1 : ℕ)).core)
        ((ι.app (1 : ℕ)).app (op (zeroIndex 2))) '' H ↔
      IsHalfDualizable hC x := by
  have hC' := isSymmetricMonoidalComplete_revTarget (1 : Fin 2) hC
  let i : (D.obj (1 : ℕ)).core ⟶ (C.obj (1 : ℕ)).core :=
    (ι.app (1 : ℕ)).app (op (zeroIndex 2))
  have htr : ∀ o : (D.obj (1 : ℕ)).Obj,
      objMap ((truncation 1 1).map (ι.app (1 : ℕ))) (truncObj o) =
        toTruncObj (C.obj (1 : ℕ)) (i.app (op ⦋0⦌) o) := fun o ↦
    (truncObj_natural (ι.app (1 : ℕ)) o).trans (truncObj_revTarget _)
  have key : ∀ o : (D.obj (1 : ℕ)).Obj,
      SSet.π₀.mk o ∈ H ↔ IsHalfDualizable hC (i.app (op ⦋0⦌) o) := by
    intro o
    have hd : IsDualizable (isSymmetricMonoidal_truncationOne hC.1)
        (toTruncObj (C.obj (1 : ℕ)) (i.app (op ⦋0⦌) o)) := by
      rw [← htr o]
      exact (isDualizable_revTarget_iff hC _).1 (isDualizable_objMap_of_part hC' hι _)
    refine ((hH o).trans (hasCap_map_iff_of_dualizableObjects hC' hD hι hT'
      (adjHom_of_map_dualizableObjects hC' hD hι) (hoCat.mk (truncObj o))).symm).trans
        (Iff.trans ?_ (isHalfDualizable_iff_isDualizable_and_hasCap hC _).symm)
    rw [hoCat.map_obj_mk, htr o]
    exact iff_and_self.2 fun _ ↦ hd
  have hK : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 _).2.1 _
  have hi : IsComponentInclusion i := (hι (1 : ℕ) _).1
  constructor
  · rintro ⟨c, hc, he⟩
    obtain ⟨o, rfl⟩ := SSet.π₀.mk_surjective c
    replace he : SSet.π₀.mk (i.app (op ⦋0⦌) o) = SSet.π₀.mk x := (SSet.mapπ₀_mk i o).symm.trans he
    obtain ⟨o', ho'⟩ := (hi.mem_range_of_π₀_eq he).1 ⟨o, rfl⟩
    have e : SSet.π₀.mk o' = SSet.π₀.mk o := injective_mapπ₀_of_componentInclusion hi
      ((SSet.mapπ₀_mk i o').trans ((congrArg SSet.π₀.mk ho').trans
        (he.symm.trans (SSet.mapπ₀_mk i o).symm)))
    rw [← ho']
    exact (key o').1 (e ▸ hc)
  · intro hx
    obtain ⟨o, ho⟩ : x ∈ Set.range (i.app (op ⦋0⦌)) :=
      (mem_range_objects_iff hC' (fun m K ↦ (hι m K).2) x).2 ((isDualizable_revTarget_iff hC _).2
        (Eq.mpr (congrArg (fun t ↦ IsDualizable _ t) (truncObj_revTarget x))
          ((isHalfDualizable_iff_isDualizable_and_hasCap hC x).1 hx).1))
    exact ⟨_, (key o).2 (ho ▸ hx), (SSet.mapπ₀_mk i o).trans (congrArg SSet.π₀.mk ho)⟩

end CobordismProgram.Noncompact
