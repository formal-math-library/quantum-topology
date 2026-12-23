import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Multiplicative
import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# The boxes over a family that go to one open

Let `f` be a morphism of a family of opens `x` to one open `W` such that the members of `x` sent to
`W` cover it.  The families of boxes over `x` map to the disjoint boxes inside `W`, by forgetting
the boxes that do not go to `W`.  This functor has a left adjoint: a box inside `W` lies in exactly
one of the members sent to `W`.

## Main definitions and results

* `FactorizationHomology.ActiveBoxes.sentBoxes`
* `FactorizationHomology.ActiveBoxes.isRightAdjoint_sentBoxes`
-/

universe u

open CategoryTheory TopologicalSpace Limits

noncomputable section

namespace FactorizationHomology.ActiveBoxes

variable {n : ℕ} {L : Set (RnBox n)} {x : OpenFam (ULift.{u} (Fin n → ℝ))}

/-- The boxes of the least choice are boxes of the family. -/
def fromLeast (d : CostructuredArrow (BoxTuple.toOpens.{u} L) x) :
    (toComma L x).obj (least d) ⟶ d :=
  CostructuredArrow.homMk (ObjectProperty.homMk (⟨fun a =>
      some (sentEquiv d _ ((place (least d)).symm a).2).1, fun a i h => by
        obtain rfl := Option.some_injective _ h
        exact le_rfl,
      fun a a' i h h' hne => by
        obtain ⟨⟨b, j⟩, rfl⟩ := (place (least d)).surjective a
        obtain ⟨⟨b', j'⟩, rfl⟩ := (place (least d)).surjective a'
        beta_reduce at h h'
        rw [Equiv.symm_apply_apply] at h h'
        have e := (Option.some_injective _ h).trans (Option.some_injective _ h').symm
        obtain rfl : b = b' := Option.some_injective _ ((sentEquiv d b j).2.symm.trans
          ((congrArg d.hom.1 e).trans (sentEquiv d b' j').2))
        exact absurd (congrArg (fun j => place (least d) ⟨b, j⟩)
          ((sentEquiv d b).injective (Subtype.ext e))) hne⟩ : tuple (least d) ⟶ d.left.obj))
    (Subtype.ext (funext fun a => (sentEquiv d _ ((place (least d)).symm a).2).2))

/-- There is at most one morphism from the boxes of a choice over the family of opens. -/
theorem subsingleton_toComma_hom (s : ActiveBoxes L x)
    (d : CostructuredArrow (BoxTuple.toOpens.{u} L) x) : Subsingleton ((toComma L x).obj s ⟶ d) :=
  ⟨fun φ ψ => hom_ext (funext fun a => by
    have key (φ : (toComma L x).obj s ⟶ d) : ∃ i, φ.left.hom.1 a = some i ∧
        d.hom.1 i = some ((place s).symm a).1 := Option.bind_eq_some_iff.1
      (congrFun (congrArg Subtype.val (CostructuredArrow.w φ)) a)
    obtain ⟨i, hi, hb⟩ := key φ
    obtain ⟨i', hi', hb'⟩ := key ψ
    rw [hi, hi']
    by_contra hne
    exact Set.disjoint_left.1 (d.hom.2.2 i i' _ hb hb' fun e => hne (congrArg some e))
      (show ULift.up ((tuple s).box a).center ∈ _ from
        RnBox.set_mono (φ.left.hom.2.1 a i hi) ((tuple s).box a).center_mem)
      (RnBox.set_mono (ψ.left.hom.2.1 a i' hi') ((tuple s).box a).center_mem))⟩

variable {W : Opens (ULift.{u} (Fin n → ℝ))} (f : x ⟶ OpenFam.single.obj W)

/-- The boxes over a family that go to one open. -/
def sentBoxes :
    CostructuredArrow (BoxTuple.toOpens.{u} L) x ⥤ BoxesIn (boxesInside L (boundSet W)) where
  obj d := least ((CostructuredArrow.map f).obj d) (0 : Fin 1)
  map g := homOfLE (le_def.1 (least_le _ ((CostructuredArrow.map f).map g ≫ toLeast _)) (0 : Fin 1))

variable {f}

/-- **The boxes that go to one open have a left adjoint**, if the members sent there cover it. -/
theorem isRightAdjoint_sentBoxes (hf : Covers f) : (sentBoxes (L := L) f).IsRightAdjoint := by
  have (t : BoxesIn (boxesInside L (boundSet W))) :
      HasInitial (StructuredArrow t (sentBoxes f)) := by
    let t' : ActiveBoxes L (OpenFam.single.obj W) := fun _ => t
    have h : t ≤ (sentBoxes f).obj ((toComma L x).obj (split f t')) :=
      le_def.1 (le_pushForward_split hf t') (0 : Fin 1)
    refine (IsInitial.ofUniqueHom (X := StructuredArrow.mk (homOfLE h)) (fun z => ?_)
      fun z m => ?_).hasInitial
    · refine StructuredArrow.homMk ((toComma L x).map (homOfLE (split_le ?_)) ≫
        fromLeast z.right) (Subsingleton.elim _ _)
      refine le_def.2 fun b => ?_
      obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (leOfHom z.hom).trans (leOfHom ((sentBoxes f).map (toLeast z.right)))
    · exact StructuredArrow.hom_ext _ _ ((subsingleton_toComma_hom _ _).elim _ _)
  exact isRightAdjointOfStructuredArrowInitials _

end FactorizationHomology.ActiveBoxes
