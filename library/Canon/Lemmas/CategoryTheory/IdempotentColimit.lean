import Mathlib.Algebra.Group.ULift
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

/-!
# Splittings of idempotents as colimits

The monoid `(ℤ/2, ·)` has the two elements `1` and `0`, with `0 * 0 = 0`: a functor from the
category with one object and this monoid of endomorphisms is an object with an idempotent
endomorphism, the image of `0`.  A colimit of such a functor is a splitting of the idempotent, so
a category has the colimits of this shape exactly when its idempotents split.

## Main results

* `CategoryTheory.idempotentHom`: the monoid homomorphism from `(ℤ/2, ·)` to the endomorphisms
  of an object that sends `0` to a given idempotent.
* `CategoryTheory.hasColimitsOfShape_singleObj_zmod_two_iff`: a category has the colimits
  indexed by `SingleObj (ZMod 2)` exactly when it is idempotent complete.
-/

universe w v u

namespace CategoryTheory

open Limits

variable {D : Type u} [Category.{v} D]

/-- The monoid homomorphism from `(ℤ/2, ·)` to the endomorphisms of `X` that sends `0` to an
idempotent `p`. -/
def idempotentHom {X : D} (p : X ⟶ X) (hp : p ≫ p = p) : ULift.{w} (ZMod 2) →* End X where
  toFun m := if m.down = 0 then p else 𝟙 X
  map_one' := if_neg (by decide)
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩
    change (if a * b = 0 then p else 𝟙 X) =
      (if b = 0 then p else 𝟙 X) ≫ (if a = 0 then p else 𝟙 X)
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [ha, hb, hp]
    · simp [ha, hb]
    · simp [ha, hb]
    · have : a * b ≠ 0 := by
        revert a b
        decide
      simp [ha, hb, this]

/-- The functor of an idempotent `p` sends the element `0` of `(ℤ/2, ·)` to `p`. -/
theorem idempotentHom_zero {X : D} (p : X ⟶ X) (hp : p ≫ p = p) :
    idempotentHom.{w} p hp (ULift.up 0) = p :=
  show (if (ULift.up 0 : ULift.{w} (ZMod 2)).down = 0 then p else 𝟙 X) = p from if_pos rfl

/-- A category has the colimits of the functors from the category with one object and the monoid
`(ℤ/2, ·)` of endomorphisms exactly when its idempotents split. -/
theorem hasColimitsOfShape_singleObj_zmod_two_iff :
    HasColimitsOfShape (SingleObj (ULift.{w} (ZMod 2))) D ↔ IsIdempotentComplete D := by
  constructor
  · intro H
    refine ⟨fun X p hp => ?_⟩
    let F : SingleObj (ULift.{w} (ZMod 2)) ⥤ D := SingleObj.functor (idempotentHom.{w} p hp)
    have hc := colimit.isColimit F
    let e : X ⟶ (colimit.cocone F).pt := (colimit.cocone F).ι.app (SingleObj.star _)
    have he : p ≫ e = e :=
      (congrArg (· ≫ e) (idempotentHom_zero.{w} p hp).symm).trans
        ((colimit.cocone F).w (j := SingleObj.star _) (j' := SingleObj.star _)
          (ULift.up 0 : ULift.{w} (ZMod 2)))
    let s : Cocone F :=
      { pt := X
        ι :=
          { app := fun _ => p
            naturality := by
              rintro _ _ ⟨a⟩
              change (if a = 0 then p else 𝟙 X) ≫ p = p ≫ 𝟙 X
              by_cases ha : a = 0
              · simp [ha, hp]
              · simp [ha] } }
    let i : (colimit.cocone F).pt ⟶ X := hc.desc s
    have hei : e ≫ i = p := hc.fac s (SingleObj.star _)
    refine ⟨(colimit.cocone F).pt, i, e, hc.hom_ext fun j => ?_, hei⟩
    change e ≫ i ≫ e = e ≫ 𝟙 _
    exact (Category.assoc e i e).symm.trans
      ((congrArg (· ≫ e) hei).trans (he.trans (Category.comp_id e).symm))
  · intro H
    refine ⟨fun F => ?_⟩
    let o : SingleObj (ULift.{w} (ZMod 2)) := SingleObj.star _
    let z : o ⟶ o := (ULift.up 0 : ULift.{w} (ZMod 2))
    have hp : F.map z ≫ F.map z = F.map z :=
      (F.map_comp z z).symm.trans (congrArg F.map (show z ≫ z = z from rfl))
    obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split _ _ hp
    have hmap : ∀ a : o ⟶ o, F.map a ≫ e = e := by
      rintro ⟨a⟩
      by_cases ha : a = 0
      · subst ha
        exact (congrArg (· ≫ e) hei.symm).trans
          ((Category.assoc e i e).trans ((congrArg (e ≫ ·) hie).trans (Category.comp_id e)))
      · have h1 : (ULift.up a : ULift.{w} (ZMod 2)) = 1 := by
          revert a
          decide
        have h2 : (ULift.up a : o ⟶ o) = 𝟙 o := h1
        rw [h2]
        exact (congrArg (· ≫ e) (F.map_id o)).trans (Category.id_comp e)
    exact ⟨⟨{ pt := Y
              ι :=
                { app := fun _ => e
                  naturality := fun _ _ a => (hmap a).trans (Category.comp_id e).symm } },
      { desc := fun s => i ≫ s.ι.app o
        fac := fun s j => by
          change e ≫ i ≫ s.ι.app o = s.ι.app o
          exact (Category.assoc e i _).symm.trans ((congrArg (· ≫ s.ι.app o) hei).trans (s.w z))
        uniq := fun s m hm => by
          have h1 : e ≫ m = s.ι.app o := hm o
          exact ((Category.id_comp m).symm.trans (congrArg (· ≫ m) hie.symm)).trans
            ((Category.assoc i e m).trans (congrArg (i ≫ ·) h1)) }⟩⟩

end CategoryTheory
