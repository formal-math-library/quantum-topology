/-
Simple objects of finite semisimple 2-categories.
-/
import Canon.Lemmas.Bicategory.SimpleClassCount
import Canon.Lemmas.HigherFusion.Suspension.Presemisimple
import Canon.Lemmas.FurtherNotions.Presemisimple.SimpleIdentity

/-!
# The simple objects of a finite semisimple 2-category

For Douglas and Reutter an object of a linear 2-category is simple when it is not a zero object
and every fully faithful 1-morphism into it is an equivalence or starts at a zero object.  They
count such objects up to equivalence: finiteness of a semisimple 2-category means that there are
finitely many, and that all categories of 1-morphisms are finite semisimple.  The library's
`CategoryTheory.Bicategory.IsFiniteSemisimpleTwoCategory` counts instead the objects whose identity
1-morphism is simple.  Over an algebraically closed field the two definitions agree.

## Main results

* `Checks.FiniteSemisimpleTwoCategory.isSimple_iff_simple_id`: in a finite semisimple 2-category
  an object has no proper subobject exactly when its identity 1-morphism is simple.
* `Checks.FiniteSemisimpleTwoCategory.isFiniteSemisimpleTwoCategory_iff`: the definition of Douglas
  and Reutter, with simple objects defined by their subobjects.
-/

namespace Checks.FiniteSemisimpleTwoCategory

open CategoryTheory Bicategory Limits

universe w w' v u

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- In a finite semisimple 2-category over an algebraically closed field an object is simple, in
the sense that its subobjects are zero objects or equivalences, exactly when its identity
1-morphism is simple. -/
theorem isSimple_iff_simple_id [IsAlgClosed k] (h : IsFiniteSemisimpleTwoCategory B k) (X : B) :
    IsSimple X ↔ Simple (𝟙 X) :=
  ⟨fun hX => (HigherFusion.Suspension.presemisimple h).simple_id_of_isSimple hX,
    fun _ => HigherFusion.Suspension.isSimple_of_simple_id h⟩

/-- **Definitions 1.4.1 and 1.4.2 of Douglas and Reutter.**  A linear 2-category over an
algebraically closed field is finite semisimple exactly when its categories of 1-morphisms are
finite semisimple, its 1-morphisms have adjoints, it is additive and idempotent complete, and the
objects without subobjects other than zero objects and equivalences form finitely many
equivalence classes. -/
theorem isFiniteSemisimpleTwoCategory_iff [IsAlgClosed k] :
    IsFiniteSemisimpleTwoCategory B k ↔
      (∀ a b : B, Linear.IsFiniteSemisimple k (a ⟶ b)) ∧
      (∀ {a b : B} (f : a ⟶ b), HasAdjoints f) ∧ HasFiniteDirectSums B ∧ SeparableMonadsSplit B ∧
      Finite (Quot fun X Y : {X : B // IsSimple X} =>
        Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  constructor
  · intro h
    refine ⟨h.isFiniteSemisimple, h.hasAdjoints, h.hasFiniteDirectSums, h.separableMonadsSplit, ?_⟩
    have := h.finite_equivalenceClasses
    refine Finite.of_surjective (α := Quot fun X Y : {X : B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1))
      (Quot.map (fun X => ⟨X.1, (isSimple_iff_simple_id h X.1).2 X.2⟩) fun _ _ e => e) fun q => ?_
    induction q using Quot.ind with | mk X => ?_
    exact ⟨Quot.mk _ ⟨X.1, (isSimple_iff_simple_id h X.1).1 X.2⟩, rfl⟩
  · rintro ⟨hss, hadj, hsum, hsplit, hfin⟩
    have : IsLocallySemisimple B := { isSemisimpleCategory := fun a b => (hss a b).1 }
    have hS (X : {X : B // Simple (𝟙 X)}) : IsSimple X.1 := by
      have := X.2
      exact FurtherNotions.Presemisimple.isSimple_of_simple_id fun f => (hadj f).1
    let r (X Y : {X : B // IsSimple X}) : Prop := Nonempty (Bicategory.Equivalence X.1 Y.1)
    refine ⟨hss, hadj, hsum, hsplit, Finite.of_injective (β := Quot r)
      (Quot.map (fun X => ⟨X.1, hS X⟩) fun _ _ e => e) fun q q' hq => ?_⟩
    induction q using Quot.ind with | mk X => ?_
    induction q' using Quot.ind with | mk Y => ?_
    have hXY : Quot.mk r ⟨X.1, hS X⟩ = Quot.mk r ⟨Y.1, hS Y⟩ := hq
    have hr : r ⟨X.1, hS X⟩ ⟨Y.1, hS Y⟩ :=
      (equivalence_nonempty_equivalence Subtype.val).eqvGen_iff.1 (Quot.eqvGen_exact hXY)
    exact Quot.sound hr

end Checks.FiniteSemisimpleTwoCategory
