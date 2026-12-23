/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Spherical

/-!
# Counting the classes of simple objects in a component

The number `n(A)` of a simple object `A` of a bicategory counts the classes, under equivalence
of objects, of the simple objects in the component of `A`. This file computes it in the two
smallest cases.

## Main results

* `CategoryTheory.Bicategory.numSimpleClassesInComponent_eq_one`: `n(A) = 1` when every simple
  object in the component of `A` is equivalent to `A`.
* `CategoryTheory.Bicategory.numSimpleClassesInComponent_eq_card`: `n(A)` counts the members of
  a complete family of simple objects in the component of `A`.
* `CategoryTheory.Bicategory.numSimpleClassesInComponent_eq_two`: `n(X) = 2` when the component
  of `X` contains a simple object `Y` not equivalent to `X`, and every simple object of it is
  equivalent to `X` or to `Y`.
-/

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- An equivalence of objects of a bicategory has an inverse equivalence. -/
theorem nonempty_equivalence_symm {a b : B} (h : Nonempty (Bicategory.Equivalence a b)) :
    Nonempty (Bicategory.Equivalence b a) :=
  h.map fun e => Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm

/-- Two equivalences of objects of a bicategory have a composite equivalence. -/
theorem nonempty_equivalence_trans {a b c : B} (h : Nonempty (Bicategory.Equivalence a b))
    (h' : Nonempty (Bicategory.Equivalence b c)) : Nonempty (Bicategory.Equivalence a c) := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (e.unit ≪≫ whiskerLeftIso e.hom ((λ_ e.inv).symm ≪≫ whiskerRightIso e'.unit e.inv ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm)
    (α_ _ _ _ ≪≫ whiskerLeftIso e'.inv ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit e'.hom ≪≫
      λ_ e'.hom) ≪≫ e'.counit)⟩

/-- Equivalence of objects, pulled back along a map into a bicategory, is an equivalence
relation. -/
theorem equivalence_nonempty_equivalence {ι : Type*} (F : ι → B) :
    _root_.Equivalence fun X Y : ι => Nonempty (Bicategory.Equivalence (F X) (F Y)) :=
  ⟨fun X => ⟨Bicategory.Equivalence.id (F X)⟩, nonempty_equivalence_symm,
    nonempty_equivalence_trans⟩

/-- If every simple object in the component of the simple object `A` is equivalent to `A`, then
the component of `A` contains one class of simple objects. -/
theorem numSimpleClassesInComponent_eq_one (A : {X : B // IsSimple X})
    (h : ∀ Y : {X : B // IsSimple X}, (Quot.mk SameComponent Y : SimpleComponents B) =
      Quot.mk _ A → Nonempty (Bicategory.Equivalence A.1 Y.1)) :
    numSimpleClassesInComponent A = 1 := by
  rw [numSimpleClassesInComponent, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun q q' => ?_⟩, ⟨Quot.mk _ ⟨A, rfl⟩⟩⟩
  induction q using Quot.ind with | mk Y => ?_
  induction q' using Quot.ind with | mk Y' => ?_
  exact Quot.sound
    (nonempty_equivalence_trans (nonempty_equivalence_symm (h Y.1 Y.2)) (h Y'.1 Y'.2))

/-- If the simple objects `X` and `Y` are not equivalent, a 1-morphism from `X` to `Y` is not
zero, and every simple object in the component of `X` is equivalent to `X` or to `Y`, then the
component of `X` contains two classes of simple objects. -/
theorem numSimpleClassesInComponent_eq_two {X Y : {X : B // IsSimple X}} (f : X.1 ⟶ Y.1)
    (hf : ¬Limits.IsZero f) (hXY : IsEmpty (Bicategory.Equivalence X.1 Y.1))
    (h : ∀ Z : {X : B // IsSimple X}, (Quot.mk SameComponent Z : SimpleComponents B) =
      Quot.mk _ X → Nonempty (Bicategory.Equivalence X.1 Z.1) ∨
        Nonempty (Bicategory.Equivalence Y.1 Z.1)) :
    numSimpleClassesInComponent X = 2 := by
  have hY : (Quot.mk SameComponent Y : SimpleComponents B) = Quot.mk _ X :=
    (Quot.sound ⟨f, hf⟩).symm
  rw [numSimpleClassesInComponent, Nat.card_eq_two_iff]
  refine ⟨Quot.mk _ ⟨X, rfl⟩, Quot.mk _ ⟨Y, hY⟩, fun hq => ?_, ?_⟩
  · obtain ⟨e⟩ := (equivalence_nonempty_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact hq)
    exact hXY.false e
  · ext q
    induction q using Quot.ind with | mk Z => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases h Z.1 Z.2 with he | he
    · exact Or.inl (Quot.sound (nonempty_equivalence_symm he))
    · exact Or.inr (Quot.sound (nonempty_equivalence_symm he))

/-- In a complete family of pairwise inequivalent simple objects, `n(A)` members lie in the
component of `A`. -/
theorem numSimpleClassesInComponent_eq_card {ι : Type*} [Fintype ι]
    (s : ι → {X : B // IsSimple X})
    (hinj : ∀ i j, Nonempty (Bicategory.Equivalence (s i).1 (s j).1) → i = j)
    (hsurj : ∀ X : {X : B // IsSimple X}, ∃ i, Nonempty (Bicategory.Equivalence X.1 (s i).1))
    (hcomp : ∀ {X Y : {X : B // IsSimple X}}, Nonempty (Bicategory.Equivalence X.1 Y.1) →
      (Quot.mk SameComponent X : SimpleComponents B) = Quot.mk _ Y)
    [DecidableEq (SimpleComponents B)] (A : {X : B // IsSimple X}) :
    numSimpleClassesInComponent A = (Finset.univ.filter fun j =>
      (Quot.mk SameComponent (s j) : SimpleComponents B) = Quot.mk _ A).card := by
  rw [numSimpleClassesInComponent, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_eq_of_bijective
    (fun j : {j // (Quot.mk SameComponent (s j) : SimpleComponents B) = Quot.mk _ A} =>
      Quot.mk _ ⟨s j.1, j.2⟩) ⟨?_, ?_⟩).symm
  · intro j l hjl
    exact Subtype.ext (hinj _ _
      ((equivalence_nonempty_equivalence
        (fun Y : {Y : {X : B // IsSimple X} //
          (Quot.mk SameComponent Y : SimpleComponents B) = Quot.mk _ A} => Y.1.1)).eqvGen_iff.1
            (Quot.eqvGen_exact hjl)))
  · intro q
    induction q using Quot.ind with
    | mk Y =>
      obtain ⟨j, hj⟩ := hsurj Y.1
      exact ⟨⟨j, (hcomp hj).symm.trans Y.2⟩, Quot.sound (nonempty_equivalence_symm hj)⟩

end CategoryTheory.Bicategory
