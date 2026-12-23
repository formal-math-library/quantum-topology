/-
The number of simple objects, counted on any list of representatives.
-/
import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Mathlib.CategoryTheory.Simple

/-!
# The number of simple objects, counted on any list of representatives

The number `CategoryTheory.numSimpleObjects` of a finite semisimple category is defined through
the chosen representatives of the isomorphism classes. It is the length of every list of simple
objects that contains exactly one object of each isomorphism class.

## Main results

* `CategoryTheory.numSimpleObjects_eq_natCard`: the number is that of every complete list of
  pairwise non-isomorphic simple objects.
-/

universe w v u

namespace CategoryTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If every simple object is isomorphic to exactly one member of a family of simple objects,
then the members of the family are as many as `numSimpleObjects` says. -/
theorem numSimpleObjects_eq_natCard [IsFiniteSemisimpleCategory C k] {ι : Type*} (S : ι → C)
    [∀ i, Simple (S i)] (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    numSimpleObjects C k = Nat.card ι := by
  have hout (X : C) : Nonempty (Quotient.out (s := isIsomorphicSetoid C) ⟦X⟧ ≅ X) :=
    Quotient.mk_out (s := isIsomorphicSetoid C) X
  refine (Nat.card_congr (Equiv.ofBijective
    (fun i => ⟨⟦S i⟧, Simple.of_iso (hout (S i)).some⟩) ⟨fun i j h => ?_, ?_⟩)).symm
  · exact hinj i j (Quotient.exact (s := isIsomorphicSetoid C) (congrArg Subtype.val h))
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := hsurj x.out hx
    exact ⟨i, Subtype.ext ((Quotient.sound (s := isIsomorphicSetoid C)
      ⟨hi.some.symm⟩).trans x.out_eq)⟩

end CategoryTheory
