/-
Presemisimple 2-categories through objects with simple identities.
-/
import Canon.Lemmas.Bicategory.Presemisimple.Unfold
import Canon.Lemmas.FurtherNotions.Presemisimple.SimpleIdentity

/-!
# Presemisimple 2-categories through objects with simple identities

The condition on the 1-endomorphisms of the simple objects of a presemisimple 2-category can be
carried by the decompositions: it is enough that each object is equivalent to a finite direct sum of
objects whose identity 1-morphisms are simple.

## Main results

* `CategoryTheory.Bicategory.presemisimple_iff_simple_id`: a linear 2-category is presemisimple
  exactly when it is locally semisimple, its 1-morphisms have adjoints on both sides and its objects
  are finite direct sums of objects with simple identities.
-/

universe w' w v u

namespace CategoryTheory.Bicategory

open FurtherNotions.Presemisimple

variable {k : Type w'} [Field k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- A linear 2-category is presemisimple exactly when it is locally semisimple, each of its
1-morphisms has a right adjoint and a left adjoint, and each of its objects is equivalent to a
direct sum of finitely many objects whose identity 1-morphisms are simple. -/
theorem presemisimple_iff_simple_id : Presemisimple k B ↔
    LocallySemisimple k B ∧ (∀ {a b : B} (f : a ⟶ b), HasAdjoints f) ∧
      ∀ X : B, ∃ (n : ℕ) (Y : Fin n → B) (S : B),
        (∀ i, Simple (𝟙 (Y i))) ∧ IsDirectSum Y S ∧ Equivalent B X S := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun X => ?_⟩, fun ⟨h, hadj, hsum⟩ => ?_⟩
  · have := h.1.locallyPointed
    obtain ⟨n, Y, S, hY, hS, hX⟩ := h.2.2.1 X
    exact ⟨n, Y, S, fun i => h.simple_id_of_isSimple (hY i).isSimple, hS, hX⟩
  have := h.locallyPointed
  have : IsLocallySemisimple B :=
    { homBiproducts := fun a b => (h a b).toHasFiniteBiproducts
      whiskerLeft_add := LocallyLinear.whiskerLeft_add (k := k)
      add_whiskerRight := LocallyLinear.add_whiskerRight (k := k)
      isSemisimpleCategory := h }
  refine ⟨h, hadj, fun X => ?_, fun A hA => ⟨h A A, fun f => hadj f, ?_⟩⟩
  · obtain ⟨n, Y, S, hY, hS, hX⟩ := hsum X
    exact ⟨n, Y, S, fun i => have := hY i
      (isSimple_of_simple_id fun f => (hadj f).1).isSimpleObject, hS, hX⟩
  · obtain ⟨n, Y, S, hY, ⟨ι, ρ, h1, h0, c, ⟨hc⟩, ⟨e⟩⟩, hX⟩ := hsum A
    exact (simple_id_iff_of_equivalent hX).2
      (simple_id_of_isSimple ι ρ h1 hc e (hA.isSimple.of_equivalent hX) hY h0)

end CategoryTheory.Bicategory
