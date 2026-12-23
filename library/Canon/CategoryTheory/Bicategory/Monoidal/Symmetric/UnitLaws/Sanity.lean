import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric.UnitLaws
import Canon.Lemmas.Bicategory.DoubleDeloopMonoidal
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests of facts that instance search finds by their subject

`Supplements.FactAbout x p` says the same as Mathlib's `Fact p`. The unit laws of a monoidal
bicategory are such a fact, about 2-unitors and a pentagonator. They are evaluated over the double
delooping `B²A` of an abelian group `A`, where all components are elements of `A`.
-/

namespace Supplements.FactAbout

universe u

open CategoryTheory Bicategory

/-- A fact about `x` is a fact in the sense of Mathlib. -/
theorem iff_fact {α : Type u} (x : α) (p : Prop) : FactAbout x p ↔ Fact p :=
  ⟨fun h => ⟨h.out⟩, fun h => ⟨h.out⟩⟩

/-- It is a fact about five that five is prime. -/
theorem prime_five : FactAbout 5 (Nat.Prime 5) :=
  ⟨by norm_num⟩

/-- It is no fact about four that four is prime. -/
theorem not_prime_four : ¬ FactAbout 4 (Nat.Prime 4) := fun h =>
  absurd h.out (by norm_num)

open DoubleDeloop in
/-- Over `B²A` with the constraint `c` of the tensor product, 2-unitors `l'`, `m'`, `r'` satisfy the
unit laws with the pentagonator `p` and have the middle part `m` exactly if `m' = m`,
`l' = p + 3c` and `r' = p + c`. -/
theorem monoidalUnitLaws_iff {A : Type u} [AddCommGroup A] (c e eₗ eᵣ l m r l' m' r' p : A) :
    MonoidalUnitLaws (twoUnitors c e eₗ eᵣ l m r) (twoUnitors c e eₗ eᵣ l' m' r')
        (pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p) ↔
      m' = m ∧ p + (c + c + c) = l' ∧ p + c = r' := by
  refine ⟨fun h => ⟨?_, (unitPrism₂_iff ..).1 h.out.2.1, (unitPrism₃_iff ..).1 h.out.2.2⟩, ?_⟩
  · exact congrArg (fun f => val A (f ⟨⟩ ⟨⟩).hom) h.out.1
  · rintro ⟨rfl, hl, hr⟩
    exact ⟨rfl, (unitPrism₂_iff ..).2 hl, (unitPrism₃_iff ..).2 hr⟩

end Supplements.FactAbout
