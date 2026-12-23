/-
The parts of graded values of functors along words of steps.
-/
import Canon.Lemmas.Diagram.StepFunctors
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Graded values along words of steps

If the values of functors along words are split into parts that morphisms keep and that forgetting
the shift moves by a fixed map of the indices, the same holds for the values of every word, and
every dot of every line moves the parts in that way.

## Main results

* `Diagram.StepFunctors.alongPart`
* `Diagram.StepFunctors.dotAt_mem_alongPart`
-/

open CategoryTheory

namespace Diagram.StepFunctors

universe w v v' u

variable {L : Type*} {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {next : L → ℕ → ℕ} (F : StepFunctors.{w, v, v'} K C next) {I : Type*}
  (part : ∀ n, I → ∀ X : C n, Submodule K ((F.value n).obj X))

/-- The part of the value of a word. -/
def alongPart : ∀ (A : List L) (n : ℕ), I → ∀ X : C n, Submodule K ((F.along A n).obj X)
  | [], n, i, X => part n i X
  | s :: A, n, i, X => alongPart A (next s n) i ((F.step s n).obj X)

variable {F part}

/-- A property of all values in the last row holds of the values of the word. -/
theorem alongPart_induction (P : ∀ M : ModuleCat.{v'} K, (I → Submodule K M) → Prop) :
    ∀ (A : List L) (n : ℕ), (∀ Y, P ((F.value (lastRow next A n)).obj Y) fun i =>
      part (lastRow next A n) i Y) → ∀ X, P ((F.along A n).obj X) fun i => F.alongPart part A n i X
  | [], _, h, X => h X
  | s :: A, n, h, X => alongPart_induction P A (next s n) h _

/-- Morphisms keep the parts of a word. -/
theorem map_mem_alongPart
    (hmap : ∀ n i (X Y : C n) (f : X ⟶ Y), ∀ v ∈ part n i X,
      ((F.value n).map f).hom v ∈ part n i Y) :
    ∀ (A : List L) (n : ℕ) (i : I) {X Y : C n} (f : X ⟶ Y),
      ∀ v ∈ F.alongPart part A n i X, ((F.along A n).map f).hom v ∈ F.alongPart part A n i Y
  | [], n, i, _, _, f, v, hv => hmap n i _ _ f v hv
  | s :: A, n, i, _, _, f, v, hv => map_mem_alongPart hmap A (next s n) i ((F.step s n).map f) v hv

/-- Forgetting the shift moves the parts of a word as it moves those of the values. -/
theorem alongShift_mem_alongPart
    (hmap : ∀ n i (X Y : C n) (f : X ⟶ Y), ∀ v ∈ part n i X,
      ((F.value n).map f).hom v ∈ part n i Y)
    {e : I → I} (hshift : ∀ n i (X : C n), ∀ v ∈ part n i ((F.shift n).obj X),
      ((F.valueShift n).hom.app X).hom v ∈ part n (e i) X) :
    ∀ (A : List L) (n : ℕ) (i : I) (X : C n), ∀ v ∈ F.alongPart part A n i ((F.shift n).obj X),
      ((F.alongShift A n).hom.app X).hom v ∈ F.alongPart part A n (e i) X
  | [], n, i, X, v, hv => hshift n i X v hv
  | s :: A, n, i, X, v, hv => by
    rw [F.alongShift_cons_app]
    exact alongShift_mem_alongPart hmap hshift A (next s n) i _ _
      (map_mem_alongPart hmap A (next s n) i _ v hv)

/-- **Every dot moves the parts as forgetting the shift does.** -/
theorem dotAt_mem_alongPart
    (hmap : ∀ n i (X Y : C n) (f : X ⟶ Y), ∀ v ∈ part n i X,
      ((F.value n).map f).hom v ∈ part n i Y)
    {e : I → I} (hshift : ∀ n i (X : C n), ∀ v ∈ part n i ((F.shift n).obj X),
      ((F.valueShift n).hom.app X).hom v ∈ part n (e i) X) :
    ∀ (A : List L) (n : ℕ) (p : ℕ × ℕ), p.1 ≤ A.length → ∀ (i : I) (X : C n),
      ∀ v ∈ F.alongPart part A n i X,
        ((F.dotAt A n p).app X).hom v ∈ F.alongPart part A n (e i) X
  | [], n, (t, a), h, i, X, v, hv => by
    obtain rfl : t = 0 := by simpa using h
    rw [show (F.dotAt [] n (0, a)).app X = _ from F.dotAt_bottom [] n a X]
    exact alongShift_mem_alongPart hmap hshift [] n i X _ (map_mem_alongPart hmap [] n i _ v hv)
  | s :: A, n, (t, a), h, i, X, v, hv => by
    rcases Nat.lt_or_eq_of_le h with ht | rfl
    · rw [F.dotAt_above s A n a (by simpa using Nat.lt_succ_iff.1 ht) X]
      exact dotAt_mem_alongPart hmap hshift A _ (t, a) (by simpa using Nat.lt_succ_iff.1 ht) i _ v hv
    · rw [F.dotAt_bottom]
      exact alongShift_mem_alongPart hmap hshift (s :: A) n i X _
        (map_mem_alongPart hmap (s :: A) n i _ v hv)

end Diagram.StepFunctors
