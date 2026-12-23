/-
Squares of words of exchanges.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Slots
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Thin
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve

/-!
# Squares of words of exchanges

A move between two composites of words of exchanges is a square of words.  Squares of words paste,
compose, change their ends and go behind a letter, and their values are the squares so built.  By
the coherence of exchanges two squares of words with the same sides have one value, so an equation
between squares built from exchanges holds as soon as both sides are values of words.

## Main definitions

* `Push.Forest.WordSquare`, with `paste`, `comp`, `changeEnds` and `behind`.

## Main results

* `Push.Forest.eval_behind`, `Push.Forest.forall_slots`.
-/

universe w v u o

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {O : Type o} {K K' L L' N N' : List O}

/-- A square of words of exchanges. -/
abbrev WordSquare (u : SwapWord K L) (v : SwapWord K' L') (f : SwapWord K K')
    (g : SwapWord L L') : Type o :=
  SwapMove (.comp f v) (.comp u g)

variable {u : SwapWord K L} {v : SwapWord K' L'} {f : SwapWord K K'} {g : SwapWord L L'}

/-- Squares of words pasted along a common side. -/
@[reducible]
def WordSquare.paste {u' : SwapWord L N} {v' : SwapWord L' N'} {h : SwapWord N N'}
    (s : WordSquare u v f g) (t : WordSquare u' v' g h) :
    WordSquare (.comp u u') (.comp v v') f h :=
  .trans (.symm (.assoc f v v')) <| .trans (.whiskerRight s v') <|
    .trans (.assoc u g v') <| .trans (.whiskerLeft u t) (.symm (.assoc u u' h))

/-- Squares of words composed. -/
@[reducible]
def WordSquare.comp {w : SwapWord N N'} {f' : SwapWord K' N} {g' : SwapWord L' N'}
    (s : WordSquare u v f g) (t : WordSquare v w f' g') :
    WordSquare u w (.comp f f') (.comp g g') :=
  .trans (.assoc f f' w) <| .trans (.whiskerLeft f t) <|
    .trans (.symm (.assoc f v g')) <| .trans (.whiskerRight s g') (.assoc u g g')

/-- A square of words with its ends changed. -/
@[reducible]
def WordSquare.changeEnds {u' : SwapWord K L} {v' : SwapWord K' L'} (P : SwapMove u u')
    (Q : SwapMove v v') (s : WordSquare u v f g) : WordSquare u' v' f g :=
  .trans (.whiskerLeft f (.symm Q)) <| .trans s (.whiskerRight P g)

/-- A square of words behind a letter. -/
@[reducible]
def WordSquare.behind (x : O) (s : WordSquare u v f g) :
    WordSquare (.lift x u) (.lift x v) (.lift x f) (.lift x g) :=
  .trans (.liftComp x f v) <| .trans (.lift x s) (.symm (.liftComp x u g))

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (obj : O → M)

/-- The value of a square behind a letter is the square behind the factor. -/
theorem eval_behind (x : O) (s : WordSquare u v f g) :
    (s.behind x).eval obj = BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) (s.eval obj) := by
  ext
  simp only [SwapMove.eval, Iso.trans_hom, Iso.symm_hom]
  simp
  erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
  simp

/-- The slots are a nested product of one letter. -/
theorem slots_eq_nest (a : M) :
    ∀ q : ℕ, slots a q = nest (fun _ : PUnit.{1} => a) (List.replicate q PUnit.unit)
  | 0 => rfl
  | q + 1 => congrArg (tensorObj a) (slots_eq_nest a q)

/-- What holds in front of every nested product of a letter holds in front of all slots. -/
theorem forall_slots {a : M} {P : M → Prop}
    (h : ∀ L : List PUnit.{1}, P (nest (fun _ : PUnit.{1} => a) L)) (q : ℕ) : P (slots a q) :=
  (slots_eq_nest a q).symm ▸ h _

end BordismPresentation.Push.Forest
