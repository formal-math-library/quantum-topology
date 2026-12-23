import Canon.Complexity.ClassSharpP
import Canon.Complexity.Oracle

/-!
# #P-hard and #P-complete problems

A function problem is a map from the words over one alphabet to the words over another.

* `Complexity.IsSharpPHard f`: every counting problem of the class #P is polynomial-time Turing
  reducible to the function problem `f`.
* `Complexity.IsSharpPComplete g`: the counting problem `g`, with its values written in binary,
  is #P-hard, and `g` lies in #P.
-/

namespace Complexity

/-- The function problem `f`, a map from the words over an alphabet `Γ` to the words over an
alphabet `Γ'`, is #P-hard: every counting problem `g` of the class #P is polynomial-time Turing
(Cook) reducible to `f`. That is, an oracle machine that may ask for the value of `f` on the
words that it writes computes, from a binary word `x`, the binary numeral of `g x` in time
polynomial in the length of `x`, a query being one step. The reductions are Turing reductions,
not many-one reductions: the machine may ask many questions and compute with the answers. The
values of a #P-hard problem are written over a finite alphabet, as the machine reads them. -/
def IsSharpPHard {Γ Γ' : Type} (f : List Γ → List Γ') : Prop :=
  ∀ g ∈ classSharpP, PolyTimeTuringReducible (fun x : List Bool => x) Computability.encodeNat g
    (fun w : List Γ => w) (fun v : List Γ' => v) f

/-- The counting problem `g` on binary words is #P-complete: it is #P-hard, as the function
problem that sends a word `x` to the binary numeral of `g x`, and it belongs to the class #P.
Here a function problem `f`, a map from words over a finite alphabet to words, is #P-hard
(`Complexity.IsSharpPHard`) when every counting problem of the class #P is polynomial-time
Turing (Cook) reducible to `f`: some oracle machine that queries `f` computes it in polynomial
time. Hardness is under Turing reductions, not under many-one reductions.

See more: standard textbooks
Convention: natural numbers are output as binary numerals, least significant digit first and the empty word for zero (Mathlib's `Computability.encodeNat`); oracle machines and their running time are those of `Complexity.PolyTimeTuringReducible`. -/
def IsSharpPComplete (g : List Bool → ℕ) : Prop :=
  IsSharpPHard (fun x => Computability.encodeNat (g x)) ∧ g ∈ classSharpP

end Complexity
