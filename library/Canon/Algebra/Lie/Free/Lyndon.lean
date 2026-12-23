import Canon.Combinatorics.Lyndon
import Mathlib.Algebra.Lie.Free

noncomputable section

namespace FreeMonoid

variable (R : Type*) [CommRing R] {α : Type*} [LinearOrder α]

/-- Standard factorisation `w = uv`: the index `|u|` for which `v` is the lex-least proper suffix.
The source (p. 487) defines this factorisation for a Lyndon word `w`, taking `v` to be its
lexicographically least proper suffix. "Proper suffix" here means proper and non-empty
(`1 ≤ |u| ≤ |w| - 1`), so that `w = uv` is a nontrivial product. The source speaks of Lyndon
words; this function is defined on every word. It is meaningful only for `|w| ≥ 2`: a word of
length `0` or `1` has no such suffix, and the value there is `0`, a convention of this library
not taken from the source.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §A.3.2, p. 487.
Catalogue: qt-con-lyndon-basis. -/
def standardSplit (w : List α) : ℕ :=
  (List.range' 1 (w.length - 1)).foldl
    (fun b i => if List.Lex (· < ·) (w.drop i) (w.drop b) then i else b) (w.length - 1)

/-- Standard bracketing with fuel: letters to generators, `uv` to `⁅[u], [v]⁆`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §A.3.2, p. 487.
Catalogue: qt-con-lyndon-basis. -/
def lyndonBracketAux : ℕ → List α → FreeLieAlgebra R α
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, [a] => FreeLieAlgebra.of R a
  | n + 1, w => ⁅lyndonBracketAux n (w.take (standardSplit w)),
      lyndonBracketAux n (w.drop (standardSplit w))⁆

/-- The iterated commutator of a word by its standard factorisation.
Following the source (p. 487), a letter is sent to the corresponding generator, and a word with
standard factorisation `uv` is sent to the bracket of the commutators of `u` and `v`. The source
gives the procedure for Lyndon words only; this function runs the same recursion on every word
(the empty word gives `0`), and its values at words that are not Lyndon words are a convention
of this library, not taken from the source. `lyndonBasis` uses it on Lyndon words only.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §A.3.2, p. 487.
Catalogue: qt-con-lyndon-basis. -/
def lyndonBracket (w : FreeMonoid α) : FreeLieAlgebra R α :=
  lyndonBracketAux R w.toList.length w.toList

/-- The family of elements of the free Lie algebra indexed by Lyndon words: one iterated
commutator per Lyndon word.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §A.3.2, p. 487.
Catalogue: qt-con-lyndon-basis. -/
def lyndonBasis (w : {w : FreeMonoid α // w.IsLyndon}) : FreeLieAlgebra R α := lyndonBracket R w.1

end FreeMonoid

end
