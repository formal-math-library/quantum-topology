/-
Proof of the equivalence of open-closed TQFTs and knowledgeable Frobenius algebras.
-/
import Canon.Bordism.OpenClosed.Statements
import Canon.Lemmas.OpenClosedTFT.Free
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators

/-!
# Open-closed TQFTs are knowledgeable Frobenius algebras

`2Cob^ext` is free as a symmetric monoidal category on the knowledgeable Frobenius object formed
by its generators, so evaluation at this object is an equivalence.

## Main results

* `OpenClosedTQFT.nonempty_equivalence_knowledgeableFrobenius_proved`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace OpenClosedTQFT

/-- Evaluation at the generators is an equivalence.

Route: Lauda–Pfeiffer's Corollary 4.3, from Theorem 4.2 and Proposition 2.8. Proposition 2.8 is
`CategoryTheory.IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.isEquivalence_evalFunctor`,
Theorem 4.2 is `OpenClosedWord.PlanarGenerators.isFree`, with Proposition 3.10 as
`OpenClosedWord.PlanarGenerators.knowledgeable`, Proposition 3.9 as
`OpenClosedWord.PlanarGenerators.mem_of_isTensorClosed` and Corollary 3.24 as
`OpenClosedWord.eq_of_hasData`; of the coherence theorem for symmetric monoidal categories only
`SymmetricWord.append_assoc` is needed. Departures: generation and classification come from the
combinatorial data of marked surfaces and the classification of compact surfaces, not from Morse
functions; the category `Th(K-Frob)` and the rewriting to the normal form of Theorem 3.22 are
replaced by `OpenClosedWord.stateSumFunctor`, the evaluation of these data. -/
theorem nonempty_equivalence_knowledgeableFrobenius_proved (V : Type u) [Category.{v} V]
    [MonoidalCategory V] [SymmetricCategory V] :
    Nonempty (OpenClosedTQFT V ≌ KnowledgeableFrobenius V) :=
  OpenClosedWord.planarGenerators.nonempty_equivalence V

end OpenClosedTQFT
