/-
Proof of the symmetric monoidal equivalence of open-closed TQFTs with knowledgeable Frobenius
objects.
-/
import Canon.Lemmas.FurtherTheorems.OpenClosed.Evaluation
import Canon.Lemmas.OpenClosedTFT.Free
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators
import Canon.Lemmas.TensorCat.Functor
import Canon.FurtherTheorems.OpenClosed.Statements

/-!
# The symmetric monoidal equivalence: proof

* `FurtherTheorems.OpenClosed.exists_monoidalEquivalence_proved`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace FurtherTheorems.OpenClosed

/-- Evaluation at the generators is a symmetric monoidal equivalence.

Route: Lauda–Pfeiffer's Corollary 4.3, from Theorem 4.2 and Proposition 2.8.  Theorem 4.2, that
`2Cob^ext` is free on its generators, is `OpenClosedWord.PlanarGenerators.isFree`; Proposition 2.8 is
`CategoryTheory.IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.isEquivalence_evalFunctor`, and that
its equivalence is symmetric monoidal is `FurtherTheorems.OpenClosed.evalBraided`, with
`TensorCat.isMonoidal_inverseMonoidal` and `TensorCat.inverseBraided` for the quasi-inverse. -/
theorem exists_monoidalEquivalence_proved (V : Type u) [Category.{v} V]
    [MonoidalCategory V] [SymmetricCategory V] :
    ∃ E : MonoidalEquivalence (OpenClosedTQFT V) (KnowledgeableFrobenius V), E.IsBraided := by
  let P := OpenClosedWord.planarGenerators.knowledgeable
  have := (OpenClosedWord.PlanarGenerators.isFree.{v, u}
    OpenClosedWord.planarGenerators).isEquivalence_evalFunctor V
  let e := (P.evalFunctor V).asEquivalence
  let : e.functor.Braided := evalBraided V P
  let b := TensorCat.inverseBraided e
  let : e.inverse.Monoidal := e.inverseMonoidal
  exact ⟨⟨e, TensorCat.isMonoidal_inverseMonoidal e⟩,
    fun F G => Functor.LaxBraided.braided (F := e.functor) F G, b.braided⟩

end FurtherTheorems.OpenClosed
