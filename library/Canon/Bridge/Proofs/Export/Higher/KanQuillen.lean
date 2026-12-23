import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# Trivial cofibrations and acyclic fibrations of simplicial sets

Proofs about the Kan–Quillen weak equivalences, stated for
`HigherCat.IsWeakEquivalence`.
-/

open CategoryTheory Limits HomotopicalAlgebra SSet.modelCategoryQuillen
universe u
namespace Export.Higher

/-- The cobase change of a monomorphism that is a weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_of_isPushout {A B C P : SSet.{u}} {f : A ⟶ C} {i : A ⟶ B} {g : C ⟶ P}
    {h : B ⟶ P} (sq : IsPushout f i g h) [Mono i] (hi : HigherCat.IsWeakEquivalence i) :
    HigherCat.IsWeakEquivalence g :=
  (HigherCat.Bridge.isWeakEquivalence_iff g).1
    (Canon.IsWeakEquivalence.of_isPushout sq ((HigherCat.Bridge.isWeakEquivalence_iff i).2 hi))

/-- A Kan fibration over a Kan complex that is a weak equivalence lifts against monomorphisms. -/
theorem rlp_monomorphisms_of_fibration {E B : SSet.{u}} [SSet.KanComplex B] {p : E ⟶ B}
    [Fibration p] (hp : HigherCat.IsWeakEquivalence p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp p :=
  ((HigherCat.Bridge.isWeakEquivalence_iff p).2 hp).rlp_of_fibration

end Export.Higher
