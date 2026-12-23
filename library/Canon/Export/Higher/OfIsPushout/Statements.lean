import Canon.HigherCat.WeakEquivalence

/-!
# Cobase change of trivial cofibrations of simplicial sets
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- In a pushout square of simplicial sets with top side `f : A ⟶ C` and left side `i : A ⟶ B`,
where `i` is a monomorphism and a weak homotopy equivalence, the side `g : C ⟶ P` opposite to `i`
is a weak homotopy equivalence.

Catalogue: qt-thm-w-export-of-ispushout -/
theorem isWeakEquivalence_of_isPushout {A B C P : SSet.{u}} {f : A ⟶ C} {i : A ⟶ B}
    {g : C ⟶ P} {h : B ⟶ P} (sq : IsPushout f i g h) [Mono i]
    (hi : HigherCat.IsWeakEquivalence i) : HigherCat.IsWeakEquivalence g :=
  sorry

end Export
