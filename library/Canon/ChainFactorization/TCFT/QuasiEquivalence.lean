/-
Quasi-equivalences of categories with quasi-isomorphisms.
-/
import Canon.ChainFactorization.HomotopyEquivalence

/-!
# Quasi-equivalences

A quasi-equivalence between two categories with quasi-isomorphisms is a pair of functors between
them, inverse to each other up to quasi-isomorphism.  It is used as its first functor.

## Main definitions

* `ChainFactorization.QuasiEquivalence`: quasi-equivalences.
-/

universe v₁ v₂ u₁ u₂

namespace ChainFactorization

open CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A **quasi-equivalence** between the categories `C` and `D`, with quasi-isomorphisms `W₁` and
`W₂`: a functor `F : C ⥤ D` and a functor `inverse : D ⥤ C` such that both composites are
quasi-isomorphic to the identities.

See more: costello-tcft-calabi-yau p.22
Convention: both functors, and the functors along a chain, are exact, which is where the source speaks of quasi-isomorphisms of functors. -/
structure QuasiEquivalence (W₁ : MorphismProperty C) (W₂ : MorphismProperty D) extends C ⥤ D where
  /-- The functor in the other direction. -/
  inverse : D ⥤ C
  /-- The two functors are inverse to each other up to quasi-isomorphism. -/
  areHomotopyInverse : AreHomotopyInverse W₁ W₂ toFunctor inverse

/-- A quasi-equivalence is used as its first functor. -/
instance (W₁ : MorphismProperty C) (W₂ : MorphismProperty D) :
    CoeOut (QuasiEquivalence W₁ W₂) (C ⥤ D) :=
  ⟨QuasiEquivalence.toFunctor⟩

end ChainFactorization
