import Canon.CategoryTheory.Linear.QuasiIsomorphism

/-!
# Homotopy equivalence of categories with quasi-isomorphisms

Two categories, each with a class of morphisms called quasi-isomorphisms, are homotopy equivalent
when functors between them that send quasi-isomorphisms to quasi-isomorphisms are inverse to each
other up to zigzags of natural quasi-isomorphisms.  This is the sense in which the categories of
open topological conformal field theories and of Calabi-Yau `A∞` categories agree.

## Main definitions

* `ChainFactorization.IsHomotopyEquivalent`: the relation between two such categories.
* `ChainFactorization.AreHomotopyInverse`: a pair of functors that witnesses it.
-/

universe v₁ v₂ u₁ u₂

namespace ChainFactorization

open CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- `AreHomotopyInverse W₁ W₂ F G`: the exact functors `F` and `G` form a quasi-equivalence, that
is, both composites are joined to the identities by finite chains of natural quasi-isomorphisms.

See more: costello-tcft-calabi-yau p.22
Convention: both functors, and the functors along a chain, are exact, which is where the source speaks of quasi-isomorphisms of functors. -/
def AreHomotopyInverse (W₁ : MorphismProperty C) (W₂ : MorphismProperty D) (F : C ⥤ D)
    (G : D ⥤ C) : Prop :=
  Functor.IsQuasiEquivalence W₁ W₂ F G

/-- `IsHomotopyEquivalent W₁ W₂`: the categories `C` and `D`, with quasi-isomorphisms `W₁` and
`W₂`, are quasi-equivalent. There are functors `F : C ⥤ D` and `G : D ⥤ C`, each taking
quasi-isomorphisms to quasi-isomorphisms, such that `G ⋙ F` is joined to the identity of `D`, and
`F ⋙ G` to the identity of `C`, by a finite chain of natural transformations, in either direction,
whose components are quasi-isomorphisms.

See more: costello-tcft-calabi-yau p.22
See more: costello-tcft-calabi-yau p.8
Convention: both functors, and the functors along a chain, are exact, which is where the source speaks of quasi-isomorphisms of functors. -/
def IsHomotopyEquivalent (W₁ : MorphismProperty C) (W₂ : MorphismProperty D) : Prop :=
  ∃ (F : C ⥤ D) (G : D ⥤ C), AreHomotopyInverse W₁ W₂ F G

end ChainFactorization
