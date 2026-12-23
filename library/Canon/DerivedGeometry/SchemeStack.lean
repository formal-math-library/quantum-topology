import Canon.Lemmas.DerivedGeometry.SchemeStacks.StackifiedPoints

/-!
# The points of schemes over animated algebras

A scheme has points over animated algebras: those of the derived stack that its functor of points on
ordinary algebras generates.

## Main definitions

* `DerivedGeometry.schemeAnimatedPoints k`: the functor taking a scheme over `k` to its derived
  stack, as a simplicial set over animated algebras.
* `DerivedGeometry.IsFullyFaithfulToPrestacks F`: full faithfulness of a functor to prestacks.
* `DerivedGeometry.specIdentityPoint R`: the identity point of `Spec R`.
* `DerivedGeometry.schemeToClassicalPoints η`: a map out of the points of a scheme, read on
  ordinary algebras.
-/

universe w u

open CategoryTheory Simplicial AlgebraicGeometry

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The functor of points of schemes over `k` on animated `k`-algebras.  A scheme `X` goes to its
derived stack: the étale sheafification of the left Kan extension of its functor of points
`R ↦ Hom(Spec R, X)` on ordinary algebras, given as the left fibration of its points.

See more: standard textbooks
Convention: the derived stacks are chosen functorially; their universal property, the maps `η`, determines them up to equivalence. -/
noncomputable def schemeAnimatedPoints :
    Over (Spec (CommRingCat.of k)) ⥤ Over (animatedAlgebras k) :=
  Classical.choose (show ∃ F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k,
    ∃ η : Scheme.schemePoints (CommRingCat.of k) ⋙
        ClassicalPrestack.elementsFibrationFunctor k ⟶
      F ⋙ ObjectProperty.ι _ ⋙ Over.pullback (animatedAlgebras.ofAlgebraFunctor k),
    ∀ X, IsStackifiedKanExtension (η.app X) from
      exists_isStackifiedKanExtension_schemePoints k) ⋙ ObjectProperty.ι _

/-- The natural maps `η`: points of schemes on ordinary algebras are points of their derived stacks
over the discrete animated algebras. -/
noncomputable def schemeAnimatedPointsUnit :
    Scheme.schemePoints (CommRingCat.of k) ⋙ ClassicalPrestack.elementsFibrationFunctor k ⟶
      schemeAnimatedPoints k ⋙ Over.pullback (animatedAlgebras.ofAlgebraFunctor k) :=
  Classical.choose (Classical.choose_spec (exists_isStackifiedKanExtension_schemePoints k))

variable {k}

/-- A map `η` over animated algebras out of the points of a scheme `X`, read on ordinary
algebras: it sends a map `Spec R ⟶ X` to its image, as a point of the target over the discrete
algebra of `R`.

See more: standard textbooks -/
noncomputable def schemeToClassicalPoints {X : Over (Spec (CommRingCat.of k))}
    {Y : Over (animatedAlgebras k)} (η : (schemeAnimatedPoints k).obj X ⟶ Y) :
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⟶
      ((Over.pullback (animatedAlgebras.ofAlgebraFunctor k)).obj Y).left :=
  ((schemeAnimatedPointsUnit k).app X ≫ (Over.pullback _).map η).left

/-- The identity of `Spec R`, as a point of the scheme `Spec R` over the algebra `R`.

See more: standard textbooks -/
noncomputable def specIdentityPoint (R : CommAlgCat.{u} k) :
    ((schemeAnimatedPoints k).obj
      ((algSpec (CommRingCat.of k)).obj (Opposite.op R))).left _⦋0⦌ :=
  (((schemeAnimatedPointsUnit k).app _).left ≫ Limits.pullback.fst _ _).app _
    (ComposableArrows.mk₀ (Functor.elementsMk _ R (𝟙 _)))

/-- A functor `F` from a category to prestacks is *fully faithful as a functor of
infinity-categories* if for all objects `X` and `Y` the map from the discrete simplicial set of
morphisms `X ⟶ Y` to the space of maps over animated algebras from `F X` to `F Y` is an
equivalence: each component of that space is contractible and comes from exactly one morphism.

See more: standard textbooks
Convention: a functor from a category to the infinity-category of prestacks is given strictly; the discrete simplicial set of morphisms is the coproduct of points indexed by them. -/
def IsFullyFaithfulToPrestacks {C : Type w} [Category.{u} C] (F : C ⥤ Prestack k) : Prop :=
  ∀ X Y : C, InfinityCat.IsEquivalence
    (Limits.Sigma.desc fun f : ULift.{u + 1} (X ⟶ Y) => eHomEquiv SSet.{u + 1} (F.map f.down))

end DerivedGeometry
