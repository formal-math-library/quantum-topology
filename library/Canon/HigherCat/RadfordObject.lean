import Canon.HigherCat.DualizableObject
import Canon.HigherCat.GammaComplete

/-!
# Radford objects of a symmetric monoidal 3-category

A 2-dualizable object `x` of a symmetric monoidal 3-category has a dual with an evaluation
`ev` and a coevaluation, and `ev` has a right adjoint `evᴿ`. The adjunction between `ev` and
`evᴿ` has a unit, a 2-morphism from the identity to `evᴿ ∘ ev`, and a counit, a 2-morphism from
`ev ∘ evᴿ` to the identity. The object is a Radford object when this unit and this counit both
have right adjoints. Every 3-dualizable object is a Radford object, and a Radford object is
2-dualizable.

A symmetric monoidal 3-category is a symmetric monoidal complete 3-fold Segal space: a functor
`A` from Segal's category `Γ` to 3-uple simplicial spaces satisfying
`HigherCat.IsSymmetricMonoidalComplete`. As for 2-dualizable objects, everything is read in its
bar construction `HigherCat.deloopingSpace A`, whose 1-morphisms are the objects of `A`, whose
2-morphisms are the 1-morphisms of `A` and whose 3-morphisms are the 2-morphisms of `A`.

## Main definitions

* `HigherCat.IsRadfordObject A x`: `A` is a symmetric monoidal 3-category and its object `x` is
  2-dualizable by a dual whose evaluation has a right adjoint with a unit and a counit that
  both have right adjoints.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- An object `x` of a symmetric monoidal 3-category `A`, a functor from Segal's category `Γ`
to 3-uple simplicial spaces that is a symmetric monoidal complete 3-fold Segal space, is a
Radford object when it is 2-dualizable and the unit and the counit of an adjunction between
its evaluation and a right adjoint of the evaluation both have right adjoints.

The conditions are read in the bar construction of `A`, whose 1-morphisms are the objects of
`A`, composed by the monoidal product, whose 2-morphisms are the 1-morphisms of `A` and whose
3-morphisms are the 2-morphisms of `A`. There are a 1-morphism `x̄` of the bar construction,
the dual, and 2-morphisms `ev` and `coev` of it, such that `x̄` is adjoint to `x` on the side
for which `coev` is the unit and `ev` is the counit, both up to isomorphism of arrows, and `ev`
and `coev` each lie in a chain of adjoints indexed by the integers: these say that `x` is
2-dualizable. Moreover there are a 2-morphism `evᴿ` and 3-morphisms `u` and `v` of the bar
construction such that `evᴿ` is a right adjoint of `ev` by an adjunction whose unit and counit
are isomorphic as arrows to `u` and `v`, so that, up to invertible 3-morphisms, `u` goes from an
identity to `ev` followed by `evᴿ` and `v` goes from `evᴿ` followed by `ev` to an identity,
and `u` and `v` each have a right adjoint among the 3-morphisms, by adjunctions whose units
and counits are 4-morphisms up to the paths of their space.

See more: dsps-dualizable-tensor-categories p.31
See more: dsps-dualizable-tensor-categories p.13
See more: dsps-dualizable-tensor-categories p.14
See more: dsps-dualizable-tensor-categories p.31
See more: dsps-dualizable-tensor-categories p.13
Convention: a predicate on functors from `Γ`, false unless `A` is a symmetric monoidal complete 3-fold Segal space; the dual, evaluation, coevaluation, adjoint of the evaluation, unit and counit are some such data, the source's being unique up to equivalence; all are read in the bar construction. -/
def IsRadfordObject (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3)
    (x : (A.obj (1 : ℕ)).Obj) : Prop :=
  IsSymmetricMonoidalComplete A ∧
  ∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (ev coev evR : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (u v : ((((deloopingSpace A).cells 3) _⦋1⦌) _⦋0⦌) _⦋0⦌),
    IsTwoDualizableObject.IsDualityOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
        ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev) ∧
      IsTwoDualizableObject.HasAdjointChain ((deloopingSpace A).cells 2) ev ∧
      IsTwoDualizableObject.HasAdjointChain ((deloopingSpace A).cells 2) coev ∧
      IsTwoDualizableObject.IsDualityOf ((deloopingSpace A).cells 2) ev evR
        ((deloopingSpace A).cellArrow 2 u) ((deloopingSpace A).cellArrow 2 v) ∧
      (∃ r η ε, IsTwoDualizableObject.IsAdjointPairOf ((deloopingSpace A).cells 3) u r η ε) ∧
      ∃ r η ε, IsTwoDualizableObject.IsAdjointPairOf ((deloopingSpace A).cells 3) v r η ε

end HigherCat
