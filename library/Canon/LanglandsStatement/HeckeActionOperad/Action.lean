import Canon.InfinityCat.CommutativeModule
import Canon.InfinityCat.Dualisable
import Canon.LanglandsStatement.LanglandsFunctor

/-!
# Hecke actions as families over the operations

The half-twisted crystals on the stack of bundles, with those on the local Hecke stacks, form a
family over the operations of Hecke actions: an operation by which a colour acts stands for pull-back
to the Hecke stack, tensor product with the colour and push-forward.  A map `S` from a family `R` to
the crystals on the local Hecke stacks makes the objects of `R` the colours.  They act if this family
is a monoidal infinity-category over the operad of Hecke actions: every operation has a functor,
these depend functorially on the operation, and an object over a tuple of colours is a tuple of
objects over the single colours.  Iteration of Hecke functors, their restriction along diagonals and
their values over disjoint loci are then the composition laws of the operations.

## Main definition

* `LanglandsStatement.IsHeckeAction q qR colours units`: the objects of `R` act on the half-twisted
  crystals on the stack of bundles, with the given units.
-/

universe u

open CategoryTheory CartesianMonoidalCategory Limits Simplicial InfinityCat AlgebraicGeometry
  ClassicalLanglands

namespace LanglandsStatement

/-- The laws of an action over the operad of Hecke actions, for a family `q` of objects over colours,
scalars and a module and the family `qR` of its colours.

Every operation on colours has a functor, composites have composite functors, and an object over a
tuple of colours is a tuple of objects over its members.  So it is for the operations on the module:
the colours of a value are the value of the colours, and an object over a tuple is one over its
colours, one over its scalars and one over the module alone.  A unit for `n` is an object over one
Hecke colour with `n + 1` labels and acts by pullback along the projection.  The map to the fibre
product of the bases is an isofibration, so that its fibres are homotopy fibres: a condition on the
model only. -/
def IsHeckeAction.Laws {A R : SSet.{u + 1}} (q : A ⟶ nerve HeckeActionOperad.{u + 1})
    (qR : R ⟶ nerve FactorisationOperad.{u + 1}) (colours : A ⟶ R)
    (units : ℕ → R _⦋0⦌ → Prop) : Prop :=
  ∃ h : colours ≫ qR = q ≫ nerveMap HeckeActionOperad.algebraPart,
    IsIsofibration (pullback.lift colours q h :
      A ⟶ pullback qR (nerveMap HeckeActionOperad.algebraPart)) ∧
    IsCoCartesianFibration qR ∧
    (∀ {P : FactorisationOperad.{u + 1}} {Y : Fin P.index.card → FactorisationOperad.{u + 1}}
      (f : ∀ i, P ⟶ Y i), IsOperatorTuple FactorisationOperad.toFinPtd f →
        ∃ F : ∀ i, (fibre qR (nerveEquiv.symm P) : SSet.{u + 1}) ⟶ fibre qR (nerveEquiv.symm (Y i)),
          (∀ i, IsAssociatedFunctor qR (nerve.edgeMk (f i)) (F i)) ∧ IsEquivalence (Pi.lift F)) ∧
    IsCoCartesianFibration q ∧
    (∀ e : A _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge qR (colours.app _ e)) ∧
    (∃ (C : SSet.{u + 1}) (qC : C ⟶ NFin.{u + 1}) (scalars : A ⟶ C)
      (hC : scalars ≫ qC = q ≫ nerveMap HeckeActionOperad.scalarPart),
      IsSymmetricMonoidal qC ∧
      (∀ e : A _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge qC (scalars.app _ e)) ∧
      ∀ {X : HeckeActionOperad.{u + 1}} {n : ℕ} (f : X ⟶ HeckeActionOperad.moduleObject n),
        (∀ a, f.act a = none) → (∀ i, f.scalars i ≠ .marked ()) → Function.Bijective f.label →
          ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{u + 1}) ⟶
              fibre q (nerveEquiv.symm (HeckeActionOperad.moduleObject n)),
            IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence
              (lift (fibreMapOver (nerveMap HeckeActionOperad.algebraPart) colours h _)
                (lift (fibreMapOver (nerveMap HeckeActionOperad.scalarPart) scalars hC _) F))) ∧
    (∀ (n : ℕ) (v : R _⦋0⦌), units n v →
      qR.app _ v = nerveEquiv.symm (HeckeActionOperad.heckeObject.{u + 1} n).points) ∧
    IsUnitalAt q colours units

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ}

/-- The *Hecke action* on the half-twisted crystals on the stack of bundles.  The monoidal functor
`S` carries the objects of `R` to half-twisted crystals on the local Hecke stacks, and these act by
pull-back to the Hecke stack, tensor product and push-forward: the family `q` of these crystals over
the operations has a functor for every operation, and composites of operations have composite
functors.  So for every number of labels a colour and a crystal on bundles give a crystal on bundles
with these points, and acting twice is acting by the convolution.  The colours that satisfy `units`,
if there are any, act by pullback along the projection.

For `S` the identity the crystals on the local Hecke stacks themselves act, and for `S` the Satake
functor the representations of the dual group do, as in *Proof of the geometric Langlands conjecture
I*, 1.2.1 (p. 10).  The maps `q` and `colours` are fixed by `S`.

See more: gaitsgory-outline-gl2 p.34
Convention: coherent associativity is functoriality over the category of operations; the units are given by a predicate on colours with a number of labels, empty for the source's non-unital action; any family with a monoidal functor to the half-twisted crystals on the local Hecke stacks may act, and that these act by pull-push is a theorem; finite sets of points for Ran(X); an action as in Lurie, Higher Algebra, 2.1.2.13: a monoidal infinity-category over an operad, here that of Hecke actions; tuples without a module are read in `qR` and among the scalars, which carry the linearity of DG categories. -/
def IsHeckeAction {R : SSet.{u + 1}} {S : R ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (q : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ nerve HeckeActionOperad.{u + 1})
    (qR : R ⟶ nerve FactorisationOperad.{u + 1})
    (colours : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ R)
    (units : ℕ → R _⦋0⦌ → Prop) : Prop :=
  q = pullback.fst _ S ≫ globalAutomorphicFamily.proj @χ hχ ∧ colours = pullback.snd _ S ∧
    S ≫ automorphicFamily.proj k H X = qR ∧
    (∀ e, IsCoCartesianEdge qR e →
      IsCoCartesianEdge (automorphicFamily.proj k H X) (S.app _ e)) ∧
    IsHeckeAction.Laws q qR colours units

end LanglandsStatement
