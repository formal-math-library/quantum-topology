/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hopf.FDRep.Pivotal
import Canon.Hopf.Integral
import Canon.SimplicialComplex.Stellar
import Canon.StateSum.Invariant
import Mathlib.CategoryTheory.Simple

/-!
# Involutory Hopf algebras give invariants of 3-manifolds

The statement of Barrett and Westbury's Proposition 6.8: the finite-dimensional representations
of a finite-dimensional involutory Hopf algebra whose dimension is not zero in the ground field,
with the pivotal structure of the pivotal element `1`, form a finite semisimple spherical
category of non-zero dimension, so that its state sum is an invariant of oriented singular
3-manifolds, closed oriented piecewise-linear 3-manifolds among them.
-/

open CategoryTheory MonoidalCategory

universe u v w

namespace Hopf.FDRep

/-- **Involutory Hopf algebras give 3-manifold invariants** (Barrett–Westbury,
Proposition 6.8).  Let `A` be a finite-dimensional Hopf algebra over a field `k` whose antipode
is an involution and whose dimension is not zero in `k`, and suppose that the endomorphisms of
every simple finite-dimensional representation of `A` are the scalars.  Then `1` is a pivotal
element of `A`, and for the pivotal structure that it determines on the category of
finite-dimensional representations of `A`:

* the category is an additive spherical category;
* it is a finite semisimple spherical category in the sense of Barrett and Westbury;
* its unit object is simple, and an object is simple exactly when its endomorphisms are the
  scalars;
* the dimension of the category, the sum over the isomorphism classes of simple representations
  of the square of the dimension of a representation of the class, is not zero in `k`;
* for two sets `J` and `J'` of simple representations, each containing exactly one
  representation from each isomorphism class of simple representations, the state sum with
  labels `J`, as a function of a complex whose vertices carry a total order together with the
  set of its positively ordered tetrahedra, is an invariant of oriented singular 3-manifolds
  under orientation-preserving piecewise-linear homeomorphism, closed oriented piecewise-linear
  3-manifolds among them; and on every oriented singular 3-manifold it equals the state sum
  with labels `J'`: the invariant does not depend on the simple representations chosen.

Catalogue: qt-prop-finite-dimensional-involutory-hopf-algebras-give-3-manifold
First proved or stated (we believe): Barrett, Westbury (1996), Invariants of piecewise-linear 3-manifolds. -/
theorem isPLInvariant_invariant_of_isInvolutory {k : Type u} [Field k] {A : Type v} [Ring A]
    [HopfAlgebra k A] [Module.Finite k A] (hinv : Hopf.IsInvolutory k A)
    (hdim : (Module.finrank k A : k) ≠ 0)
    (hsplit : ∀ M : Hopf.FDRep k A, Simple M → IsSimpleObject k M) :
    ∃ hg : Hopf.IsPivotalElem k (1 : A),
      letI := Hopf.FDRep.pivotalCategory hg
      ∃ _ : IsAdditiveSpherical k (Hopf.FDRep k A),
      IsFiniteSemisimpleSpherical k (Hopf.FDRep k A) ∧
      Simple (𝟙_ (Hopf.FDRep k A)) ∧
      (∀ M : Hopf.FDRep k A, Simple M ↔ IsSimpleObject k M) ∧
      IsAdditiveSpherical.categoryDim k (Hopf.FDRep k A) ≠ 0 ∧
      ∀ J J' : Set {X : Hopf.FDRep k A // IsSimpleObject k X},
        (∀ X : Hopf.FDRep k A, IsSimpleObject k X →
          ∃! a : {X : Hopf.FDRep k A // IsSimpleObject k X},
            a ∈ J ∧ Nonempty (X ≅ (a : Hopf.FDRep k A))) →
        (∀ X : Hopf.FDRep k A, IsSimpleObject k X →
          ∃! a : {X : Hopf.FDRep k A // IsSimpleObject k X},
            a ∈ J' ∧ Nonempty (X ≅ (a : Hopf.FDRep k A))) →
        PreAbstractSimplicialComplex.IsPLInvariant
            (fun (V : Type w) (_ : LinearOrder V) (M : PreAbstractSimplicialComplex V)
              (P : Set (Fin 4 → V)) => StateSum.invariant k J M P) ∧
          ∀ (V : Type w) [LinearOrder V] (M : PreAbstractSimplicialComplex V)
            (P : Set (Fin 4 → V)), M.IsSingularManifold → M.IsOrientation P →
            StateSum.invariant k J M P = StateSum.invariant k J' M P :=
  sorry

end Hopf.FDRep
