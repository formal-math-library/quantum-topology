/-
The partition function of the untwisted finite gauge theory, as a complex number.
-/
import Canon.FiniteGauge.PrincipalBundle
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Complex.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The complex partition function of untwisted finite gauge theory

In the untwisted theory every principal bundle has classical action `1`, so the path integral
over the bundles of a closed manifold is the total mass of their isomorphism classes, each bundle
`P` weighing `1 / #Aut P`.  The path integrals of the twisted theories are complex numbers; this
file defines the untwisted one among them.

## Main definitions

* `FiniteGauge.untwistedPartitionFunction`: the complex number `Z_X`, the sum of the masses
  `1 / #Aut P` over the isomorphism classes of principal bundles.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

/-- The partition function `Z_X` of the untwisted gauge theory with group `Γ` on the space `X`,
a complex number: the total mass of the set of isomorphism classes of principal `Γ`-bundles
over `X` for the measure that gives the class of a bundle `P` the mass `1 / #Aut P`, where
`Aut P` is the group of the automorphisms of `P` over the identity of `X`.  It is the sum of
these masses over the classes; isomorphic bundles have equally many automorphisms, so the mass
is a function of the class.

See more: freed-quinn-finite-gauge-group p.11
See more: freed-quinn-finite-gauge-group p.10
Convention: defined for every group and every topological space, no orientation or smooth structure being used; off finite groups and compact manifolds a bundle with infinitely many automorphisms counts 0, and the sum is 0 when infinitely many classes count a non-zero number. -/
noncomputable def untwistedPartitionFunction (Γ : Type v) [Group Γ] (X : Type u)
    [TopologicalSpace X] : ℂ :=
  ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
    Quotient.lift (fun P : PrincipalBundleB Γ X => 1 / (Nat.card (Aut P) : ℂ))
      (fun P Q (h : IsIsomorphic P Q) => h.elim fun e =>
        congrArg (fun n : ℕ => 1 / (n : ℂ)) (Nat.card_congr e.conjAut.toEquiv)) c

end FiniteGauge
