/-
The partition function of the untwisted finite gauge theory on a closed manifold.
-/
import Canon.FiniteGauge.PrincipalBundle
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Conj
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The partition function of untwisted finite gauge theory

Each principal bundle is counted with the mass `1 / #Aut P`; the partition function of a space
is the total mass of its isomorphism classes of bundles.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The mass `1 / #Aut P` of a principal bundle `P`, a rational number; it is `0` when `P` has
infinitely many automorphisms. -/
noncomputable def PrincipalBundleB.mass (P : PrincipalBundleB Γ X) : ℚ :=
  1 / (Nat.card (Aut P) : ℚ)

variable (Γ X)

/-- The partition function of the untwisted gauge theory with group `Γ` on the space `X`: the
sum, over the isomorphism classes of principal `Γ`-bundles `P` over `X`, of `1 / #Aut P`, where
`Aut P` is the group of automorphisms of `P` over the identity of `X`.  A bundle with
infinitely many automorphisms contributes `0`, and the sum is `0` when infinitely many classes
contribute a non-zero number; neither happens for a finite group `Γ` and a compact manifold `X`.

See more: freed-quinn-finite-gauge-group p.11 ; freed-quinn-finite-gauge-group p.9
Convention: a rational number, defined for every group and space; outside the source's domain of finite groups and compact manifolds a bundle with infinitely many automorphisms counts 0, and the sum is 0 when infinitely many classes count a non-zero number. -/
noncomputable def partitionFunction : ℚ :=
  ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
    Quotient.lift PrincipalBundleB.mass
      (fun P Q (h : IsIsomorphic P Q) => h.elim fun e =>
        congrArg (fun n : ℕ => 1 / (n : ℚ)) (Nat.card_congr e.conjAut.toEquiv)) c

end FiniteGauge
