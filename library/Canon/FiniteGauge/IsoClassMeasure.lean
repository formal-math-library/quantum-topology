/-
The groupoid cardinality measure on the isomorphism classes of principal bundles.
-/
import Canon.FiniteGauge.PartitionFunction

/-!
# The measure on the isomorphism classes of principal bundles

Freed and Quinn weigh a principal bundle `P` with finite structure group by `1 / #Aut P`.
Isomorphic bundles have isomorphic groups of automorphisms, so this weight is a function on the
set of the isomorphism classes of bundles; the partition function of the untwisted theory is the
total weight of that set.

## Main definitions

* `FiniteGauge.isoClassMeasure c`: the weight of the isomorphism class `c` of bundles.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

/-- **The groupoid cardinality measure** on the set `C̄_M` of the isomorphism classes of principal
`Γ`-bundles over `M`: the class `[P]` of a bundle `P` has the measure `µ_P = 1 / #Aut P`, the
reciprocal of the order of the group of the automorphisms (gauge transformations) of `P`. The
value does not depend on the bundle chosen in the class, because isomorphic bundles have
isomorphic groups of automorphisms; the measure `µ` on the collection `C_M` of all bundles gives a
bundle the weight of its class.

See more: freed-quinn-finite-gauge-group p.9
Convention: a rational number, defined for every group `Γ` and topological space `M`; outside the source's domain of finite groups and manifolds a class of bundles with infinitely many automorphisms has measure `0`; the automorphisms are those over the identity of `M`, the group `Aut P` of the category `FiniteGauge.PrincipalBundleB Γ M`. -/
noncomputable def isoClassMeasure {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]
    (c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) : ℚ :=
  Quotient.lift PrincipalBundleB.mass
    (fun P Q (h : IsIsomorphic P Q) => h.elim fun e =>
      congrArg (fun n : ℕ => 1 / (n : ℚ)) (Nat.card_congr e.conjAut.toEquiv)) c

end FiniteGauge
