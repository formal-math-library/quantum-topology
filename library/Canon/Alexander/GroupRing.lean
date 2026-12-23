/-
Abelianisation maps onto the infinite cyclic group and the ring homomorphism to the Laurent
polynomials that such a map induces on the integral group ring.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Abelianisation onto `⟨t⟩`

The group of a knot has infinite cyclic abelianisation.  A homomorphism from the group onto
`⟨t⟩` which is the abelianisation followed by an isomorphism with `⟨t⟩` is an *abelianisation
map*; it induces a homomorphism of the integral group ring to `ℤ[t, t⁻¹]`, along which Fox
derivatives and twisted chain complexes become matrices of Laurent polynomials.

## Main definitions

* `Alexander.IsAbelianizationMap φ`: `φ` identifies the abelianisation of its source with the
  infinite cyclic group.
* `Alexander.groupRingHom ψ`: the ring homomorphism `ℤ[G] → ℤ[T;T⁻¹]` induced by `ψ`.
-/

open LaurentPolynomial

namespace Alexander

variable {G : Type*} [Group G]

/-- The homomorphism `φ` from `G` to the infinite cyclic group `⟨t⟩` (written
`Multiplicative ℤ`, with `t` the element `1`) is an **abelianisation map**: it is onto and its
kernel is the commutator subgroup, so that it is the quotient map `G → G / [G, G]` followed by
an isomorphism of this quotient with `⟨t⟩`.  A group has such a map exactly when its
abelianisation is infinite cyclic, and then it has two, which differ by `t ↦ t⁻¹`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.362.
See more: Druţu, Kapovich, Geometric Group Theory, Proposition 5.22; Bays, Geometrische Gruppentheorie
I, Definition 1.7
Convention: `G` is any group; for a knot it is the group of the complement, and neither of the two identifications of the abelianised group with `⟨t⟩` is preferred. -/
def IsAbelianizationMap (φ : G →* Multiplicative ℤ) : Prop :=
  Function.Surjective φ ∧ φ.ker = commutator G

/-- The monoid homomorphism `g ↦ t ^ ψ g` from a group to the Laurent polynomial ring attached to
a homomorphism `ψ` to the infinite cyclic group. -/
noncomputable def tpow (ψ : G →* Multiplicative ℤ) : G →* LaurentPolynomial ℤ :=
  (AddMonoidAlgebra.of ℤ ℤ).comp ψ

/-- The **ring homomorphism induced on the group ring** by a homomorphism `ψ` from `G` to the
infinite cyclic group `⟨t⟩`: the homomorphism `ℤ[G] → ℤ[t, t⁻¹]` that takes the finite sum
`∑ a_g g` to `∑ a_g t ^ ψ g`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.362.
See more: Druţu, Kapovich, Geometric Group Theory, Proposition 5.22; Bays, Geometrische Gruppentheorie
I, Definition 1.7
Convention: `ψ` is any homomorphism to `⟨t⟩`, not only an abelianisation map; the values are kept in `ℤ[t, t⁻¹]`, inside the field of rational functions. -/
noncomputable def groupRingHom (ψ : G →* Multiplicative ℤ) :
    MonoidAlgebra ℤ G →+* LaurentPolynomial ℤ :=
  (MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) G (tpow ψ)).toRingHom

end Alexander
