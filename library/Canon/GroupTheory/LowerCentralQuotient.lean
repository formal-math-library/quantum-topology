/-
The quotients of a group by the terms of its lower central series, and their graded pieces.
-/
import Canon.Algebra.Lie.FreeGraded
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.Nilpotent

/-!
# The nilpotent quotients of a group

For a group `G` write `Γ_1 G = G` and `Γ_{j+1} G = [G, Γ_j G]`; in Mathlib's numbering `Γ_{k+1} G`
is `(⊤ : Subgroup G).lowerCentralSeries k`.  A homomorphism of groups induces homomorphisms of
the quotients `G ⧸ Γ_{k+1} G`, by `Group.lowerCentralSeries_le_comap`.  The kernel of
`G ⧸ Γ_{k+2} G → G ⧸ Γ_{k+1} G` is the abelian group `Γ_{k+1} G / Γ_{k+2} G`; for a free group
it is the part of degree `k + 1` of the free Lie ring, iterated commutators of basis elements corresponding to iterated brackets of generators.

## Main definitions

* `Group.lowerCentralPiece G k`: the subgroup `Γ_{k+1} G / Γ_{k+2} G` of `G ⧸ Γ_{k+2} G`.
* `FreeGroupBasis.IsLieClassEquiv b k Φ`: `Φ` is the canonical isomorphism
  `Γ_{k+1} F / Γ_{k+2} F ≅ L_{k+1}` of a free group `F` with basis `b`.
-/

namespace Group

variable (G : Type*) [Group G]

/-- The subgroup `Γ_{k+1} G / Γ_{k+2} G` of `G ⧸ Γ_{k+2} G`: the image of `Γ_{k+1} G`.

See more: garoufalidis-levine-tree-level-invariants p.8
Original citation: Magnus, Karrass, Solitar, Combinatorial Group Theory.
See more: Wade, The lower central series of a right-angled Artin group, arXiv:1109.1722, §2 and Theorem
6.3; Darné, Milnor invariants of braids and welded braids up to homotopy; Satoh, A survey of the
Johnson homomorphisms, arXiv:1204.0876, Definition 3.2
Convention: Γ_{k+1} is Mathlib's lower central series of index k, so the piece with k = 0 is the abelianisation, inside G ⧸ Γ_2. -/
def lowerCentralPiece (k : ℕ) : Subgroup (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :=
  ((⊤ : Subgroup G).lowerCentralSeries k).map
    (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1)))

variable {G} {K : Type*} [Group K]

/-- A homomorphism maps each term of the lower central series into the term of the same index, so
that `QuotientGroup.map` gives the induced homomorphisms of the quotients. -/
theorem lowerCentralSeries_le_comap (f : G →* K) (k : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries k ≤ ((⊤ : Subgroup K).lowerCentralSeries k).comap f := by
  rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_lowerCentralSeries]
  exact Subgroup.lowerCentralSeries_mono k le_top

end Group

namespace FreeGroupBasis

open scoped commutatorElement

variable {X G : Type*} [Group G]

/-- The iterated commutator of basis elements with a given bracketing pattern: a generator `x`
gives the basis element `b x`, and a product of two patterns gives the commutator
`⁅u, v⁆ = u * v * u⁻¹ * v⁻¹` of their elements. -/
def commutatorMonomial (b : FreeGroupBasis X G) : FreeMagma X → G
  | .of x => b x
  | .mul m n => ⁅commutatorMonomial b m, commutatorMonomial b n⁆

/-- The additive equivalence `Φ` is the canonical isomorphism between `Γ_{k+1} G / Γ_{k+2} G`
and the part `L_{k+1}` of bracket length `k + 1` of the free Lie ring on the basis of the free
group `G`: it sends the class of every iterated commutator of `k + 1` basis elements to the
iterated bracket of the same generators with the same bracketing.  These classes generate the
group, so that there is at most one such `Φ`.

Original citation: Magnus, Karrass, Solitar, Combinatorial Group Theory.
See more: Wade, The lower central series of a right-angled Artin group, arXiv:1109.1722, §2 and Theorem
6.3; Darné, Milnor invariants of braids and welded braids up to homotopy; Satoh, A survey of the
Johnson homomorphisms, arXiv:1204.0876, Definition 3.2
See more: garoufalidis-levine-tree-level-invariants p.8
Convention: a relation on Φ; Γ_{k+1} is Mathlib's lower central series of index k, the commutator is ⁅u, v⁆ = u v u⁻¹ v⁻¹, and the free Lie ring is Mathlib's free Lie algebra over ℤ on the index type of the basis. -/
def IsLieClassEquiv (b : FreeGroupBasis X G) (k : ℕ)
    (Φ : Additive (Group.lowerCentralPiece G k) ≃+ FreeLieAlgebra.gradedPart ℤ X (k + 1)) :
    Prop :=
  ∀ (m : FreeMagma X) (y : Group.lowerCentralPiece G k), m.length = k + 1 →
    (y : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) =
        QuotientGroup.mk (b.commutatorMonomial m) →
      (Φ (Additive.ofMul y) : FreeLieAlgebra ℤ X) = FreeLieAlgebra.monomial ℤ X m

end FreeGroupBasis
