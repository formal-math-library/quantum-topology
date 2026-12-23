/-
The invariant of a closed 3-manifold that collects its Massey products of one length.
-/
import Canon.AlgebraicTopology.CapProduct
import Canon.Export.Manifold.Orientation
import Canon.GroupTheory.LowerCentralQuotient
import Canon.Lemmas.GroupHomology.SingularTwo
import Canon.TopManifold.Closed
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# The Massey invariant of a closed 3-manifold

Let `M` be a closed oriented 3-manifold, `π = π₁(M)` and `p : F → π` a homomorphism of a free group
that induces an isomorphism `F / F_n ≅ π / π_n`.  Then there is an exact sequence
`H₂(M) → F_n / F_{n+1} → π_n / π_{n+1} → 0`, and by Poincaré duality its first map is a homomorphism
from `H¹(M)` to `F_n / F_{n+1}`, an element of `H ⊗ L_n(H)` for `H = H₁(M)`.  Its coordinates are
the Massey products of `n` classes of `H¹(M)`.

## Main definitions

* `FurtherTheorems.TreeLevel.IsMasseyInvariant p k w μ`: `μ` is the invariant `μ_n(M, p)`, where
  `n = k + 1` and `w` is the fundamental class of `M`.
-/

open AlgebraicTopology groupHomology TopManifold

namespace FurtherTheorems.TreeLevel

variable {M : Type} [TopologicalSpace M] {x : M} {F : Type} [Group F]

/-- The class `v` in `H₂(π; ℤ)`, where `π = π₁(M, x)`, is the image of the class `y` in `H₂(M; ℤ)`
under the natural homomorphism (Hopf): a singular triangle becomes the pair of the loops through its
edges.  The pair has the later edge first, as products of loops in Mathlib, which turns the triangle
over; hence the sign. -/
def IsHopfImage (y : (singularHomologyB ℤ 2).obj (TopCat.of M))
    (v : H2 (Rep.trivial ℤ (FundamentalGroup M x) ℤ)) : Prop :=
  ∃ (c : LinearMap.ker (singularChainBoundary M 2)) (q : ∀ a, Path x a),
    cycleClass ℤ (singularChainComplexB ℤ M) 2
      ((singularChainLinearEquivFinsupp ℤ M 2).symm c) = y ∧
    v = -singularClass (FundamentalGroup.edgeLabel q) (FundamentalGroup.isEdgeLabel_edgeLabel q) c

/-- The element `a` of `F_n / F_{n+1}`, where `n = k + 1`, is the image of the class `z` in
`H₂(F / F_n; ℤ)` under the map of Stallings' exact sequence
`H₂(F) → H₂(F / F_n) → F_n / F_{n+1} → H₁(F)`: with an element `s g` of every coset `g`, the cycle
`∑ c_{g,h} (g, h)` goes to the product of the `(s(g) s(h) s(gh)⁻¹) ^ c_{g,h}`. -/
def IsStallingsImage (k : ℕ)
    (z : H2 (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ))
    (a : Additive (Group.lowerCentralPiece F k)) : Prop :=
  ∃ (c : cycles₂ (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ))
    (s : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k → F)
    (K : ((F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
      (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) →₀ ℤ) →+ Additive (Group.lowerCentralPiece F k)),
    H2π _ c = z ∧ (∀ g, QuotientGroup.mk (s g) = g) ∧
    (∀ g h, (K (Finsupp.single (g, h) 1)).toMul.1 =
      QuotientGroup.mk (s g * s h * (s (g * h))⁻¹)) ∧
    K c.1 = a

/-- The element `a` of `F_n / F_{n+1}`, where `n = k + 1`, is the image of the class `y` in
`H₂(M; ℤ)` under the first map of the exact sequence
`H₂(M) → F_n / F_{n+1} → π_n / π_{n+1} → 0` of an `n`-equivalence `p : F → π = π₁(M, x)`: the
composite of `H₂(M) → H₂(π) → H₂(π / π_n) ≅ H₂(F / F_n)` and the map to `F_n / F_{n+1}`. -/
def IsLowerCentralImage (p : F →* FundamentalGroup M x) (k : ℕ)
    (y : (singularHomologyB ℤ 2).obj (TopCat.of M))
    (a : Additive (Group.lowerCentralPiece F k)) : Prop :=
  ∃ (v : H2 (Rep.trivial ℤ (FundamentalGroup M x) ℤ))
    (z : H2 (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ)),
    IsHopfImage y v ∧
    groupHomology.map
        (QuotientGroup.mk' ((⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k))
        (trivialResHom _) 2 v =
      groupHomology.map (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap _ k))
        (trivialResHom _) 2 z ∧
    IsStallingsImage k z a

/-- The homomorphism `μ : H¹(M; ℤ) → F_n / F_{n+1}`, with `n = k + 1`, is the **Massey invariant**
`μ_n(M, p)` of the closed 3-manifold `M` with the fundamental class `w` and of the homomorphism
`p : F → π = π₁(M, x)` of a free group, which induces an isomorphism `F / F_n ≅ π / π_n`.  It is the
first map of the exact sequence `H¹(M) → F_n / F_{n+1} → π_n / π_{n+1} → 0`, which Poincaré duality
`H¹(M) ≅ H₂(M)` makes of the sequence of `p`.

See more: garoufalidis-levine-tree-level-invariants p.5
See more: garoufalidis-levine-tree-level-invariants p.20
Convention: an element of H ⊗ L_n(H) is a map from H¹(M), the dual of H, to L_n(H) = F_n/F_{n+1}; coefficients are integers; k is n - 1, with n ≥ 2 as for Massey products; F has finite rank, as M is compact, and M is connected; the sign is that of the formula by Massey products. -/
structure IsMasseyInvariant (p : F →* FundamentalGroup M x) (k : ℕ)
    (w : (singularHomologyB ℤ 3).obj (TopCat.of M))
    (μ : singularCohomologyB ℤ M ℤ 1 →+ Additive (Group.lowerCentralPiece F k)) : Prop where
  isClosedManifold : IsClosedManifold 3 M
  pathConnectedSpace : PathConnectedSpace M
  /-- The class `w` is the fundamental class for an orientation of `M`. -/
  exists_isFundamentalClass : ∃ o, Export.Manifold.IsFundamentalClass (n := 3) o w
  isFreeGroup : IsFreeGroup F
  one_le : 1 ≤ k
  /-- The homomorphism `p` is an `n`-equivalence. -/
  bijective : Function.Bijective
    (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap _ k))
  /-- The value on `u` is the image of the Poincaré dual of `u`. -/
  exists_isCapProduct : ∀ u, ∃ y, IsCapProduct (p := 2) (q := 1) u w y ∧
    IsLowerCentralImage p k y (μ u)

end FurtherTheorems.TreeLevel
