import Canon.Lemmas.TwistedAlexander.LiftedChains

/-!
# Homology with local coefficients

Let `X` be a topological space with base point `x₀`, let `π = π₁(X, x₀)` be its fundamental
group and `X̃` its universal cover, on which `π` acts by deck transformations.  For a
representation `A` of `π` over a commutative ring `k` (for `k = ℤ`: a left `ℤπ`-module), the
homology of `X` with local coefficients in `A` is the homology of the complex
`S_*(X; A) = S_*(X̃) ⊗_{kπ} A`, where `S_*(X̃)` is the singular chain complex of `X̃` with
coefficients in `k`.

The singular chains of the universal cover are taken in the form of
`AlgebraicTopology.universalCoverChains`: a singular simplex of `X̃` is a singular simplex `σ`
of `X` together with the point of `X̃` over the vertex `0` of `σ` at which it starts, and that
point is a homotopy class of paths in `X` from `x₀` to the vertex.  The tensor product over the
group ring appears as the module of coinvariants of `π` on `A ⊗ S_n(X̃)`, as in Mathlib's group
homology: the classes of `g a ⊗ g s` and `a ⊗ s` agree, which is the relation
`z g ⊗ a = z ⊗ g a` for the right action `z g = g⁻¹ z` on the chains.

## Main definitions

* `AlgebraicTopology.localCoefficientHomology k X x₀ A n`: the module `H_n(X; A)`.
-/

universe u

namespace AlgebraicTopology

/-- The *homology with local coefficients* `H_n(X; A)` of a space `X` with base point `x₀`, for
a representation `A` of the fundamental group `π = π₁(X, x₀)` over a commutative ring `k`; for
`k = ℤ` such a representation is a left module over the group ring `ℤπ`.  It is the `n`-th
homology of the complex `S_*(X; A) = S_*(X̃) ⊗_{kπ} A`, where `S_*(X̃)` is the singular chain
complex of the universal cover `X̃` of `X`, a complex of modules over the group ring through
the deck transformations.  The term of degree `n` of `S_*(X; A)` is the module of coinvariants
of `π` on `A ⊗ S_n(X̃)`, in which `g a ⊗ g s` and `a ⊗ s` have the same class, and the
differential is induced by the singular boundary operator; the homology is a module over `k`
only.  The complex is defined for every pointed space: only the path component of `x₀` enters,
and a space without a universal cover has the same lifted simplices.

Convention: S_*(X̃) is the singular chain complex of the universal cover on the simplices (σ, c), c a path class from x₀ to the vertex 0 of σ; Mathlib's π₁ has g * h = h·g (h first) and acts by g • (σ, c) = (σ, g⁻¹·c), the corresponding right action being z g = g⁻¹ • z; k = ℤ is the classical case.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.111.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.3.6; Friedl–Nagel–Orson–Powell, A
survey of the foundations of four-manifold theory, arXiv:1910.07372, Definition A.2; Seong, A Torres
formula for twisted Reidemeister torsion, arXiv:2412.00080, Definition 2.1
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.110.
See more: Friedl–Nagel–Orson–Powell, A survey of the foundations of four-manifold theory,
arXiv:1910.07372, Definition A.2; Löh, Group Cohomology & Bounded Cohomology -/
noncomputable def localCoefficientHomology (k : Type u) [CommRing k] (X : Type u)
    [TopologicalSpace X] (x₀ : X) (A : Rep.{u} k (FundamentalGroup X x₀)) (n : ℕ) :
    ModuleCat.{u} k :=
  ((universalCoverChains k X x₀).coinvariantsTensorObj A).homology n

end AlgebraicTopology
