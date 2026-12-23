/-
The finite type degree of the parts of the LMO invariant.
-/
import Canon.LMO.ZInvariant
import Canon.Jacobi.BaseChange
import Canon.Manifold3.FiniteType

/-!
# The parts of the LMO invariant are of finite type

The part of the LMO invariant with `2N` trivalent vertices vanishes on the terms of the Y-graph
filtration above `2N`.
-/

open scoped Manifold

namespace Export

open Jacobi

/-- **The degree `N` part of the LMO invariant is of finite type of degree `2N`.** There is a
linear map on the rational vector space spanned by the classes of oriented integral homology
spheres that sends the class of each sphere to its LMO invariant, and for every such map `Z`,
whenever `2N < d`, the part of degree `N` of `Z` vanishes on the `d`-th term of the Y-graph
filtration. The invariance of the elements `Ω_n` of framed links, which makes the invariant
well defined, is part of what is claimed and is not assumed.

Catalogue: qt-thm-w-export-ygraphfiltration-le-ker-lmo
Convention: `Manifold3.yFiltration` is by definition spanned by the alternating sums over `d` disjoint Y-graphs, so (i) needs no hypothesis; (ii) is not assumed and (iii) defines `Z`; a series of trivalent graphs has at index `N` its part with `2N` vertices. -/
theorem yFiltration_le_ker_lmo :
    (∃ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      ∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier),
        LMO.IsValue M (Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)))) ∧
      ∀ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
        (∀ (M : BordismB.ClosedOrientedManifold 3)
          (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier),
          LMO.IsValue M (Space.Completed.baseChange (algebraMap ℚ ℂ)
            (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)))) →
        ∀ N d : ℕ, 2 * N < d → Manifold3.yFiltration ℚ d ≤
          LinearMap.ker (GradedCompletion.component (Space.degreePart ℚ) N ∘ₗ Z) :=
  sorry

end Export
