/-
The degree n part of the LMO invariant on brackets of matchings.
-/
import Canon.Export.FiniteType.MatchingBracket
import Canon.Export.FiniteType.MatchingClass
import Canon.Jacobi.BaseChange
import Canon.LMO.ZInvariant
import Canon.Manifold3.FiniteType

/-!
# The LMO invariant on brackets of matchings

The part of degree `n` of the LMO invariant sends the bracket of a matching of `2 n` Y-graphs to
the trivalent graph of the matching.
-/

open scoped Manifold

namespace Export

open Jacobi

/-- **The LMO invariant on matched Y-graph brackets.** The LMO invariant of oriented integral
homology spheres has one value at each, with rational coefficients, so it extends to one linear
map `Z` on the rational vector space spanned by their classes. The part of degree `n` of `Z`
vanishes on the step `2 n + 1` of the filtration by Y-graphs, and every fixed-point-free
involution `τ` of the legs of `2 n` Y-graphs has a bracket, and for every bracket `x` of this
matching the value at `x` is `c_n` times the trivalent graph glued as `τ` prescribes, the leading value `c_n` at the
parameters `-1` and `1` being `1`.

Catalogue: qt-thm-w-export-linearcombination-lmo-matchingbracket
Convention: `c_n` is written as its value `1`; the text's premises (invariance under change of presentation, weight compatibility, vanishing on the filtration) are theorems, so concluded or left to the proof, not assumed; the cyclic order at a vertex is `(i, 0)`, `(i, 1)`, `(i, 2)`. -/
theorem component_lmo_matchingBracket (n : ℕ) :
    ∃ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      (∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        LMO.IsValue M z ↔ z = Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1))) ∧
      Manifold3.yFiltration ℚ (2 * n + 1) ≤
        LinearMap.ker (GradedCompletion.component (Space.degreePart ℚ) n ∘ₗ Z) ∧
      ∀ (τ : Equiv.Perm (Fin (2 * n) × Fin 3)) (hτ : Function.Involutive τ)
        (hne : ∀ a, τ a ≠ a), (∃ x, IsMatchingBracket τ x) ∧ ∀ x, IsMatchingBracket τ x →
          GradedCompletion.component (Space.degreePart ℚ) n (Z x) = matchingClass ℚ τ hτ hne :=
  sorry

end Export
