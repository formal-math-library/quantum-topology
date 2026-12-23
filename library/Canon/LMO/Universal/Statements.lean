import Canon.LMO.ZInvariant
import Canon.Jacobi.BaseChange
import Canon.Manifold3.FiniteType

/-!
# The LMO invariant is a universal finite type invariant of integral homology spheres

The part of the LMO invariant with at most `d` trivalent vertices is a finite type invariant of
degree `d` for the filtration by Y-graphs, and every rational finite type invariant of degree `d`
factors through it.
-/

open scoped Manifold

namespace LMO

open Jacobi

/-- **Universality of the LMO invariant.** Every integral homology 3-sphere `M` has a value of
the LMO invariant `Z^LMO(M)` (`LMO.IsValue`), and the invariant of integral homology 3-spheres has
rational coefficients and extends linearly: there is a linear map `Z` from the free rational
module `ℚℳ` on the set of integral homology 3-spheres to the completed algebra `Â(∅)` of rational
trivalent graphs such that, for every integral homology sphere `M`, every value of `Z^LMO(M)` is
`Z(M)` read with complex coefficients. Let `Z` be such a map, let `d ≥ 0`, and let `Z_{≤d}` be
`Z` followed by the projection of `Â(∅)` onto its part with at most `d` trivalent vertices, the
quotient by the series all of whose terms have more than `d` trivalent vertices. Then:

1. for every rational linear form `f` on the part with at most `d` trivalent vertices, the
   composite `f ∘ Z_{≤d}` is a finite type invariant of degree `d` for the filtration by
   Y-graphs: it vanishes on `F_{d+1}^Y(ℚℳ)`;
2. every linear form `v` on `ℚℳ` that is a finite type invariant of degree `d`, that is, vanishes
   on `F_{d+1}^Y(ℚℳ)`, is `f ∘ Z_{≤d}` for some rational linear form `f` on the part with at
   most `d` trivalent vertices.

The result grades `Â(∅)` by the number of trivalent vertices.  The term of index `e` of a series
of `Jacobi.Space.Completed` has `2e` of them, so the series all of whose terms have more than `d`
trivalent vertices are those of `GradedCompletion.degreeGE` at the index `d / 2 + 1`, the least
`e` with `2e > d`.  The rational coefficients of `Z^LMO(M)` are read in `ℂ`; homology spheres
are smooth, and their classes are those of orientation-preserving diffeomorphism.

Catalogue: qt-thm-the-lmo-invariant-is-a-universal-finite-type-invariant-of-in
First proved or stated (we believe): Le (1997), An invariant of integral homology 3-spheres which is universal for all finite type invariants [universality]; Le, Murakami, Ohtsuki (1998), On a universal perturbative invariant of 3-manifolds [existence of the invariant].
See more: ohtsuki-problems-invariants p.155
Convention: `Z^LMO(M)` is the value `LMO.IsValue M`, the series of a surgery presentation, read in `ℂ` by `Jacobi.Space.Completed.baseChange`; homology spheres are smooth; index `e` of a series has `2e` vertices, so more than `d` vertices in every term means `degreeGE` at `d / 2 + 1`. -/
theorem omegaSeries_universal :
    (∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier → ∃ z, IsValue M z) ∧
    (∃ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      ∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z) ∧
    ∀ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      (∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z) →
      ∀ d : ℕ,
        (∀ f : (Space.Completed ℚ ⧸
              GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)) →ₗ[ℚ] ℚ,
            Manifold3.IsFiniteTypeOfDegree (Manifold3.yFiltration ℚ) d
              (f ∘ₗ (GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)).mkQ ∘ₗ Z)) ∧
        ∀ v : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] ℚ,
          Manifold3.IsFiniteTypeOfDegree (Manifold3.yFiltration ℚ) d v →
            ∃ f : (Space.Completed ℚ ⧸
                GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)) →ₗ[ℚ] ℚ,
              v = f ∘ₗ (GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)).mkQ ∘ₗ Z :=
  sorry

end LMO
