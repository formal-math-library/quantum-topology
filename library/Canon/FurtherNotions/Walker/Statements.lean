/-
The corrected count of representations is Walker's invariant: statement.
-/
import Canon.Casson.Walker
import Canon.Casson.Walker.CorrectedCount
import Canon.Lescop.Invariant

/-!
# The corrected count of representations is Walker's invariant: statement

* `ComparisonTheorems.Walker.exists_isCorrectedCount_isWalkerInvariant`: the corrected count of the
  representations of a rational homology 3-sphere does not depend on the choices made in it, it is
  the one function with the properties that characterise Walker's invariant, and it is twice
  Lescop's invariant divided by the order of the first homology group.
-/

open scoped Manifold

namespace ComparisonTheorems.Walker

/-- **The corrected count of representations is Walker's invariant.**  There is a function `λ_W`
that assigns a rational number to every oriented rational homology 3-sphere `M`, with the following
properties.

* `M` has a Heegaard splitting, and for every Heegaard splitting of `M` the corrected count of the
  representations in `SU(2)` has exactly one value, the number `λ_W(M)`: some perturbation makes the
  count possible, and the value depends on no choice.
* `λ_W` is the only function that is invariant under orientation-preserving diffeomorphisms,
  vanishes on the 3-sphere, obeys Walker's surgery formula and is twice Casson's invariant on
  integral homology spheres.
* `M` has exactly one Lescop invariant `z`, and `λ_W(M) = 2 z / |H₁(M; ℤ)|`.

Catalogue: qt-thm-w-std-bridge-1-41-is-walker-invariant

First proved or stated (we believe): Walker (1990), An extension of Casson's invariant to rational homology spheres; Lescop (1996), Global Surgery Formula for the Casson–Walker Invariant.
See more: definition of λ: Wu, Cosmetic Surgery in Integral Homology L-Spaces, arXiv:0911.5333; Nosaka,
An SL_2(R)-Casson invariant and Reidemeister torsions, arXiv:2005.06132.
See more: rozansky-witten-hyper-kahler-geometry p.29
Convention: the signed count with its corrections is divided by |H₁(M; ℤ)|; undivided it fails the surgery formula: 3-surgery on the unknot has the sum -1/6, the formula gives -1/18; the perturbation may act near the reducible classes, where common irreducible ones can end, as for L(3,1) # L(3,1). -/
theorem exists_isCorrectedCount_isWalkerInvariant :
    ∃ lamW : ∀ M : BordismB.ClosedOrientedManifold 3,
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ,
      (∀ M hM,
        (∃ (g : ℕ) (W₁ W₂ : Set M.carrier), Manifold3.IsHeegaardSplitting g W₁ W₂) ∧
          ∀ (g : ℕ) (W₁ W₂ : Set M.carrier) (hs : Manifold3.IsHeegaardSplitting g W₁ W₂) (v : ℝ),
            IsCorrectedCount M.orientation hs v ↔ v = lamW M hM) ∧
      (∀ lam, Casson.IsWalkerInvariant lam ↔ lam = lamW) ∧
      ∀ M hM (z : ℚ), Lescop.IsLescopInvariant M z ↔
        lamW M hM = 2 * z / Manifold3.firstHomologyOrder M.carrier := sorry

end ComparisonTheorems.Walker
