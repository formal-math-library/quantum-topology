/-
Framed longitudes of a link in space bound, with multiples of meridians, in the link complement.
-/
import Canon.AlgebraicTopology.SingularHomology.ChainsOver
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber

/-!
# Framed longitudes bound in the link complement
-/

open scoped Manifold
open CategoryTheory Simplicial Opposite

namespace Export

/-- Let `L` be a framed link in `ℝ³` with a tube `T` realising the framings: each component and
its parallel `t ↦ T i (t, 1)` have linking number equal to the framing.  There are signs `ε j`
such that, for every component `i` and every radius `r > 0`, the cycle made of the longitude
`t ↦ T i (t, r)` and, for each `j`, of `ε j * Λ i j` times the meridian `θ ↦ T j (0, r e^{iθ})`,
where `Λ` is the linking matrix, is the boundary of a 2-chain all whose simplices avoid the link.
Thus the longitude is, in the first homology of the complement, the combination of the meridians
with the entries of row `i` of `Λ` up to signs.

Catalogue: qt-thm-w-export-exists-chain-boundary-eq-tubeboundary
Convention: chains are integer singular chains of `ℝ³`, and one with all simplices off the link is a chain of the complement, so the homological wording says the same; a closed curve is the 1-simplex parametrised by the second barycentric coordinate; `Λ` is read in the 3-sphere, with the same linking numbers. -/
theorem exists_chain_boundary_eq_tubeBoundary {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube L.toLink)
    (hT : ∀ i, ∃ P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, P 0 t = L.toLink i t) ∧ (∀ t, P 1 t = T i (t, 1)) ∧
        P.linkingNumber 0 1 = L.framing i) :
    let X := TopCat.of (EuclideanSpace ℝ (Fin 3))
    let Δ : Type := stdSimplex ℝ (Fin 2)
    ∃ ε : Fin n → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) ∧ ∀ i (r : ℝ), 0 < r →
      ∃ (S : (TopCat.toSSet.obj X) _⦋2⦌ →₀ ℤ) (l : (TopCat.toSSet.obj X) _⦋1⦌)
        (m : Fin n → (TopCat.toSSet.obj X) _⦋1⦌),
        (∀ s : Δ, TopCat.toSSetObjEquiv X (op ⦋1⦌) l s =
          T i (2 * Real.pi * s.1 1, (r : ℂ))) ∧
        (∀ j (s : Δ), TopCat.toSSetObjEquiv X (op ⦋1⦌) (m j) s =
          T j (0, (r : ℂ) * Complex.exp (((2 * Real.pi * s.1 1 : ℝ) : ℂ) * Complex.I))) ∧
        (∀ σ ∈ S.support,
          Set.range (TopCat.toSSetObjEquiv X (op ⦋2⦌) σ) ⊆ (L.toLink.carrier)ᶜ) ∧
        (((TopCat.singularChainComplexOver ℤ).obj X).d 2 1).hom S =
          Finsupp.single l 1 + ∑ j, Finsupp.single (m j)
            (ε j * L.toSphere.toLink.linkingMatrix L.toSphere.framing i j) :=
  sorry

end Export
