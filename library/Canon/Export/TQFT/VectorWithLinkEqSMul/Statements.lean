/-
The surgery axiom in the spaces of `θ_p`: statement.
-/
import Canon.WRT.TQFT
import Canon.Skein.Module
import Canon.Export.Skein.ColouredLink
import Canon.Export.TQFT.BordismSurgery
import Canon.Export.TQFT.FramedCores
import Canon.Export.TQFT.LevelConstants
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The surgery axiom

* `Export.exists_vector_withLink_eq_smul`: the vector of a surgered filling with a link is a fixed
  power of `κ` times the vector of the filling with the link and the Kirby-coloured surgery link.
-/

open scoped Manifold ContDiff
open BordismB Polynomial

namespace Export

/-- The surgery axiom.

Let `p ≥ 3`, let `A` be a primitive root of unity of order `2p`, let `M` be a connected filling of
an extended surface and let `M'` come from `M` by surgery along the framed solid tori `κ i`,
relative to the boundary, the map `f` carrying the exterior of their cores into `M'`.  Let `C` be
the link of the core circles with their inherited framing, given by the bands `framedCores κ`.
Then there are an integer `s` and a linear map `q` from the skein module of `M`
sending every link `K` to the vector of `(M, K)`, such that for every framed link `L` of `M`
disjoint from `C` and every framed link `L'` of `M'` equal to `f(L)` the vector of `(M', L')` is
`κ^s` times the image under `q` of `L ∪ C` with every component of `C` coloured by `η ω_p` and
every component of `L` by the core.

Catalogue: qt-thm-w-export-exists-vector-withlink-eq-smul
Convention: the ω of the surgery axiom of BHMV contains the factor η, so `C` is coloured by `η ω_p` and the scalar is `κ^s`; with `∑ ⟨e_i⟩ e_i` alone the equation fails, one component giving an extra η; weights are arbitrary and absorbed by `s`. -/
theorem exists_vector_withLink_eq_smul (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {E S : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M M' : ExtendedBordismB E S) [ConnectedSpace M.toBordismB.carrier] {n : ℕ}
    (κ : Fin n → ℝ × ℂ → M.toBordismB.carrier) (f : M.toBordismB.carrier → M'.toBordismB.carrier)
    (ν : Fin n → ℝ × ℂ → M'.toBordismB.carrier)
    (h : IsSurgeryRelBoundary M.toBordismB M'.toBordismB κ f ν) :
    ∃ (s : ℤ) (q : Skein.SkeinModule M.toBordismB.orientation ℂ A →ₗ[ℂ] WRT.StateSpace p A S),
      (∀ K : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier,
        q (Skein.SkeinModule.mk M.toBordismB.orientation ℂ A K) = WRT.StateSpace.mk p A M K) ∧
      ∀ (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (m : ℕ)
        (c : Fin m → ℝ × ℝ → M.toBordismB.carrier), IsBandParametrisation L c →
        (∀ (i : Fin n) (u t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
          framedCores κ i (u, t) ∉ (L : Set M.toBordismB.carrier)) →
        ∀ L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier,
          (L' : Set M'.toBordismB.carrier) = f '' (L : Set M.toBordismB.carrier) →
          WRT.StateSpace.mk p A M' L' = levelKappa p A ^ s •
            q (colouredLink M.toBordismB.orientation A
              (Fin.append (fun _ => Polynomial.C (levelEta p A) * levelKirbyColour p A)
                fun _ => X)
              (Fin.append (framedCores κ) c)) :=
  sorry

end Export
