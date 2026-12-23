/-
The invariants of links in a closed 3-manifold factor through the skein module.
-/
import Canon.WRT.Pair
import Canon.Skein.Module
import Canon.Bordism.Basic
import Canon.Export.Skein.ColouredLink
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.OrderOfElement

/-!
# A functional on the skein module computing the invariants of links
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- **The invariants of links factor through the skein module.**  Let `M` be a closed connected
oriented 3-manifold, `p ≥ 3`, `A` a primitive `2p`-th root of unity in `ℂ` and `r` the order of
`A⁴`.  A linear functional `Φ` on the skein module of `M` has the value `v` on the class of every
framed link `K` for every value `v` of the invariant of `(M, K)`, and vanishes on every framed
link with components coloured by polynomials, one of them `S_{r-1}`.

Catalogue: qt-thm-w-export-exists-pairfunctional
Convention: closed 3-manifolds are smooth; the invariant is the relation `WRT.IsPairValue`; the parallel copies of a coloured component lie in its annulus. -/
theorem exists_pairFunctional (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ Φ : Skein.SkeinModule M.orientation ℂ A →ₗ[ℂ] ℂ,
      (∀ (K : Skein.FramedLink (𝓡 3) M.carrier) (v : ℂ),
        WRT.IsPairValue p A M.carrier M.orientation K v →
          v = Φ (Skein.SkeinModule.mk M.orientation ℂ A K)) ∧
      ∀ (n : ℕ) (L : Skein.FramedLink (𝓡 3) M.carrier) (b : Fin n → ℝ × ℝ → M.carrier)
        (R : Fin n → Polynomial ℂ),
        IsBandParametrisation L b →
        (∃ j, R j = Polynomial.Chebyshev.S ℂ ((orderOf (A ^ 4) : ℤ) - 1)) →
          Φ (colouredLink M.orientation A R b) = 0 := sorry

end Export

end
