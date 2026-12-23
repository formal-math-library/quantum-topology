import Canon.Skein.Algebra
import Canon.Skein.ChebyshevFrobeniusB
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Chebyshev–Frobenius map of a closed surface

The statement that this map identifies a skein algebra with the centre of another.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- Let `S` be a connected closed oriented surface, `ζ` a complex root of unity whose order is
not a multiple of `4`, `N` the order of `ζ ^ 4` and `ε = ζ ^ (N ^ 2)`.  There is an algebra
homomorphism from the skein algebra at `ε` to the one at `ζ` which threads `T_N` along every
framed link, and every such homomorphism is injective with the centre as its image, so it is an
isomorphism of algebras onto the centre.

Catalogue: qt-thm-w-export-closedorientedmanifold-injective-and-range-eq-center -/
theorem chebyshevFrobenius_injective_and_range_eq_center {S : Type*} [TopologicalSpace S]
    [T2Space S] [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ)
    (h4 : ¬ 4 ∣ orderOf ζ) (N : ℕ) (ε : ℂˣ) (hN : orderOf (ζ ^ 4) = N) (hε : ε = ζ ^ (N ^ 2)) :
    (∃ Ch : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ε →ₐ[ℂ]
        Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ,
      Skein.IsChebyshevFrobenius N Ch.toLinearMap) ∧
    ∀ Ch : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ε →ₐ[ℂ]
        Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ,
      Skein.IsChebyshevFrobenius N Ch.toLinearMap →
        Function.Injective Ch ∧
          Ch.range = Subalgebra.center ℂ (Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ) ∧
          ∃ e : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ε ≃ₐ[ℂ]
              Subalgebra.center ℂ (Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ),
            ∀ x, (e x : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ) = Ch x :=
  sorry

end Export
