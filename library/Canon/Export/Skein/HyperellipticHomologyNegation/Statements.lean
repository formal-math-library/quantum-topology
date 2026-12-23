import Canon.Surface.ClosedOriented
import Canon.Surface.HyperellipticHomeomorph
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The hyperelliptic involution on first homology

A hyperelliptic involution of a closed oriented surface acts as minus the identity on the first
homology of the surface.
-/

open scoped Manifold ContDiff

universe u

namespace Export

/-- Let `Sg` be a closed oriented surface of genus `g` and `τ` a hyperelliptic involution of it.
For every base point `x` and every path `p` from `τ x` back to `x`, the endomorphism of the
fundamental group at `x` that is `τ_*` followed by the change of base point along `p` inverts every
class of the abelianised fundamental group; and `τ` acts as `-1` on the first singular homology
with integer coefficients.

Catalogue: qt-thm-w-export-abelianization-of-apply-eq-inv
Convention: `τ` may be any orientation-preserving homeomorphism of order two with `2 g + 2` fixed points, diffeomorphisms among them; that count of fixed points is what makes the quotient a sphere. -/
theorem hyperelliptic_abelianization_eq_inv {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : Surface.ClosedOriented S g) (τ : Surface.homeoGroup Sg.orientation (∅ : Set S))
    (hτ : Surface.IsHyperellipticHomeomorph Sg.orientation g τ) :
    (∀ (x : S) (p : Path ((τ : S ≃ₜ S) x) x) (a : FundamentalGroup S x),
      Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map ((τ : S ≃ₜ S) : C(S, S)) x a)) = (Abelianization.of a)⁻¹) ∧
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom ((τ : S ≃ₜ S) : C(S, S)))).hom = -LinearMap.id :=
  sorry

end Export
