import Canon.Skein.Algebra
import Canon.Skein.Functoriality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Maps fixing the characters of a closed surface

A self map of a closed surface that fixes all `SL(2, ℂ)` characters fixes the skein algebra at
`A = -1`.
-/

open scoped Manifold ContDiff MatrixGroups

universe u

namespace Export

/-- Let `S` be a closed connected oriented smooth surface, `f` a smooth injective
orientation-preserving map of `S` to itself, `x` a point and `p` a path from `f x` to `x`.  If
`f_*` followed by the change of base point along `p` keeps the trace of every representation of
the fundamental group at `x` in `SL(2, ℂ)`, then the map that `f` induces on the Kauffman bracket
skein algebra of `S` over `ℂ` at `A = -1` is the identity.

Catalogue: qt-thm-w-export-map-eq-self-of-fixescharacters -/
theorem skeinMap_eq_id_of_fixes_characters {S : Type u} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) (f : C(S, S))
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hinj : Function.Injective f) (ho : o.Preserves o f)
    (x : S) (p : Path (f x) x)
    (h : ∀ (ρ : FundamentalGroup S x →* SL(2, ℂ)) (γ : FundamentalGroup S x),
      Matrix.trace (ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map f x γ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.trace (ρ γ : Matrix (Fin 2) (Fin 2) ℂ)) :
    Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) ℂ
      (-1 : ℂˣ) (Prod.map f id) = LinearMap.id :=
  sorry

end Export
