import Canon.RingTheory.AlmostAzumaya
import Canon.Skein.Algebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.OrderOfElement

/-!
# Skein algebras of closed surfaces at roots of unity

The statement that these algebras are affine almost Azumaya.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- For a connected closed oriented surface `S` and a complex root of unity `ζ`, the Kauffman
bracket skein algebra of `S` at `ζ` is affine almost Azumaya: a finitely generated complex
algebra which is prime and finite as a module over its centre.

Catalogue: qt-thm-w-export-closedorientedmanifold-isaffinealmostazumaya-skeinalgebra -/
theorem isAffineAlmostAzumaya_skeinAlgebra {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ) :
    IsAffineAlmostAzumaya ℂ (Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ) :=
  sorry

end Export
