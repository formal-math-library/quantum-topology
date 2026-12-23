/-
Four-dimensional 1-handlebodies.
-/
import Canon.Trisection.Diagram

/-!
# Four-dimensional 1-handlebodies

Attaching `k` orientable 1-handles to the 4-ball gives the boundary connected sum of `k` copies of
`S¹ × B³`, a compact smooth manifold with boundary. There is a single 0-handle and every 1-handle
is orientable, so the manifold is connected and orientable. The domain `Trisection.model k` of `ℝ⁴`
is one such manifold; the others are those that embed smoothly onto it.

## Main definition

* `HandleCalculus.IsOneHandlebody k W`: the manifold with boundary `W` is a boundary connected sum
  of `k` copies of `S¹ × B³`.
-/

open scoped Manifold ContDiff

namespace HandleCalculus

/-- The smooth 4-manifold with boundary `W` is a **boundary connected sum of `k` copies of
`S¹ × B³`**, the 4-ball for `k = 0`: some smooth embedding of `W` in `ℝ⁴` has the standard such
domain `Trisection.model k` as its image. These are the 1-handlebodies of dimension four with one
0-handle and `k` orientable 1-handles.

See more: ccc-4-manifold-invariants p.30
See more: standard notion (Laudenbach–Poénaru 1972, A note on 4-dimensional handlebodies)
Convention: the boundary connected sum is one fixed model domain with smooth boundary, up to diffeomorphism; a handlebody with several 0-handles or a twisted 1-handle, which may be disconnected or not orientable, is not meant; the diffeomorphism is an embedding into ℝ⁴ smooth up to the boundary. -/
def IsOneHandlebody (k : ℕ) (W : Type*) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] : Prop :=
  ∃ ι : W → EuclideanSpace ℝ (Fin 4),
    Manifold.IsSmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞ ι ∧ Set.range ι = Trisection.model k

end HandleCalculus
