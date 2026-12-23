/-
Diffeomorphisms of the boundary of a 4-dimensional 1-handlebody: statement.
-/
import Canon.HandleCalculus.OneHandlebody
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Extension of diffeomorphisms over 1-handlebodies

* `HandleCalculus.exists_diffeomorph_extending_boundary`: every diffeomorphism of the boundary
  of a 4-dimensional 1-handlebody extends over the handlebody.
-/

open scoped Manifold ContDiff

namespace HandleCalculus

/-- **Diffeomorphisms extend over 4-dimensional 1-handlebodies** (Laudenbach–Poénaru). Let `W` be
a 1-handlebody with `k` handles and let `j` be a smooth embedding of a 3-manifold `M` onto the
boundary of `W`, so that `M` is the boundary with its smooth structure. Then every
diffeomorphism of `M` is the restriction of a diffeomorphism of `W`.

Catalogue: qt-thm-w-step-extension-over-one-handlebodies -/
theorem exists_diffeomorph_extending_boundary (k : ℕ) (W : Type*) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] (hW : IsOneHandlebody k W)
    (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (j : M → W)
    (hj : Manifold.IsSmoothEmbedding (𝓡 3) (𝓡∂ 4) ∞ j)
    (hrange : Set.range j = (𝓡∂ 4).boundary W) (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    ∃ Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W, ∀ x, Φ (j x) = j (φ x) :=
  sorry

end HandleCalculus
