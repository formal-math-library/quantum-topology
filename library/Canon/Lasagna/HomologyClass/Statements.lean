/-
The splitting of skein lasagna modules of 2-handlebodies by second homology: statement.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Kirby.TwoHandlebody
import Canon.Lasagna.HomologyClass

/-!
# Decomposition by second homology

The skein lasagna module of a 2-handlebody with empty boundary link is bigraded, every filling
has one class in `H₂`, and the module is the direct sum of the bigraded subspaces spanned by the
fillings of each class.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology

namespace Lasagna

/-- **Decomposition of skein lasagna modules by second homology.**  Let `N ≥ 2`.  Functorial
`gl_N` Khovanov–Rozansky homology over `ℚ`, with its extension to links in boundaries of balls,
exists: there is a lasagna algebra that has on drawn links and movies the spaces and maps of foam
homology.  Let `A` be one, and let `L` be a framed link with `m` components in `S³`.  Then `L` has
a 2-handlebody, and for each such `W`: `H₂(W; ℤ) ≅ ℤᵐ`; every filling of `W` with empty boundary
link has exactly one class in `H₂(W; ℤ)`; the skein lasagna module `S₀(W)` is the direct sum of
its parts of the bidegrees; each subspace `S₀(W; α)` spanned by the fillings of class `α` is
bigraded; and these subspaces, over all `α ∈ H₂(W; ℤ)`, are independent and span `S₀(W)`.

Catalogue: qt-thm-w-decomposition-by-second-homology-of-the-gl-n-ske

First proved or stated (we believe): Manolescu, Neithalath (2020), Skein lasagna modules for 2-handlebodies.
See more: sullivan-zhang-kirby-belts-categorified p.22
See more: mww-invariants-4-manifolds p.25
See more: mww-invariants-4-manifolds p.28
Convention: `KhR_N` with its extension to boundaries of balls is a lasagna algebra with `FoamCat.IsFoamKhRAlgebra`; its existence is part of the claim, and the decomposition is stated for each one. -/
theorem skeinModule_decomposition {N : ℕ} (hN : 2 ≤ N) :
    (∃ A : Theory.{0} ℚ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ A : Theory.{0} ℚ N, FoamCat.IsFoamKhRAlgebra A → ∀ {m : ℕ}
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
    (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W), Kirby.IsTwoHandlebody L W o) ∧
    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W),
      Kirby.IsTwoHandlebody L W o →
    Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ)) ∧
    (∀ F : LabelledFilling A o (OrientedFramedLink.empty (𝓡∂ 4) W),
      ∃! α, F.filling.HasClass α) ∧
    (iSupIndep (SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W)) ∧
      ⨆ p, SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p = ⊤) ∧
    (∀ α, SkeinModule.classPiece o A α =
      ⨆ p, SkeinModule.classPiece o A α ⊓
        SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p) ∧
    iSupIndep (SkeinModule.classPiece o A) ∧ ⨆ α, SkeinModule.classPiece o A α = ⊤ :=
  sorry

end Lasagna
