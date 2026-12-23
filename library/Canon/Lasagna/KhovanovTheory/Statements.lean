/-
Khovanov skein lasagna modules of two knot traces: statement.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Kirby.KnotTrace
import Canon.Knot.DoubleTwist
import Canon.Knot.Pretzel
import Canon.Lasagna.HomologyClass
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Skein lasagna modules of the `(-1)`-traces of `-5₂` and `P(3, -3, -8)`

The theorem of Ren and Willis that the rational `gl₂` skein lasagna modules of the two traces
differ, once the grading by second homology and the bigrading are both kept.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology

namespace Lasagna

/-- **Khovanov skein lasagna modules tell apart the traces of `-5₂` and `P(3, -3, -8)`.**  There
is a lasagna algebra of rational `gl₂` Khovanov–Rozansky homology, and knots `-5₂` and
`P(3, -3, -8)` exist.  For every two such knots both have `(-1)`-traces and, for every such
algebra `A` and every pair `(X₁, X₂)` of these traces, both second homology groups are infinite
cyclic, the two modules `S₀(Xᵢ)` are the
direct sums of their parts of given class and bidegree, and no isomorphism `φ` of the homology
groups comes with rational linear isomorphisms `S₀(X₁; α)^{h,q} ≅ S₀(X₂; φ α)^{h,q}` for all `α`
and all `(h, q)`.

Catalogue: qt-thm-w-khovanov-skein-lasagna-modules-separate-the-trac

First proved or stated (we believe): Ren, Willis (2024), Khovanov homology and exotic 4-manifolds.
See more: ren-willis-khovanov-homology-exotic p.2
Convention: `-5₂` is `J(2, -3)`, the positive chirality of `5₂`; in the pretzel knot positive entries are right-handed half twists; framings are measured against the Seifert framing; `KhR₂` enters as any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`, one of which exists. -/
theorem skeinModule_traces_fiveTwo_pretzel_nonisomorphic :
    (∃ A : Theory.{0} ℚ 2, FoamCat.IsFoamKhRAlgebra A) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K) ∧
    ∀ A : Theory.{0} ℚ 2, FoamCat.IsFoamKhRAlgebra A →
    ∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K₁ → Knot.IsPretzel [3, -3, -8] K₂ →
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
        (o : Manifold.Orientation (𝓡∂ 4) X), Kirby.IsKnotTrace K₁ (-1) X o) ∧
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
        (o : Manifold.Orientation (𝓡∂ 4) X), Kirby.IsKnotTrace K₂ (-1) X o) ∧
      ∀ (X₁ : Type) [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace (EuclideanHalfSpace 4) X₁]
        [IsManifold (𝓡∂ 4) ∞ X₁] (o₁ : Manifold.Orientation (𝓡∂ 4) X₁)
        (X₂ : Type) [TopologicalSpace X₂] [T2Space X₂] [ChartedSpace (EuclideanHalfSpace 4) X₂]
        [IsManifold (𝓡∂ 4) ∞ X₂] (o₂ : Manifold.Orientation (𝓡∂ 4) X₂),
        Kirby.IsKnotTrace K₁ (-1) X₁ o₁ → Kirby.IsKnotTrace K₂ (-1) X₂ o₂ →
          Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of X₁) ≃ₗ[ℤ] ℤ) ∧
          Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of X₂) ≃ₗ[ℤ] ℤ) ∧
          (iSupIndep (fun x : (singularHomologyB ℤ 2).obj (TopCat.of X₁) × (ℤ × ℤ) =>
              SkeinModule.classPiece o₁ A x.1 ⊓ SkeinModule.gradedPiece A o₁ _ x.2) ∧
            ⨆ x : (singularHomologyB ℤ 2).obj (TopCat.of X₁) × (ℤ × ℤ),
              SkeinModule.classPiece o₁ A x.1 ⊓ SkeinModule.gradedPiece A o₁ _ x.2 = ⊤) ∧
          (iSupIndep (fun x : (singularHomologyB ℤ 2).obj (TopCat.of X₂) × (ℤ × ℤ) =>
              SkeinModule.classPiece o₂ A x.1 ⊓ SkeinModule.gradedPiece A o₂ _ x.2) ∧
            ⨆ x : (singularHomologyB ℤ 2).obj (TopCat.of X₂) × (ℤ × ℤ),
              SkeinModule.classPiece o₂ A x.1 ⊓ SkeinModule.gradedPiece A o₂ _ x.2 = ⊤) ∧
          ¬ ∃ φ : (singularHomologyB ℤ 2).obj (TopCat.of X₁) ≃+
              (singularHomologyB ℤ 2).obj (TopCat.of X₂),
            ∀ α p, Nonempty
              ((SkeinModule.classPiece o₁ A α ⊓ SkeinModule.gradedPiece A o₁ _ p :
                  Submodule ℚ _) ≃ₗ[ℚ]
                (SkeinModule.classPiece o₂ A (φ α) ⊓ SkeinModule.gradedPiece A o₂ _ p :
                  Submodule ℚ _)) :=
  sorry

end Lasagna
