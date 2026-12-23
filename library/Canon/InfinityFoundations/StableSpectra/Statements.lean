import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.InfinityCat.PresentableCategory
import Canon.InfinityCat.UnitTransformation
import Canon.InfinityFoundations.LocalObject
import Canon.InfinityFoundations.Spectra
import Canon.InfinityFoundations.StableHomotopyCategory

/-!
# Stable ∞-categories and spectra
-/

universe w u

open CategoryTheory CategoryTheory.Pretriangulated Simplicial Opposite

namespace InfinityFoundations

/-- The homotopy category of a stable ∞-category is triangulated, with suspension as shift and
the distinguished triangles those of cofibre sequences; the Ind-category of a small stable
∞-category is stable; spectra form a presentable stable ∞-category, `Ω^∞` has a left adjoint,
and, `S` being the image of the point under it, evaluation at `S` identifies the ∞-category of
colimit-preserving functors from spectra to any presentable stable `D` with `D`.

Catalogue: qt-thm-w-gl-stable-categories-and-spectra
First proved or stated (we believe): Lurie (2006), Derived Algebraic Geometry I: Stable ∞-categories.
See more: lurie-ha p.157 ; lurie-ha p.32
Convention: small means `w`-small, and presentable ∞-categories, like spaces and spectra, live in the universe `w + 1`; `S` is taken through any left adjoint, unique up to equivalence. -/
theorem stableCategories_and_spectra :
    (∀ C : SSet.{u}, SSet.IsStableCategory C →
      ∃ (_ : Limits.HasZeroObject (SSet.hoFunctor.obj C))
        (_ : Preadditive (SSet.hoFunctor.obj C)) (_ : HasShift (SSet.hoFunctor.obj C) ℤ)
        (_ : ∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj C) n).Additive)
        (_ : Pretriangulated (SSet.hoFunctor.obj C))
        (φ : SuspensionIso C (shiftFunctor (SSet.hoFunctor.obj C) (1 : ℤ))),
          IsTriangulated (SSet.hoFunctor.obj C) ∧
            ∀ T : Triangle (SSet.hoFunctor.obj C),
              T ∈ distTriang (SSet.hoFunctor.obj C) ↔ IsCofiberTriangle φ T) ∧
    (∀ C : SSet.{w + 1}, (∀ n, Small.{w} (C.obj n)) → SSet.IsStableCategory C →
      SSet.IsStableCategory
        (SSet.indCategory C (Cardinal.aleph0.{w}) Cardinal.isRegular_aleph0 : SSet.{w + 1})) ∧
    (∃ _ : SSet.Quasicategory spectra.{w}, InfinityCat.IsPresentable.{w} spectra.{w}) ∧
    SSet.IsStableCategory spectra.{w} ∧
    (∃ L : SSet.infinityCategoryOfSpaces.{w} ⟶ spectra.{w},
      InfinityCat.IsLeftAdjoint L omegaInfinity.{w}) ∧
    ∀ L : SSet.infinityCategoryOfSpaces.{w} ⟶ spectra.{w},
      InfinityCat.IsLeftAdjoint L omegaInfinity.{w} →
      ∀ (D : SSet.{w + 1}) [D.Quasicategory], InfinityCat.IsPresentable.{w} D →
        SSet.IsStableCategory D →
        InfinityCat.IsEquivalence
          ((InfinityCat.cocontinuousFunctors.{w} spectra.{w} D).ι ≫
            CartesianMonoidalCategory.lift
              (SSet.const (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w})) (𝟙 _) ≫
            (ihom.ev spectra.{w}).app D) :=
  sorry

end InfinityFoundations
