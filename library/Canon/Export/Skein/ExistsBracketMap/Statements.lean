import Canon.Export.Skein.StateBracket
import Canon.Manifold.IBundle
import Canon.Skein.Module
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The bracket map of an interval bundle

The statement that the Kauffman bracket state sum is defined on the skein module of an interval
bundle over a surface.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- **The state sum descends to the skein module.**  Let `M` be an oriented interval bundle over
the surface `F`, with projection `p`, let `R` be a commutative ring and `A` a unit.  There is a
linear map from the skein module of `M` to the free module on the isotopy classes of multicurves
of `F` without trivial components that sends the class of every framed link with a regular
projection to its Kauffman bracket; and every such link has a bracket.  In particular the bracket
depends on the class alone.

Catalogue: qt-thm-w-export-exists-linearmap
Convention: links lie in the interior of `M` and multicurves in that of `F`; the bundle is given with a zero section, which the map does not use; the bracket of a link is claimed equal for every presentation by bands with regular projection and every choice of resolutions. -/
theorem exists_linearMap_eq_kauffmanBracket
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} (hE : Module.finrank ℝ E = 3)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation I M) (p : M → F) (s : F → M)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : Skein.SkeinModule o R A →ₗ[R] (Surface.SmoothMulticurveClass F →₀ R),
      ∀ (L : Skein.FramedLink I M) (n : ℕ) (b : Fin n → ℝ × ℝ → M),
        IsRegularProjection o p L b →
          (∃ g, IsKauffmanBracket o p R A L b g) ∧
            ∀ g, IsKauffmanBracket o p R A L b g → f (Skein.SkeinModule.mk o R A L) = g :=
  sorry

end Export
