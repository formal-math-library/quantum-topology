import Canon.Export.Skein.DiscDeletion
import Canon.Export.Skein.FibreFramedLink
import Canon.Export.Skein.ShadowDiagram
import Canon.Manifold.IBundle
import Canon.Skein.Module
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Deleting trivial circles of a diagram

The statement that circles of a crossingless diagram lying over discs may be deleted at the cost
of one loop value each.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- Let `M` be an interval bundle over a surface `F`, and let `L`, `L'` be framed links with
regular projections to `F`, both framed by the fibre direction.  Suppose that the diagram of `L`
has no crossings and that the diagram of `L'` comes from it by deleting the circles over a finite
family of disjoint discs in `F`.  If there are `k` such circles then
`[L] = (-A² - A⁻²) ^ k • [L']`.

Catalogue: qt-thm-w-export-isdiscchange-mk-eq-pow-smul -/
theorem mk_eq_pow_smul_of_discChange
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} (hE : Module.finrank ℝ E = 3)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation I M) (p : M → F) (s : F → M)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (R : Type*) [CommRing R] (A : Rˣ)
    (L L' : Skein.FramedLink I M) {n n' : ℕ} (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M)
    (hreg : IsRegularProjection o p L b) (hreg' : IsRegularProjection o p L' b')
    (hL : IsFibreFramedOver (𝓡∂ 2) p L b) (hL' : IsFibreFramedOver (𝓡∂ 2) p L' b')
    (hcross : IsCrossingFree fun i t => p (b i (t, 0)))
    {d : ℕ} (D : Fin d → Set F)
    (hdel : IsDiscDeletion (𝓡∂ 2) (fun i t => p (b i (t, 0))) (fun i t => p (b' i (t, 0))) D) :
    Skein.SkeinModule.mk o R A L =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (circlesOver (fun i t => p (b i (t, 0))) D).ncard •
        Skein.SkeinModule.mk o R A L' :=
  sorry

end Export
