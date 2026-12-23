/-
The exterior of a knot retracts to the parts of its boundary beside its sutures.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Converse.ShellRetraction
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Exterior
import Canon.Lemmas.Supplements.SeifertMap.Closed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KnotExteriors

/-!
# Retractions of the exterior of a knot to the parts of its boundary

The exterior of a null-homologous knot with two meridional sutures retracts to the annulus on each
side of the sutures.

## Main result

* `ComplementaryLemmas.PreferredClosure.exists_retractions`: the retractions.
-/

open Set
open scoped Manifold ContDiff
open GaugeAnalysis GaugeAnalysis.KnotExterior
open FurtherProofs.InstantonKnot (exists_isSuturedDiffeo)

namespace ComplementaryLemmas.PreferredClosure

/-- **The exterior of a knot with a Seifert surface retracts to the annulus on each side of its two
meridional sutures**, and the annuli round the sutures shrink to their edges. -/
theorem exists_retractions {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [CompactSpace Z] [T2Space Z]
    {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1} {γ : Sutured.SuturedManifold o}
    {j : M → Z} (h : γ.IsKnotExterior K j oZ) {F : Set Z} (hF : Knot.IsSeifertSurface K F) :
    ∃ a b : C(M, M), (∀ x, a x ∈ γ.rPlus) ∧ (∀ x ∈ γ.rPlus, a x = x) ∧
      (∀ i z, ∀ s ∈ Icc (-1 : ℝ) 1, a (γ.collar i (z, s)) = γ.collar i (z, 1)) ∧
      (∀ x, b x ∈ γ.rMinus) ∧ (∀ x ∈ γ.rMinus, b x = x) ∧
        ∀ i z, ∀ s ∈ Icc (-1 : ℝ) 1, b (γ.collar i (z, s)) = γ.collar i (z, -1) := by
  obtain ⟨T, δ, θ, hT, hδ, hδ1, hθ, hn, -, -, hθT⟩ :=
    Supplements.SeifertMap.exists_seifertMap oZ hF
  obtain ⟨a, b, ha, ha', hac, hb, hb', hbc⟩ := exists_retractions_shell hT hδ hδ1 hθ.continuousOn hn
    fun t w hw => by
      rw [hθT t w (norm_ne_zero_iff.1 (hw ▸ one_ne_zero)) (by rw [hw]; norm_num), hw]
      simp
  obtain ⟨μ, e, -, hμ, -⟩ := exists_isSuturedDiffeo h (isKnotExterior_meridianSutures hT)
  have hμs (i z) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) := hμ.apply_collar i z s (abs_le.2 hs)
  refine ⟨⟨fun x => μ.symm (a (μ x)), by fun_prop⟩, ⟨fun x => μ.symm (b (μ x)), by fun_prop⟩,
    fun x => ?_, fun x hx => ?_, fun i z s hs => ?_, fun x => ?_, fun x hx => ?_,
      fun i z s hs => ?_⟩
  · obtain ⟨y, hy, h1⟩ := hμ.image_rPlus.ge (ha (μ x))
    exact (μ.eq_symm_apply.2 h1) ▸ hy
  · exact μ.symm_apply_eq.2 (ha' _ (hμ.image_rPlus.le ⟨x, hx, rfl⟩))
  · refine μ.symm_apply_eq.2 ?_
    rw [hμs i z hs, hμs i z (by norm_num)]
    exact hac _ z s hs
  · obtain ⟨y, hy, h1⟩ := hμ.image_rMinus.ge (hb (μ x))
    exact (μ.eq_symm_apply.2 h1) ▸ hy
  · exact μ.symm_apply_eq.2 (hb' _ (hμ.image_rMinus.le ⟨x, hx, rfl⟩))
  · refine μ.symm_apply_eq.2 ?_
    rw [hμs i z hs, hμs i z (by norm_num)]
    exact hbc _ z s hs

end ComplementaryLemmas.PreferredClosure
