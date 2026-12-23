/-
Homeomorphisms carry dual cores of handlebodies.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.Manifold3.PointedEquator.Basic

/-!
# Dual cores and homeomorphisms

A homeomorphism carries a knot that is the core dual to one of some circles in a handlebody to one
dual to the image of the circle.  Only the images of the circles matter, and not their numbering.

## Main results

* `FloerAnalysis.TurnedTwoHandleTriple.IsDualCore.image`: homeomorphisms.
* `FloerAnalysis.TurnedTwoHandleTriple.IsDualCore.congr`: circles with the same images.
-/

open Set Topology Manifold3

namespace FloerAnalysis.TurnedTwoHandleTriple

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {d : ℕ} {H K : Set M}
  {b : Fin d → Circle → M}

/-- **A homeomorphism carries a dual core to a dual core** of the images. -/
theorem IsDualCore.image (h : IsDualCore H b K) (ψ : M ≃ₜ N) :
    IsDualCore (ψ '' H) (fun i => ψ ∘ b i) (ψ '' K) := by
  obtain ⟨F, A, hF, hA, hAH, hAK, hAfr, i₀, v, hdis, hrad, c, hc⟩ := h
  have hend (r : unitInterval) : ψ '' (range fun u => A (r, u)) = range fun u => (ψ ∘ A) (r, u) :=
    (range_comp ψ fun u => A (r, u)).symm
  have hcross := hc.exists_image ψ.isEmbedding
  rw [ψ.image_frontier, hend, ← range_comp] at hcross
  refine ⟨fun i => ψ ∘ F i, ψ ∘ A, fun i => ⟨ψ.isEmbedding.comp (hF i).1,
    (range_comp ψ _).trans_subset (image_mono (hF i).2.1),
    fun z u hu => congrArg ψ ((hF i).2.2 z u hu)⟩, ψ.isEmbedding.comp hA,
    (range_comp ψ _).trans_subset (image_mono hAH), (hend 0).symm.trans (congrArg _ hAK),
    (hend 1).symm.trans_subset ((image_mono hAfr).trans_eq (ψ.image_frontier H)), i₀, v,
    fun i hi => ?_, ?_, hcross⟩
  · rw [range_comp, range_comp]
    exact (disjoint_image_iff ψ.injective).2 (hdis i hi)
  · refine Eq.trans ?_ (range_comp ψ fun r => A (r, v)).symm
    rw [← hrad, image_inter ψ.injective, range_comp, range_comp]

/-- **Circles with the same images** have the same dual cores, whatever their numbering. -/
theorem IsDualCore.congr (h : IsDualCore H b K) (hb : ∀ i, IsEmbedding (b i))
    {b' : Fin d → Circle → M} (hb' : ∀ i, IsEmbedding (b' i)) (σ : Equiv.Perm (Fin d))
    (hr : ∀ i, range (b' (σ i)) = range (b i)) : IsDualCore H b' K := by
  obtain ⟨F, A, hF, hA, hAH, hAK, hAfr, i₀, v, hdis, hrad, c, hc⟩ := h
  choose D hD hDr _ hDb using fun i => exists_disc_of_range_eq (hb i) (hb' (σ i)) (hr i) (hF i).1
    (hF i).2.2
  refine ⟨fun i => D (σ.symm i), A, fun i => ⟨hD _, (hDr _).trans_subset (hF _).2.1,
    fun z u hu => (hDb _ z u hu).trans (congrArg (fun j => b' j u) (σ.apply_symm_apply i))⟩, hA,
    hAH, hAK, hAfr, σ i₀, v, fun i hi => ?_, ?_, c, ?_⟩
  · rw [hDr]
    exact hdis _ fun h => hi (σ.symm_apply_eq.1 h)
  · show range (D (σ.symm (σ i₀))) ∩ _ = _
    rw [σ.symm_apply_apply, hDr, hrad]
  · rwa [hr]

end FloerAnalysis.TurnedTwoHandleTriple
