/-
Open embeddings which preserve the orientation on a dense set.
-/
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# Open embeddings which preserve the orientation on a dense set

A continuous open embedding of oriented manifolds without boundary which is differentiable and
orientation preserving at the points of a dense set carries the local classes of the orientation
to those of the orientation at every point, however singular it may be elsewhere.

## Main results

* `BordismPresentation.SignatureLayer.mapsOrientation_of_dense`.
-/

open Set Topology AlgebraicTopology Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H H' : Type} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [LocallyConnectedSpace M]
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- **An open embedding which preserves the orientation on a dense set carries the local classes
of the orientation everywhere.** -/
theorem mapsOrientation_of_dense {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {n : ℕ} (hn : finrank ℝ E = n) (hn' : finrank ℝ E' = n) (h0 : n ≠ 0)
    (hi : ∀ x : M, I.IsInteriorPoint x) (hi' : ∀ x : M', I'.IsInteriorPoint x) {ι : C(M, M')}
    (hι : IsOpenEmbedding ι) {D : Set M} (hD : Dense D)
    (hf : ∀ x ∈ D, MDifferentiableAt I I' ι x ∧ o.PreservesAt o' ι x) :
    MapsOrientation ι (fun (z : singularChain M n) x => Manifold.IsLocalCycleAt o z x)
      fun (z : singularChain M' n) x => Manifold.IsLocalCycleAt o' z x := by
  intro z x hz
  have hO := Manifold.isOrientation_isLocalCycleAt o hn h0 hi
  have hO' := Manifold.isOrientation_isLocalCycleAt o' hn' h0 hi'
  obtain ⟨N, hN, z₀, hb, hz₀⟩ := hO.exists_nhds x
  obtain ⟨Ω, hΩN, hΩ, hxΩ, hΩc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹LocallyConnectedSpace M› x N hN
  obtain ⟨p, hpΩ, hpD⟩ := hD.inter_open_nonempty Ω hΩ ⟨x, hxΩ⟩
  have hb' : singularChainBoundary M' n (singularChainPush n ι z₀) ∈
      singularChainsIn M' (ι '' Ω)ᶜ (n - 1) := by
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ _ (fun q hq => ?_) hb
    rintro ⟨q', hq', he⟩
    exact hq (hι.injective he ▸ hΩN hq')
  have h : Manifold.IsLocalCycleAt o' (singularChainPush n ι z₀) (ι x) :=
    Manifold.IsLocalCycleAt.of_isPreconnected hn' (hι.isOpenMap Ω hΩ)
      (hΩc.isPreconnected.image ι ι.continuous.continuousOn) (fun q _ => hi' q) hb'
      ⟨p, hpΩ, rfl⟩ ⟨x, hxΩ, rfl⟩
      (Manifold.IsLocalCycleAt.push hn ι (hi p) (hi' _) (hf p hpD).1 (hf p hpD).2
        (fun _ h => hι.injective h) (hz₀ p (hΩN hpΩ)))
  refine hO'.of_homologousRel h ?_
  have h' := (hO.homologousRel (hz₀ x (mem_of_mem_nhds hN)) hz).singularChainPush_compl
    (f := ι) hι.injective
  rwa [image_singleton] at h'

end BordismPresentation.SignatureLayer
