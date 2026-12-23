/-
Two properties of generic paths on a balanced diagram hold together generically.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.Sutured.GenericPaths

/-!
# Conjunctions of generic properties on a balanced diagram

The paths of the data near the complex structure form a Baire space, so the intersection of two
dense Gδ sets of paths inside two open neighbourhoods is dense among the paths inside both.

## Main results

* `Sutured.SurfaceFloerData.HoldsForGenericPath.and`: the conjunction holds for a generic path.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace Sutured.SurfaceFloerData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- **Two properties that hold for a generic path hold together for a generic path.** -/
theorem HoldsForGenericPath.and {P Q : T.Path → Prop} (hP : T.HoldsForGenericPath P)
    (hQ : T.HoldsForGenericPath Q) : T.HoldsForGenericPath fun J => P J ∧ Q J := by
  obtain ⟨U, hUo, hj, G, hG, hGd, hGP⟩ := hP
  obtain ⟨U', hUo', hj', G', hG', hGd', hGQ⟩ := hQ
  refine ⟨U ∩ U', hUo.inter hUo', ⟨hj, hj'⟩, ?_⟩
  let paths := fun S : Set (EndomorphismField 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct) =>
    nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric (T.structures ∩ S)
  -- the paths in a smaller open set are open among those in a larger one
  have key : ∀ V W : Set (EndomorphismField 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct),
      IsOpen V → ∀ hVW : paths V ⊆ nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal
          T.metric W,
        (∀ J ∈ nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric W,
          ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ T.structures) →
        Topology.IsOpenEmbedding (Set.inclusion hVW) := fun V W hV hVW hT => by
    refine ⟨Topology.IsEmbedding.inclusion hVW, ?_⟩
    rw [Set.range_inclusion]
    convert AnalyticBridge.isOpen_setOf_forall_mem
      (fun J (hJ : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric W) =>
        hJ.1.1) hV using 1
    ext J
    exact ⟨fun h s hs => (h.2 s hs).2, fun h => ⟨J.2.1, fun s hs => ⟨hT _ J.2 s hs, h s hs⟩⟩⟩
  have hUU : ∀ V, U ∩ U' ⊆ V → paths (U ∩ U') ⊆ paths V :=
    fun V hV J hJ => ⟨hJ.1, fun s hs => ⟨(hJ.2 s hs).1, hV (hJ.2 s hs).2⟩⟩
  have hsub : paths (U ∩ U') ⊆
      nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric T.structures :=
    fun J hJ => ⟨hJ.1, fun s hs => (hJ.2 s hs).1⟩
  have := T.baireSpace_nearlySymmetricPaths
  have := (key _ T.structures (hUo.inter hUo') hsub fun J hJ => hJ.2).baireSpace
  have hT : ∀ V, ∀ J ∈ paths V, ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ T.structures :=
    fun V J hJ s hs => (hJ.2 s hs).1
  have e := key _ _ (hUo.inter hUo') (hUU U inter_subset_left) (hT U)
  have e' := key _ _ (hUo.inter hUo') (hUU U' inter_subset_right) (hT U')
  refine ⟨_, (hG.preimage e.continuous).inter (hG'.preimage e'.continuous),
    (hGd.preimage e.isOpenMap).inter_of_Gδ (hG.preimage e.continuous) (hG'.preimage e'.continuous)
      (hGd'.preimage e'.isOpenMap), fun J hJ => ?_⟩
  obtain ⟨p, hp, hPp⟩ := hGP _ hJ.1
  obtain ⟨p', hp', hQp⟩ := hGQ _ hJ.2
  have : p = p' := (T.existsUnique_path_eqOn (J := J.1) (hsub J.2)).unique hp hp'
  exact ⟨p, hp, hPp, this ▸ hQp⟩

end Sutured.SurfaceFloerData
