/-
Generic paths of a diagram with analytic data and of its pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Generic paths near the complex structure

The structures of a smooth path depend continuously on the path and on the parameter, so, the
interval of parameters being compact, the paths inside an open set of structures form an open set
in the space of paths.  Hence what holds for a generic path of a diagram with analytic data, near
the complex structure, holds together with what holds for a generic path of the data of its
pointed diagram; and some path has such a property.

## Main results

* `FloerAnalysis.AnalyticBridge.isOpen_setOf_forall_mem`: paths inside an open set.
* `FloerAnalysis.AnalyticBridge.holdsForGenericPath_and_data`: both kinds of properties together.
* `FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath`: some path has a generic property.
-/

open Set
open scoped Manifold ContDiff Topology

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.AnalyticBridge

/-- In a set of paths with smooth coefficients those inside an open set of structures form an open
set. -/
theorem isOpen_setOf_forall_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]
    {N : Set (EndomorphismPath 𝓘(ℝ, E) X)}
    (hN : ∀ J ∈ N, IsAlmostComplexPath 𝓘(ℝ, E) J) {U : Set (EndomorphismField 𝓘(ℝ, E) X)}
    (hU : IsOpen U) :
    IsOpen {J : N | ∀ s ∈ Icc (0 : ℝ) 1, (J : EndomorphismPath 𝓘(ℝ, E) X) s ∈ U} := by
  let Φ : N × Icc (0 : ℝ) 1 → EndomorphismField 𝓘(ℝ, E) X := fun p => p.1.1 p.2
  have hΦ : Continuous Φ := by
    refine continuous_induced_rng.2 (continuous_iInf_rng.2 fun x₀ => continuous_iInf_rng.2
      fun k => continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun p₀ => ?_))
    have hsm : ∀ J ∈ N, ContDiffOn ℝ ∞ (pathInChart 𝓘(ℝ, E) J x₀)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := fun J hJ =>
      pathInChart_eq_coefficients J x₀ ▸
        PathCoefficients.contDiffOn_coefficients (hN J hJ).2 x₀
    refine UniformOnFun.tendsto_iff_tendstoUniformlyOn.2 fun K hK => ?_
    refine PathCoefficients.tendstoUniformlyOn_slice (isOpen_extChartAt_target x₀)
      (fun p => hsm _ p.1.2) (hsm _ p₀.1.2) p₀.2.2 (Filter.Eventually.of_forall fun p => p.2.2)
      ((continuous_subtype_val.comp continuous_snd).tendsto p₀) hK.1 hK.2 fun L hL hLs => ?_
    have hc : Continuous fun J : EndomorphismPath 𝓘(ℝ, E) X => UniformOnFun.ofFun
        {K | IsCompact K ∧ K ⊆ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target}
        (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, E) J x₀)
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) :=
      continuous_iInf_dom (i := x₀) (continuous_iInf_dom (i := k) continuous_induced_dom)
    exact UniformOnFun.tendsto_iff_tendstoUniformlyOn.1
      ((hc.comp (continuous_subtype_val.comp continuous_fst)).tendsto p₀) L ⟨hL, hLs⟩
  rw [show {J : N | ∀ s ∈ Icc (0 : ℝ) 1, (J : EndomorphismPath 𝓘(ℝ, E) X) s ∈ U} =
      (Prod.fst '' (Φ ⁻¹' U)ᶜ)ᶜ by
        ext J
        simp only [mem_ofPred_eq, mem_compl_iff, mem_image, mem_preimage, not_exists, not_and]
        exact ⟨fun h p hp hJ => hp (by subst hJ; exact h p.2 p.2.2),
          fun h s hs => not_not.1 fun hn => h (J, ⟨s, hs⟩) hn rfl⟩]
  exact (isClosedMap_fst_of_compactSpace _ (hU.preimage hΦ).isClosed_compl).isOpen_compl

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {P Q : D.StructurePath → Prop}

/-- Some path has a property that holds for a generic path. -/
theorem exists_of_holdsForGenericPath (h : D.HoldsForGenericPath P) : ∃ J, P J := by
  obtain ⟨U, -, hU, G, -, hd, hGP⟩ := h
  obtain ⟨F, hF⟩ := D.exists_isNearlySymmetric
  have hp : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
      (complexStructurePath D.SymProduct) :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hF.1.2.2.2.1 D.metric
  have : Nonempty (nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
      ({F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
        D.metric F} ∩ U)) :=
    ⟨⟨complexStructurePath D.SymProduct, hp, fun _ _ => ⟨⟨hF.1, hp⟩, hU⟩⟩⟩
  obtain ⟨J, hJ⟩ := hd.nonempty
  exact ⟨_, hGP J hJ⟩

/-- What holds for a generic path of the diagram holds together with what holds for a generic
path of the data of its pointed diagram. -/
theorem holdsForGenericPath_and_data (hd : 0 < D.genus + 1 - 1) (hP : D.HoldsForGenericPath P)
    (hQ : (data D hd).HoldsForGenericPath Q) : D.HoldsForGenericPath fun J => P J ∧ Q J := by
  obtain ⟨U, hUo, hU0, G, hG, hGd, hGP⟩ := hP
  obtain ⟨G', hG', hGd', hGQ⟩ := hQ
  refine ⟨U, hUo, hU0, ?_⟩
  set T : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) :=
    {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric F}
  have hsub : nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric (T ∩ U) ⊆
      nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric T :=
    fun J hJ => ⟨hJ.1, fun s hs => (hJ.2 s hs).1⟩
  have he : Topology.IsOpenEmbedding (inclusion hsub) := by
    refine ⟨Topology.IsEmbedding.inclusion hsub, ?_⟩
    rw [range_inclusion]
    convert isOpen_setOf_forall_mem (fun J (hJ : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk
      D.nearDiagonal D.metric T) => hJ.1.1) hUo using 1
    ext J
    exact ⟨fun h s hs => (h.2 s hs).2, fun h => ⟨J.2.1, fun s hs => ⟨J.2.2 s hs, h s hs⟩⟩⟩
  have : BaireSpace (nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric T) :=
    (data D hd).toNearlySymmetricData.baireSpace_nearlySymmetricPaths
  have := he.baireSpace
  have hpre := hG'.preimage he.continuous
  exact ⟨_, hG.inter hpre, hGd.inter_of_Gδ hG hpre (hGd'.preimage he.isOpenMap),
    fun J hJ => ⟨hGP J hJ.1, hGQ _ hJ.2⟩⟩

end FloerAnalysis.AnalyticBridge

end
