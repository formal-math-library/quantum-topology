/-
Generic properties of a diagram with analytic data near the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic

/-!
# Generic properties of a diagram at its data

What holds for a generic path of a diagram with analytic data is asked only inside some open set
of fields about the complex structure.  So it holds for a generic path of the data of the pointed
diagram among those in a neighbourhood of the constant path at the complex structure.

## Main results

* `FloerAnalysis.AnalyticBridge.exists_holdsForGenericPath_of_diagram`: the neighbourhood.
-/

open Set Filter Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.AnalyticBridge

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)

/-- **A generic property of a diagram is generic for its data near the complex structure.** -/
theorem exists_holdsForGenericPath_of_diagram {P : D.StructurePath → Prop}
    (hP : D.HoldsForGenericPath P) :
    ∃ O ∈ 𝓝 (complexStructurePath D.SymProduct),
      (data D hd).HoldsForGenericPath fun J => J ∈ O → P J := by
  obtain ⟨U, hUo, hU, G, hG, hGd, hGP⟩ := hP
  obtain ⟨K, hKd, -⟩ := D.exists_isNearlySymmetric
  set NS := {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
    D.metric F}
  set W := nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric NS
  set WU := nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric (NS ∩ U)
  -- the paths inside the set are an open set of paths
  have hsub : WU ⊆ W := fun J hJ => ⟨hJ.1, fun s hs => (hJ.2 s hs).1⟩
  let i : WU → W := inclusion hsub
  have hrange : range i = {J : W | ∀ s ∈ Icc (0 : ℝ) 1, J.1 s ∈ U} := by
    rw [range_inclusion]
    ext J
    exact ⟨fun h s hs => (h.2 s hs).2, fun h => ⟨J.2.1, fun s hs => ⟨J.2.2 s hs, h s hs⟩⟩⟩
  have hopen : IsOpen (range i) := by
    rw [hrange]
    exact isOpen_iff_mem_nhds.2 fun J hJ => PathSpace.eventually_forall_mem_field
      (fun J hJ => (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ.1.1).2) hUo J hJ
  have hemb : IsOpenEmbedding i := ⟨IsEmbedding.inclusion _, hopen⟩
  -- the neighbourhood of the complex structure
  have hJ₀ := ComplexStructurePath.isNearlySymmetricPathFor_smul_I
    (S := D.Surface) hKd.2.2.2.1 D.metric
  let J₀ : W := ⟨complexStructurePath D.SymProduct, hJ₀, fun _ _ => ⟨hKd, hJ₀⟩⟩
  have hmem : range i ∈ 𝓝 J₀ := hopen.mem_nhds (by
    rw [hrange]
    exact fun _ _ => hU)
  obtain ⟨O, hO, hOi⟩ := (mem_nhds_subtype _ _ _).1 hmem
  obtain ⟨T, hT, hTc, rfl⟩ := hG
  refine ⟨O, hO, (closure (range i))ᶜ ∪ range i ∩ ⋂ t ∈ T, i '' t,
    IsGδ.union isClosed_closure.isOpen_compl.isGδ (hopen.isGδ.inter
      (IsGδ.biInter_of_isOpen hTc fun t ht => hemb.isOpenMap t (hT t ht))), ?_, ?_⟩
  · refine dense_iff_inter_open.2 fun V hV hVne => ?_
    rcases (V ∩ range i).eq_empty_or_nonempty with he | ⟨_, hxV, x, rfl⟩
    · obtain ⟨x, hx⟩ := hVne
      exact ⟨x, hx, Or.inl fun hcl => absurd
        (mem_closure_iff.1 hcl V hV hx) (not_nonempty_iff_eq_empty.2 he)⟩
    obtain ⟨y, hyV, hyG⟩ := hGd.inter_open_nonempty _ (hV.preimage hemb.continuous) ⟨x, hxV⟩
    exact ⟨i y, hyV, Or.inr ⟨mem_range_self y, mem_iInter₂.2 fun t ht =>
      mem_image_of_mem i (hyG t ht)⟩⟩
  · rintro J hJ hJO
    have hJr : J ∈ range i := hOi hJO
    rcases hJ with h | ⟨-, h⟩
    · exact absurd (subset_closure hJr) h
    obtain ⟨x, rfl⟩ := hJr
    refine hGP x (mem_sInter.2 fun t ht => ?_)
    obtain ⟨y, hy, e⟩ := mem_iInter₂.1 h t ht
    rwa [← hemb.injective e]

end FloerAnalysis.AnalyticBridge

end
