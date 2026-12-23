/-
Two generic properties of the paths of a diagram with analytic data hold together.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Generic paths near the complex structure

The nearly symmetric paths with all structures in an open set of fields form an open subspace of
the Baire space of nearly symmetric paths.  So the neighbourhoods of the complex structure in two
generic properties of a diagram with analytic data may be intersected, and a generic path in the
common neighbourhood has both properties.

## Main results

* `FloerAnalysis.PathSpace.eventually_forall_mem_field`: lying in an open set of fields is open.
* `FloerAnalysis.FlavourLevels.holdsForGenericPath_and`: two generic properties hold together.
* `FloerAnalysis.FlavourLevels.exists_path_and`: some path has both.
-/

open Set Filter Function HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

namespace PathSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- Near a path with all structures in an open set of fields, the smooth paths have all their
structures in it. -/
theorem eventually_forall_mem_field {Q : Set (Family E X)}
    (hQ : ∀ J ∈ Q, ∀ x₀, ContDiffOn ℝ ∞ (PathCoefficients.coefficients J x₀) (chartDomain E x₀))
    {U : Set (EndomorphismField 𝓘(ℝ, E) X)} (hU : IsOpen U) (J₀ : Q)
    (h₀ : ∀ s ∈ Icc (0 : ℝ) 1, J₀.1 s ∈ U) :
    ∀ᶠ J : Q in 𝓝 J₀, ∀ s ∈ Icc (0 : ℝ) 1, J.1 s ∈ U := by
  suffices h : ∀ᶠ J : Q in 𝓝 J₀, ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 → J.1 s ∈ U from
    h.mono fun J hJ s hs => hJ s hs hs
  refine isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (J : Q) s => s ∈ Icc (0 : ℝ) 1 → J.1 s ∈ U) fun s₀ hs₀ => ?_
  set l := 𝓝[{z : Q × ℝ | z.2 ∈ Icc (0 : ℝ) 1}] (J₀, s₀)
  have ht : Tendsto (β := EndomorphismField 𝓘(ℝ, E) X) (fun z : Q × ℝ => z.1.1 z.2) l
      (𝓝 (J₀.1 s₀)) := by
    refine (tendsto_comap_iff.2 ?_).mono_right
      (nhds_induced (T := smoothPathTopology 𝓘(ℝ, E)) _ _).ge
    refine (tendsto_nhds_iff (F := fun z : Q × ℝ => ((fun _ => z.1.1 z.2) : Family E X))
      (J := ((fun _ => J₀.1 s₀) : Family E X))).2 fun x₀ k K hK hKs => ?_
    exact PathCoefficients.tendstoUniformlyOn_slice (isOpen_extChartAt_target x₀)
      (fun z => hQ _ z.1.2 x₀) (hQ _ J₀.2 x₀) hs₀ self_mem_nhdsWithin
      ((continuous_snd.tendsto (J₀, s₀)).mono_left nhdsWithin_le_nhds) hK hKs
      fun L hL hLs => tendsto_nhds_iff.1
        (((continuous_subtype_val.comp continuous_fst).tendsto (J₀, s₀)).mono_left
          nhdsWithin_le_nhds) x₀ k L hL hLs
  exact eventually_nhdsWithin_iff.1 (ht.eventually (hU.mem_nhds (h₀ s₀ hs₀)))

end PathSpace

namespace FlavourLevels

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (E : AnalyticDiagram o)
  {P Q : E.StructurePath → Prop}

/-- **Two generic properties hold together.** -/
theorem holdsForGenericPath_and (hP : E.HoldsForGenericPath P) (hQ : E.HoldsForGenericPath Q) :
    E.HoldsForGenericPath fun J => P J ∧ Q J := by
  obtain ⟨U, hUo, hU, G, hG, hGd, hGP⟩ := hP
  obtain ⟨U', hUo', hU', G', hG', hGd', hGQ⟩ := hQ
  obtain ⟨K, hKd, -⟩ := E.exists_isNearlySymmetric
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have := baireSpace_isNearlySymmetricPathFor (g := E.metric) hKd.2.2.1 hKd.2.2.2.1
  set N := {J : EndomorphismPath 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) E.SymProduct |
    IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric J}
  set NS := {F | IsNearlySymmetric (range ∘ E.lower) (range ∘ E.upper) E.marked E.nearDiagonal
    E.metric F}
  set sp := fun V => nearlySymmetricPaths SymmetricProductSpace.mk E.nearDiagonal E.metric (NS ∩ V)
  have hsp : ∀ V J, J ∈ sp V ↔ J ∈ N ∧ ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ V := fun V J =>
    ⟨fun h => ⟨h.1, fun s hs => (h.2 s hs).2⟩, fun h => ⟨h.1, fun s hs =>
      ⟨⟨hKd, ⟨fun _ _ => h.1.1.1 s hs, h.1.1.2.comp
          (contMDiff_const.prodMk contMDiff_snd).contMDiffOn fun _ _ => ⟨hs, mem_univ _⟩⟩,
        fun _ _ => h.1.2.1 s hs, fun _ _ => h.1.2.2 s hs⟩, h.2 s hs⟩⟩⟩
  have hopen : ∀ V, IsOpen V → IsOpen (Subtype.val ⁻¹' sp V : Set N) := fun V hV =>
    isOpen_iff_mem_nhds.2 fun J hJ => (PathSpace.eventually_forall_mem_field
      (fun J hJ => (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ.1).2) hV J
      ((hsp V J.1).1 hJ).2).mono fun J' hJ' => (hsp V J'.1).2 ⟨J'.2, hJ'⟩
  have hsub : ∀ {V V'}, V ⊆ V' → sp V ⊆ sp V' := fun hVV' J hJ =>
    ⟨hJ.1, fun s hs => ⟨(hJ.2 s hs).1, hVV' (hJ.2 s hs).2⟩⟩
  let W := sp (U ∩ U')
  have heN : Topology.IsOpenEmbedding (inclusion (show W ⊆ N from fun J hJ => hJ.1)) :=
    ⟨Topology.IsEmbedding.inclusion _, by
      rw [range_inclusion]
      exact hopen _ (hUo.inter hUo')⟩
  have hres : ∀ {V} (hV : U ∩ U' ⊆ V), Topology.IsOpenEmbedding
      (inclusion (hsub hV : W ⊆ sp V)) := fun {V} hV =>
    ⟨Topology.IsEmbedding.inclusion _, by
      rw [range_inclusion]
      exact (hopen _ (hUo.inter hUo')).preimage
        (Topology.IsEmbedding.inclusion (show sp V ⊆ N from fun J hJ => hJ.1)).continuous⟩
  have hW : BaireSpace W :=
    let R : Set N := Subtype.val ⁻¹' W
    have : BaireSpace R := (hopen _ (hUo.inter hUo')).baireSpace
    ({ toFun := fun J => ⟨J.1.1, J.2⟩
       invFun := fun J => ⟨⟨J.1, J.2.1⟩, J.2⟩
       continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
       continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ } :
      R ≃ₜ W).baireSpace
  have e := hres (inter_subset_left : U ∩ U' ⊆ U)
  have e' := hres (inter_subset_right : U ∩ U' ⊆ U')
  refine ⟨U ∩ U', hUo.inter hUo', ⟨hU, hU'⟩, _, (hG.preimage e.continuous).inter
    (hG'.preimage e'.continuous), ?_, fun J hJ => ⟨hGP _ hJ.1, hGQ _ hJ.2⟩⟩
  exact @Dense.inter_of_Gδ _ _ hW _ _ (hG.preimage e.continuous) (hG'.preimage e'.continuous)
    (hGd.preimage e.isOpenMap) (hGd'.preimage e'.isOpenMap)

/-- The complex structure lies in every space of paths near it, so a property that holds for a
generic path holds for some path. -/
theorem exists_path (hP : E.HoldsForGenericPath P) : ∃ J, P J := by
  obtain ⟨U, -, hU, G, -, hGd, hGP⟩ := hP
  obtain ⟨K, hKd, -⟩ := E.exists_isNearlySymmetric
  have hJ := ComplexStructurePath.isNearlySymmetricPathFor_smul_I
    (S := E.Surface) hKd.2.2.2.1 E.metric
  have h0 : complexStructurePath E.SymProduct ∈ nearlySymmetricPaths SymmetricProductSpace.mk
      E.nearDiagonal E.metric ({F | IsNearlySymmetric (range ∘ E.lower) (range ∘ E.upper) E.marked
        E.nearDiagonal E.metric F} ∩ U) :=
    ⟨hJ, fun _ _ => ⟨⟨hKd, hJ⟩, hU⟩⟩
  have : Nonempty _ := ⟨(⟨_, h0⟩ : nearlySymmetricPaths SymmetricProductSpace.mk
      E.nearDiagonal E.metric ({F | IsNearlySymmetric (range ∘ E.lower) (range ∘ E.upper) E.marked
        E.nearDiagonal E.metric F} ∩ U))⟩
  obtain ⟨J, hJG⟩ := hGd.nonempty
  exact ⟨J.1, hGP J hJG⟩

/-- Some path has two properties that hold for generic paths. -/
theorem exists_path_and (hP : E.HoldsForGenericPath P) (hQ : E.HoldsForGenericPath Q) :
    ∃ J, P J ∧ Q J :=
  exists_path E (holdsForGenericPath_and E hP hQ)

end FlavourLevels

end FloerAnalysis
