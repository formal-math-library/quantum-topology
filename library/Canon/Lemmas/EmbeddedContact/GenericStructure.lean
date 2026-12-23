/-
Embedded contact homology is that of a generic structure for the `C^∞` topology.
-/
import Canon.EmbeddedContact.Homology
import Canon.Lemmas.GaugeAnalysis.EmbeddedContact.CompatibleBaire

/-!
# Generic compatible structures

The almost complex structures compatible with a contact form carry the `C^∞` topology: they converge
when, in every chart, all derivatives of their coefficients converge uniformly on compact sets.
Embedded contact homology is the homology of the complex for all structures in a residual set for
this topology.

## Main results

* `EmbeddedContact.tendsto_nhds_iff_tendstoUniformlyOn`: **convergence of structures**.
* `EmbeddedContact.instTopologicalSpaceSubtype_eq_iInf`: **the topology**.
* `EmbeddedContact.isEmbeddedContactHomologyModTwo_iff_eventually_residual`: **the generic
  structure**.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis.PathSpace
open GaugeAnalysis.CompatibleStructure (E3 coefficients_const isInducing_constPath constPath)

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The coefficients of a structure in the chart at `x₀`. -/
private def coords (J : EndomorphismField (𝓡 3) M) (x₀ : M) (z : E3) : E3 →L[ℝ] E3 :=
  inTangentCoordinates (𝓡 3) (𝓡 3) id id J x₀ ((extChartAt (𝓡 3) x₀).symm z)

private theorem coords_eq (J : EndomorphismField (𝓡 3) M) {x₀ : M} {z : E3}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    coords J x₀ z =
      (tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) x₀).symm z) x₀
          ((extChartAt (𝓡 3) x₀).symm z)).comp
        ((show E3 →L[ℝ] E3 from J ((extChartAt (𝓡 3) x₀).symm z)).comp
          (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
            ((extChartAt (𝓡 3) x₀).symm z))) := by
  have hx : (extChartAt (𝓡 3) x₀).symm z ∈ (chartAt E3 x₀).source := by
    simpa [extChartAt_source] using (extChartAt (𝓡 3) x₀).map_target hz
  exact inTangentCoordinates_eq id id J hx hx

/-- The derivatives of a constant path are those of the structure. -/
private theorem coeffDeriv_const {J : EndomorphismField (𝓡 3) M} (hJ : IsCompatibleStructure α J)
    (x₀ : M) (k : ℕ) {p : ℝ × E3} (hp : p ∈ chartDomain E3 x₀) :
    coeffDeriv (fun _ => J) x₀ k p =
      (iteratedFDeriv ℝ k (coords J x₀) p.2).compContinuousLinearMap fun _ => .snd ℝ ℝ E3 := by
  have ho := isOpen_extChartAt_target (I := 𝓡 3) x₀
  have hs : ContDiffOn ℝ k (coords J x₀) (extChartAt (𝓡 3) x₀).target :=
    ((hJ.1 x₀).congr fun z hz => coords_eq J hz).of_le (by exact_mod_cast le_top)
  have h1 : EqOn (coefficients (fun _ => J) x₀) (coords J x₀ ∘ ContinuousLinearMap.snd ℝ ℝ E3)
      (chartDomain E3 x₀) := fun q hq =>
    (coefficients_const J x₀ hq.2).trans (coords_eq J hq.2).symm
  have h2 := ((hs.ftaylorSeriesWithin ho.uniqueDiffOn).compContinuousLinearMap
    (.snd ℝ ℝ E3)).mono (t := chartDomain E3 x₀) fun q hq => hq.2
  refine (iteratedFDerivWithin_congr h1 hp k).trans ((h2.eq_iteratedFDerivWithin_of_uniqueDiffOn
    le_rfl ((uniqueDiffOn_Icc zero_lt_one).prod ho.uniqueDiffOn) hp).symm.trans ?_)
  rw [← iteratedFDerivWithin_of_isOpen k ho hp.2]
  rfl

private theorem uniformContinuous_compContinuousLinearMap (k : ℕ) {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E →L[ℝ] F) :
    UniformContinuous fun m : F [×k]→L[ℝ] G => m.compContinuousLinearMap fun _ => g := by
  have h : LipschitzWith (∏ _i : Fin k, ‖g‖₊) fun m : F [×k]→L[ℝ] G =>
      m.compContinuousLinearMap fun _ => g := by
    refine .of_dist_le_mul fun m n => ?_
    rw [dist_eq_norm, dist_eq_norm, mul_comm]
    exact ((m - n).norm_compContinuousLinearMap_le fun _ => g).trans (by simp)
  exact h.uniformContinuous

/-- **Convergence of compatible structures** is uniform convergence of all derivatives of their
coefficients on the compact sets of every chart. -/
theorem tendsto_nhds_iff_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
    {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}} :
    Tendsto F l (𝓝 J) ↔ ∀ (x₀ : M) (k : ℕ), ∀ K ⊆ (extChartAt (𝓡 3) x₀).target, IsCompact K →
      TendstoUniformlyOn
        (fun i => iteratedFDeriv ℝ k fun z =>
          inTangentCoordinates (𝓡 3) (𝓡 3) id id (F i).1 x₀ ((extChartAt (𝓡 3) x₀).symm z))
        (iteratedFDeriv ℝ k fun z =>
          inTangentCoordinates (𝓡 3) (𝓡 3) id id J.1 x₀ ((extChartAt (𝓡 3) x₀).symm z)) l K := by
  rw [isInducing_constPath.tendsto_nhds_iff, Topology.IsInducing.subtypeVal.tendsto_nhds_iff,
    tendsto_nhds_iff]
  refine forall₂_congr fun x₀ k => ⟨fun h K hK hc => ?_, fun h K hc hK => ?_⟩
  · have h0 {z} (hz : z ∈ K) : ((0 : ℝ), z) ∈ chartDomain E3 x₀ := ⟨⟨le_rfl, zero_le_one⟩, hK hz⟩
    have h1 := (uniformContinuous_compContinuousLinearMap k
      (.inr ℝ ℝ E3)).comp_tendstoUniformlyOn ((h ({0} ×ˢ K) (isCompact_singleton.prod hc) (by
          rintro ⟨_, z⟩ ⟨rfl, hz⟩
          exact h0 hz)).comp fun z => ((0 : ℝ), z))
    have h2 (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) {z} (hz : z ∈ K) :
        (coeffDeriv (fun _ => J.1) x₀ k (0, z)).compContinuousLinearMap
          (fun _ => .inr ℝ ℝ E3) = iteratedFDeriv ℝ k (coords J.1 x₀) z := by
      rw [coeffDeriv_const J.2 x₀ k (h0 hz)]
      ext v w
      rfl
    exact ((h1.mono fun z hz => ⟨rfl, hz⟩).congr (.of_forall fun i z hz => h2 (F i) hz)).congr_right
      fun z hz => h2 J hz
  · have h1 := (uniformContinuous_compContinuousLinearMap k
      (.snd ℝ ℝ E3)).comp_tendstoUniformlyOn ((h (Prod.snd '' K) (by
          rintro _ ⟨p, hp, rfl⟩
          exact (hK hp).2) (hc.image continuous_snd)).comp (Prod.snd : ℝ × E3 → E3))
    exact ((h1.mono fun p hp => ⟨p, hp, rfl⟩).congr (.of_forall fun i p hp =>
      (coeffDeriv_const (F i).2 x₀ k (hK hp)).symm)).congr_right fun p hp =>
        (coeffDeriv_const J.2 x₀ k (hK hp)).symm

/-- **The topology of compatible structures is the `C^∞` topology**, the coarsest one for which, in
every chart, all derivatives of the coefficients depend continuously on the structure for uniform
convergence on compact sets. -/
theorem instTopologicalSpaceSubtype_eq_iInf :
    (instTopologicalSpaceSubtype :
        TopologicalSpace {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) =
      ⨅ (x₀ : M) (k : ℕ), .induced (fun J => UniformOnFun.ofFun
        {K | IsCompact K ∧ K ⊆ (extChartAt (𝓡 3) x₀).target} (iteratedFDeriv ℝ k fun z =>
          inTangentCoordinates (𝓡 3) (𝓡 3) id id J.1 x₀ ((extChartAt (𝓡 3) x₀).symm z)))
        inferInstance := by
  refine TopologicalSpace.ext_nhds fun J => ?_
  have h {ι : Type u} {l : Filter ι}
      {F : ι → {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}} :
      Tendsto F l (𝓝 J) ↔ Tendsto F l (@nhds _ (⨅ (x₀ : M) (k : ℕ), .induced
        (fun J => UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ (extChartAt (𝓡 3) x₀).target}
          (iteratedFDeriv ℝ k fun z => inTangentCoordinates (𝓡 3) (𝓡 3) id id J.1 x₀
            ((extChartAt (𝓡 3) x₀).symm z))) inferInstance) J) := by
    refine tendsto_nhds_iff_tendstoUniformlyOn.trans ?_
    simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
    refine forall₂_congr fun x₀ k => ?_
    rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
    exact ⟨fun h K hK => h K hK.2 hK.1, fun h K hK hc => h K ⟨hc, hK⟩⟩
  exact le_antisymm (h.1 tendsto_id) (h.2 tendsto_id)

/-- **Embedded contact homology is that of a generic structure**: of all compatible structures in a
residual set for the `C^∞` topology, the coarsest one for which, in every chart, all derivatives of
the coefficients depend continuously on the structure for uniform convergence on compact sets. -/
theorem isEmbeddedContactHomologyModTwo_iff_eventually_residual
    {o : Manifold.Orientation (𝓡 3) M} {Γ} {V : ModuleCat.{u} (ZMod 2)}
    {t : TopologicalSpace {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
    (ht : t = ⨅ (x₀ : M) (k : ℕ), .induced (fun J => UniformOnFun.ofFun
      {K | IsCompact K ∧ K ⊆ (extChartAt (𝓡 3) x₀).target} (iteratedFDeriv ℝ k fun z =>
        inTangentCoordinates (𝓡 3) (𝓡 3) id id J.1 x₀ ((extChartAt (𝓡 3) x₀).symm z)))
      inferInstance) :
    IsEmbeddedContactHomologyModTwo α Γ o V ↔ CompactSpace M ∧ T2Space M ∧
      Manifold3.IsContactForm o α ∧ Manifold3.IsNondegenerateReeb α ∧
      (∃ J, IsCompatibleStructure α J) ∧ ∀ᶠ J in @residual _ t, HasFiniteCounts α J.1 Γ ∧
        differential α J.1 Γ ∘ₗ differential α J.1 Γ = 0 ∧ Nonempty (homology α J.1 Γ ≅ V) := by
  obtain rfl : t = instTopologicalSpaceSubtype :=
    ht.trans instTopologicalSpaceSubtype_eq_iInf.symm
  constructor
  · rintro ⟨hM, hM', h1, h2, ⟨J⟩, G, hG, hd, h⟩
    exact ⟨hM, hM', h1, h2, ⟨J.1, J.2⟩, mem_of_superset (residual_of_dense_Gδ hG hd) h⟩
  · rintro ⟨hM, hM', h1, h2, ⟨J, hJ⟩, h⟩
    have := GaugeAnalysis.CompatibleStructure.baireSpace (α := α)
    obtain ⟨G, hs, hG, hd⟩ := mem_residual.1 h
    exact ⟨hM, hM', h1, h2, ⟨⟨J, hJ⟩⟩, G, hG, hd, fun J hJ => hs hJ⟩

end EmbeddedContact
