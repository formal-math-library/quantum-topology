import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Conjugation
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Continuity
import Canon.Lemmas.Topology.OnePointFamily

/-!
# Conjugation of pairs is continuous

Let a compact group act by linear isometries on inner product spaces `E` and `F`, continuously and
such that the finite-dimensional subspaces lie in invariant ones. Then conjugation is continuous on
the linear isometries `E → F` and on the Thom spaces.

## Main definitions

* `ComplementaryLemmas.IsTameAction`: these actions. A universe `U` and its powers `Uⁿ` are examples.

## Main results

* `ComplementaryLemmas.exists_isCompact_conj`: the continuity on Thom spaces.
-/

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G]
  {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- An action by linear isometries that is continuous and under which every finite-dimensional
subspace lies in an invariant one. -/
structure IsTameAction (α : G →* (E ≃ₗᵢ[ℝ] E)) : Prop where
  continuous_apply : ∀ x, Continuous fun g => α g x
  exists_invariant_le : ∀ V : Submodule ℝ E, FiniteDimensional ℝ V →
    ∃ W : Submodule ℝ E, FiniteDimensional ℝ W ∧ (∀ g, ∀ w ∈ W, α g w ∈ W) ∧ V ≤ W

namespace IsTameAction

variable {α : G →* (E ≃ₗᵢ[ℝ] E)} (hα : IsTameAction α)

include hα

/-- A tame action is jointly continuous for the norm. -/
theorem continuous_norm : Continuous fun q : G × E => α q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g, x⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have h₁ : ∀ᶠ q : G × E in 𝓝 (g, x), dist (α q.1 x) (α g x) < ε / 2 :=
    Metric.tendsto_nhds.1 (((hα.continuous_apply x).comp continuous_fst).tendsto (g, x)) _
      (half_pos hε)
  have h₂ : ∀ᶠ q : G × E in 𝓝 (g, x), dist q.2 x < ε / 2 :=
    Metric.tendsto_nhds.1 (continuous_snd.tendsto (g, x)) _ (half_pos hε)
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  calc dist (α q.1 q.2) (α g x)
      ≤ dist (α q.1 q.2) (α q.1 x) + dist (α q.1 x) (α g x) := dist_triangle ..
    _ < ε := by rw [(α q.1).isometry.dist_eq]; linarith

/-- A tame action of a compact group is jointly continuous for the topology of the union of the
finite-dimensional subspaces. -/
theorem continuous_colimitTopology [CompactSpace G] [T2Space G] :
    @Continuous (G × E) E (@instTopologicalSpaceProd G E _ (colimitTopology E)) (colimitTopology E)
      fun q => α q.1 q.2 := by
  let π (x : Σ V : {V : Submodule ℝ E // FiniteDimensional ℝ V}, V.1) : E := x.2
  have hπ : @IsQuotientMap _ E _ (colimitTopology E) π := by
    refine @IsQuotientMap.mk _ _ _ (colimitTopology E) _
      (@IsCoinducing.mk _ _ _ (colimitTopology E) _ ?_) fun u =>
        ⟨⟨⟨ℝ ∙ u, inferInstance⟩, ⟨u, Submodule.mem_span_singleton_self u⟩⟩, rfl⟩
    refine Eq.trans ?_ (coinduced_iSup (f := π)).symm
    exact iSup_congr fun V => (coinduced_compose (f := Sigma.mk V) (g := π)).symm
  refine @IsQuotientMap.continuous_lift_prod_right _ E G E _ (colimitTopology E) _
    (colimitTopology E) _ π hπ (fun q => α q.1 q.2) ?_
  refine (@continuous_iff_continuousAt _ E _ (colimitTopology E) _).2 fun ⟨g, V, v⟩ => ?_
  have := V.2
  obtain ⟨W, hW, hinv, hVW⟩ := hα.exists_invariant_le V.1 V.2
  have hc : Continuous fun q : G × V.1 => (⟨α q.1 q.2, hinv _ _ (hVW q.2.2)⟩ : W) :=
    (hα.continuous_norm.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have he : IsOpenEmbedding fun q : G × V.1 =>
      (q.1, (⟨V, q.2⟩ : Σ V : {V : Submodule ℝ E // FiniteDimensional ℝ V}, V.1)) :=
    IsOpenEmbedding.id.prodMap .sigmaMk
  refine (@IsOpenEmbedding.continuousAt_iff _ _ E _ (fun q => α q.1 (π q.2)) _ _
    (colimitTopology E) he (g, v)).1 ?_
  have hc' : @Continuous (G × V.1) E _ (colimitTopology E) fun q => α q.1 q.2 :=
    @Continuous.comp _ W E _ _ (colimitTopology E) _ _
      (FoundationalLemmas.continuous_subspace_val W) hc
  exact @Continuous.continuousAt _ E _ (colimitTopology E) _ _ hc'

end IsTameAction

/-- The conjugate `g f g⁻¹` of a linear isometry. -/
def conjIsometry (α : G →* (E ≃ₗᵢ[ℝ] E)) (β : G →* (F ≃ₗᵢ[ℝ] F)) (g : G)
    (f : LinearIsometrySpace E F) : LinearIsometrySpace E F :=
  ⟨(β g).toLinearIsometry.comp (f.toLinearIsometry.comp (α g⁻¹).toLinearIsometry)⟩

variable {α : G →* (E ≃ₗᵢ[ℝ] E)} {β : G →* (F ≃ₗᵢ[ℝ] F)} [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- Conjugation of linear isometries by a compact group is jointly continuous. -/
theorem continuous_conjIsometry (hα : IsTameAction α) (hβ : IsTameAction β) :
    Continuous fun q : G × LinearIsometrySpace E F => conjIsometry α β q.1 q.2 := by
  refine continuous_isometries_iff.2 fun V _ => ?_
  obtain ⟨W, hW, hinv, hVW⟩ := hα.exists_invariant_le V inferInstance
  have hc : Continuous fun q : (G × LinearIsometrySpace E F) × V =>
      (⟨α q.1.1⁻¹ q.2, hinv _ _ (hVW q.2.2)⟩ : W) :=
    (hα.continuous_norm.comp ((continuous_fst.comp continuous_fst).inv.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hf : @Continuous _ F _ (colimitTopology F)
      fun q : (G × LinearIsometrySpace E F) × V => q.1.2 (α q.1.1⁻¹ q.2) :=
    @Continuous.comp _ _ F _ _ (colimitTopology F) _ _
      (FoundationalLemmas.continuous_linearIsometrySpace_apply W)
      ((continuous_snd.comp continuous_fst).prodMk hc)
  exact @Continuous.comp _ (G × F) F _ (@instTopologicalSpaceProd G F _ (colimitTopology F))
    (colimitTopology F) _ _ hβ.continuous_colimitTopology
    (@Continuous.prodMk G F _ _ (colimitTopology F) _ _ _ (continuous_fst.comp continuous_fst) hf)

/-- Conjugation is continuous on Thom spaces: it maps the part over a compact set of linear
isometries continuously to the part over a larger compact set. -/
theorem exists_isCompact_conj (hα : IsTameAction α) (hβ : IsTameAction β) {V : Submodule ℝ E}
    {W : Submodule ℝ F} [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hV : ∀ g, ∀ v ∈ V, α g v ∈ V) (hW : ∀ g, ∀ w ∈ W, β g w ∈ W)
    {K : Set (LinearIsometrySpace E F)} (hK : IsCompact K) :
    ∃ K' : Set (LinearIsometrySpace E F), IsCompact K' ∧
      ∃ h : ∀ (g : G) (p : {p : ThomPoint V W // p.isometry ∈ K}),
        (p.1.conj α β hV hW g).isometry ∈ K',
      Continuous fun q : G × OnePoint {p : ThomPoint V W // p.isometry ∈ K} =>
        q.2.map fun p => (⟨p.1.conj α β hV hW q.1, h q.1 p⟩ :
          {p : ThomPoint V W // p.isometry ∈ K'}) := by
  let K' := (fun q : G × LinearIsometrySpace E F => conjIsometry α β q.1 q.2) '' (Set.univ ×ˢ K)
  have h (g : G) (p : {p : ThomPoint V W // p.isometry ∈ K}) :
    (p.1.conj α β hV hW g).isometry ∈ K' := ⟨(g, p.1.isometry), ⟨trivial, p.2⟩, rfl⟩
  refine ⟨K', (isCompact_univ.prod hK).image (continuous_conjIsometry hα hβ), h, ?_⟩
  refine OnePoint.continuous_map_uncurry (φ := fun g (p : {p : ThomPoint V W // p.isometry ∈ K}) =>
    (⟨p.1.conj α β hV hW g, h g p⟩ : {p : ThomPoint V W // p.isometry ∈ K'})) ?_ fun s _ hs => ?_
  · exact (ThomPoint.isEmbedding_pair.continuous_iff.2 (((continuous_conjIsometry hα hβ).comp
      (continuous_fst.prodMk (ThomPoint.continuous_isometry.comp
        (continuous_subtype_val.comp continuous_snd)))).prodMk (hβ.continuous_norm.comp
          (continuous_fst.prodMk (ThomPoint.continuous_vector.comp
            (continuous_subtype_val.comp continuous_snd)))))).subtype_mk _
  · obtain ⟨r, hr⟩ := (hs.image (ThomPoint.continuous_vector.comp
      continuous_subtype_val)).isBounded.subset_closedBall 0
    refine ⟨{p | ‖p.1.vector‖ ≤ r}, isClosed_le (_root_.continuous_norm.comp
      (ThomPoint.continuous_vector.comp continuous_subtype_val)) continuous_const,
      Subtype.isCompact_iff.2 ?_, fun g x hx => ?_⟩
    · have he : Subtype.val '' {z : {p : ThomPoint V W // p.isometry ∈ K} | ‖z.1.vector‖ ≤ r} =
          {p : ThomPoint V W | p.isometry ∈ K ∧ ‖p.vector‖ ≤ r} :=
        Set.ext fun p => ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩⟩
      exact he ▸ ThomPoint.isCompact_part hK r
    · have := mem_closedBall_zero_iff.1 (hr ⟨_, hx, rfl⟩)
      exact ((β g).norm_map _).symm.le.trans this

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- The action on a universe is tame. -/
theorem isTameAction_act : IsTameAction 𝒰.act := ⟨𝒰.continuous_act, 𝒰.exists_invariant_le⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- The diagonal action on a power of a universe is tame. -/
theorem isTameAction_diagonalAct (n : ℕ) : IsTameAction (diagonalAct 𝒰 n) where
  continuous_apply x := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => 𝒰.continuous_act (x i))
  exists_invariant_le V hV := by
    let A : Submodule ℝ U := ⨆ i : Fin n, V.map (PiLp.projₗ 2 (fun _ : Fin n => U) i)
    obtain ⟨W, hW, hinv, hAW⟩ := 𝒰.exists_invariant_le A inferInstance
    let W' : Submodule ℝ (PiLp 2 fun _ : Fin n => U) :=
      { carrier := {x | ∀ i, x i ∈ W}
        add_mem' := fun hx hy i => add_mem (hx i) (hy i)
        zero_mem' := fun _ => zero_mem W
        smul_mem' := fun c _ hx i => W.smul_mem c (hx i) }
    refine ⟨W', ?_, fun g w hw i => hinv g _ (hw i), fun v hv i =>
      hAW (Submodule.mem_iSup_of_mem i ⟨v, hv, rfl⟩)⟩
    let f : W' →ₗ[ℝ] Fin n → W :=
      { toFun := fun v i => ⟨v.1 i, v.2 i⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective f fun v w h => Subtype.ext (PiLp.ext fun i =>
      congrArg Subtype.val (congrFun h i))

end ComplementaryLemmas
