import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.ThomSpace
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Continuity
import Canon.Lemmas.FoundationalLemmas.GeneratedSpectrum

/-!
# Composition is continuous on Thom spaces

## Main results

* `ComplementaryLemmas.continuous_comp_isometry`: the composites of two continuous families of linear
  isometries over a compact space are a continuous family.
* `ComplementaryLemmas.exists_isCompact_comp`: the composition of pairs is continuous on Thom spaces.
-/

open CategoryTheory CoordinateFree OnePoint Topology FoundationalLemmas

noncomputable section

namespace ComplementaryLemmas

variable {E F H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The composites `c d` are a continuous family if `c` is one and `d` is continuous on
finite-dimensional subspaces and keeps them in finite-dimensional subspaces. -/
theorem continuous_comp_of_forall {P : Type} [TopologicalSpace P]
    {c : P → LinearIsometrySpace F H} (hc : Continuous c) {d : P → E →ₗᵢ[ℝ] F}
    (hd : ∀ (V : Submodule ℝ E) [FiniteDimensional ℝ V],
      (Continuous fun r : P × V => d r.1 (r.2 : E)) ∧
        ∃ W : Submodule ℝ F, FiniteDimensional ℝ W ∧ ∀ p, ∀ x ∈ V, d p x ∈ W) :
    Continuous fun p => (⟨(c p).toLinearIsometry.comp (d p)⟩ : LinearIsometrySpace E H) := by
  refine continuous_isometries_iff.2 fun V _ => ?_
  obtain ⟨hb, W, hW, hb'⟩ := hd V
  exact @Continuous.comp _ _ H _ _ (colimitTopology H) _ _ (continuous_isometries_iff.1 hc W)
    ((continuous_fst (X := P) (Y := V)).prodMk (hb.subtype_mk fun r => hb' r.1 _ r.2.2))

/-- The composites of two continuous families of linear isometries over a compact space are a
continuous family. -/
theorem continuous_comp_isometry {P : Type} [TopologicalSpace P] [CompactSpace P]
    {c : P → LinearIsometrySpace F H} (hc : Continuous c) {d : P → LinearIsometrySpace E F}
    (hd : Continuous d) : Continuous fun p =>
      (⟨(c p).toLinearIsometry.comp (d p).toLinearIsometry⟩ : LinearIsometrySpace E H) :=
  continuous_comp_of_forall hc fun V _ =>
    ⟨(continuous_linearIsometrySpace_apply_norm V).comp
      ((hd.comp continuous_fst).prodMk continuous_snd),
      ⨆ p, V.map (d p).toLinearIsometry.toLinearMap, finiteDimensional_iSup_map ⟨d, hd⟩ V,
      fun p _ hx => le_iSup (fun p => V.map (d p).toLinearIsometry.toLinearMap) p
        (Submodule.mem_map_of_mem hx)⟩

variable {V : Submodule ℝ E} {W : Submodule ℝ F} {Z : Submodule ℝ H}

/-- Composition is continuous on Thom spaces: it maps the product of the parts over two compact sets
of linear isometries continuously to the part over a third. -/
theorem exists_isCompact_comp [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ Z] {K : Set (LinearIsometrySpace F H)} (hK : IsCompact K)
    {L : Set (LinearIsometrySpace E F)} (hL : IsCompact L) :
    ∃ K' : Set (LinearIsometrySpace E H), IsCompact K' ∧
      ∃ h : ∀ (q : {q : ThomPoint W Z // q.isometry ∈ K})
          (p : {p : ThomPoint V W // p.isometry ∈ L}), (q.1.comp p.1).isometry ∈ K',
      Continuous fun x : OnePoint {q : ThomPoint W Z // q.isometry ∈ K} ×
          OnePoint {p : ThomPoint V W // p.isometry ∈ L} =>
        (x.1.elim ∞ fun q => x.2.elim ∞ fun p => OnePoint.some ⟨q.1.comp p.1, h q p⟩ :
          OnePoint {p : ThomPoint V Z // p.isometry ∈ K'}) := by
  have := isCompact_iff_compactSpace.1 hK
  have := isCompact_iff_compactSpace.1 hL
  let c (x : K × L) : LinearIsometrySpace E H :=
    ⟨x.1.1.toLinearIsometry.comp x.2.1.toLinearIsometry⟩
  have hc : Continuous c := continuous_comp_isometry (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)
  have h (q : {q : ThomPoint W Z // q.isometry ∈ K}) (p : {p : ThomPoint V W // p.isometry ∈ L}) :
      (q.1.comp p.1).isometry ∈ Set.range c := ⟨(⟨_, q.2⟩, ⟨_, p.2⟩), rfl⟩
  refine ⟨Set.range c, isCompact_range hc, h, ?_⟩
  let φ (x : {q : ThomPoint W Z // q.isometry ∈ K} × {p : ThomPoint V W // p.isometry ∈ L}) :
      {p : ThomPoint V Z // p.isometry ∈ Set.range c} := ⟨x.1.1.comp x.2.1, h x.1 x.2⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (ThomPoint.isEmbedding_pair.continuous_iff.2 ?_) _
    refine (hc.comp (((ThomPoint.continuous_isometry.comp (continuous_subtype_val.comp
      continuous_fst)).subtype_mk fun x => x.1.2).prodMk ((ThomPoint.continuous_isometry.comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk fun x => x.2.2))).prodMk ?_
    exact (ThomPoint.continuous_apply_subspace.comp ((ThomPoint.continuous_isometry.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk ((ThomPoint.continuous_vector.comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk fun x => x.2.1.vector_mem))).add
          (ThomPoint.continuous_vector.comp (continuous_subtype_val.comp continuous_fst))
  have hpart {E' F' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup F']
      [InnerProductSpace ℝ F'] {V' : Submodule ℝ E'} {W' : Submodule ℝ F'} [FiniteDimensional ℝ V']
      [FiniteDimensional ℝ W'] {K : Set (LinearIsometrySpace E' F')} (hK : IsCompact K) (r : ℝ) :
      IsCompact {z : {p : ThomPoint V' W' // p.isometry ∈ K} | ‖z.1.vector‖ ≤ r} := by
    refine Subtype.isCompact_iff.2 ?_
    have he : Subtype.val '' {z : {p : ThomPoint V' W' // p.isometry ∈ K} | ‖z.1.vector‖ ≤ r} =
        {p : ThomPoint V' W' | p.isometry ∈ K ∧ ‖p.vector‖ ≤ r} :=
      Set.ext fun p => ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩⟩
    exact he ▸ ThomPoint.isCompact_part hK r
  have hprop (s : Set {p : ThomPoint V Z // p.isometry ∈ Set.range c}) (hs : IsCompact s) :
      IsCompact (φ ⁻¹' s) := by
    obtain ⟨r, hr⟩ := (hs.image (ThomPoint.continuous_vector.comp
      continuous_subtype_val)).isBounded.subset_closedBall 0
    refine ((hpart hK r).prod (hpart hL r)).of_isClosed_subset (hs.isClosed.preimage hφ)
      fun z hz => ?_
    have hn : ‖z.1.1.isometry z.2.1.vector + z.1.1.vector‖ ≤ r := by
      have := hr (Set.mem_image_of_mem _ hz)
      rwa [mem_closedBall_zero_iff] at this
    have := ThomPoint.norm_le_of_inner_eq_zero (z.1.1.inner_eq_zero _ z.2.1.vector_mem)
    exact ⟨this.2.trans hn, (z.1.1.isometry.toLinearIsometry.norm_map z.2.1.vector).ge.trans
      (this.1.trans hn)⟩
  have hmap : Continuous (OnePoint.map φ) := by
    refine OnePoint.continuous_map hφ ?_
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun s hs =>
      ⟨_, hprop s hs, fun z hz => hz⟩
  refine (hmap.comp SpectrumGenerators.continuous_onePointSmash).congr fun q => ?_
  obtain ⟨z, v⟩ := q
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => induction v using OnePoint.rec <;> rfl

end ComplementaryLemmas
