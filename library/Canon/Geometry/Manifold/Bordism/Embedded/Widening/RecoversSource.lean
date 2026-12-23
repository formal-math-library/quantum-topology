import Canon.Geometry.Manifold.Bordism.Embedded.Sanity

universe u
open CategoryTheory Manifold Set Topology Simplicial
open scoped ContDiff
noncomputable section

namespace Manifold.EmbeddedBordismSanity

open TopologicalSpace
open scoped Manifold

section SplitPush

variable {H : Type*} [TopologicalSpace H] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The charted space on `Y` carried from `X` along a homeomorphism `e : Y ≃ₜ X`: its charts are
`e` followed by the charts of `X`.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
@[instance_reducible]
def pushTransportChartedSpace (e : Y ≃ₜ X) [ChartedSpace H X] : ChartedSpace H Y :=
  letI := e.toOpenPartialHomeomorph.singletonChartedSpace
    (Homeomorph.toOpenPartialHomeomorph_source e)
  ChartedSpace.comp H X Y

/-- Moving two charts along a homeomorphism does not change their transition map. Auxiliary
lemma.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem pushTransport_symm_trans (e : Y ≃ₜ X) (φ c : OpenPartialHomeomorph X H) :
    (e.toOpenPartialHomeomorph ≫ₕ φ).symm ≫ₕ (e.toOpenPartialHomeomorph ≫ₕ c) = φ.symm ≫ₕ c := by
  have h1 : e.toOpenPartialHomeomorph.symm ≫ₕ e.toOpenPartialHomeomorph =
      OpenPartialHomeomorph.refl X := by
    rw [← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
      Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph]
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm, h1,
    OpenPartialHomeomorph.refl_trans]

/-- A chart of the carried charted space is the homeomorphism followed by a chart of `X`.
Auxiliary lemma.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem mem_atlas_pushTransport (e : Y ≃ₜ X) [ChartedSpace H X] {g : OpenPartialHomeomorph Y H}
    (hg : g ∈ (let _ := pushTransportChartedSpace (H := H) e; atlas H Y)) :
    ∃ c ∈ atlas H X, g = e.toOpenPartialHomeomorph ≫ₕ c := by
  obtain ⟨f, hf, c, hc, rfl⟩ := hg
  have hf' : f = e.toOpenPartialHomeomorph := hf
  exact ⟨c, hc, by rw [hf']⟩

/-- The carried charted space has every structure groupoid that `X` has. Auxiliary lemma for the
entry below.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem pushTransport_hasGroupoid (e : Y ≃ₜ X) [ChartedSpace H X] (G : StructureGroupoid H)
    [HasGroupoid X G] :
    (let _ := pushTransportChartedSpace (H := H) e; HasGroupoid Y G) := by
  let _ := pushTransportChartedSpace (H := H) e
  refine ⟨fun {g g'} hg hg' => ?_⟩
  obtain ⟨c, hc, rfl⟩ := mem_atlas_pushTransport e hg
  obtain ⟨c', hc', rfl⟩ := mem_atlas_pushTransport e hg'
  rw [pushTransport_symm_trans]
  exact HasGroupoid.compatible hc hc'

/-- A chart of the maximal atlas of `X`, moved along the homeomorphism, lies in the maximal atlas
of the carried charted space.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem pushTransport_mem_maximalAtlas (e : Y ≃ₜ X) [ChartedSpace H X] (G : StructureGroupoid H)
    {φ : OpenPartialHomeomorph X H} (hφ : φ ∈ G.maximalAtlas X) :
    (let _ := pushTransportChartedSpace (H := H) e;
      e.toOpenPartialHomeomorph ≫ₕ φ ∈ G.maximalAtlas Y) := by
  intro _ g hg
  obtain ⟨c, hc, rfl⟩ := mem_atlas_pushTransport e hg
  rw [pushTransport_symm_trans, pushTransport_symm_trans]
  exact hφ c hc

end SplitPush

section SplitIncl

variable {E E' C : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup C] [NormedSpace ℝ C] (L : E' ≃L[ℝ] E × C)

/-- The split linear embedding `x ↦ L⁻¹ (x, 0)` of `E` into `E'`. Auxiliary definition for the
entry below.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
def splitIncl (x : E) : E' := L.symm (x, 0)

/-- `L` sends `splitIncl L x` back to `(x, 0)`.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem apply_splitIncl (x : E) : L (splitIncl L x) = (x, 0) := by
  simp [splitIncl]

/-- The image of `S` under `splitIncl L` is the preimage under `L` of `S × {0}`. Auxiliary lemma
for the entry below.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem image_splitIncl (S : Set E) : splitIncl L '' S = L ⁻¹' (S ×ˢ {0}) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [apply_splitIncl, hx]
  · intro hy
    refine ⟨(L y).1, hy.1, ?_⟩
    have h2 : (L y).2 = 0 := hy.2
    apply L.injective
    rw [apply_splitIncl]
    exact Prod.ext rfl h2.symm

/-- A point of the image of `S` under `splitIncl L` has its first coordinate under `L` in `S`.

See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem fst_apply_mem_of_mem_image_splitIncl {S : Set E} {y : E'} (hy : y ∈ splitIncl L '' S) :
    (L y).1 ∈ S := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [apply_splitIncl]
  exact hx

/-- A point of the image of `splitIncl L` is `splitIncl L` of its first coordinate under `L`.

See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem splitIncl_fst_apply_of_mem_image {S : Set E} {y : E'} (hy : y ∈ splitIncl L '' S) :
    splitIncl L (L y).1 = y := by
  obtain ⟨x, -, rfl⟩ := hy
  rw [apply_splitIncl]

/-- `S` is homeomorphic to its image under `splitIncl L`, with inverse `y ↦ (L y).1`. Auxiliary
definition for the entry below.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
def splitInclHomeomorph (S : Set E) : S ≃ₜ splitIncl L '' S where
  toFun x := ⟨splitIncl L x, x, x.2, rfl⟩
  invFun y := ⟨(L y).1, fst_apply_mem_of_mem_image_splitIncl L y.2⟩
  left_inv x := Subtype.ext (by simp only [apply_splitIncl])
  right_inv y := Subtype.ext (splitIncl_fst_apply_of_mem_image L y.2)
  continuous_toFun :=
    ((L.symm.continuous.comp (continuous_subtype_val.prodMk continuous_const))).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp (L.continuous.comp continuous_subtype_val)).subtype_mk _

/-- A point of the image is `splitIncl L` of its preimage.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem coe_eq_splitIncl_symm (S : Set E) (y : splitIncl L '' S) :
    (y : E') = splitIncl L ((splitInclHomeomorph L S).symm y : E) := by
  conv_lhs => rw [← (splitInclHomeomorph L S).apply_symm_apply y]
  rfl

variable {Em Hm : Type*} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  (I : ModelWithCorners ℝ Em Hm)

/-- The charted space on the image `splitIncl L '' S`, moved from `S`. Auxiliary definition for
the entry below.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
@[instance_reducible]
def splitInclChartedSpace (S : Set E) [ChartedSpace Hm S] : ChartedSpace Hm (splitIncl L '' S) :=
  pushTransportChartedSpace (splitInclHomeomorph L S).symm

/-- With the charts moved from `S` (any model with corners), the inclusion of `splitIncl L '' S`
into `E'` is a `C^∞` immersion when that of `S` into `E` is one: in the charts it reads
`u ↦ L⁻¹ (A (u, 0), 0)`, `A` the linear equivalence of the immersion chart of `S`. Auxiliary
lemma for the entry below.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem isImmersion_image_splitIncl (S : Set E) [ChartedSpace Hm S]
    (hS : IsImmersion I 𝓘(ℝ, E) ∞ (Subtype.val : S → E)) :
    (let _ := splitInclChartedSpace L (Hm := Hm) S;
      IsImmersion I 𝓘(ℝ, E') ∞ (Subtype.val : splitIncl L '' S → E')) := by
  intro _
  set e := (splitInclHomeomorph L S).symm with he
  obtain ⟨F, _, _, hF⟩ := hS
  refine ⟨F × C, inferInstance, inferInstance, fun y => ?_⟩
  have h := hF (e y)
  have hψ := h.codChart_mem_maximalAtlas
  let ψ' : OpenPartialHomeomorph E' E' := L.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    (h.codChart.prod (OpenPartialHomeomorph.refl C)) ≫ₕ L.symm.toHomeomorph.toOpenPartialHomeomorph
  have hval : ∀ z : splitIncl L '' S, (z : E') = splitIncl L (e z : E) := coe_eq_splitIncl_symm L S
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    ((ContinuousLinearEquiv.prodAssoc ℝ Em F C).symm.trans
      ((h.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ C)).trans L.symm))
    (e.toOpenPartialHomeomorph ≫ₕ h.domChart) ψ' ?_ ?_ ?_ ?_ ?_
  · simpa [mfld_simps] using h.mem_domChart_source
  · simp only [ψ', mfld_simps]
    rw [hval y]
    change (L (splitIncl L (e y : E))).1 ∈ h.codChart.source
    rw [apply_splitIncl]
    exact h.mem_codChart_source
  · exact pushTransport_mem_maximalAtlas e _ h.domChart_mem_maximalAtlas
  · have h1 : ContDiffOn ℝ ∞ h.codChart h.codChart.source :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hψ)
    have h2 : ContDiffOn ℝ ∞ h.codChart.symm h.codChart.target :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hψ)
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      have h3 : ContDiffOn ℝ ∞ (fun z : E' => L.symm (h.codChart (L z).1, (L z).2))
          (L ⁻¹' (h.codChart.source ×ˢ univ)) :=
        L.symm.contDiff.comp_contDiffOn (ContDiffOn.prodMk
          (h1.comp (contDiff_fst.comp L.contDiff).contDiffOn (fun z hz => hz.1))
          (contDiff_snd.comp L.contDiff).contDiffOn)
      convert h3 using 1
      · ext z
        simp [ψ', mfld_simps]
      · ext z
        simp [ψ', mfld_simps]
    · rw [contMDiffOn_iff_contDiffOn]
      have h3 : ContDiffOn ℝ ∞ (fun z : E' => L.symm (h.codChart.symm (L z).1, (L z).2))
          (L ⁻¹' (h.codChart.target ×ˢ univ)) :=
        L.symm.contDiff.comp_contDiffOn (ContDiffOn.prodMk
          (h2.comp (contDiff_fst.comp L.contDiff).contDiffOn (fun z hz => hz.1))
          (contDiff_snd.comp L.contDiff).contDiffOn)
      convert h3 using 1
      · ext z
        simp [ψ', mfld_simps]
      · ext z
        simp [ψ', mfld_simps]
  · intro u hu
    have hu' : u ∈ (h.domChart.extend I).target := by
      simp only [mfld_simps] at hu ⊢
      exact hu
    have hw := h.writtenInCharts hu'
    simp only [Function.comp_apply, mfld_simps] at hw ⊢
    rw [hval, Homeomorph.apply_symm_apply]
    simp [ψ', mfld_simps, apply_splitIncl, hw]
    constructor <;> rfl

/-- With the charts moved from `S`, the inclusion of `splitIncl L '' S` into `E'` is a smooth
embedding when that of `S` into `E` is one.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem isSmoothEmbedding_image_splitIncl (S : Set E) [ChartedSpace Hm S]
    (hS : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ (Subtype.val : S → E)) :
    (let _ := splitInclChartedSpace L (Hm := Hm) S;
      IsSmoothEmbedding I 𝓘(ℝ, E') ∞ (Subtype.val : splitIncl L '' S → E')) := by
  intro _
  exact ⟨isImmersion_image_splitIncl L I S hS.isImmersion, IsEmbedding.subtypeVal⟩

/-- With the charts moved from `S`, the image `splitIncl L '' S` is a smooth manifold when `S` is
one.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem isManifold_image_splitIncl (S : Set E) [ChartedSpace Hm S] [IsManifold I ∞ S] :
    (let _ := splitInclChartedSpace L (Hm := Hm) S; IsManifold I ∞ (splitIncl L '' S)) := by
  intro _
  exact { toHasGroupoid := pushTransport_hasGroupoid (splitInclHomeomorph L S).symm _ }

/-- With the charts moved from `S`, the boundary of `splitIncl L '' S`, as a subset of `E'`, is
the image of the boundary of `S`.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem val_image_boundary_image_splitIncl (S : Set E) [ChartedSpace Hm S] :
    (let _ := splitInclChartedSpace L (Hm := Hm) S;
      Subtype.val '' I.boundary (splitIncl L '' S) =
        splitIncl L '' (Subtype.val '' I.boundary S)) := by
  intro _
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨_, hy, rfl⟩, (coe_eq_splitIncl_symm L S y).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨splitInclHomeomorph L S w, ?_, rfl⟩
    show I.IsBoundaryPoint (splitInclHomeomorph L S w)
    have : I.IsBoundaryPoint ((splitInclHomeomorph L S).symm (splitInclHomeomorph L S w)) := by
      rw [Homeomorph.symm_apply_apply]
      exact hw
    exact this

/-- The composite of a smooth embedding with `splitIncl L` is a smooth embedding. -/
theorem isSmoothEmbedding_splitIncl_comp {M : Type*} [TopologicalSpace M] [ChartedSpace Hm M]
    {f : M → E} (hf : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ f) :
    IsSmoothEmbedding I 𝓘(ℝ, E') ∞ fun x => splitIncl L (f x) := by
  obtain ⟨F, _, _, hF⟩ := hf.isImmersion
  have hc : Continuous (splitIncl L) :=
    L.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have he : IsEmbedding (splitIncl L) :=
    IsEmbedding.of_comp hc (continuous_fst.comp L.continuous)
      (by
        have e : (fun y : E' => (L y).1) ∘ splitIncl L = id := funext fun x => by
          simp [apply_splitIncl]
        exact e ▸ IsEmbedding.id)
  refine ⟨IsImmersionOfComplement.isImmersion (F := F × C) fun y => ?_, he.comp hf.isEmbedding⟩
  have h := hF y
  have hψ := h.codChart_mem_maximalAtlas
  let ψ' : OpenPartialHomeomorph E' E' := L.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    (h.codChart.prod (OpenPartialHomeomorph.refl C)) ≫ₕ L.symm.toHomeomorph.toOpenPartialHomeomorph
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (hc.comp hf.contMDiff.continuous).continuousAt
    ((ContinuousLinearEquiv.prodAssoc ℝ Em F C).symm.trans
      ((h.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ C)).trans L.symm))
    h.domChart ψ' h.mem_domChart_source ?_ h.domChart_mem_maximalAtlas ?_ ?_
  · simp only [ψ', mfld_simps]
    change (L (splitIncl L (f y))).1 ∈ h.codChart.source
    rw [apply_splitIncl]
    exact h.mem_codChart_source
  · have h1 : ContDiffOn ℝ ∞ h.codChart h.codChart.source :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hψ)
    have h2 : ContDiffOn ℝ ∞ h.codChart.symm h.codChart.target :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hψ)
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      have h3 : ContDiffOn ℝ ∞ (fun z : E' => L.symm (h.codChart (L z).1, (L z).2))
          (L ⁻¹' (h.codChart.source ×ˢ univ)) :=
        L.symm.contDiff.comp_contDiffOn (ContDiffOn.prodMk
          (h1.comp (contDiff_fst.comp L.contDiff).contDiffOn (fun z hz => hz.1))
          (contDiff_snd.comp L.contDiff).contDiffOn)
      convert h3 using 1
      · ext z
        simp [ψ', mfld_simps]
      · ext z
        simp [ψ', mfld_simps]
    · rw [contMDiffOn_iff_contDiffOn]
      have h3 : ContDiffOn ℝ ∞ (fun z : E' => L.symm (h.codChart.symm (L z).1, (L z).2))
          (L ⁻¹' (h.codChart.target ×ˢ univ)) :=
        L.symm.contDiff.comp_contDiffOn (ContDiffOn.prodMk
          (h2.comp (contDiff_fst.comp L.contDiff).contDiffOn (fun z hz => hz.1))
          (contDiff_snd.comp L.contDiff).contDiffOn)
      convert h3 using 1
      · ext z
        simp [ψ', mfld_simps]
      · ext z
        simp [ψ', mfld_simps]
  · intro u hu
    have hw := h.writtenInCharts hu
    simp only [Function.comp_apply, mfld_simps] at hw ⊢
    simp [ψ', mfld_simps, apply_splitIncl, hw]
    constructor <;> rfl

/-- The map `N ↦ splitIncl L '' N` is continuous for the image topologies. -/
theorem continuous_imageTopology_image_splitIncl (S : Set (Set E)) (S' : Set (Set E'))
    (g : S → S') (hg : ∀ N, (g N : Set E') = splitIncl L '' N) :
    Continuous[imageTopology E I S, imageTopology E' I S'] g := by
  refine continuous_iSup_dom.2 fun M => continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun _ =>
    continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 ?_
  let A : E →L[ℝ] E' := (L.symm : E × C →L[ℝ] E').comp (ContinuousLinearMap.inl ℝ E C)
  let P : C^∞⟮I, M; 𝓘(ℝ, E), E⟯ → C^∞⟮I, M; 𝓘(ℝ, E'), E'⟯ := fun f =>
    ⟨fun x => A (f x), A.contDiff.comp_contMDiff f.contMDiff⟩
  have hP : Continuous[smoothMapTopology E I M, smoothMapTopology E' I M] P := by
    let _ := smoothMapTopology E I M
    refine continuous_iInf_rng.2 fun p => continuous_induced_rng.2 ?_
    refine ((ContinuousMap.continuous_postcomp ⟨_, (ContinuousLinearMap.compContinuousMultilinearMapL
      ℝ (fun _ : Fin p.2 => Em) E E' A).continuous⟩).comp (continuous_chartDerivative p.1 p.2)).congr
      fun f => ContinuousMap.ext fun z => ?_
    exact (A.iteratedFDerivWithin_comp_left ((contMDiffOn_iff_contDiffOn.1
      (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm p.1))) z z.2)
        (uniqueDiffOn_extChartAt_target p.1) z.2 (mod_cast le_top)).symm
  let Q : Emb E I M → Emb E' I M := fun f => ⟨P f.1, isSmoothEmbedding_splitIncl_comp L I f.2⟩
  have hE : Continuous Q :=
    continuous_induced_rng.2 (@Continuous.comp _ _ _ _ (smoothMapTopology E I M)
      (smoothMapTopology E' I M) _ _ hP continuous_induced_dom)
  have e : ∀ f : {f : Emb E I M // range f.1 ∈ S},
      range (P f.1.1) = (g ⟨_, f.2⟩ : Set E') := fun f => by
    rw [hg, ← range_comp]
    rfl
  have hF : Continuous fun f : {f : Emb E I M // range f.1 ∈ S} =>
      (⟨Q f.1, e f ▸ (g ⟨_, f.2⟩).2⟩ : {f : Emb E' I M // range f.1 ∈ S'}) :=
    (hE.comp continuous_subtype_val).subtype_mk _
  let _ : TopologicalSpace S' := imageTopology E' I S'
  have hin : Continuous fun f : {f : Emb E' I M // range f.1 ∈ S'} =>
      (⟨range f.1.1, f.2⟩ : S') :=
    continuous_iSup_rng (i := M) <| continuous_iSup_rng (i := ‹_›) <|
      continuous_iSup_rng (i := ‹_›) <| continuous_iSup_rng (i := ‹_›) <|
      continuous_iSup_rng (i := ‹_›) continuous_coinduced_rng
  exact Continuous.congr (hin.comp hF) fun f => Subtype.ext (e f)

end SplitIncl

section SemiCobPush

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {V V' : Submodule ℝ W}

/-- For finite-dimensional `V ≤ V'` there is a split `L₀ : V' ≃L V × C` whose inverse sends
`(v, 0)` to `v`.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem exists_split_of_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (h : V ≤ V') :
    ∃ (C : Submodule ℝ V') (L₀ : V' ≃L[ℝ] V × C),
      ∀ v : V, L₀.symm (v, 0) = Submodule.inclusion h v := by
  obtain ⟨C, hC⟩ := (LinearMap.range (Submodule.inclusion h)).exists_isCompl
  let J : V ≃ₗ[ℝ] LinearMap.range (Submodule.inclusion h) :=
    LinearEquiv.ofInjective _ (Submodule.inclusion_injective h)
  let K : (V × C) ≃ₗ[ℝ] V' :=
    (J.prodCongr (LinearEquiv.refl ℝ C)).trans (Submodule.prodEquivOfIsCompl _ C hC)
  have hK : ∀ v : V, K (v, 0) = Submodule.inclusion h v := by
    intro v
    simp [K, J]
  refine ⟨C, K.toContinuousLinearEquiv.symm, fun v => ?_⟩
  simpa using hK v

/-- For finite-dimensional `V ≤ V'` there is a split `L : V' × ℝ ≃L (V × ℝ) × C` whose inverse
sends `((v, s), 0)` to `(v, s)`.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem exists_split_prod_of_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (h : V ≤ V') :
    ∃ (C : Submodule ℝ V') (L : (V' × ℝ) ≃L[ℝ] (V × ℝ) × C),
      ∀ p : V × ℝ, L.symm (p, 0) = (Submodule.inclusion h p.1, p.2) := by
  obtain ⟨C, hC⟩ := (LinearMap.range (Submodule.inclusion h)).exists_isCompl
  let J : V ≃ₗ[ℝ] LinearMap.range (Submodule.inclusion h) :=
    LinearEquiv.ofInjective _ (Submodule.inclusion_injective h)
  let K : (V × C) ≃ₗ[ℝ] V' :=
    (J.prodCongr (LinearEquiv.refl ℝ C)).trans (Submodule.prodEquivOfIsCompl _ C hC)
  have hK : ∀ v : V, K (v, 0) = Submodule.inclusion h v := by
    intro v
    simp [K, J]
  let M : ((V × ℝ) × C) ≃ₗ[ℝ] V' × ℝ :=
    ((LinearEquiv.prodAssoc ℝ V ℝ C).trans
      ((LinearEquiv.refl ℝ V).prodCongr (LinearEquiv.prodComm ℝ ℝ C))).trans
      ((LinearEquiv.prodAssoc ℝ V C ℝ).symm.trans (K.prodCongr (LinearEquiv.refl ℝ ℝ)))
  refine ⟨C, M.toContinuousLinearEquiv.symm, fun p => ?_⟩
  simp only [M, LinearEquiv.coe_toContinuousLinearEquiv', ContinuousLinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.prodAssoc_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, LinearEquiv.prodComm_apply]
  exact Prod.ext (hK p.1) rfl

/-- The image under a split embedding `V → V'` of a member of `Sub₀(V)` is a member of `Sub₀(V')`.

See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem image_splitIncl_mem_closedSubmanifolds (n : ℕ) [NeZero n] {C : Submodule ℝ V'}
    (L₀ : V' ≃L[ℝ] V × C) {N : Set V} (hN : N ∈ closedSubmanifolds V n) :
    splitIncl L₀ '' N ∈ closedSubmanifolds V' n := by
  obtain ⟨⟨hc, -, cs, hm, hemb⟩, hK⟩ := hN
  have := hm
  let _ := splitInclChartedSpace L₀ (Hm := EuclideanSpace ℝ (Fin (n - 1))) N
  refine ⟨⟨?_, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty], inferInstance,
    isManifold_image_splitIncl L₀ _ N, isSmoothEmbedding_image_splitIncl L₀ _ N hemb⟩, ?_⟩
  · rw [image_splitIncl]
    exact (hc.prod isClosed_singleton).preimage L₀.continuous
  · exact hK.image (L₀.symm.continuous.comp (continuous_id.prodMk continuous_const))

/-- The image under a split embedding `V × ℝ → V' × ℝ` that is the inclusion on `V` and keeps the
height (hypothesis `hL`), of a member of `Sub(V)` is a member of `Sub(V')`. Auxiliary lemma for
the entry below.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem image_splitIncl_mem_properSubmanifolds (h : V ≤ V') (n : ℕ) [NeZero n]
    {C : Submodule ℝ V'} (L : (V' × ℝ) ≃L[ℝ] (V × ℝ) × C)
    (hL : ∀ p : V × ℝ, L.symm (p, 0) = (Submodule.inclusion h p.1, p.2)) {N : Set (V × ℝ)}
    (hN : N ∈ properSubmanifolds V n) : splitIncl L '' N ∈ properSubmanifolds V' n := by
  have h2 : ∀ p : V × ℝ, (splitIncl L p).2 = p.2 := fun p => by simp only [splitIncl, hL]
  obtain ⟨hK, hsub, cs, hm, hemb, hbd⟩ := hN
  have := hm
  let _ := splitInclChartedSpace L (Hm := EuclideanHalfSpace n) N
  refine ⟨hK.image (L.symm.continuous.comp (continuous_id.prodMk continuous_const)), ?_,
    inferInstance, isManifold_image_splitIncl L _ N, isSmoothEmbedding_image_splitIncl L _ N hemb,
    ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    show (splitIncl L p).2 ∈ Icc 0 1
    rw [h2]
    exact hsub hp
  · rw [val_image_boundary_image_splitIncl L (𝓡∂ n) N, hbd]
    ext z
    constructor
    · rintro ⟨p, ⟨hp, hT⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      show (splitIncl L p).2 = 0 ∨ (splitIncl L p).2 = 1
      rw [h2]
      exact hT
    · rintro ⟨⟨p, hp, rfl⟩, hT⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      have hT' : (splitIncl L p).2 = 0 ∨ (splitIncl L p).2 = 1 := hT
      rw [h2] at hT'
      exact hT'

/-- Under the source's hypotheses (`V ≤ V'` finite-dimensional subspaces of the ambient space,
`n ≥ 1`), pushing `(t; M)` along `V × ℝ ⊆ V' × ℝ` is a continuous
map `SemiCob(n)^V_k → SemiCob(n)^{V'}_k` that commutes with `pushPair`: the transition maps of the
system `{SemiCob(n)^V_k}_V`, level by level, whose direct limit `SemiCobColim` renders (that the
maps commute with faces and compose is not stated here), so that its union in `W × ℝ` is over a
system with these maps (upper bounds of two subspaces are not stated here). The push is defined
on all of `SemiCob(n)^V_k` and the slices, the rescaled pieces and transversality survive it;
continuity is checked on the generators of the level topology.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem exists_push_semiCob [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (h : V ≤ V')
    (n : ℕ) [NeZero n] (k : ℕ) :
    ∃ f : C(SemiCob V n k, SemiCob V' n k), ∀ x, pushPair W (f x).1 = pushPair W x.1 := by
  obtain ⟨C₀, L₀, hL₀⟩ := exists_split_of_le h
  obtain ⟨C₁, L, hL⟩ := exists_split_prod_of_le h
  have hup : ∀ M : Set (V × ℝ), splitIncl L '' M = Prod.map (Submodule.inclusion h) id '' M :=
    fun M => image_congr fun p _ => hL p
  have hslice : ∀ (M : Set (V × ℝ)) (c : ℝ),
      {v | (v, c) ∈ splitIncl L '' M} = splitIncl L₀ '' {v | (v, c) ∈ M} := by
    intro M c
    rw [hup]
    ext v'
    constructor
    · rintro ⟨p, hp, he⟩
      refine ⟨p.1, ?_, ?_⟩
      · have h2 : p.2 = c := congrArg Prod.snd he
        show (p.1, c) ∈ M
        rw [← h2]
        exact hp
      · rw [splitIncl, hL₀]
        exact congrArg Prod.fst he
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(v, c), hv, by rw [splitIncl, hL₀]; rfl⟩
  have hslab : ∀ (M : Set (V × ℝ)) (a b : ℝ),
      splitIncl L '' M ∩ slab V' a b = splitIncl L '' (M ∩ slab V a b) := by
    intro M a b
    rw [hup, hup]
    exact (image_inter_preimage _ M (slab V' a b)).symm
  have hresc : ∀ (M : Set (V × ℝ)) (a b : ℝ),
      rescale V' a b (splitIncl L '' M) = splitIncl L '' rescale V a b M := by
    intro M a b
    rw [hup, hup]
    ext ⟨v', s⟩
    constructor
    · rintro ⟨p, hp, he⟩
      have h1 : Submodule.inclusion h p.1 = v' := congrArg Prod.fst he
      refine ⟨(p.1, s), ?_, Prod.ext h1 rfl⟩
      have h2 : p.2 = a + (b - a) * s := congrArg Prod.snd he
      show (p.1, a + (b - a) * s) ∈ M
      rw [← h2]
      exact hp
    · rintro ⟨q, hq, he⟩
      refine ⟨(q.1, a + (b - a) * q.2), hq, ?_⟩
      have h1 : Submodule.inclusion h q.1 = v' := congrArg Prod.fst he
      have h2 : q.2 = s := congrArg Prod.snd he
      show (Submodule.inclusion h q.1, a + (b - a) * q.2) = (v', a + (b - a) * s)
      rw [h1, h2]
  have htr : ∀ (M : Set (V × ℝ)) (c : ℝ), IsTransverseAt V M c →
      IsTransverseAt V' (splitIncl L '' M) c := by
    intro M c hM
    rw [hup]
    rintro _ ⟨x, hx, rfl⟩ hc
    obtain ⟨γ, hγ, h0, hev, hd⟩ := hM x hx hc
    let Lm : V × ℝ →L[ℝ] V' × ℝ :=
      (V.subtypeL.codRestrict V' fun v => h v.2).prodMap (ContinuousLinearMap.id ℝ ℝ)
    have hLm : ∀ q, Lm q = Prod.map (Submodule.inclusion h) id q := fun _ => rfl
    have hγd : HasDerivAt γ (deriv γ 0) 0 :=
      ((hγ.differentiable (by simp)).differentiableAt).hasDerivAt
    refine ⟨Lm ∘ γ, Lm.contDiff.comp hγ, by simp only [Function.comp_apply, h0, hLm], ?_, ?_⟩
    · exact hev.mono fun s hs => ⟨γ s, hs, (hLm _).symm⟩
    · rw [(Lm.hasFDerivAt.comp_hasDerivAt 0 hγd).deriv]
      exact hd
  have hsc : ∀ x : SemiCob V n k, IsSemiCob V' n x.1.1 (splitIncl L '' x.1.2) := by
    rintro ⟨⟨t, M⟩, ht, hsub, hs, hp⟩
    refine ⟨ht, ?_, fun i => ?_, fun i j hij => ?_⟩
    · rw [hup]
      rintro _ ⟨p, hp', rfl⟩
      exact hsub hp'
    · show {v | (v, t i) ∈ splitIncl L '' M} ∈ closedSubmanifolds V' n
      rw [hslice]
      exact image_splitIncl_mem_closedSubmanifolds n L₀ (hs i)
    · show rescale V' (t i) (t j) (splitIncl L '' M ∩ slab V' (t i) (t j)) ∈
          properSubmanifolds V' n ∧ ∀ l, i ≤ l → l ≤ j →
            IsTransverseAt V' (splitIncl L '' M ∩ slab V' (t i) (t j)) (t l)
      rw [hslab, hresc]
      exact ⟨image_splitIncl_mem_properSubmanifolds h n L hL (hp i j hij).1, fun l h1 h2 =>
        htr _ _ ((hp i j hij).2 l h1 h2)⟩
  let _ : TopologicalSpace ((Fin (k + 1) → ℝ) × Set (V × ℝ)) :=
    generateFrom (slabGenerators V n k)
  let _ : TopologicalSpace ((Fin (k + 1) → ℝ) × Set (V' × ℝ)) :=
    generateFrom (slabGenerators V' n k)
  have hsl : ∀ i, Continuous fun x : SemiCob V n k =>
      (⟨{v | (v, x.1.1 i) ∈ x.1.2}, x.2.2.2.1 i⟩ : closedSubmanifolds V n) := fun i =>
    continuous_def.2 fun G hG => isOpen_induced_iff.2 ⟨_, isOpen_generateFrom_of_mem
      (g := slabGenerators V n k) (Or.inl (Or.inr ⟨i, G, hG, rfl⟩)),
        ext fun x => ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨_, hx⟩⟩⟩
  have hpc : ∀ i j (hij : i < j), Continuous fun x : SemiCob V n k =>
      (⟨rescale V (x.1.1 i) (x.1.1 j) (x.1.2 ∩ slab V (x.1.1 i) (x.1.1 j)),
        (x.2.2.2.2 i j hij).1⟩ : properSubmanifolds V n) := fun i j hij =>
    continuous_def.2 fun G hG => isOpen_induced_iff.2 ⟨_, isOpen_generateFrom_of_mem
      (g := slabGenerators V n k) (Or.inr ⟨i, j, G, hG, rfl⟩),
        ext fun x => ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨x.2.1 hij, _, hx⟩⟩⟩
  let g₀ : closedSubmanifolds V n → closedSubmanifolds V' n :=
    fun N => ⟨splitIncl L₀ '' N, image_splitIncl_mem_closedSubmanifolds n L₀ N.2⟩
  have hg₀ : Continuous g₀ := continuous_imageTopology_image_splitIncl L₀ (𝓡 (n - 1)) _ _ g₀ fun _ => rfl
  let g₁ : properSubmanifolds V n → properSubmanifolds V' n :=
    fun N => ⟨splitIncl L '' N, image_splitIncl_mem_properSubmanifolds h n L hL N.2⟩
  have hg₁ : Continuous g₁ := continuous_imageTopology_image_splitIncl L (𝓡∂ n) _ _ g₁ fun _ => rfl
  refine ⟨⟨fun x => ⟨(x.1.1, splitIncl L '' x.1.2), hsc x⟩, ?_⟩, fun x => ?_⟩
  · refine continuous_induced_rng.2 (continuous_generateFrom_iff.2 ?_)
    rintro U ((⟨O, hO, rfl⟩ | ⟨i, G, hG, rfl⟩) | ⟨i, j, G, hG, rfl⟩)
    · exact isOpen_induced (isOpen_generateFrom_of_mem (g := slabGenerators V n k)
        (Or.inl (Or.inl ⟨O, hO, rfl⟩)))
    · convert (hg₀.comp (hsl i)).isOpen_preimage G hG using 1
      ext x
      change (∃ h, _) ↔ _
      constructor
      · rintro ⟨h', hx⟩
        have e : (⟨_, h'⟩ : closedSubmanifolds V' n) = g₀ ⟨_, x.2.2.2.1 i⟩ :=
          Subtype.ext (hslice _ _)
        rw [e] at hx
        exact hx
      · intro hx
        have hmem : {v | (v, x.1.1 i) ∈ splitIncl L '' x.1.2} ∈ closedSubmanifolds V' n := by
          rw [hslice]
          exact (g₀ ⟨_, x.2.2.2.1 i⟩).2
        refine ⟨hmem, ?_⟩
        have e : (⟨_, hmem⟩ : closedSubmanifolds V' n) = g₀ ⟨_, x.2.2.2.1 i⟩ :=
          Subtype.ext (hslice _ _)
        show (⟨_, hmem⟩ : closedSubmanifolds V' n) ∈ G
        rw [e]
        exact hx
    · by_cases hij : i < j
      · convert (hg₁.comp (hpc i j hij)).isOpen_preimage G hG using 1
        ext x
        change (_ ∧ ∃ h, _) ↔ _
        have hE : rescale V' (x.1.1 i) (x.1.1 j)
            (splitIncl L '' x.1.2 ∩ slab V' (x.1.1 i) (x.1.1 j)) =
              splitIncl L '' rescale V (x.1.1 i) (x.1.1 j)
                (x.1.2 ∩ slab V (x.1.1 i) (x.1.1 j)) := by
          rw [hslab, hresc]
        constructor
        · rintro ⟨-, h', hx⟩
          have e : (⟨_, h'⟩ : properSubmanifolds V' n) = g₁ ⟨_, (x.2.2.2.2 i j hij).1⟩ :=
            Subtype.ext hE
          rw [e] at hx
          exact hx
        · intro hx
          have hmem : rescale V' (x.1.1 i) (x.1.1 j)
              (splitIncl L '' x.1.2 ∩ slab V' (x.1.1 i) (x.1.1 j)) ∈
                properSubmanifolds V' n := by
            rw [hE]
            exact (g₁ ⟨_, (x.2.2.2.2 i j hij).1⟩).2
          refine ⟨x.2.1 hij, hmem, ?_⟩
          have e : (⟨_, hmem⟩ : properSubmanifolds V' n) = g₁ ⟨_, (x.2.2.2.2 i j hij).1⟩ :=
            Subtype.ext hE
          show (⟨_, hmem⟩ : properSubmanifolds V' n) ∈ G
          rw [e]
          exact hx
      · convert isOpen_empty using 1
        ext x
        exact ⟨fun hx => absurd (x.2.1.lt_iff_lt.1 hx.1) hij, fun hx => hx.elim⟩
  · show (x.1.1, Prod.map Subtype.val id '' (splitIncl L '' x.1.2)) =
      (x.1.1, Prod.map Subtype.val id '' x.1.2)
    rw [hup, image_image]
    rfl

end SemiCobPush

end Manifold.EmbeddedBordismSanity

end
