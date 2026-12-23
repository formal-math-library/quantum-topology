import Canon.Geometry.Manifold.Bordism.Haloed
import Mathlib.Geometry.Manifold.Instances.Icc

open Set Manifold CategoryTheory Module
open scoped ContDiff

noncomputable section

namespace HaloedTwoBordismWidening.PointInterval

open SmoothManifoldCat TopologicalSpace

section Analytic

variable {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The restriction of a map with derivative `g'` to an open subset has derivative `g'`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem hasMFDerivAt_opens_comp {U : Opens E} {g : E → E'} {g' : E →L[ℝ] E'} (x : U)
    (hg : HasFDerivAt g g' (x : E)) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') (fun p : U => g p) x g' := by
  refine ⟨hg.continuousAt.comp continuous_subtype_val.continuousAt, ?_⟩
  have hx : (x : E) ∈ ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target := by
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using
      (chartAt E (x : E)).map_subtype_source (hs := ⟨x⟩) (mem_chart_source E (x : E))
  have h₁ : (extChartAt 𝓘(ℝ, E) x) x = (x : E) := by
    simp only [extChartAt, OpenPartialHomeomorph.extend, Opens.chartAt_eq, chartAt_self_eq,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, OpenPartialHomeomorph.subtypeRestr_coe,
      OpenPartialHomeomorph.refl_apply, domRestrict_apply, id_eq]
  rw [h₁, modelWithCornersSelf_coe, range_id]
  refine HasFDerivAt.hasFDerivWithinAt ?_
  refine hg.congr_of_eventuallyEq ?_
  have ho : IsOpen ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target :=
    ((chartAt E (x : E)).subtypeRestr ⟨x⟩).open_target
  filter_upwards [ho.mem_nhds hx] with y hy
  have := (chartAt E (x : E)).subtypeRestr_symm_apply ⟨x⟩ hy
  simp only [writtenInExtChartAt, extChartAt, Opens.chartAt_eq, chartAt_self_eq] at this ⊢
  simp only [Function.comp_apply, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, id_eq] at this
  exact congrArg g this

/-- A translation of a vector space is a chart of its maximal atlas.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem translate_mem_maximalAtlas (c : E') :
    (Homeomorph.addRight c).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ E' := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · have : ContDiff ℝ ∞ (fun y : E' => y + c) := by fun_prop
    simpa only [Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addRight,
      Homeomorph.toOpenPartialHomeomorph_source, contMDiffOn_iff_contDiffOn,
      contDiffOn_univ] using this
  · have : ContDiff ℝ ∞ (fun y : E' => y + -c) := by fun_prop
    simpa only [Homeomorph.addRight, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      Homeomorph.homeomorph_mk_coe_symm, Equiv.addRight_symm, Equiv.coe_addRight,
      Homeomorph.toOpenPartialHomeomorph_target, contMDiffOn_iff_contDiffOn, contDiffOn_univ]
      using this

/-- An affine map `x ↦ e (x, 0) + c` on an open subset is a smooth embedding.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothEmbedding_opens_affine (U : Opens E) (e : (E × F) ≃L[ℝ] E') (c : E') :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun p : U => e ((p : E), (0 : F)) + c) := by
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩, ?_⟩
  · apply IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop) e (chartAt E x)
      (Homeomorph.addRight (-c)).toOpenPartialHomeomorph (mem_chart_source E x)
      (by simp only [Homeomorph.toOpenPartialHomeomorph_source, mem_univ])
      (IsManifold.chart_mem_maximalAtlas x) (translate_mem_maximalAtlas (-c))
    intro y hy
    have hy' : y ∈ ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target := by
      simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
        preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ, id_eq] at hy
      rwa [Opens.chartAt_eq] at hy
    have := (chartAt E (x : E)).subtypeRestr_symm_apply ⟨x⟩ hy'
    simp only [Function.comp_apply, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, chartAt_self_eq] at this
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
      PartialEquiv.coe_trans]
    change e ((((chartAt E x).symm y : U) : E), 0) + c + -c = e (y, 0)
    rw [Opens.chartAt_eq, chartAt_self_eq, this, add_neg_cancel_right]
  · exact (Homeomorph.addRight c).isEmbedding.comp (e.toHomeomorph.isEmbedding.comp
      ((isEmbedding_prodMkLeft (0 : F)).comp Topology.IsEmbedding.subtypeVal))

/-- An affine map `x ↦ e (x, 0) + c` is a smooth embedding.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothEmbedding_affine (e : (E × F) ≃L[ℝ] E') (c : E') :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun p : E => e (p, (0 : F)) + c) := by
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩, ?_⟩
  · apply IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop) e (chartAt E x)
      (Homeomorph.addRight (-c)).toOpenPartialHomeomorph (mem_chart_source E x)
      (by simp only [Homeomorph.toOpenPartialHomeomorph_source, mem_univ])
      (IsManifold.chart_mem_maximalAtlas x) (translate_mem_maximalAtlas (-c))
    intro y _
    simp only [OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.coe_addRight, chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, CompTriple.comp_eq, Function.comp_apply,
      add_neg_cancel_right]
  · exact (Homeomorph.addRight c).isEmbedding.comp (e.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkLeft (0 : F)))

/-- `z ↦ (z, 0)` embeds `[0, 1]` in `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothEmbedding_Icc_prod :
    IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : Icc (0 : ℝ) 1 => ((z : ℝ), (0 : ℝ))) := by
  refine ⟨⟨Unit × ℝ, inferInstance, inferInstance, fun z => ?_⟩, ?_⟩
  · have h := (isImmersionOfComplement_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)) z
    let e : (EuclideanSpace ℝ (Fin 1) × (Unit × ℝ)) ≃L[ℝ] ℝ × ℝ :=
      ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm.trans
        (h.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
    refine IsImmersionAtOfComplement.mk_of_charts e h.domChart
      (h.codChart.prod (OpenPartialHomeomorph.refl ℝ)) h.mem_domChart_source
      ⟨h.mem_codChart_source, trivial⟩ h.domChart_mem_maximalAtlas ?_ ?_ ?_
    · have hψ := h.codChart_mem_maximalAtlas
      have h₁ := contMDiffOn_of_mem_maximalAtlas hψ
      have h₂ := contMDiffOn_symm_of_mem_maximalAtlas hψ
      rw [contMDiffOn_iff_contDiffOn] at h₁ h₂
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · rw [contMDiffOn_iff_contDiffOn]
        exact h₁.prodMap contDiffOn_id
      · rw [contMDiffOn_iff_contDiffOn]
        exact h₂.prodMap contDiffOn_id
    · intro w hw
      exact ⟨h.source_subset_preimage_source hw, trivial⟩
    · intro y hy
      have := h.writtenInCharts hy
      simp only [Function.comp_apply] at this
      simp only [Function.comp_apply, e, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply]
      have h' : h.codChart (((h.domChart.extend (𝓡∂ 1)).symm y : Icc (0 : ℝ) 1) : ℝ) =
          h.equiv (y, 0) := by
        simpa only [OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
          PartialHomeomorph.coe_toPartialEquiv_symm,
          OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
          ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply, PUnit.zero_eq,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
          PartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialHomeomorph]
          using this
      simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp,
        OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, id_eq, h']
      rfl
  · exact (isEmbedding_prodMkLeft (0 : ℝ)).comp Topology.IsEmbedding.subtypeVal

/-- The `mfderiv` of an affine map `x ↦ e (x, 0) + c` on an open subset.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem mfderiv_opens_affine (U : Opens E) (e : (E × F) ≃L[ℝ] E') (c : E') (x : U) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun p : U => e ((p : E), (0 : F)) + c) x v = e (v, 0) := by
  have hg : HasFDerivAt (fun y : E => e (y, (0 : F)) + c)
      ((e : E × F →L[ℝ] E').comp (ContinuousLinearMap.inl ℝ E F)) (x : E) :=
    ((e : E × F →L[ℝ] E').hasFDerivAt.comp _
      (hasFDerivAt_prodMk_left (x : E) (0 : F))).add_const c
  rw [(hasMFDerivAt_opens_comp x hg).mfderiv]
  rfl

/-- The velocity at `0` of the line `t ↦ t • u + c` is `u`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem mfderiv_line (u c : E') :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t : ℝ => t • u + c) 0 (1 : ℝ) = u := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t : ℝ => t • u + c) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight u) :=
    (((hasFDerivAt_id (0 : ℝ)).smul_const u).add_const c).hasMFDerivAt
  rw [h.mfderiv]
  exact one_smul ℝ u

/-- A real vector space as a smooth manifold.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
abbrev vecCat (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    SmoothManifoldCat where
  E := E
  H := E
  I := 𝓘(ℝ, E)
  M := E

/-- A constant vector along a continuous map into a vector space is a continuous section.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem continuous_constVector {X : Type} [TopologicalSpace X] {f : X → E'} (hf : Continuous f)
    (v : E') : Continuous (fun x => (⟨f x, v⟩ : TangentBundle 𝓘(ℝ, E') E')) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).symm.continuous.comp
    (hf.prodMk continuous_const)

variable {X : SmoothManifoldCat} [FiniteDimensional ℝ E']

/-- The constant frame `w` is a basis of every normal space of `e`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def IsNormalFrame (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (w : Fin k → E') : Prop :=
  ∀ x, LinearIndependent ℝ (fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x)) ∧
    ⊤ ≤ Submodule.span ℝ (range fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x))

/-- The constant frame `w` read in the normal spaces of `e`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def frameBasis (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M) :
    Module.Basis (Fin e.codim) ℝ (e.normalSpace x) :=
  (Module.Basis.mk (hw x).1 (hw x).2).reindex (finCongr hk.symm)

/-- The vectors of `frameBasis` are the classes of the frame.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem frameBasis_apply (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M) (i : Fin e.codim) :
    frameBasis e hk w hw x i = Submodule.Quotient.mk (w (finCongr hk i)) := by
  simp only [frameBasis, Basis.coe_reindex, Basis.coe_mk, finCongr_symm, Function.comp_apply,
    finCongr_apply]
  rfl

/-- The coorientation of `e` given by a constant frame `w`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def frameCoorientation (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) : e.Coorientation where
  orientation x := (frameBasis e hk w hw x).orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun i x => ⟨e.toFun x, w (finCongr hk i)⟩,
    fun _ => continuous_constVector e.isSmoothEmbedding.contMDiff.continuous _,
    fun _ _ => rfl, fun x _ => ⟨_, frameBasis_apply e hk w hw x, rfl⟩⟩

/-- A frame complementary to the image of `de` is a normal frame.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem isNormalFrame_of (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (w : Fin k → E')
    (hli : ∀ x (c : Fin k → ℝ) (u : TangentSpace X.I x),
      @id E' (mfderiv X.I 𝓘(ℝ, E') e.toFun x u) = ∑ i, c i • w i → c = 0)
    (hsp : ∀ x (v : E'), ∃ (c : Fin k → ℝ) (u : TangentSpace X.I x),
      v = @id E' (mfderiv X.I 𝓘(ℝ, E') e.toFun x u) + ∑ i, c i • w i) :
    IsNormalFrame e w := by
  intro x
  let w' : Fin k → TangentSpace 𝓘(ℝ, E') (e.toFun x) := w
  let p := LinearMap.range (mfderiv X.I 𝓘(ℝ, E') e.toFun x).toLinearMap
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : p.mkQ (∑ i, g i • w' i) = 0 := by
      rw [map_sum]
      simpa only [map_smul, Submodule.mkQ_apply] using hg
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨u, hu⟩ := h0
    exact congrFun (hli x g u hu)
  · rintro q -
    induction q using Submodule.Quotient.induction_on with | _ v => ?_
    obtain ⟨c, u, hv⟩ := hsp x v
    have hq : (Submodule.Quotient.mk v : e.normalSpace x) = p.mkQ (∑ i, c i • w' i) := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine ⟨u, ?_⟩
      rw [hv]
      exact (add_sub_cancel_right (G := E') _ _).symm
    rw [hq, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul, Submodule.mkQ_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [FiniteDimensional ℝ E'] in
/-- Every differential out of a zero-dimensional manifold vanishes.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem mfderiv_apply_of_subsingleton (Z : SmoothManifoldCat) [Subsingleton Z.E] (f : Z.M → E')
    (x : Z.M) (u : TangentSpace Z.I x) : @id E' (mfderiv Z.I 𝓘(ℝ, E') f x u) = 0 := by
  have : Subsingleton (TangentSpace Z.I x) := ‹Subsingleton Z.E›
  rw [Subsingleton.elim u 0, map_zero]
  rfl

/-- The whole of an interior embedding's boundaryless target, as a neighbourhood.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def topNbhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : InteriorEmbedding X (vecCat E)) : i.NbhdIndex :=
  ⟨⊤, subset_univ _,
    by simp only [Opens.coe_top, ModelWithCorners.interior_eq_univ, Std.le_refl]⟩

/-- The affine germ `x ↦ e (x, 0) + c` on the whole of `E`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def affineGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : (E × F) ≃L[ℝ] E') (c : E') :
    InteriorEmbedding ((vecCat E).ofOpens ⊤) (vecCat E') :=
  ⟨fun p => e ((p : E), (0 : F)) + c, isSmoothEmbedding_opens_affine ⊤ e c,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

end Analytic

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

/-- `[0, 1]` as a manifold with boundary.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
abbrev intervalCat : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 1)
  H := EuclideanHalfSpace 1
  I := 𝓡∂ 1
  M := Icc (0 : ℝ) 1

/-- The point `0 ∈ ℝ`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def pointLowEmb : InteriorEmbedding (vecCat E₀) (vecCat ℝ) :=
  ⟨fun p => ContinuousLinearEquiv.uniqueProd ℝ ℝ E₀ (p, (0 : ℝ)) + 0,
    isSmoothEmbedding_affine _ _, by simp only [ContinuousLinearEquiv.uniqueProd_apply,
      add_zero, range_const, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point `0 ∈ ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def pointTopEmb : InteriorEmbedding (vecCat E₀) (vecCat (ℝ × ℝ)) :=
  ⟨fun p => ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) E₀ (p, (0 : ℝ × ℝ)) + 0,
    isSmoothEmbedding_affine _ _, by simp only [ContinuousLinearEquiv.uniqueProd_apply,
      add_zero, range_const, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- `[0, 1] ⊆ ℝ`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def intervalLowEmb : InteriorEmbedding intervalCat (vecCat ℝ) :=
  ⟨fun z => (z : ℝ), isSmoothEmbedding_subtypeVal_Icc, by simp only [Subtype.range_coe_subtype,
    mem_Icc, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- `[0, 1] ⊆ ℝ × {0} ⊆ ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def intervalTopEmb : InteriorEmbedding intervalCat (vecCat (ℝ × ℝ)) :=
  ⟨fun z => ((z : ℝ), (0 : ℝ)), isSmoothEmbedding_Icc_prod,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point has codimension `1` in `ℝ`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem pointLowEmb_codim : pointLowEmb.codim = 1 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_self, finrank_euclideanSpace,
    Fintype.card_eq_zero, tsub_zero]

/-- The point has codimension `2` in `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem pointTopEmb_codim : pointTopEmb.codim = 2 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod, finrank_self,
    Nat.reduceAdd, finrank_euclideanSpace, Fintype.card_eq_zero, tsub_zero]

/-- The interval has codimension `0` in `ℝ`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem intervalLowEmb_codim : intervalLowEmb.codim = 0 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_self, finrank_euclideanSpace,
    Fintype.card_unique, tsub_self]

/-- The interval has codimension `1` in `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem intervalTopEmb_codim : intervalTopEmb.codim = 1 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod, finrank_self,
    Nat.reduceAdd, finrank_euclideanSpace, Fintype.card_unique, Nat.add_one_sub_one]

/-- `e₁` is a normal frame of the point in `ℝ`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem pointLow_frame : IsNormalFrame pointLowEmb ![(1 : ℝ)] := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v], 0, ?_⟩)
  · rw [mfderiv_apply_of_subsingleton (vecCat E₀)] at hu
    ext i
    fin_cases i
    simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Pi.zero_apply,
      Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one, smul_eq_mul, mul_one,
      Finset.sum_singleton] using hu.symm
  · rw [mfderiv_apply_of_subsingleton (vecCat E₀)]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_singleton, one_smul, zero_add]

/-- `(e₁, e₂)` is a normal frame of the point in `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem pointTop_frame : IsNormalFrame pointTopEmb ![((1 : ℝ), (0 : ℝ)), (0, 1)] := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v.1, v.2], 0, ?_⟩)
  · rw [mfderiv_apply_of_subsingleton (vecCat E₀)] at hu
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk,
      smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add] at hu
    ext i
    fin_cases i
    · exact (congrArg Prod.fst hu).symm
    · exact (congrArg Prod.snd hu).symm
  · rw [mfderiv_apply_of_subsingleton (vecCat E₀)]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]

/-- The differential of `[0, 1] ⊆ ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem hasMFDerivAt_intervalTopEmb (z : Icc (0 : ℝ) 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) intervalTopEmb.toFun z
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z)) :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).hasMFDerivAt.comp z
    ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])).hasMFDerivAt

/-- The inclusion `[0, 1] ⊆ ℝ` sends `a • 1` to `a`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem mfderiv_subtypeVal_Icc_smul_one (z : Icc (0 : ℝ) 1) (a : ℝ) :
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z (a • (1 : TangentSpace (𝓡∂ 1) z)) : ℝ) =
      a := by
  rw [map_smul, mfderiv_subtypeVal_Icc_one]
  exact mul_one a

/-- The empty frame is a normal frame of `[0, 1]` in `ℝ`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem intervalLow_frame : IsNormalFrame intervalLowEmb (Fin.elim0 : Fin 0 → ℝ) := by
  refine isNormalFrame_of _ _ (fun x c u hu => Subsingleton.elim _ _)
    (fun z v => ⟨Fin.elim0, v • (1 : TangentSpace (𝓡∂ 1) z), ?_⟩)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact (mfderiv_subtypeVal_Icc_smul_one z v).symm

/-- `e₂` is a normal frame of `[0, 1]` in `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem intervalTop_frame : IsNormalFrame intervalTopEmb ![((0 : ℝ), (1 : ℝ))] := by
  refine isNormalFrame_of _ _ (fun z c u hu => ?_)
    (fun z v => ⟨![v.2], v.1 • (1 : TangentSpace (𝓡∂ 1) z), ?_⟩)
  · rw [(hasMFDerivAt_intervalTopEmb z).mfderiv] at hu
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Prod.smul_mk, smul_eq_mul, mul_zero,
      mul_one] at hu
    ext i
    fin_cases i
    exact (congrArg Prod.snd hu).symm
  · rw [(hasMFDerivAt_intervalTopEmb z).mfderiv]
    have h := mfderiv_subtypeVal_Icc_smul_one z v.1
    rw [Fin.sum_univ_one]
    ext
    · change v.1 = @id ℝ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z (v.1 • 1)) + v.2 * 0
      have h' : @id ℝ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z (v.1 • 1)) = v.1 := h
      rw [h', mul_zero, add_zero]
    · change v.2 = 0 + v.2 * 1
      ring

/-- The halo `0 ∈ ℝ ⊆ ℝ²` of the point, cooriented by `e₁` and `(e₁, e₂)`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.9, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def pointHalo : (vecCat E₀).HaloPair 0 where
  low := ⟨vecCat ℝ, pointLowEmb, by simp only [InteriorEmbedding.dim, finrank_self, zero_add],
    frameCoorientation pointLowEmb pointLowEmb_codim _ pointLow_frame⟩
  top := ⟨vecCat (ℝ × ℝ), pointTopEmb, by simp only [InteriorEmbedding.dim, finrank_prod,
      finrank_self, Nat.reduceAdd, zero_add],
    frameCoorientation pointTopEmb pointTopEmb_codim _ pointTop_frame⟩
  incl := ⟨topNbhd pointLowEmb, affineGerm (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0,
    fun _ => by simp only [Nat.reduceAdd, pointTopEmb, ContinuousLinearEquiv.uniqueProd_apply,
      Nat.succ_eq_add_one, pointLowEmb, affineGerm, ContinuousLinearEquiv.refl_apply, add_zero,
      Prod.mk_eq_zero, and_self]⟩

/-- The point as a haloed `0`-manifold.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.9, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def point : HaloedObject 0 where
  X := vecCat E₀
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_eq_zero]
  compactSpace := inferInstance
  boundaryless := inferInstance
  halo := pointHalo

/-- The halo `[0, 1] ⊆ ℝ ⊆ ℝ²` of the interval, cooriented by `e₂` in `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.9, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def intervalHalo : intervalCat.HaloPair 0 where
  low := ⟨vecCat ℝ, intervalLowEmb, by simp only [InteriorEmbedding.dim, finrank_self, zero_add],
    frameCoorientation intervalLowEmb intervalLowEmb_codim _ intervalLow_frame⟩
  top := ⟨vecCat (ℝ × ℝ), intervalTopEmb, by simp only [InteriorEmbedding.dim, finrank_prod,
      finrank_self, Nat.reduceAdd, zero_add],
    frameCoorientation intervalTopEmb intervalTopEmb_codim _ intervalTop_frame⟩
  incl := ⟨topNbhd intervalLowEmb, affineGerm (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0,
    fun _ => by simp only [Nat.reduceAdd, intervalTopEmb, intervalLowEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, add_zero]⟩

/-- The map of halos of the point onto the end `c` of the interval: translation by `c`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.9, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def endHom (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    pointHalo.Hom intervalHalo (fun _ => (⟨c, hc⟩ : Icc (0 : ℝ) 1)) where
  low := ⟨topNbhd pointLowEmb, affineGerm (ContinuousLinearEquiv.prodUnique ℝ ℝ E₀) c,
    fun _ => by simp only [Nat.reduceAdd, intervalHalo, intervalLowEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, pointHalo, pointLowEmb,
      ContinuousLinearEquiv.uniqueProd_apply, Nat.succ_eq_add_one,
      ContinuousLinearEquiv.prodUnique_apply, add_zero, zero_add, Function.comp_apply]⟩
  top := ⟨topNbhd pointTopEmb,
    affineGerm (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (c, 0),
    fun _ => by simp only [Nat.reduceAdd, intervalHalo, intervalTopEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, pointHalo, pointTopEmb,
      ContinuousLinearEquiv.uniqueProd_apply, Nat.succ_eq_add_one,
      ContinuousLinearEquiv.prodUnique_apply, add_zero, zero_add, Function.comp_apply]⟩
  incl_comm _ _ _ _ _ := by
    simp only [Nat.reduceAdd, intervalHalo, affineGerm, ContinuousLinearEquiv.refl_apply,
      pointHalo, Nat.succ_eq_add_one, ContinuousLinearEquiv.prodUnique_apply, add_zero]
    exact Prod.ext rfl (add_zero _)

/-- `endHom c` carries `e₁` into the interval at sign `s` whenever `s t + c ∈ [0, 1]` for small
`t > 0`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.9, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem endHom_low_isNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (endHom c hc).low.IsNormalTo (range intervalHalo.low.emb.toFun) s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  refine ⟨frameBasis pointLowEmb pointLowEmb_codim _ pointLow_frame x, rfl, fun i => ?_⟩
  refine ⟨(1 : ℝ), (frameBasis_apply pointLowEmb pointLowEmb_codim _ pointLow_frame x i).trans
    (congrArg _ (Matrix.cons_val_fin_one _ _ _)), fun t => t • (1 : ℝ) + c,
    by simp only [zero_smul, zero_add]; rfl, ?_, ?_, ε, hε,
    fun t ht => ⟨⟨_, hs t ht⟩, by simp only [smul_eq_mul, mul_one]; rfl⟩⟩
  · exact contMDiff_iff_contDiff.mpr (by fun_prop)
  · exact (mfderiv_line (1 : ℝ) c).trans (mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ ℝ E₀) c ⟨pointLowEmb.toFun x, trivial⟩ (1 : ℝ)).symm

/-- `endHom c` carries `e₁` along `ℝ × {0}` into the interval at sign `s` and `e₂` to the
coorientation `e₂` of the interval in `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.9, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem endHom_isTopNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (endHom c hc).IsTopNormalTo s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  refine ⟨frameBasis pointTopEmb pointTopEmb_codim _ pointTop_frame x, rfl, fun i => ?_⟩
  have hv := frameBasis_apply pointTopEmb pointTopEmb_codim _ pointTop_frame x i
  generalize hj : finCongr pointTopEmb_codim i = j at hv
  have hij : i.val = j.val := by rw [← hj]; rfl
  refine ⟨_, hv, fun hi => ?_, fun hi => ?_⟩
  · obtain rfl : j = 0 := Fin.ext (hij ▸ hi)
    refine ⟨fun t => t • ((1 : ℝ), (0 : ℝ)) + (c, 0), by simp only [Nat.reduceAdd,
        intervalHalo, intervalTopEmb, zero_smul, zero_add],
      contMDiff_iff_contDiff.mpr (by fun_prop), ?_, ε, hε,
      fun t _ => ⟨⟨t + c, trivial⟩, by simp only [Nat.reduceAdd, intervalHalo, affineGerm,
        ContinuousLinearEquiv.refl_apply, add_zero, Prod.smul_mk, smul_eq_mul, mul_one,
        mul_zero, Prod.mk_add_mk]⟩,
      fun t ht => ⟨⟨_, hs t ht⟩, by simp only [Nat.reduceAdd, intervalHalo, intervalTopEmb,
        Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero]⟩⟩
    exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (c, 0) ⟨pointTopEmb.toFun x, trivial⟩
      ((1 : ℝ), (0 : ℝ))).symm
  · obtain rfl : j = 1 := Fin.ext (hij ▸ hi)
    refine ⟨frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _, rfl,
      fun j' => ?_⟩
    refine (frameBasis_apply intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _ j').trans
      (congrArg _ (Eq.trans ?_ (mfderiv_opens_affine ⊤
        (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (c, 0) ⟨pointTopEmb.toFun x, trivial⟩
        ((0 : ℝ), (1 : ℝ))).symm))
    simp only [Matrix.cons_val_fin_one, ContinuousLinearEquiv.prodUnique_apply]

/-- The interval `[0, 1] ⊆ ℝ ⊆ ℝ²` as a haloed 1-bordism from the point to itself: in-end `0`,
out-end `1`, `f_in` and `f_out` the translations by `0` and `e₁` (Pstrągowski, Figure 10).
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.9, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def interval : HaloedBordism point point where
  W := intervalCat
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_unique, zero_add]
  compactSpace := inferInstance
  halo := intervalHalo
  inclIn _ := ⟨0, by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self]⟩
  inclOut _ := ⟨1, by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self]⟩
  injective := ⟨fun _ _ _ => Subsingleton.elim (α := E₀) _ _,
    fun _ _ _ => Subsingleton.elim (α := E₀) _ _⟩
  disjoint_range := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    exact zero_ne_one (congrArg Subtype.val h).symm
  range_union := by
    have : Nonempty point.X.M := ⟨(0 : E₀)⟩
    rw [range_const, range_const, boundary_Icc, insert_eq]
    rfl
  idIn := endHom 0 (by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self])
  idIn_normal := endHom_low_isNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  idIn_top_normal := endHom_isTopNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  idOut := endHom 1 (by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self])
  idOut_normal := endHom_low_isNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  idOut_top_normal := endHom_isTopNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- The doubling `v ↦ 2 v` of `E`, read on `E × E₀`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def doubling (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × E₀) ≃L[ℝ] E :=
  (ContinuousLinearEquiv.prodUnique ℝ E E₀).trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero))

/-- `doubling E` sends `(v, 0)` to `2 v`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem doubling_apply (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    doubling E (v, 0) = (2 : ℝ) • v := rfl

/-- Doubling every vector of a basis preserves its orientation.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem orientation_unitsSMul_two {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module ℝ M] (e : Basis ι ℝ M) :
    (e.unitsSMul fun _ => Units.mk0 (2 : ℝ) two_ne_zero).orientation = e.orientation :=
  ((e.orientation_eq_iff_det_pos _).2 (by
    rw [e.det_unitsSMul_self]
    exact Finset.prod_pos fun _ _ => two_pos)).symm

/-- The doubled `frameBasis` is the class of the doubled frame.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem frameBasis_unitsSMul_two {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {X : SmoothManifoldCat} (e : InteriorEmbedding X (vecCat E'))
    {k : ℕ} (hk : e.codim = k) (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M)
    (i : Fin e.codim) :
    (frameBasis e hk w hw x).unitsSMul (fun _ => Units.mk0 (2 : ℝ) two_ne_zero) i =
      Submodule.Quotient.mk ((2 : ℝ) • w (finCongr hk i)) := by
  rw [Basis.unitsSMul_apply, frameBasis_apply]
  change (2 : ℝ) • (Submodule.Quotient.mk (w (finCongr hk i)) : e.normalSpace x) = _
  exact (Submodule.Quotient.mk_smul _ _ _).symm

/-- The germ `x ↦ 2 x` of the halation `0 ∈ ℝ` of the point, over the identity.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def doublingLow : pointHalo.low.Germ pointHalo.low.Y (pointHalo.low.emb.toFun ∘ id) :=
  ⟨topNbhd pointLowEmb, affineGerm (doubling ℝ) 0, fun _ => by
    simp only [Nat.reduceAdd, pointHalo, pointLowEmb, ContinuousLinearEquiv.uniqueProd_apply,
      Nat.succ_eq_add_one, affineGerm, ContinuousLinearEquiv.refl_apply, doubling_apply,
      smul_eq_mul, add_zero, mul_zero, Function.comp_apply]⟩

/-- The germ `v ↦ 2 v` of the halation `0 ∈ ℝ²` of the point, over the identity.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def doublingTop : pointHalo.top.Germ pointHalo.top.Y (pointHalo.top.emb.toFun ∘ id) :=
  ⟨topNbhd pointTopEmb, affineGerm (doubling (ℝ × ℝ)) 0, fun _ => by
    simp only [Nat.reduceAdd, pointHalo, pointTopEmb, ContinuousLinearEquiv.uniqueProd_apply,
      Nat.succ_eq_add_one, affineGerm, ContinuousLinearEquiv.refl_apply, doubling_apply,
      add_zero, smul_zero, Function.comp_apply]⟩

/-- The map of halos of the point to itself by the germs `x ↦ 2 x` on `ℝ` and `v ↦ 2 v` on `ℝ²`;
it commutes with the inclusion `x ↦ (x, 0)`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def doublingHom : pointHalo.Hom pointHalo id where
  low := doublingLow
  top := doublingTop
  incl_comm _ _ _ _ _ := by
    simp only [Nat.reduceAdd, pointHalo, Nat.succ_eq_add_one, affineGerm,
      ContinuousLinearEquiv.refl_apply, Function.comp_id, doublingTop, doubling_apply, add_zero,
      doublingLow, smul_eq_mul]
    exact Prod.ext rfl (mul_zero _)

/-- The doubling germs preserve the coorientations `e₁` of `0 ∈ ℝ` and `(e₁, e₂)` of `0 ∈ ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem doublingHom_preservesCoorientation : doublingHom.PreservesCoorientation := by
  constructor
  · intro x
    let e := frameBasis pointLowEmb pointLowEmb_codim _ pointLow_frame x
    refine ⟨e, e.unitsSMul fun _ => Units.mk0 (2 : ℝ) two_ne_zero, rfl,
      orientation_unitsSMul_two e, fun i j hij => ?_⟩
    obtain rfl : i = j := Fin.ext hij
    refine ⟨_, frameBasis_apply pointLowEmb pointLowEmb_codim _ pointLow_frame x i, ?_⟩
    refine (frameBasis_unitsSMul_two pointLowEmb pointLowEmb_codim _ pointLow_frame x i).trans ?_
    exact congrArg _ (mfderiv_opens_affine ⊤ (doubling ℝ) 0 ⟨pointLowEmb.toFun x, trivial⟩ _).symm
  · intro x
    let e := frameBasis pointTopEmb pointTopEmb_codim _ pointTop_frame x
    refine ⟨e, e.unitsSMul fun _ => Units.mk0 (2 : ℝ) two_ne_zero, rfl,
      orientation_unitsSMul_two e, fun i j hij => ?_⟩
    obtain rfl : i = j := Fin.ext hij
    refine ⟨_, frameBasis_apply pointTopEmb pointTopEmb_codim _ pointTop_frame x i, ?_⟩
    refine (frameBasis_unitsSMul_two pointTopEmb pointTopEmb_codim _ pointTop_frame x i).trans ?_
    exact congrArg _
      (mfderiv_opens_affine ⊤ (doubling (ℝ × ℝ)) 0 ⟨pointTopEmb.toFun x, trivial⟩ _).symm

/-- The automorphism of the haloed point by the positive scalings `x ↦ 2 x` on `ℝ` and `v ↦ 2 v`
on `ℝ²` of its halo, over the identity diffeomorphism: the twist of the witness below.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def pointDoubling : point.HaloDiffeo point :=
  ⟨Diffeomorph.refl _ _ _, doublingHom, doublingHom_preservesCoorientation⟩

end HaloedTwoBordismWidening.PointInterval

namespace HaloedTwoBordismWidening.IdSquare

open Topology TopologicalSpace SmoothManifoldCat PointInterval

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

/-- The square `[0, 1]²` as a manifold with corners.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
abbrev squareCat : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  H := ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)
  I := (𝓡∂ 1).prod (𝓡∂ 1)
  M := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1

/-- The end `0` of `[0, 1]`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def i₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩

/-- The end `1` of `[0, 1]`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def i₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- `p ↦ p.2 + c` on an open subset of `pt × ℝ²` (product model) is a smooth embedding.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothEmbedding_snd_add (U : Opens (E₀ × (ℝ × ℝ))) (c : ℝ × ℝ) :
    IsSmoothEmbedding (𝓘(ℝ, E₀).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : U => (p : E₀ × (ℝ × ℝ)).2 + c) := by
  have h := isSmoothEmbedding_opens_affine (F := E₀) U
    ((ContinuousLinearEquiv.prodUnique ℝ (E₀ × (ℝ × ℝ)) E₀).trans
      (ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) E₀)) c
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod (H := E₀) (H' := ℝ × ℝ)] at h
  exact h

/-- `y ↦ (0, y)` from an open subset of `ℝ²` into `pt × ℝ²` (product model) is a smooth
embedding.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothEmbedding_zero_prod (U : Opens (ℝ × ℝ)) :
    IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, E₀).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (fun y : U => ((0 : E₀), (y : ℝ × ℝ))) := by
  have h := isSmoothEmbedding_opens_affine (F := E₀) U
    ((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀).trans
      (ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) E₀).symm) 0
  rw [modelWithCornersSelf_prod (E := E₀) (F := ℝ × ℝ),
    ← chartedSpaceSelf_prod (H := E₀) (H' := ℝ × ℝ)] at h
  have hfun : (fun y : U => ((0 : E₀), (y : ℝ × ℝ))) = fun y : U =>
      ((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀).trans
        (ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) E₀).symm) ((y : ℝ × ℝ), (0 : E₀)) + 0 := by
    funext y
    refine Prod.ext (Subsingleton.elim _ _) ?_
    simp
  rw [hfun]
  exact h

/-- The inclusion `[0, 1]² ⊆ ℝ²` is a smooth embedding.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothEmbedding_square :
    IsSmoothEmbedding ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => ((p.1 : ℝ), (p.2 : ℝ))) := by
  have h := (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).prodMap
    (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞))
  rw [← modelWithCornersSelf_prod (E := ℝ) (F := ℝ),
    chartedSpaceSelf_prod (H := ℝ) (H' := ℝ)] at h
  exact h

/-- A horizontal edge `z ↦ (z, c)` of the square is a smooth closed embedding.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothClosedEmbedding_horizontal (c : Icc (0 : ℝ) 1) :
    Bordism.IsSmoothClosedEmbedding (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡∂ 1))
      (fun z : Icc (0 : ℝ) 1 => (z, c)) := by
  refine ⟨contMDiff_id.prodMk contMDiff_const,
    (continuous_id.prodMk continuous_const).isClosedEmbedding
      (fun _ _ h => congrArg Prod.fst h), fun z => ?_⟩
  rw [show (fun z : Icc (0 : ℝ) 1 => (z, c)) = fun y => (id y, c) from rfl,
    ((hasMFDerivAt_id (I := 𝓡∂ 1) z).prodMk
    (hasMFDerivAt_const (I := 𝓡∂ 1) (I' := 𝓡∂ 1) c z)).mfderiv]
  intro u w h
  exact (Prod.ext_iff.1 h).1

/-- A vertical edge `(a, t) ↦ (c, t)` of the square is a smooth closed embedding.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothClosedEmbedding_vertical (c : Icc (0 : ℝ) 1) :
    Bordism.IsSmoothClosedEmbedding (𝓘(ℝ, E₀).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1))
      (fun p : E₀ × unitInterval => (c, p.2)) := by
  refine ⟨contMDiff_const.prodMk contMDiff_snd,
    (continuous_const.prodMk continuous_snd).isClosedEmbedding
      (fun _ _ h => Prod.ext (Subsingleton.elim _ _) (Prod.ext_iff.1 h).2), fun p => ?_⟩
  rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_snd, mfderiv_snd]
  intro u w h
  exact Prod.ext (Subsingleton.elim (α := E₀) _ _) (Prod.ext_iff.1 h).2

/-- The four edges of the square cover its boundary.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem square_union_eq :
    range (fun z : Icc (0 : ℝ) 1 => (z, i₀)) ∪ range (fun z : Icc (0 : ℝ) 1 => (z, i₁)) ∪
      (range (fun p : E₀ × unitInterval => (i₀, p.2)) ∪
        range (fun p : E₀ × unitInterval => (i₁, p.2))) =
      squareCat.I.boundary squareCat.M := by
  have hb : squareCat.I.boundary squareCat.M = univ ×ˢ {i₀, i₁} ∪ {i₀, i₁} ×ˢ univ := by
    rw [ModelWithCorners.boundary_prod, boundary_Icc]
    rfl
  rw [hb]
  ext ⟨u, t⟩
  simp only [mem_union, mem_range, Prod.mk.injEq, mem_prod, mem_univ, mem_insert_iff,
    mem_singleton_iff, true_and, and_true, Prod.exists, exists_eq_left, exists_const]
  aesop

/-- The horizontal and vertical edges of the square meet in its corners.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem square_inter_eq :
    (range (fun z : Icc (0 : ℝ) 1 => (z, i₀)) ∪ range (fun z : Icc (0 : ℝ) 1 => (z, i₁))) ∩
      (range (fun p : E₀ × unitInterval => (i₀, p.2)) ∪
        range (fun p : E₀ × unitInterval => (i₁, p.2))) =
      (fun z : Icc (0 : ℝ) 1 => (z, i₀)) '' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∪
        (fun z : Icc (0 : ℝ) 1 => (z, i₁)) '' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
  rw [boundary_Icc]
  ext ⟨u, t⟩
  simp only [mem_union, mem_inter_iff, mem_range, mem_image, Prod.mk.injEq, mem_insert_iff,
    mem_singleton_iff, Prod.exists, exists_eq_left, exists_const, exists_eq_right]
  have h₀ : (⊥ : Icc (0 : ℝ) 1) = i₀ := rfl
  have h₁ : (⊤ : Icc (0 : ℝ) 1) = i₁ := rfl
  rw [h₀, h₁]
  aesop

/-- The inclusion `[0, 1]² ⊆ ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def squareEmb : InteriorEmbedding squareCat (vecCat (ℝ × ℝ)) :=
  ⟨fun p => ((p.1 : ℝ), (p.2 : ℝ)), isSmoothEmbedding_square,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The square has codimension `0` in `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem squareEmb_codim : squareEmb.codim = 0 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod, finrank_self,
    finrank_euclideanSpace, Fintype.card_unique, Nat.reduceAdd, tsub_self]

/-- The empty frame is a normal frame of `[0, 1]² ⊆ ℝ²`: its differential is onto, also at the
corners.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem square_frame : IsNormalFrame squareEmb (Fin.elim0 : Fin 0 → ℝ × ℝ) := by
  refine isNormalFrame_of _ _ (fun x c u hu => Subsingleton.elim _ _)
    (fun p v => ⟨Fin.elim0, (v.1 • (1 : TangentSpace (𝓡∂ 1) p.1),
      v.2 • (1 : TangentSpace (𝓡∂ 1) p.2)), ?_⟩)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have hd : ∀ z : Icc (0 : ℝ) 1, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z := fun z =>
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  have hf := (hd p.1).hasMFDerivAt.comp p (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡∂ 1) p)
  have hg := (hd p.2).hasMFDerivAt.comp p (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡∂ 1) p)
  have hD : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) squareEmb.toFun p
      (((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val p.1).comp
          (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡∂ 1) p.1) (TangentSpace (𝓡∂ 1) p.2))).prod
        ((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val p.2).comp
          (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡∂ 1) p.1) (TangentSpace (𝓡∂ 1) p.2)))) :=
    ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  rw [hD.mfderiv]
  have h₁ := mfderiv_subtypeVal_Icc_smul_one p.1 v.1
  have h₂ := mfderiv_subtypeVal_Icc_smul_one p.2 v.2
  exact Prod.ext h₁.symm h₂.symm

/-- The halo `[0, 1]² ⊆ ℝ²` of the square (codimension `0`).
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def squareHalo : squareCat.CoorientedHalation 2 :=
  ⟨vecCat (ℝ × ℝ), squareEmb, by simp only [InteriorEmbedding.dim, finrank_prod, finrank_self,
      Nat.reduceAdd],
    frameCoorientation squareEmb squareEmb_codim _ square_frame⟩

/-- The germ of the halo `ℝ²` of the interval along the edge `I × {c}` of the square: the
translation by `(0, c)`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def edgeGerm (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    intervalHalo.top.Germ squareHalo.Y
      (squareHalo.emb.toFun ∘ fun z => (z, (⟨c, hc⟩ : Icc (0 : ℝ) 1))) :=
  ⟨topNbhd intervalTopEmb, affineGerm (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (0, c),
    fun _ => by
      simp [affineGerm, intervalHalo, intervalTopEmb, squareHalo, squareEmb]⟩

/-- `edgeGerm c` carries the coorientation `e₂` of the interval into the square at sign `s`
whenever `s t + c ∈ [0, 1]` for small `t > 0`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem edgeGerm_isNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (edgeGerm c hc).IsNormalTo (range squareHalo.emb.toFun) s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  refine ⟨frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame x, rfl, fun i => ?_⟩
  refine ⟨((0 : ℝ), (1 : ℝ)),
    (frameBasis_apply intervalTopEmb intervalTopEmb_codim _ intervalTop_frame x i).trans
      (congrArg _ (Matrix.cons_val_fin_one _ _ _)),
    fun t => t • ((0 : ℝ), (1 : ℝ)) + ((x : ℝ), c), ?_,
    contMDiff_iff_contDiff.mpr (by fun_prop), ?_, ε, hε,
    fun t ht => ⟨(x, ⟨_, hs t ht⟩), ?_⟩⟩
  · simp [squareHalo, squareEmb]
  · exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (0, c) ⟨intervalTopEmb.toFun x, trivial⟩
      ((0 : ℝ), (1 : ℝ))).symm
  · simp [squareHalo, squareEmb]

/-- The vertical germ of the haloed point along the side `{c} × I` of the square: `pt × ℝ² → ℝ²`,
`(a, v) ↦ v + (c, 0)`, its `+x` coorientation pointing into the square at sign `s`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def sideGerm (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ r ∈ Ioo 0 ε, s * r + c ∈ Icc (0 : ℝ) 1) :
    point.VerticalGerm squareHalo.Y
      (squareHalo.emb.toFun ∘ fun p : E₀ × unitInterval => ((⟨c, hc⟩ : Icc (0 : ℝ) 1), p.2))
      (range squareHalo.emb.toFun) s where
  nbhd := ⊤
  mem_nbhd _ _ := trivial
  toEmb := ⟨fun p => p.1.2 + (c, 0), isSmoothEmbedding_snd_add ⊤ _,
    fun x _ => (Set.ext_iff.1 (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, ℝ × ℝ))
      (M := ℝ × ℝ)) x).2 trivial⟩
  apply_zero a t := by simp [squareHalo, squareEmb]; rfl
  mem a t := by
    obtain ⟨ε, hε, hs⟩ := hs
    exact ⟨ε, hε, fun r hr _ => ⟨(⟨_, hs r hr⟩, t), by simp [squareHalo, squareEmb]⟩⟩

/-- The germ `v ↦ (pt, v)` of the halo `0 ∈ ℝ²` of the point into `pt × ℝ²`, over `a ↦ (a, 0)`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def cornerGerm : pointHalo.top.Germ ⟨_, _, 𝓘(ℝ, E₀).prod 𝓘(ℝ, ℝ × ℝ), E₀ × (ℝ × ℝ)⟩
    (fun a => (a, ((0 : ℝ), (0 : ℝ)))) where
  nbhd := topNbhd pointTopEmb
  toEmb := ⟨fun y => ((0 : E₀), y.1), isSmoothEmbedding_zero_prod ⊤,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩
  apply_emb x := Prod.ext (Subsingleton.elim _ _) (by simp [pointHalo, pointTopEmb]; rfl)

/-- The printed case back: the identity haloed 2-bordism `I × I` of the haloed interval,
untwisted (`hA = hB = HaloDiffeo.refl point`): the square `[0, 1]²` with halo `[0, 1]² ⊆ ℝ²`,
`V = I × {0}`, `W = I × {1}`, `pt × I = {0} × I` and `{1} × I`; the germs along the edges are
translations of `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.
See more: Schommer-Pries, thesis (2D extended TQFT), Definition 3.38, pdf p. 227.
Catalogue: qt-def-haloed-2-bordism. -/
def idSquareBord : interval.TwoBordism interval
    (HaloedObject.HaloDiffeo.refl point) (HaloedObject.HaloDiffeo.refl point) where
  S := squareCat
  finrank_eq := by simp only [finrank_prod, finrank_euclideanSpace, Fintype.card_unique,
    Nat.reduceAdd]
  compactSpace := inferInstance
  halo := squareHalo
  gV z := (z, i₀)
  gW z := (z, i₁)
  fA p := (i₀, p.2)
  fB p := (i₁, p.2)
  isEmbedding := ⟨isSmoothClosedEmbedding_horizontal i₀, isSmoothClosedEmbedding_horizontal i₁,
    isSmoothClosedEmbedding_vertical i₀, isSmoothClosedEmbedding_vertical i₁⟩
  disjoint := by
    constructor
    · rw [Set.disjoint_iff]
      rintro _ ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
      exact one_ne_zero (congrArg Subtype.val (Prod.ext_iff.1 hw).2)
    · rw [Set.disjoint_iff]
      rintro _ ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
      exact one_ne_zero (congrArg Subtype.val (Prod.ext_iff.1 hq).1)
  union_eq := square_union_eq
  inter_eq := square_inter_eq
  corner := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  germV := edgeGerm 0 (left_mem_Icc.2 zero_le_one)
  germV_normal := edgeGerm_isNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  germW := edgeGerm 1 (right_mem_Icc.2 zero_le_one)
  germW_normal := edgeGerm_isNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  germA := sideGerm 0 (left_mem_Icc.2 zero_le_one) 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  germB := sideGerm 1 (right_mem_Icc.2 zero_le_one) (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  germ_corner_A := ⟨cornerGerm,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => by
      show y + ((0 : ℝ), (0 : ℝ)) = y + ((0 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ))
      simp⟩,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => by
      show (y.1, y.2 + 1) + ((0 : ℝ), (0 : ℝ)) = y + ((0 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))
      refine Prod.ext ?_ ?_ <;> simp⟩⟩
  germ_corner_B := ⟨cornerGerm,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => by
      show y + ((1 : ℝ), (0 : ℝ)) = y + ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ))
      simp⟩,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => by
      show (y.1, y.2 + 1) + ((1 : ℝ), (0 : ℝ)) = y + ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))
      refine Prod.ext ?_ ?_ <;> simp⟩⟩

end HaloedTwoBordismWidening.IdSquare

namespace HaloedTwoBordismWidening.HaloTwist

open Set Topology TopologicalSpace SmoothManifoldCat HaloedObject

variable {n : ℕ}

/-- A chain `χ ∘ f = ψ ∘ g₁' ∘ g₁` along `K` stays true with `g' ∘ g` in place of `g₁' ∘ g₁`
when, near `K`, wherever `g' ∘ g` is defined so is `g₁' ∘ g₁`, and the two agree.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem germChainEq_of_agree {P Q R R₁ R' Z : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] [TopologicalSpace R₁] [TopologicalSpace R'] {K : Set P} {U : Opens P}
    {f : U → Q} {U' : Opens Q} {χ : U' → Z} {V : Opens P} {g : V → R} {V' : Opens R}
    {g' : V' → R'} {V₁ : Opens P} {g₁ : V₁ → R₁} {V₁' : Opens R₁} {g₁' : V₁' → R'}
    {V'' : Opens R'} {ψ : V'' → Z} (hc : GermChainEq K f χ g₁ g₁' ψ)
    (ha : ∃ O ∈ 𝓝ˢ K, ∀ y ∈ O, ∀ (h₃ : y ∈ V) (h₄ : g ⟨y, h₃⟩ ∈ V'),
      ∃ (k₃ : y ∈ V₁) (k₄ : g₁ ⟨y, k₃⟩ ∈ V₁'), g₁' ⟨_, k₄⟩ = g' ⟨_, h₄⟩) :
    GermChainEq K f χ g g' ψ := by
  obtain ⟨O₁, hO₁, hc⟩ := hc
  obtain ⟨O₂, hO₂, ha⟩ := ha
  refine ⟨O₁ ∩ O₂, Filter.inter_mem hO₁ hO₂, fun y hy h₁ h₂ h₃ h₄ h₅ => ?_⟩
  obtain ⟨k₃, k₄, hk⟩ := ha y hy.2 h₃ h₄
  rw [hc y hy.1 h₁ h₂ k₃ k₄ (by rw [hk]; exact h₅)]
  exact congrArg ψ (Subtype.ext hk)

/-- The domain of a germ of a halation is a neighbourhood of the embedded manifold.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem germ_nbhd_mem {X Y : SmoothManifoldCat} {k : ℕ} {h : X.CoorientedHalation k}
    {f : X.M → Y.M} (G : h.Germ Y f) : (G.nbhd.1 : Set h.Y.M) ∈ 𝓝ˢ (range h.emb.toFun) :=
  G.nbhd.1.isOpen.mem_nhdsSet.2 G.nbhd.2.1

/-- `H` after the twist `h` is `H₀` near `A`, on both halations: `H ∘ h = H₀` as germs. With
`h : A ≅ A'`, `H` a map of halos out of `A'` and `H₀` one out of `A`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def EndsUntwist {A A' : HaloedObject n} {Y : SmoothManifoldCat} {hY : Y.HaloPair n}
    {φ : A'.X.M → Y.M} {φ₀ : A.X.M → Y.M} (h : A.HaloDiffeo A') (H : A'.halo.Hom hY φ)
    (H₀ : A.halo.Hom hY φ₀) : Prop :=
  GermCompEq (range A.halo.low.emb.toFun) h.hom.low.toEmb.toFun H.low.toEmb.toFun
      H₀.low.toEmb.toFun ∧
    GermCompEq (range A.halo.top.emb.toFun) h.hom.top.toEmb.toFun H.top.toEmb.toFun
      H₀.top.toEmb.toFun

/-- The top clause of `EndsUntwist h H H₀`, read as agreement of `H ∘ h` with `H₀ ∘ id` in the
form that `germChainEq_of_agree` takes.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem agree_of_endsUntwist {A A' : HaloedObject n} {Y : SmoothManifoldCat} {hY : Y.HaloPair n}
    {φ : A'.X.M → Y.M} {φ₀ : A.X.M → Y.M} {h : A.HaloDiffeo A'} {H : A'.halo.Hom hY φ}
    {H₀ : A.halo.Hom hY φ₀} (e : EndsUntwist h H H₀) :
    ∃ O ∈ 𝓝ˢ (range A.halo.top.emb.toFun), ∀ y ∈ O, ∀ (h₃ : y ∈ h.hom.top.nbhd.1)
      (h₄ : h.hom.top.toEmb.toFun ⟨y, h₃⟩ ∈ H.top.nbhd.1),
      ∃ (k₃ : y ∈ (HaloDiffeo.refl A).hom.top.nbhd.1)
        (k₄ : (HaloDiffeo.refl A).hom.top.toEmb.toFun ⟨y, k₃⟩ ∈ H₀.top.nbhd.1),
        H₀.top.toEmb.toFun ⟨_, k₄⟩ = H.top.toEmb.toFun ⟨_, h₄⟩ := by
  obtain ⟨O, hO, he⟩ := e.2
  refine ⟨O ∩ (HaloDiffeo.refl A).hom.top.nbhd.1 ∩ H₀.top.nbhd.1,
    Filter.inter_mem (Filter.inter_mem hO (germ_nbhd_mem _)) (germ_nbhd_mem _),
    fun y hy h₃ h₄ => ⟨hy.1.2, hy.2, (he y hy.1.1 h₃ h₄ hy.2).symm⟩⟩

/-- The haloed 1-bordism `W` with its end maps of halos replaced by `Hin`, `Hout` (the same
manifold, halo and ends).
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def retwist {A B : HaloedObject n} (W : HaloedBordism A B) (Hin : A.halo.Hom W.halo W.inclIn)
    (hin : Hin.low.IsNormalTo (range W.halo.low.emb.toFun) 1) (hin' : Hin.IsTopNormalTo 1)
    (Hout : B.halo.Hom W.halo W.inclOut)
    (hout : Hout.low.IsNormalTo (range W.halo.low.emb.toFun) (-1))
    (hout' : Hout.IsTopNormalTo (-1)) : HaloedBordism A B :=
  { W with
    idIn := Hin
    idIn_normal := hin
    idIn_top_normal := hin'
    idOut := Hout
    idOut_normal := hout
    idOut_top_normal := hout' }

/-- The square kept, the ends retwisted: an untwisted 2-bordism `α : V ⇒ W` gives a 2-bordism
`V ⇒ retwist W Hin … Hout …` twisted by `hA`, `hB`, when `Hin`, `Hout` untwist `hA`, `hB`
against the end maps of `W` and the twists fix the ends of `W` pointwise.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def retwistSquare {A B : HaloedObject n} {V W : HaloedBordism A B}
    (α : V.TwoBordism W (HaloDiffeo.refl A) (HaloDiffeo.refl B)) (hA : A.HaloDiffeo A)
    (hB : B.HaloDiffeo B) (Hin : A.halo.Hom W.halo W.inclIn)
    (hin : Hin.low.IsNormalTo (range W.halo.low.emb.toFun) 1) (hin' : Hin.IsTopNormalTo 1)
    (Hout : B.halo.Hom W.halo W.inclOut)
    (hout : Hout.low.IsNormalTo (range W.halo.low.emb.toFun) (-1))
    (hout' : Hout.IsTopNormalTo (-1)) (hcA : ∀ a, W.inclIn (hA.toDiffeo a) = W.inclIn a)
    (hcB : ∀ b, W.inclOut (hB.toDiffeo b) = W.inclOut b) (e₁ : EndsUntwist hA Hin W.idIn)
    (e₂ : EndsUntwist hB Hout W.idOut) :
    V.TwoBordism (retwist W Hin hin hin' Hout hout hout') hA hB :=
  { α with
    corner := ⟨fun a => ⟨(α.corner.1 a).1, (congrArg α.gW (hcA a)).trans (α.corner.1 a).2⟩,
      fun b => ⟨(α.corner.2 b).1, (congrArg α.gW (hcB b)).trans (α.corner.2 b).2⟩⟩
    germ_corner_A := by
      obtain ⟨θ, h₁, h₂⟩ := α.germ_corner_A
      exact ⟨θ, h₁, germChainEq_of_agree h₂ (agree_of_endsUntwist e₁)⟩
    germ_corner_B := by
      obtain ⟨θ, h₁, h₂⟩ := α.germ_corner_B
      exact ⟨θ, h₁, germChainEq_of_agree h₂ (agree_of_endsUntwist e₂)⟩ }

end HaloedTwoBordismWidening.HaloTwist

namespace HaloedTwoBordismWidening.HaloTwist

open Set Topology TopologicalSpace SmoothManifoldCat HaloedObject HaloedBordism
open HaloedTwoBordismWidening.PointInterval

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

/-- The scaling `v ↦ r v` of `E`, read on `E × E₀`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def scaling (r : ℝˣ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × E₀) ≃L[ℝ] E :=
  (ContinuousLinearEquiv.prodUnique ℝ E E₀).trans (ContinuousLinearEquiv.smulLeft r)

/-- `scaling r E` sends `(v, 0)` to `r v`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem scaling_apply (r : ℝˣ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    scaling r E (v, 0) = (r : ℝ) • v := rfl

/-- The map of halos of the point onto the end `c` of the interval by the scaling `r` followed
by translation by `c`: `x ↦ r x + c` on `ℝ` and `v ↦ r v + (c, 0)` on `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def scaledEndHom (r : ℝˣ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    pointHalo.Hom intervalHalo (fun _ => (⟨c, hc⟩ : Icc (0 : ℝ) 1)) where
  low := ⟨topNbhd pointLowEmb, affineGerm (scaling r ℝ) c,
    fun _ => by simp [intervalHalo, intervalLowEmb, affineGerm, pointHalo, pointLowEmb, scaling]⟩
  top := ⟨topNbhd pointTopEmb, affineGerm (scaling r (ℝ × ℝ)) (c, 0),
    fun _ => by simp [intervalHalo, intervalTopEmb, affineGerm, pointHalo, pointTopEmb, scaling]⟩
  incl_comm _ _ _ _ _ := by
    simp only [intervalHalo, affineGerm, pointHalo, scaling, Nat.reduceAdd,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodUnique_apply,
      ContinuousLinearEquiv.refl_apply, add_zero]
    exact Prod.ext (by simp; rfl) (by simp)

/-- The unit `1 / 2`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def half : ℝˣ := Units.mk0 2⁻¹ (inv_ne_zero two_ne_zero)

/-- The halving end map `x ↦ x / 2 + c` of halos of the point onto the end `c` of the interval.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def halvedEndHom (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    pointHalo.Hom intervalHalo (fun _ => (⟨c, hc⟩ : Icc (0 : ℝ) 1)) :=
  scaledEndHom half c hc

/-- `halvedEndHom c` carries the doubled frame `2 e₁` to `e₁`, pointing into the interval at
sign `s` whenever `s t + c ∈ [0, 1]` for small `t > 0`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedEndHom_low_isNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (halvedEndHom c hc).low.IsNormalTo (range intervalHalo.low.emb.toFun) s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  let e := frameBasis pointLowEmb pointLowEmb_codim _ pointLow_frame x
  have hX : (1 : ℝ) = scaling half ℝ ((2 : ℝ) • (1 : ℝ), 0) := by
    rw [scaling_apply]
    norm_num [half]
  refine ⟨e.unitsSMul fun _ => Units.mk0 (2 : ℝ) two_ne_zero, orientation_unitsSMul_two e,
    fun i => ?_⟩
  refine ⟨(2 : ℝ) • (1 : ℝ),
    (frameBasis_unitsSMul_two pointLowEmb pointLowEmb_codim _ pointLow_frame x i).trans
      (congrArg _ (congrArg _ (Matrix.cons_val_fin_one _ _ _))),
    fun t => t • (1 : ℝ) + c, by simp only [zero_smul, zero_add]; rfl, ?_, ?_, ε, hε,
    fun t ht => ⟨⟨_, hs t ht⟩, by simp only [smul_eq_mul, mul_one]; rfl⟩⟩
  · exact contMDiff_iff_contDiff.mpr (by fun_prop)
  · exact (mfderiv_line (1 : ℝ) c).trans (hX.trans (mfderiv_opens_affine ⊤ (scaling half ℝ) c
      ⟨pointLowEmb.toFun x, trivial⟩ ((2 : ℝ) • (1 : ℝ))).symm)

/-- `halvedEndHom c` carries `2 e₁` to `e₁` along `ℝ × {0}` into the interval at sign `s`, and
`2 e₂` to the coorientation `e₂` of the interval in `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedEndHom_isTopNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (halvedEndHom c hc).IsTopNormalTo s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  let e := frameBasis pointTopEmb pointTopEmb_codim _ pointTop_frame x
  refine ⟨e.unitsSMul fun _ => Units.mk0 (2 : ℝ) two_ne_zero, orientation_unitsSMul_two e,
    fun i => ?_⟩
  have hv := frameBasis_unitsSMul_two pointTopEmb pointTopEmb_codim _ pointTop_frame x i
  generalize hj : finCongr pointTopEmb_codim i = j at hv
  have hij : i.val = j.val := by rw [← hj]; rfl
  refine ⟨_, hv, fun hi => ?_, fun hi => ?_⟩
  · obtain rfl : j = 0 := Fin.ext (hij ▸ hi)
    have hX : ((1 : ℝ), (0 : ℝ)) = scaling half (ℝ × ℝ)
        ((2 : ℝ) • ![((1 : ℝ), (0 : ℝ)), (0, 1)] 0, 0) := by
      rw [scaling_apply]
      norm_num [half]
    refine ⟨fun t => t • ((1 : ℝ), (0 : ℝ)) + (c, 0), by simp only [Nat.reduceAdd,
        intervalHalo, intervalTopEmb, zero_smul, zero_add],
      contMDiff_iff_contDiff.mpr (by fun_prop), ?_, ε, hε,
      fun t _ => ⟨⟨t + c, trivial⟩, by simp only [Nat.reduceAdd, intervalHalo, affineGerm,
        ContinuousLinearEquiv.refl_apply, add_zero, Prod.smul_mk, smul_eq_mul, mul_one,
        mul_zero, Prod.mk_add_mk]⟩,
      fun t ht => ⟨⟨_, hs t ht⟩, by simp only [Nat.reduceAdd, intervalHalo, intervalTopEmb,
        Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero]⟩⟩
    exact (mfderiv_line _ _).trans (hX.trans (mfderiv_opens_affine ⊤ (scaling half (ℝ × ℝ))
      (c, 0) ⟨pointTopEmb.toFun x, trivial⟩ _).symm)
  · obtain rfl : j = 1 := Fin.ext (hij ▸ hi)
    refine ⟨frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _, rfl,
      fun j' => ?_⟩
    refine (frameBasis_apply intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _ j').trans
      (congrArg _ (Eq.trans ?_ (mfderiv_opens_affine ⊤ (scaling half (ℝ × ℝ)) (c, 0)
        ⟨pointTopEmb.toFun x, trivial⟩ _).symm))
    rw [scaling_apply]
    norm_num [half]

/-- The in-end `0` lies in `[0, 1]`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem zero_mem_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one

/-- The out-end `1` lies in `[0, 1]`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem one_mem_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one

/-- The halving in-end map is inward normal at the low level.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedIn_normal :
    (halvedEndHom 0 zero_mem_Icc).low.IsNormalTo (range intervalHalo.low.emb.toFun) 1 :=
  halvedEndHom_low_isNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- The halving in-end map is inward normal at the top level.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedIn_top_normal : (halvedEndHom 0 zero_mem_Icc).IsTopNormalTo 1 :=
  halvedEndHom_isTopNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- The halving out-end map is outward normal at the low level.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedOut_normal :
    (halvedEndHom 1 one_mem_Icc).low.IsNormalTo (range intervalHalo.low.emb.toFun) (-1) :=
  halvedEndHom_low_isNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- The halving out-end map is outward normal at the top level.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedOut_top_normal : (halvedEndHom 1 one_mem_Icc).IsTopNormalTo (-1) :=
  halvedEndHom_isTopNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- The halving in-end map untwists the doubling against the interval's in-end map:
`(2 y) / 2 = y` near the point, on `ℝ` and on `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem endsUntwist_halvedIn :
    EndsUntwist pointDoubling (halvedEndHom 0 zero_mem_Icc) interval.idIn := by
  refine ⟨⟨univ, Filter.univ_mem, fun (y : ℝ) _ _ _ _ => ?_⟩,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ => ?_⟩⟩
  · show scaling half ℝ (doubling ℝ (y, 0) + 0, 0) + 0 =
      ContinuousLinearEquiv.prodUnique ℝ ℝ E₀ (y, 0) + 0
    rw [add_zero, doubling_apply, scaling_apply]
    simp [half]
  · show scaling half (ℝ × ℝ) (doubling (ℝ × ℝ) (y, 0) + 0, 0) + (0, 0) =
      ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀ (y, 0) + (0, 0)
    rw [add_zero, doubling_apply, scaling_apply]
    simp [half]

/-- The halving out-end map untwists the doubling against the interval's out-end map:
`(2 y) / 2 + 1 = y + 1` near the point, on `ℝ` and on `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
theorem endsUntwist_halvedOut :
    EndsUntwist pointDoubling (halvedEndHom 1 one_mem_Icc) interval.idOut := by
  refine ⟨⟨univ, Filter.univ_mem, fun (y : ℝ) _ _ _ _ => ?_⟩,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ => ?_⟩⟩
  · show scaling half ℝ (doubling ℝ (y, 0) + 0, 0) + 1 =
      ContinuousLinearEquiv.prodUnique ℝ ℝ E₀ (y, 0) + 1
    rw [add_zero, doubling_apply, scaling_apply]
    simp [half]
  · show scaling half (ℝ × ℝ) (doubling (ℝ × ℝ) (y, 0) + 0, 0) + (1, 0) =
      ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀ (y, 0) + (1, 0)
    rw [add_zero, doubling_apply, scaling_apply]
    simp [half]

/-- The haloed interval with the halving end maps: the same manifold, halo and ends as
`interval`, with `f_in`, `f_out` the maps `x ↦ x / 2` and `x ↦ x / 2 + 1` on `ℝ` (`v ↦ v / 2`, `v ↦
v / 2 + (1, 0)` on `ℝ²`).
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.9, pdf p. 47.

Catalogue: qt-def-haloed-2-bordism. -/
def halvedInterval : HaloedBordism point point :=
  retwist interval (halvedEndHom 0 zero_mem_Icc) halvedIn_normal halvedIn_top_normal
    (halvedEndHom 1 one_mem_Icc) halvedOut_normal halvedOut_top_normal

/-- The witness: the identity square of the haloed interval as a haloed 2-bordism
`interval ⇒ halvedInterval` twisted by the doubling of the point on both vertical sides. A
nondegenerate instance (the total space is the square `[0, 1]²`, the ends are points) that
Definition 4.10 excludes by its twists (not the identity, low germ); its loop is not proved to fail.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.
See more: Schommer-Pries, thesis (2D extended TQFT), Definition 3.38, pdf p. 227.
Catalogue: qt-def-haloed-2-bordism. -/
def twistedSquare : interval.TwoBordism halvedInterval pointDoubling pointDoubling :=
  retwistSquare IdSquare.idSquareBord pointDoubling pointDoubling _ _ _ _ _ _
    (fun _ => rfl) (fun _ => rfl) endsUntwist_halvedIn endsUntwist_halvedOut

end HaloedTwoBordismWidening.HaloTwist

namespace HaloedTwoBordismWidening

open Set Topology SmoothManifoldCat HaloedObject HaloedBordism
open HaloedTwoBordismWidening.PointInterval HaloedTwoBordismWidening.HaloTwist

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

/-- The first fact: `TwoBordism` holds of a named instance whose twists are the doubling of the
haloed point, not the identity.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.
Catalogue: qt-def-haloed-2-bordism. -/
theorem nonempty_twoBordism_twisted :
    Nonempty (interval.TwoBordism halvedInterval pointDoubling pointDoubling) :=
  ⟨twistedSquare⟩

/-- The second fact: the print's assumption is other at that instance: the twist
`pointDoubling` is not germ-equal to the identity `HaloDiffeo.refl point` (its germ `x ↦ 2 x`
differs from `x ↦ x` at every `x ≠ 0` near the point). This is shown on the low germ, which
`TwoBordism` does not read; that the print's loop, as we read it, fails at `twistedSquare` is not proved here.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.
Catalogue: qt-def-haloed-2-bordism. -/
theorem pointDoubling_not_germRel_refl :
    ¬ pointDoubling.GermRel (HaloedObject.HaloDiffeo.refl point) := by
  rintro ⟨-, ⟨-, -, O, hO, hEq⟩, -⟩
  have hO' : O ∈ nhds (0 : ℝ) := mem_nhdsSet_iff_forall.1 hO _ ⟨(0 : E₀), by
    simp only [point, pointHalo, Nat.reduceAdd, pointLowEmb,
      ContinuousLinearEquiv.uniqueProd_apply, Nat.succ_eq_add_one, add_zero]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO'
  have hy : ε / 2 ∈ O := hball (by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    linarith)
  have := hEq (ε / 2) hy trivial (by
    show ε / 2 ∈ 𝓘(ℝ, ℝ).interior ℝ
    simp only [ModelWithCorners.interior_eq_univ, mem_univ])
  change (2 : ℝ) • (ε / 2) + 0 = ε / 2 at this
  rw [smul_eq_mul, add_zero] at this
  linarith

/-- A corollary: the twist `pointDoubling` of `twistedSquare` (in and out) is not the
identity twist, not even up to germ equality.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.
Catalogue: qt-def-haloed-2-bordism. -/
theorem twistedSquare_twist_ne_refl :
    pointDoubling ≠ HaloedObject.HaloDiffeo.refl point := fun h =>
  pointDoubling_not_germRel_refl (by
    rw [h]
    exact ⟨rfl,
      ⟨(HaloedObject.HaloDiffeo.refl point).hom.low.nbhd.2.1,
        (HaloedObject.HaloDiffeo.refl point).hom.low.nbhd.2.1,
        univ, Filter.univ_mem, fun _ _ _ _ => rfl⟩,
      ⟨(HaloedObject.HaloDiffeo.refl point).hom.top.nbhd.2.1,
        (HaloedObject.HaloDiffeo.refl point).hom.top.nbhd.2.1,
        univ, Filter.univ_mem, fun _ _ _ _ => rfl⟩⟩)

/-- The total space of `IdSquare.idSquareBord`, the untwisted square
`interval ⇒ interval`, has model space of dimension `2`: the field `finrank_eq` at `n = 0`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.10, pdf p. 47.
Catalogue: qt-def-haloed-2-bordism. -/
theorem idSquareBord_finrank : finrank ℝ IdSquare.idSquareBord.S.E = 2 :=
  IdSquare.idSquareBord.finrank_eq

end HaloedTwoBordismWidening
