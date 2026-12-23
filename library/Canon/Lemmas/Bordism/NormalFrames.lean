import Canon.Geometry.Manifold.Bordism.Halation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Embeddings into vector spaces cooriented by constant frames

A frame of vectors that is complementary to the image of the differential of an embedding at every
point coorients the embedding. The point and the interval `[0, 1]` on the axis of the plane are
cooriented in this way, and so are their positions in the line. A curve whose velocity lies on the
side of such a frame passes to that side.
-/

open Set Manifold Topology TopologicalSpace Module SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace HaloedBordism.PointInterval

variable {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The restriction of a map with derivative `g'` to an open subset has derivative `g'`. -/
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

/-- A translation of a vector space is a chart of its maximal atlas. -/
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

/-- An affine map `x ↦ e (x, 0) + c` on an open subset is a smooth embedding. -/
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

/-- An affine map `x ↦ e (x, 0) + c` is a smooth embedding. -/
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

/-- `z ↦ (z, 0)` embeds `[0, 1]` in `ℝ²`. -/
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

/-- The `mfderiv` of an affine map `x ↦ e (x, 0) + c` on an open subset. -/
theorem mfderiv_opens_affine (U : Opens E) (e : (E × F) ≃L[ℝ] E') (c : E') (x : U) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun p : U => e ((p : E), (0 : F)) + c) x v = e (v, 0) := by
  have hg : HasFDerivAt (fun y : E => e (y, (0 : F)) + c)
      ((e : E × F →L[ℝ] E').comp (ContinuousLinearMap.inl ℝ E F)) (x : E) :=
    ((e : E × F →L[ℝ] E').hasFDerivAt.comp _
      (hasFDerivAt_prodMk_left (x : E) (0 : F))).add_const c
  rw [(hasMFDerivAt_opens_comp x hg).mfderiv]
  rfl

/-- The velocity at `0` of the line `t ↦ t • u + c` is `u`. -/
theorem mfderiv_line (u c : E') :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t : ℝ => t • u + c) 0 (1 : ℝ) = u := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t : ℝ => t • u + c) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight u) :=
    (((hasFDerivAt_id (0 : ℝ)).smul_const u).add_const c).hasMFDerivAt
  rw [h.mfderiv]
  exact one_smul ℝ u

/-- A real vector space as a smooth manifold. -/
abbrev vecCat (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    SmoothManifoldCat where
  E := E
  H := E
  I := 𝓘(ℝ, E)
  M := E

/-- A constant vector along a continuous map into a vector space is a continuous section. -/
theorem continuous_constVector {X : Type} [TopologicalSpace X] {f : X → E'} (hf : Continuous f)
    (v : E') : Continuous (fun x => (⟨f x, v⟩ : TangentBundle 𝓘(ℝ, E') E')) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).symm.continuous.comp
    (hf.prodMk continuous_const)

variable {X : SmoothManifoldCat} [FiniteDimensional ℝ E']

/-- The constant frame `w` is a basis of every normal space of `e`. -/
def IsNormalFrame (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (w : Fin k → E') : Prop :=
  ∀ x, LinearIndependent ℝ (fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x)) ∧
    ⊤ ≤ Submodule.span ℝ (range fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x))

/-- The constant frame `w` read in the normal spaces of `e`. -/
def frameBasis (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M) :
    Module.Basis (Fin e.codim) ℝ (e.normalSpace x) :=
  (Module.Basis.mk (hw x).1 (hw x).2).reindex (finCongr hk.symm)

/-- The vectors of `frameBasis` are the classes of the frame. -/
theorem frameBasis_apply (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M) (i : Fin e.codim) :
    frameBasis e hk w hw x i = Submodule.Quotient.mk (w (finCongr hk i)) := by
  simp only [frameBasis, Basis.coe_reindex, Basis.coe_mk, finCongr_symm, Function.comp_apply,
    finCongr_apply]
  rfl

/-- The coorientation of `e` given by a constant frame `w`. -/
def frameCoorientation (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) : e.Coorientation where
  orientation x := (frameBasis e hk w hw x).orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun i x => ⟨e.toFun x, w (finCongr hk i)⟩,
    fun _ => continuous_constVector e.isSmoothEmbedding.contMDiff.continuous _,
    fun _ _ => rfl, fun x _ => ⟨_, frameBasis_apply e hk w hw x, rfl⟩⟩

/-- A frame complementary to the image of `de` is a normal frame. -/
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
/-- Every differential out of a zero-dimensional manifold vanishes. -/
theorem mfderiv_apply_of_subsingleton (Z : SmoothManifoldCat) [Subsingleton Z.E] (f : Z.M → E')
    (x : Z.M) (u : TangentSpace Z.I x) : @id E' (mfderiv Z.I 𝓘(ℝ, E') f x u) = 0 := by
  have : Subsingleton (TangentSpace Z.I x) := ‹Subsingleton Z.E›
  rw [Subsingleton.elim u 0, map_zero]
  rfl

/-- `[0, 1]` as a manifold with boundary. -/
abbrev intervalCat : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 1)
  H := EuclideanHalfSpace 1
  I := 𝓡∂ 1
  M := Icc (0 : ℝ) 1

/-- The whole of an interior embedding's boundaryless target, as a neighbourhood. -/
def topNbhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : InteriorEmbedding X (vecCat E)) : i.NbhdIndex :=
  ⟨⊤, subset_univ _,
    by simp only [Opens.coe_top, ModelWithCorners.interior_eq_univ, Std.le_refl]⟩

/-- The affine germ `x ↦ e (x, 0) + c` on the whole of `E`. -/
def affineGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : (E × F) ≃L[ℝ] E') (c : E') :
    InteriorEmbedding ((vecCat E).ofOpens ⊤) (vecCat E') :=
  ⟨fun p => e ((p : E), (0 : F)) + c, isSmoothEmbedding_opens_affine ⊤ e c,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point `0 ∈ ℝ`. -/
def pointLowEmb : InteriorEmbedding (vecCat (EuclideanSpace ℝ (Fin 0))) (vecCat ℝ) :=
  ⟨fun p => ContinuousLinearEquiv.uniqueProd ℝ ℝ (EuclideanSpace ℝ (Fin 0)) (p, (0 : ℝ)) + 0,
    isSmoothEmbedding_affine _ _, by simp only [ContinuousLinearEquiv.uniqueProd_apply,
      add_zero, range_const, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point `0 ∈ ℝ²`. -/
def pointTopEmb : InteriorEmbedding (vecCat (EuclideanSpace ℝ (Fin 0))) (vecCat (ℝ × ℝ)) :=
  ⟨fun p => ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0)) (p, (0 : ℝ × ℝ)) + 0,
    isSmoothEmbedding_affine _ _, by simp only [ContinuousLinearEquiv.uniqueProd_apply,
      add_zero, range_const, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- `[0, 1] ⊆ ℝ`. -/
def intervalLowEmb : InteriorEmbedding intervalCat (vecCat ℝ) :=
  ⟨fun z => (z : ℝ), isSmoothEmbedding_subtypeVal_Icc, by simp only [Subtype.range_coe_subtype,
    mem_Icc, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- `[0, 1] ⊆ ℝ × {0} ⊆ ℝ²`. -/
def intervalTopEmb : InteriorEmbedding intervalCat (vecCat (ℝ × ℝ)) :=
  ⟨fun z => ((z : ℝ), (0 : ℝ)), isSmoothEmbedding_Icc_prod,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point has codimension `1` in `ℝ`. -/
theorem pointLowEmb_codim : pointLowEmb.codim = 1 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_self, finrank_euclideanSpace,
    Fintype.card_eq_zero, tsub_zero]

/-- The point has codimension `2` in `ℝ²`. -/
theorem pointTopEmb_codim : pointTopEmb.codim = 2 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod, finrank_self,
    Nat.reduceAdd, finrank_euclideanSpace, Fintype.card_eq_zero, tsub_zero]

/-- The interval has codimension `0` in `ℝ`. -/
theorem intervalLowEmb_codim : intervalLowEmb.codim = 0 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_self, finrank_euclideanSpace,
    Fintype.card_unique, tsub_self]

/-- The interval has codimension `1` in `ℝ²`. -/
theorem intervalTopEmb_codim : intervalTopEmb.codim = 1 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod, finrank_self,
    Nat.reduceAdd, finrank_euclideanSpace, Fintype.card_unique, Nat.add_one_sub_one]

/-- `e₁` is a normal frame of the point in `ℝ`. -/
theorem pointLow_frame : IsNormalFrame pointLowEmb ![(1 : ℝ)] := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v], 0, ?_⟩)
  · rw [mfderiv_apply_of_subsingleton (vecCat (EuclideanSpace ℝ (Fin 0)))] at hu
    ext i
    fin_cases i
    simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Pi.zero_apply,
      Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one, smul_eq_mul, mul_one,
      Finset.sum_singleton] using hu.symm
  · rw [mfderiv_apply_of_subsingleton (vecCat (EuclideanSpace ℝ (Fin 0)))]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_singleton, one_smul, zero_add]

/-- `(e₁, e₂)` is a normal frame of the point in `ℝ²`. -/
theorem pointTop_frame : IsNormalFrame pointTopEmb ![((1 : ℝ), (0 : ℝ)), (0, 1)] := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v.1, v.2], 0, ?_⟩)
  · rw [mfderiv_apply_of_subsingleton (vecCat (EuclideanSpace ℝ (Fin 0)))] at hu
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk,
      smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add] at hu
    ext i
    fin_cases i
    · exact (congrArg Prod.fst hu).symm
    · exact (congrArg Prod.snd hu).symm
  · rw [mfderiv_apply_of_subsingleton (vecCat (EuclideanSpace ℝ (Fin 0)))]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]

/-- The differential of `[0, 1] ⊆ ℝ²`. -/
theorem hasMFDerivAt_intervalTopEmb (z : Icc (0 : ℝ) 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) intervalTopEmb.toFun z
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z)) :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).hasMFDerivAt.comp z
    ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])).hasMFDerivAt

/-- The inclusion `[0, 1] ⊆ ℝ` sends `a • 1` to `a`. -/
theorem mfderiv_subtypeVal_Icc_smul_one (z : Icc (0 : ℝ) 1) (a : ℝ) :
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z (a • (1 : TangentSpace (𝓡∂ 1) z)) : ℝ) =
      a := by
  rw [map_smul, mfderiv_subtypeVal_Icc_one]
  exact mul_one a

/-- The empty frame is a normal frame of `[0, 1]` in `ℝ`. -/
theorem intervalLow_frame : IsNormalFrame intervalLowEmb (Fin.elim0 : Fin 0 → ℝ) := by
  refine isNormalFrame_of _ _ (fun x c u hu => Subsingleton.elim _ _)
    (fun z v => ⟨Fin.elim0, v • (1 : TangentSpace (𝓡∂ 1) z), ?_⟩)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact (mfderiv_subtypeVal_Icc_smul_one z v).symm

/-- `e₂` is a normal frame of `[0, 1]` in `ℝ²`. -/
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

/-- In codimension one the vectors of the given direction lie on one side of the image. -/
theorem pos_of_orientation_eq (e : InteriorEmbedding X (vecCat E')) (hk : e.codim = 1)
    (w : Fin 1 → E') (hw : IsNormalFrame e w) {x : X.M}
    {b : Basis (Fin e.codim) ℝ (e.normalSpace x)}
    (hb : b.orientation = (frameBasis e hk w hw x).orientation) {i : Fin e.codim} {v : E'}
    (hv : b i = Submodule.Quotient.mk v) {l : E' →L[ℝ] ℝ}
    (hl : ∀ u : TangentSpace X.I x, l (mfderiv X.I 𝓘(ℝ, E') e.toFun x u) = 0) (hlw : 0 < l (w 0)) :
    0 < l v := by
  have : Unique (Fin e.codim) := by rw [hk]; infer_instance
  obtain rfl : i = default := Subsingleton.elim _ _
  let L : e.normalSpace x →ₗ[ℝ] ℝ := Submodule.liftQ _ l.toLinearMap fun y ⟨u, hu⟩ => by
    rw [← hu]
    exact hl u
  have hd := (Basis.orientation_eq_iff_det_pos _ _).1 hb.symm
  rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply] at hd
  have hs := congrArg L ((frameBasis e hk w hw x).sum_repr (b default))
  rw [Fintype.sum_unique, map_smul, frameBasis_apply, Subsingleton.elim (finCongr hk default) 0,
    hv] at hs
  rw [hv] at hd
  exact (mul_pos hd hlw).trans_eq hs

omit [FiniteDimensional ℝ E'] in
/-- A smooth curve whose velocity has a positive coordinate comes from smaller values of this
coordinate and goes to greater ones. -/
theorem exists_lt_of_mfderiv {γ : ℝ → E'} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E') ∞ γ) {v : E'}
    (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') γ 0 (1 : ℝ) = v) {l : E' →L[ℝ] ℝ} (hl : 0 < l v) {ε : ℝ}
    (hε : 0 < ε) : (∃ t ∈ Ioo 0 ε, l (γ (-t)) < l (γ 0)) ∧ ∃ t ∈ Ioo 0 ε, l (γ 0) < l (γ t) := by
  have hd : HasDerivAt (fun t => l (γ t)) (l v) 0 := by
    rw [← hv, mfderiv_eq_fderiv]
    exact (l.hasFDerivAt.comp 0
      ((contMDiff_iff_contDiff.1 hγ).differentiable (by simp) 0).hasFDerivAt).hasDerivAt
  have h₁ := ((tendsto_order.1 hd.tendsto_slope_zero_right).1 0 hl).and (Ioo_mem_nhdsGT hε)
  have h₂ := ((tendsto_order.1 hd.tendsto_slope_zero_left).1 0 hl).and
    (Ioo_mem_nhdsLT (neg_lt_zero.2 hε))
  obtain ⟨t, ht, ht'⟩ := h₁.exists
  obtain ⟨s, hs, hs'⟩ := h₂.exists
  simp only [zero_add, smul_eq_mul] at ht hs
  refine ⟨⟨-s, ⟨neg_pos.2 hs'.2, neg_lt.1 hs'.1⟩, ?_⟩, t, ht',
    sub_pos.1 ((mul_pos_iff_of_pos_left (inv_pos.2 ht'.1)).1 ht)⟩
  rw [neg_neg]
  exact sub_neg.1 (neg_of_mul_pos_right hs (inv_lt_zero.2 hs'.2).le)

end HaloedBordism.PointInterval
