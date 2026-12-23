import Canon.Geometry.Manifold.Bordism.Bicategory
import Canon.Lemmas.Bordism.NormalFrames
import Canon.Lemmas.Manifold.ConnectedSum.Interior

/-!
# Parallel intervals on the axis of the plane

Finitely many points, and as many intervals between two copies of them, as manifolds embedded in the
line and in the plane.
-/

open Set Manifold Topology TopologicalSpace Module SmoothManifoldCat
open HaloedBordism.PointInterval
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.HaloedStrips

/-- Finitely many points, charted on the point. -/
abbrev finCharts (m : ℕ) : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin m) :=
  ChartedSpace.ofDiscreteTopology

attribute [local instance] finCharts

/-- Finitely many points are a smooth manifold. -/
theorem finSmooth (m : ℕ) : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ (Fin m) :=
  IsManifold.of_discreteTopology _

attribute [local instance] finSmooth

/-- `m` points as a manifold. -/
abbrev pointsCat (m : ℕ) : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 0)
  H := EuclideanSpace ℝ (Fin 0)
  I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
  M := Fin m

/-- `m` intervals as a manifold. -/
abbrev stripsCat (m : ℕ) : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)
  H := ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 0))
  I := (𝓡∂ 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
  M := Icc (0 : ℝ) 1 × Fin m

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m m' : ℕ}

/-- The chart at one of finitely many points contains no other. -/
theorem eq_of_mem_chartAt_source {i j : Fin m}
    (h : j ∈ (chartAt (EuclideanSpace ℝ (Fin 0)) i).source) : j = i :=
  (chartAt (EuclideanSpace ℝ (Fin 0)) i).injOn h (mem_chart_source _ i) (Subsingleton.elim _ _)

/-- An injective map of finitely many points into a vector space is a smooth embedding. -/
theorem isSmoothEmbedding_points [FiniteDimensional ℝ E] (f : Fin m → E)
    (hf : Function.Injective f) : IsSmoothEmbedding (pointsCat m).I 𝓘(ℝ, E) ∞ f := by
  refine ⟨⟨E, inferInstance, inferInstance, fun x => ?_⟩,
    (continuous_of_discreteTopology.isClosedEmbedding hf).isEmbedding⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_of_discreteTopology.continuousAt
    (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin 0) × E) E
      (by simp [finrank_prod])).toContinuousLinearEquiv
    (chartAt _ x) ((Homeomorph.addRight (-f x)).toOpenPartialHomeomorph) (mem_chart_source _ x)
    (by simp) (IsManifold.chart_mem_maximalAtlas x) (translate_mem_maximalAtlas (-f x)) ?_
  intro u hu
  have hy := ((chartAt (EuclideanSpace ℝ (Fin 0)) x).extend (pointsCat m).I).map_target hu
  rw [OpenPartialHomeomorph.extend_source] at hy
  obtain rfl : u = 0 := Subsingleton.elim _ _
  simp only [Function.comp_apply, eq_of_mem_chartAt_source hy]
  simp [Prod.mk_zero_zero]

/-- An injective map between finite sets of points is a smooth embedding. -/
theorem isSmoothEmbedding_fin {f : Fin m → Fin m'} (hf : Function.Injective f) :
    IsSmoothEmbedding (pointsCat m).I (pointsCat m').I ∞ f := by
  refine ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun x => ?_⟩,
    (continuous_of_discreteTopology.isClosedEmbedding hf).isEmbedding⟩
  exact IsImmersionAtOfComplement.mk_of_continuousAt continuous_of_discreteTopology.continuousAt
    (ContinuousLinearEquiv.prodUnique ℝ _ _) (chartAt _ x) (chartAt _ (f x)) (mem_chart_source _ x)
    (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas _) fun _ _ => Subsingleton.elim _ _

/-- The inclusion of a block of strips is a smooth closed embedding. -/
theorem isSmoothClosedEmbedding_strips {f : Fin m → Fin m'} (hf : Function.Injective f) :
    Bordism.IsSmoothClosedEmbedding (stripsCat m).I (stripsCat m').I
      (Prod.map id f : (stripsCat m).M → (stripsCat m').M) := by
  have h : IsSmoothEmbedding (stripsCat m).I (stripsCat m').I ∞
      (Prod.map id f : (stripsCat m).M → (stripsCat m').M) :=
    IsSmoothEmbedding.prodMap .id (isSmoothEmbedding_fin hf)
  exact ⟨h.contMDiff, h.isEmbedding.continuous.isClosedEmbedding h.isEmbedding.injective,
    fun x => Manifold.IsImmersionAt.mfderiv_injective (by simp) (h.isImmersion.isImmersionAt x)⟩

/-- Translates of an embedded interval that do not meet are embedded together. -/
theorem isSmoothEmbedding_translates {g : Icc (0 : ℝ) 1 → E}
    (hg : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, E) ∞ g) (c : Fin m → E)
    (hinj : Function.Injective fun p : Icc (0 : ℝ) 1 × Fin m => g p.1 + c p.2) :
    IsSmoothEmbedding (stripsCat m).I 𝓘(ℝ, E) ∞ fun p : (stripsCat m).M => g p.1 + c p.2 := by
  obtain ⟨⟨F, hF₁, hF₂, hF⟩, hemb⟩ := hg
  have hcont : Continuous fun p : (stripsCat m).M => g p.1 + c p.2 :=
    (hemb.continuous.comp continuous_fst).add (continuous_of_discreteTopology.comp continuous_snd)
  refine ⟨⟨F, hF₁, hF₂, fun x => ?_⟩, (hcont.isClosedEmbedding hinj).isEmbedding⟩
  have h := hF x.1
  let e : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)) × F) ≃L[ℝ] E :=
    ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 0))).prodCongr (ContinuousLinearEquiv.refl ℝ F)).trans h.equiv
  refine IsImmersionAtOfComplement.mk_of_charts e
    (h.domChart.prod (chartAt (EuclideanSpace ℝ (Fin 0)) x.2))
    ((Homeomorph.addRight (-c x.2)).toOpenPartialHomeomorph.trans h.codChart)
    ⟨h.mem_domChart_source, mem_chart_source _ x.2⟩ ⟨trivial, ?_⟩
    (IsManifold.mem_maximalAtlas_prod h.domChart_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x.2)) ?_ (fun y hy => ⟨trivial, ?_⟩) fun u hu => ?_
  · simpa using h.mem_codChart_source
  · have hψ := h.codChart_mem_maximalAtlas
    have h₁ := contMDiffOn_of_mem_maximalAtlas hψ
    have h₂ := contMDiffOn_symm_of_mem_maximalAtlas hψ
    rw [contMDiffOn_iff_contDiffOn] at h₁ h₂
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      exact h₁.comp (contDiff_id.add contDiff_const).contDiffOn fun y hy => hy.2
    · rw [contMDiffOn_iff_contDiffOn]
      have h₃ : ContDiffOn ℝ ∞ (fun y => h.codChart.symm y + c x.2) h.codChart.target :=
        h₂.add contDiffOn_const
      refine (h₃.mono inter_subset_left).congr fun y hy => ?_
      simp [Homeomorph.addRight]
  · have := h.source_subset_preimage_source hy.1
    rw [mem_preimage] at this
    simpa [eq_of_mem_chartAt_source hy.2] using this
  · have hu' := ((h.domChart.prod (chartAt (EuclideanSpace ℝ (Fin 0)) x.2)).extend
      (stripsCat m).I).map_target hu
    rw [OpenPartialHomeomorph.extend_source] at hu'
    have hu₁ : u.1 ∈ (h.domChart.extend (𝓡∂ 1)).target := by
      rw [OpenPartialHomeomorph.extend_target] at hu ⊢
      exact ⟨hu.1.1, by
        have := hu.2
        rw [ModelWithCorners.range_prod] at this
        exact this.1⟩
    have hw := h.writtenInCharts hu₁
    have h2 := eq_of_mem_chartAt_source hu'.2
    change h.codChart (g ((h.domChart.extend (𝓡∂ 1)).symm u.1) + c _ + -c x.2) = h.equiv (u.1, 0)
    rw [h2, add_neg_cancel_right]
    exact hw

/-- The differential of translates of a map is that of the map. -/
theorem mfderiv_translates {g : Icc (0 : ℝ) 1 → E} (c : Fin m → E) (x : (stripsCat m).M)
    (hg : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, E) g x.1) (u : TangentSpace (stripsCat m).I x) :
    @id E (mfderiv (stripsCat m).I 𝓘(ℝ, E) (fun p : (stripsCat m).M => g p.1 + c p.2) x u) =
      @id E (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) g x.1 u.1) := by
  have h₁ := hg.hasMFDerivAt.comp x (hasMFDerivAt_fst (I := 𝓡∂ 1)
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) x)
  have h₂ : MDifferentiableAt (pointsCat m).I 𝓘(ℝ, E) c x.2 :=
    (contMDiff_of_discreteTopology (n := 1)).mdifferentiableAt (by simp)
  have h₃ := h₂.hasMFDerivAt.comp x (hasMFDerivAt_snd (I := 𝓡∂ 1)
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) x)
  have h := (h₁.add h₃).mfderiv
  have h0 : ∀ v : TangentSpace (pointsCat m).I x.2,
      mfderiv (pointsCat m).I 𝓘(ℝ, E) c x.2 v = 0 := fun v => by
    rw [Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0]
    exact map_zero _
  exact (congrArg (fun L => @id E (L u)) h).trans
    ((congrArg (@id E (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) g x.1 u.1) + ·) (h0 u.2)).trans (add_zero _))

/-- The places `0, 2, 4, …` in the line. -/
def place (i : Fin m) : ℝ := 2 * (i : ℕ)

/-- The places differ. -/
theorem place_injective : Function.Injective (place (m := m)) := fun _ _ h =>
  Fin.ext (Nat.cast_injective (mul_left_cancel₀ (two_ne_zero (α := ℝ)) h))

/-- The translates of `[0, 1]` by the places do not meet. -/
theorem add_place_injective :
    Function.Injective fun p : Icc (0 : ℝ) 1 × Fin m => (p.1 : ℝ) + place p.2 := by
  have key : ∀ {t s : Icc (0 : ℝ) 1} {i j : Fin m}, (t : ℝ) + place i = s + place j → ¬ i < j := by
    intro t s i j h hij
    have h₁ : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    have h₂ : (t : ℝ) + 2 * (i : ℕ) = s + 2 * (j : ℕ) := h
    linarith [t.2.2, s.2.1]
  rintro ⟨t, i⟩ ⟨s, j⟩ h
  obtain rfl : i = j := le_antisymm (not_lt.1 (key h.symm)) (not_lt.1 (key h))
  exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl

/-- The places in the line. -/
def pointsLowEmb (m : ℕ) : InteriorEmbedding (pointsCat m) (vecCat ℝ) :=
  ⟨place, isSmoothEmbedding_points place place_injective,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The places on the axis of the plane. -/
def pointsTopEmb (m : ℕ) : InteriorEmbedding (pointsCat m) (vecCat (ℝ × ℝ)) :=
  ⟨fun i => (place i, 0),
    isSmoothEmbedding_points _ fun _ _ h => place_injective (congrArg Prod.fst h),
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The strips `[0, 1] ∪ [2, 3] ∪ …` in the line. -/
def stripsLowEmb (m : ℕ) : InteriorEmbedding (stripsCat m) (vecCat ℝ) :=
  ⟨fun p => (p.1 : ℝ) + place p.2,
    isSmoothEmbedding_translates isSmoothEmbedding_subtypeVal_Icc place add_place_injective,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The strips on the axis of the plane. -/
def stripsTopEmb (m : ℕ) : InteriorEmbedding (stripsCat m) (vecCat (ℝ × ℝ)) :=
  ⟨fun p => ((p.1 : ℝ), (0 : ℝ)) + (place p.2, 0),
    isSmoothEmbedding_translates isSmoothEmbedding_Icc_prod (fun i => (place i, 0))
      fun _ _ h => add_place_injective (congrArg Prod.fst h),
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The two embeddings of the points agree. -/
theorem pointsTopEmb_eq (i : Fin m) :
    (pointsTopEmb m).toFun i = ((pointsLowEmb m).toFun i, 0) := rfl

/-- The two embeddings of the strips agree. -/
theorem stripsTopEmb_eq (p : (stripsCat m).M) :
    (stripsTopEmb m).toFun p = ((stripsLowEmb m).toFun p, 0) :=
  Prod.ext rfl (add_zero _)

/-- The points have codimension `1` in the line. -/
theorem pointsLowEmb_codim : (pointsLowEmb m).codim = 1 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim]

/-- The points have codimension `2` in the plane. -/
theorem pointsTopEmb_codim : (pointsTopEmb m).codim = 2 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod]

/-- The strips have codimension `0` in the line. -/
theorem stripsLowEmb_codim : (stripsLowEmb m).codim = 0 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim]

/-- The strips have codimension `1` in the plane. -/
theorem stripsTopEmb_codim : (stripsTopEmb m).codim = 1 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod]

/-- `1` is a normal frame of the points in the line. -/
theorem pointsLow_frame : IsNormalFrame (pointsLowEmb m) ![(1 : ℝ)] := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v], 0, ?_⟩)
  · rw [mfderiv_apply_of_subsingleton (pointsCat m)] at hu
    ext i
    fin_cases i
    simpa using hu.symm
  · rw [mfderiv_apply_of_subsingleton (pointsCat m)]
    simp

/-- `(e₁, e₂)` is a normal frame of the points in the plane. -/
theorem pointsTop_frame : IsNormalFrame (pointsTopEmb m) ![((1 : ℝ), (0 : ℝ)), (0, 1)] := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v.1, v.2], 0, ?_⟩)
  · rw [mfderiv_apply_of_subsingleton (pointsCat m)] at hu
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk,
      smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add] at hu
    ext i
    fin_cases i
    · exact (congrArg Prod.fst hu).symm
    · exact (congrArg Prod.snd hu).symm
  · rw [mfderiv_apply_of_subsingleton (pointsCat m)]
    simp [Fin.sum_univ_two]

/-- The direction `a` along the strips. -/
def along (z : (stripsCat m).M) (a : ℝ) : TangentSpace (stripsCat m).I z :=
  ((a • (1 : TangentSpace (𝓡∂ 1) z.1) : TangentSpace (𝓡∂ 1) z.1), (0 : EuclideanSpace ℝ (Fin 0)))

/-- The direction `a` of the strips in the line. -/
theorem mfderiv_stripsLowEmb_along (z : (stripsCat m).M) (a : ℝ) :
    @id ℝ (mfderiv (stripsCat m).I 𝓘(ℝ, ℝ) (stripsLowEmb m).toFun z (along z a)) = a :=
  (mfderiv_translates place z ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp))
    _).trans (mfderiv_subtypeVal_Icc_smul_one z.1 a)

/-- The differential of the strips in the plane is that of the interval. -/
theorem mfderiv_stripsTopEmb (z : (stripsCat m).M) (u : TangentSpace (stripsCat m).I z) :
    @id (ℝ × ℝ) (mfderiv (stripsCat m).I 𝓘(ℝ, ℝ × ℝ) (stripsTopEmb m).toFun z u) =
      (@id ℝ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z.1 u.1), 0) :=
  (mfderiv_translates (fun i => (place i, (0 : ℝ))) z
    (hasMFDerivAt_intervalTopEmb z.1).mdifferentiableAt u).trans
    (congrArg (fun L => @id (ℝ × ℝ) (L u.1)) (hasMFDerivAt_intervalTopEmb z.1).mfderiv)

/-- The empty frame is a normal frame of the strips in the line. -/
theorem stripsLow_frame : IsNormalFrame (stripsLowEmb m) (Fin.elim0 : Fin 0 → ℝ) := by
  refine isNormalFrame_of _ _ (fun x c u hu => Subsingleton.elim _ _)
    (fun z v => ⟨Fin.elim0, along z v, ?_⟩)
  rw [mfderiv_stripsLowEmb_along, Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- `e₂` is a normal frame of the strips in the plane. -/
theorem stripsTop_frame : IsNormalFrame (stripsTopEmb m) ![((0 : ℝ), (1 : ℝ))] := by
  refine isNormalFrame_of _ _ (fun z c u hu => ?_) (fun z v => ⟨![v.2], along z v.1, ?_⟩)
  · rw [mfderiv_stripsTopEmb] at hu
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Prod.smul_mk, smul_eq_mul, mul_zero,
      mul_one] at hu
    ext i
    fin_cases i
    exact (congrArg Prod.snd hu).symm
  · rw [mfderiv_stripsTopEmb]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg (·, (0 : ℝ))
      (mfderiv_subtypeVal_Icc_smul_one z.1 v.1).symm) rfl)
    simp

/-- The first `m` and the last `m'` of `m + m'` points are complementary. -/
theorem isCompl_range_fin (m m' : ℕ) :
    IsCompl (range (Fin.castAdd m' : Fin m → _)) (range (Fin.natAdd m : Fin m' → _)) := by
  refine isCompl_iff.2 ⟨Set.disjoint_left.2 ?_, codisjoint_iff_le_sup.2 fun i _ =>
    i.addCases (fun j => Or.inl ⟨j, rfl⟩) fun j => Or.inr ⟨j, rfl⟩⟩
  rintro _ ⟨i, rfl⟩ ⟨j, h⟩
  have : m + (j : ℕ) = i := congrArg Fin.val h
  omega

end AdditionalLemmas.HaloedStrips
