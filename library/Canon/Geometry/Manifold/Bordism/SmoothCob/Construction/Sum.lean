import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Reparam


open Set Topology CategoryTheory Module Manifold ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace SmoothCob

namespace SumOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M'] {m : ℕ}

def sum (o : TangentOrientation I M m) (o' : TangentOrientation I M' m) :
    TangentOrientation I (M ⊕ M') m where
  toFun x := match x with
    | .inl y => o.toFun y
    | .inr y => o'.toFun y
  exists_frame x₀ := by
    cases x₀ with
    | inl y₀ =>
      obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame y₀
      refine ⟨Sum.inl '' U, IsOpenEmbedding.inl.isOpenMap.image_mem_nhds hU,
        fun i x => tangentMap I I (@Sum.inl M M') (v i (Sum.elim id (fun _ => y₀) x)),
        fun i => ?_, s, ?_⟩
      · refine (ContMDiff.continuous_tangentMap (ContMDiff.inl :
          ContMDiff I I ∞ (@Sum.inl M M')) (by simp)).comp_continuousOn
          ((hv i).comp (continuous_id.sumElim continuous_const).continuousOn ?_)
        rintro _ ⟨y, hy, rfl⟩
        exact hy
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨b, hb, hbo⟩ := h y hy
        refine ⟨b, fun i => ⟨?_, ?_⟩, hbo⟩
        · change Sum.inl (v i y).proj = Sum.inl y
          rw [(hb i).1]
        · change b i = mfderiv I I (@Sum.inl M M') (v i y).proj (v i y).2
          rw [mfderiv_sumInl, (hb i).2]
          rfl
    | inr y₀ =>
      obtain ⟨U, hU, v, hv, s, h⟩ := o'.exists_frame y₀
      refine ⟨Sum.inr '' U, IsOpenEmbedding.inr.isOpenMap.image_mem_nhds hU,
        fun i x => tangentMap I I (@Sum.inr M M') (v i (Sum.elim (fun _ => y₀) id x)),
        fun i => ?_, s, ?_⟩
      · refine (ContMDiff.continuous_tangentMap (ContMDiff.inr :
          ContMDiff I I ∞ (@Sum.inr M M')) (by simp)).comp_continuousOn
          ((hv i).comp (continuous_const.sumElim continuous_id).continuousOn ?_)
        rintro _ ⟨y, hy, rfl⟩
        exact hy
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨b, hb, hbo⟩ := h y hy
        refine ⟨b, fun i => ⟨?_, ?_⟩, hbo⟩
        · change Sum.inr (v i y).proj = Sum.inr y
          rw [(hb i).1]
        · change b i = mfderiv I I (@Sum.inr M M') (v i y).proj (v i y).2
          rw [mfderiv_sumInr, (hb i).2]
          rfl

theorem isPreservedBy_inl (o : TangentOrientation I M m) (o' : TangentOrientation I M' m) :
    o.IsPreservedBy (sum o o') Sum.inl := by
  intro x b b' hb
  have : b' = b := Basis.eq_of_apply_eq fun i => by
    rw [hb i, mfderiv_sumInl (p := Sum.inl x)]
    rfl
  rw [this]
  rfl

theorem isPreservedBy_inr (o : TangentOrientation I M m) (o' : TangentOrientation I M' m) :
    o'.IsPreservedBy (sum o o') Sum.inr := by
  intro x b b' hb
  have : b' = b := Basis.eq_of_apply_eq fun i => by
    rw [hb i, mfderiv_sumInr]
    rfl
  rw [this]
  rfl

theorem isPreservedBy_sumMap {N N' : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I ∞ N']
    {o : TangentOrientation I M m} {o' : TangentOrientation I M' m}
    {p : TangentOrientation I N m} {p' : TangentOrientation I N' m} {f : M → N} {g : M' → N'}
    (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g) (h : o.IsPreservedBy p f)
    (h' : o'.IsPreservedBy p' g) : (sum o o').IsPreservedBy (sum p p') (Sum.map f g) := by
  have hm : ContMDiff I I ∞ (Sum.map f g) :=
    ContMDiff.sumElim (ContMDiff.inl.comp hf) (ContMDiff.inr.comp hg)
  rintro (y | y) b b' hb
  · refine h y b b' fun i => ?_
    have key := mfderiv_comp (I' := I) (I'' := I) y
      ((hm (Sum.inl y)).mdifferentiableAt (by simp))
      ((ContMDiff.inl (I := I) (n := ∞) (M' := M') y).mdifferentiableAt (by simp))
    have key' := mfderiv_comp (I' := I) (I'' := I) y
      ((ContMDiff.inl (I := I) (n := ∞) (M' := N') (f y)).mdifferentiableAt (by simp))
      ((hf y).mdifferentiableAt (by simp))
    have hcomp : Sum.map f g ∘ Sum.inl = Sum.inl ∘ f := rfl
    rw [hcomp, key', mfderiv_sumInl (p := Sum.inl (f y)), mfderiv_sumInl (p := Sum.inl y)] at key
    exact (hb i).trans (congrArg (fun L => L (b i)) key).symm
  · refine h' y b b' fun i => ?_
    have key := mfderiv_comp (I' := I) (I'' := I) y
      ((hm (Sum.inr y)).mdifferentiableAt (by simp))
      ((ContMDiff.inr (I := I) (n := ∞) (M := M) y).mdifferentiableAt (by simp))
    have key' := mfderiv_comp (I' := I) (I'' := I) y
      ((ContMDiff.inr (I := I) (n := ∞) (M := N) (g y)).mdifferentiableAt (by simp))
      ((hg y).mdifferentiableAt (by simp))
    have hcomp : Sum.map f g ∘ Sum.inr = Sum.inr ∘ g := rfl
    rw [hcomp, key', mfderiv_sumInr, mfderiv_sumInr] at key
    exact (hb i).trans (congrArg (fun L => L (b i)) key).symm

end SumOrientation


namespace EmbeddingAux

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H G : Type*} [TopologicalSpace H]
  [TopologicalSpace G] {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H M'] {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [TopologicalSpace Y']
  [ChartedSpace G Y'] {k : ℕ∞ω}

theorem isImmersionAt_comp_diffeo [IsManifold I k M] [IsManifold I k M'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → N} (g : Diffeomorph I I M' M k) {x : M'}
    (h : IsImmersionAtOfComplement F I J k f (g x)) :
    IsImmersionAtOfComplement F I J k (f ∘ g) x := by
  have hmem : g.toHomeomorph.toOpenPartialHomeomorph.trans h.domChart ∈
      IsManifold.maximalAtlas I k M' := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    have h1 := contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
    have h2 := contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
    constructor
    · exact h1.comp g.contMDiff.contMDiffOn (fun y hy => by simpa using hy)
    · exact g.symm.contMDiff.comp_contMDiffOn (h2.mono (fun y hy => by simpa using hy.1))
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv
    (g.toHomeomorph.toOpenPartialHomeomorph.trans h.domChart) h.codChart
    (by simpa using h.mem_domChart_source) h.mem_codChart_source hmem h.codChart_mem_maximalAtlas
    (fun y hy => h.source_subset_preimage_source (by simpa using hy)) ?_
  intro z hz
  have hz' : z ∈ (h.domChart.extend I).target := by simpa using hz
  have := h.writtenInCharts hz'
  simp only [Function.comp_apply] at this ⊢
  rw [← this]
  simp

theorem lift_inl_mem_maximalAtlas [IsManifold I k M] [IsManifold I k M'] [Nonempty H]
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I k M) :
    e.lift_openEmbedding (X' := M ⊕ M') IsOpenEmbedding.inl ∈
      IsManifold.maximalAtlas I k (M ⊕ M') := by
  rw [IsManifold.mem_maximalAtlas_iff]
  intro e' he'
  obtain (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) := ChartedSpace.mem_atlas_sum he'
  · rw [OpenPartialHomeomorph.lift_openEmbedding_trans,
      OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ⟨IsManifold.compatible_of_mem_maximalAtlas he (IsManifold.subset_maximalAtlas hf),
      IsManifold.compatible_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf) he⟩
  · constructor <;> apply ContDiffGroupoid.mem_of_source_eq_empty <;> ext x <;>
      exact ⟨fun ⟨hx₁, hx₂⟩ ↦ by simp_all, fun hx ↦ hx.elim⟩

theorem lift_inr_mem_maximalAtlas [IsManifold I k M] [IsManifold I k M'] [Nonempty H]
    {e : OpenPartialHomeomorph M' H} (he : e ∈ IsManifold.maximalAtlas I k M') :
    e.lift_openEmbedding (X' := M ⊕ M') IsOpenEmbedding.inr ∈
      IsManifold.maximalAtlas I k (M ⊕ M') := by
  rw [IsManifold.mem_maximalAtlas_iff]
  intro e' he'
  obtain (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) := ChartedSpace.mem_atlas_sum he'
  · constructor <;> apply ContDiffGroupoid.mem_of_source_eq_empty <;> ext x <;>
      exact ⟨fun ⟨hx₁, hx₂⟩ ↦ by simp_all, fun hx ↦ hx.elim⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_trans,
      OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ⟨IsManifold.compatible_of_mem_maximalAtlas he (IsManifold.subset_maximalAtlas hf),
      IsManifold.compatible_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf) he⟩

theorem isImmersionOfComplement_sumMap [IsManifold I k M] [IsManifold I k M']
    [IsManifold J k Y] [IsManifold J k Y'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {ι : Y → M} {ι' : Y' → M'}
    (h : IsImmersionOfComplement F J I k ι) (h' : IsImmersionOfComplement F J I k ι') :
    IsImmersionOfComplement F J I k (Sum.map ι ι') := by
  rintro (x | x)
  · have hx := h x
    have : Nonempty H := ⟨chartAt H (ι x) (ι x)⟩
    have : Nonempty G := ⟨chartAt G x x⟩
    refine IsImmersionAtOfComplement.mk_of_charts hx.equiv
      (hx.domChart.lift_openEmbedding (X' := Y ⊕ Y') IsOpenEmbedding.inl)
      (hx.codChart.lift_openEmbedding (X' := M ⊕ M') IsOpenEmbedding.inl)
      ⟨x, hx.mem_domChart_source, rfl⟩ ⟨ι x, hx.mem_codChart_source, rfl⟩
      (lift_inl_mem_maximalAtlas hx.domChart_mem_maximalAtlas)
      (lift_inl_mem_maximalAtlas hx.codChart_mem_maximalAtlas) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨ι z, hx.source_subset_preimage_source hz, rfl⟩
    · intro z hz
      have hz' : z ∈ (hx.domChart.extend J).target := by
        simpa [OpenPartialHomeomorph.extend_target] using hz
      have := hx.writtenInCharts hz'
      simp only [Function.comp_apply] at this ⊢
      rw [← this]
      simp [OpenPartialHomeomorph.lift_openEmbedding_symm, Sum.inl_injective.extend_apply]
  · have hx := h' x
    have : Nonempty H := ⟨chartAt H (ι' x) (ι' x)⟩
    have : Nonempty G := ⟨chartAt G x x⟩
    refine IsImmersionAtOfComplement.mk_of_charts hx.equiv
      (hx.domChart.lift_openEmbedding (X' := Y ⊕ Y') IsOpenEmbedding.inr)
      (hx.codChart.lift_openEmbedding (X' := M ⊕ M') IsOpenEmbedding.inr)
      ⟨x, hx.mem_domChart_source, rfl⟩ ⟨ι' x, hx.mem_codChart_source, rfl⟩
      (lift_inr_mem_maximalAtlas hx.domChart_mem_maximalAtlas)
      (lift_inr_mem_maximalAtlas hx.codChart_mem_maximalAtlas) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨ι' z, hx.source_subset_preimage_source hz, rfl⟩
    · intro z hz
      have hz' : z ∈ (hx.domChart.extend J).target := by
        simpa [OpenPartialHomeomorph.extend_target] using hz
      have := hx.writtenInCharts hz'
      simp only [Function.comp_apply] at this ⊢
      rw [← this]
      simp [OpenPartialHomeomorph.lift_openEmbedding_symm, Sum.inr_injective.extend_apply]

end

theorem isImmersionOfComplement_line {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Y → W}
    (h : IsImmersionOfComplement F (𝓡 n) (𝓑 n) ∞ ι) :
    IsImmersionOfComplement (EuclideanSpace ℝ (Fin 1)) (𝓡 n) (𝓑 n) ∞ ι := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨x⟩⟩
  · exact fun x => isEmptyElim x
  let e := (h x).equiv
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) × F) :=
    e.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ F :=
    Module.Finite.of_surjective (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) F)
      LinearMap.snd_surjective
  have hr := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod] at hr
  simp only [finrank_euclideanSpace_fin] at hr
  exact h.trans_F (ContinuousLinearEquiv.ofFinrankEq (by simp; omega))

theorem isEmbedding_sumMap {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {f : α → γ} {g : β → δ} (hf : IsEmbedding f)
    (hg : IsEmbedding g) : IsEmbedding (Sum.map f g) := by
  have h : Sum.map f g = Sum.elim (Sum.inl ∘ f) (Sum.inr ∘ g) := by
    funext x; cases x <;> rfl
  refine ⟨?_, Sum.map_injective.2 ⟨hf.injective, hg.injective⟩⟩
  rw [h]
  have hl : closure (range (Sum.inl ∘ f)) ⊆ range (@Sum.inl γ δ) :=
    IsClosedEmbedding.inl.isClosed_range.closure_subset_iff.2 (range_comp_subset_range _ _)
  have hr : closure (range (Sum.inr ∘ g)) ⊆ range (@Sum.inr γ δ) :=
    IsClosedEmbedding.inr.isClosed_range.closure_subset_iff.2 (range_comp_subset_range _ _)
  exact (IsEmbedding.inl.comp hf).isInducing.sumElim (IsEmbedding.inr.comp hg).isInducing
    (isCompl_range_inl_range_inr.disjoint.mono hl (range_comp_subset_range _ _))
    (isCompl_range_inl_range_inr.disjoint.mono (range_comp_subset_range _ _) hr)

end EmbeddingAux


theorem smoothEmbeddingCompDiffeo (n : ℕ) : SmoothEmbeddingCompDiffeo.{u} n := by
  intro Y Y' W _ _ ι g ⟨⟨F, _, _, hF⟩, he⟩
  exact ⟨⟨F, _, _, fun x => EmbeddingAux.isImmersionAt_comp_diffeo g (hF (g x))⟩,
    he.comp g.toHomeomorph.isEmbedding⟩

namespace SumObject

variable {n : ℕ}

def SmoothEmbeddingSumMap (n : ℕ) : Prop :=
  ∀ (Y Y' : ClosedOrientedManifold.{u} n) {W W' : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 n) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W']
    [IsManifold (𝓑 n) ∞ W'] (ι : Y → W) (ι' : Y' → W'), IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι →
      IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι' →
      IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ (Sum.map ι ι' : Y ⊕ Y' → W ⊕ W')

theorem smoothEmbeddingSumMap (n : ℕ) : SmoothEmbeddingSumMap.{u} n := by
  intro Y Y' W W' _ _ _ _ _ _ ι ι' ⟨⟨F, _, _, hF⟩, he⟩ ⟨⟨F', _, _, hF'⟩, he'⟩
  exact ⟨⟨_, _, _, EmbeddingAux.isImmersionOfComplement_sumMap
    (EmbeddingAux.isImmersionOfComplement_line hF)
    (EmbeddingAux.isImmersionOfComplement_line hF')⟩, EmbeddingAux.isEmbedding_sumMap he he'⟩

def sum (Y Y' : ClosedOrientedManifold.{u} n) : ClosedOrientedManifold.{u} n where
  carrier := Y ⊕ Y'
  orientation := SumOrientation.sum Y.orientation Y'.orientation

def sumObj (X Y : SmoothCob.{u} n) : SmoothCob.{u} n := ⟨sum X.toManifold Y.toManifold⟩

theorem sumObj_toManifold (X Y : SmoothCob.{u} n) :
    (sumObj X Y).toManifold = sum X.toManifold Y.toManifold := rfl

def sumCongr {X₀ X₁ X₀' X₁' : SmoothCob.{u} n}
    (f : OrientedDiffeo X₀.toManifold X₁.toManifold)
    (g : OrientedDiffeo X₀'.toManifold X₁'.toManifold) :
    OrientedDiffeo (sumObj X₀ X₀').toManifold (sumObj X₁ X₁').toManifold where
  toDiffeo := Diffeomorph.sumCongr f.toDiffeo g.toDiffeo
  isPreservedBy := SumOrientation.isPreservedBy_sumMap f.toDiffeo.contMDiff
    g.toDiffeo.contMDiff f.isPreservedBy g.isPreservedBy
  isPreservedBy_symm := SumOrientation.isPreservedBy_sumMap f.toDiffeo.symm.contMDiff
    g.toDiffeo.symm.contMDiff f.isPreservedBy_symm g.isPreservedBy_symm

theorem isBoundaryOrientation_sumMap {Y Y' : ClosedOrientedManifold.{u} n} {W W' : Type u}
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 n) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W']
    [IsManifold (𝓑 n) ∞ W'] {o : TangentOrientation (𝓑 n) W (n + 1)}
    {o' : TangentOrientation (𝓑 n) W' (n + 1)} {ι : Y → W} {ι' : Y' → W'}
    (hι : ContMDiff (𝓡 n) (𝓑 n) ∞ ι) (hι' : ContMDiff (𝓡 n) (𝓑 n) ∞ ι')
    {σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    {σ' : ∀ y : Y', Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    (τ : ∀ y : Y ⊕ Y', Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n))
    (hτ : ∀ y, τ (.inl y) = σ y) (hτ' : ∀ y, τ (.inr y) = σ' y)
    (h : o.IsBoundaryOrientation ι σ) (h' : o'.IsBoundaryOrientation ι' σ') :
    (SumOrientation.sum o o').IsBoundaryOrientation (Sum.map ι ι') τ := by
  have hm : ContMDiff (𝓡 n) (𝓑 n) ∞ (Sum.map ι ι') :=
    ContMDiff.sumElim (ContMDiff.inl.comp hι) (ContMDiff.inr.comp hι')
  rintro (y | y) c e hc hn
  · rw [hτ]
    refine h y c e (fun i => ?_) hn
    have key := mfderiv_comp (I' := 𝓡 n) (I'' := 𝓑 n) y
      ((hm (Sum.inl y)).mdifferentiableAt (by simp))
      ((ContMDiff.inl (I := 𝓡 n) (n := ∞) (M' := Y') y).mdifferentiableAt (by simp))
    have key' := mfderiv_comp (I' := 𝓑 n) (I'' := 𝓑 n) y
      ((ContMDiff.inl (I := 𝓑 n) (n := ∞) (M' := W') (ι y)).mdifferentiableAt (by simp))
      ((hι y).mdifferentiableAt (by simp))
    have hcomp : Sum.map ι ι' ∘ Sum.inl = Sum.inl ∘ ι := rfl
    rw [hcomp, key', mfderiv_sumInl (p := Sum.inl (ι y)), mfderiv_sumInl (p := Sum.inl y)] at key
    exact (hc i).trans (congrArg (fun L => L (e i)) key).symm
  · rw [hτ']
    refine h' y c e (fun i => ?_) hn
    have key := mfderiv_comp (I' := 𝓡 n) (I'' := 𝓑 n) y
      ((hm (Sum.inr y)).mdifferentiableAt (by simp))
      ((ContMDiff.inr (I := 𝓡 n) (n := ∞) (M := Y) y).mdifferentiableAt (by simp))
    have key' := mfderiv_comp (I' := 𝓑 n) (I'' := 𝓑 n) y
      ((ContMDiff.inr (I := 𝓑 n) (n := ∞) (M := W) (ι' y)).mdifferentiableAt (by simp))
      ((hι' y).mdifferentiableAt (by simp))
    have hcomp : Sum.map ι ι' ∘ Sum.inr = Sum.inr ∘ ι' := rfl
    rw [hcomp, key', mfderiv_sumInr, mfderiv_sumInr] at key
    exact (hc i).trans (congrArg (fun L => L (e i)) key).symm

theorem inl_mem_range_sumMap {α β γ δ : Type*} (f : α → γ) (g : β → δ) (x : γ) :
    Sum.inl x ∈ range (Sum.map f g) ↔ ∃ y, f y = x :=
  ⟨by rintro ⟨a | a, h⟩; exacts [⟨a, Sum.inl_injective h⟩, (Sum.inr_ne_inl h).elim],
    by rintro ⟨y, rfl⟩; exact ⟨.inl y, rfl⟩⟩

theorem inr_mem_range_sumMap {α β γ δ : Type*} (f : α → γ) (g : β → δ) (x : δ) :
    Sum.inr x ∈ range (Sum.map f g) ↔ ∃ y, g y = x :=
  ⟨by rintro ⟨a | a, h⟩; exacts [(Sum.inl_ne_inr h).elim, ⟨a, Sum.inr_injective h⟩],
    by rintro ⟨y, rfl⟩; exact ⟨.inr y, rfl⟩⟩

def cobordismSum {Y₀ Y₁ Y₀' Y₁' : ClosedOrientedManifold.{u} n}
    (W : Cobordism Y₀ Y₁) (W' : Cobordism Y₀' Y₁') : Cobordism (sum Y₀ Y₀') (sum Y₁ Y₁') where
  W := W.W ⊕ W'.W
  orientation := SumOrientation.sum W.orientation W'.orientation
  inclIn := Sum.map W.inclIn W'.inclIn
  inclOut := Sum.map W.inclOut W'.inclOut
  isSmoothEmbedding_inclIn :=
    smoothEmbeddingSumMap n _ _ _ _ W.isSmoothEmbedding_inclIn W'.isSmoothEmbedding_inclIn
  isSmoothEmbedding_inclOut :=
    smoothEmbeddingSumMap n _ _ _ _ W.isSmoothEmbedding_inclOut W'.isSmoothEmbedding_inclOut
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨a | a, rfl⟩ ⟨b | b, hb⟩
    · exact Set.disjoint_left.1 W.disjoint_range ⟨a, rfl⟩ ⟨b, Sum.inl_injective hb⟩
    · exact Sum.inr_ne_inl hb
    · exact Sum.inl_ne_inr hb
    · exact Set.disjoint_left.1 W'.disjoint_range ⟨a, rfl⟩ ⟨b, Sum.inr_injective hb⟩
  range_union := by
    rw [ModelWithCorners.boundary_disjointUnion, ← W.range_union, ← W'.range_union]
    ext (x | x)
    · change Sum.inl x ∈ range (Sum.map W.inclIn W'.inclIn) ∪
        range (Sum.map W.inclOut W'.inclOut) ↔ _
      rw [mem_union, inl_mem_range_sumMap, inl_mem_range_sumMap]
      simp
    · change Sum.inr x ∈ range (Sum.map W.inclIn W'.inclIn) ∪
        range (Sum.map W.inclOut W'.inclOut) ↔ _
      rw [mem_union, inr_mem_range_sumMap, inr_mem_range_sumMap]
      simp
  isBoundaryOrientation_in := isBoundaryOrientation_sumMap
    W.isSmoothEmbedding_inclIn.contMDiff W'.isSmoothEmbedding_inclIn.contMDiff _
    (fun _ => rfl) (fun _ => rfl) W.isBoundaryOrientation_in W'.isBoundaryOrientation_in
  isBoundaryOrientation_out := isBoundaryOrientation_sumMap
    W.isSmoothEmbedding_inclOut.contMDiff W'.isSmoothEmbedding_inclOut.contMDiff _
    (fun _ => rfl) (fun _ => rfl) W.isBoundaryOrientation_out W'.isBoundaryOrientation_out

theorem diffeomorphic_cobordismSum {Y₀ Y₁ Y₀' Y₁' : ClosedOrientedManifold.{u} n}
    {W V : Cobordism Y₀ Y₁} {W' V' : Cobordism Y₀' Y₁'} (h : W.Diffeomorphic V)
    (h' : W'.Diffeomorphic V') :
    (cobordismSum W W').Diffeomorphic (cobordismSum V V') := by
  obtain ⟨φ, hφ, hin, hout⟩ := h
  obtain ⟨ψ, hψ, hin', hout'⟩ := h'
  refine ⟨Diffeomorph.sumCongr φ ψ, SumOrientation.isPreservedBy_sumMap φ.contMDiff
    ψ.contMDiff hφ hψ, ?_, ?_⟩
  · change Sum.map φ ψ ∘ Sum.map W.inclIn W'.inclIn = Sum.map V.inclIn V'.inclIn
    rw [Sum.map_comp_map, hin, hin']
  · change Sum.map φ ψ ∘ Sum.map W.inclOut W'.inclOut = Sum.map V.inclOut V'.inclOut
    rw [Sum.map_comp_map, hout, hout']

theorem mfderiv_sumMap_inl {M M' N N' : Type u} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
    [IsManifold (𝓑 n) ∞ M] [TopologicalSpace M']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M']
    [IsManifold (𝓑 n) ∞ M'] [TopologicalSpace N]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) N]
    [IsManifold (𝓑 n) ∞ N] [TopologicalSpace N']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) N']
    [IsManifold (𝓑 n) ∞ N'] {f : M → N} {g : M' → N'} (hf : ContMDiff (𝓑 n) (𝓑 n) ∞ f)
    (hg : ContMDiff (𝓑 n) (𝓑 n) ∞ g) (y : M) :
    ⇑(mfderiv (𝓑 n) (𝓑 n) (Sum.map f g) (Sum.inl y)) = ⇑(mfderiv (𝓑 n) (𝓑 n) f y) := by
  have hm : ContMDiff (𝓑 n) (𝓑 n) ∞ (Sum.map f g) :=
    ContMDiff.sumElim (ContMDiff.inl.comp hf) (ContMDiff.inr.comp hg)
  have key := mfderiv_comp (I' := 𝓑 n) (I'' := 𝓑 n) y
    ((hm (Sum.inl y)).mdifferentiableAt (by simp))
    ((ContMDiff.inl (I := 𝓑 n) (n := ∞) (M' := M') y).mdifferentiableAt (by simp))
  have key' := mfderiv_comp (I' := 𝓑 n) (I'' := 𝓑 n) y
    ((ContMDiff.inl (I := 𝓑 n) (n := ∞) (M' := N') (f y)).mdifferentiableAt (by simp))
    ((hf y).mdifferentiableAt (by simp))
  have hcomp : Sum.map f g ∘ Sum.inl = Sum.inl ∘ f := rfl
  rw [hcomp, key', mfderiv_sumInl (p := Sum.inl (f y)), mfderiv_sumInl (p := Sum.inl y)] at key
  exact (congrArg DFunLike.coe key).symm

theorem mfderiv_sumMap_inr {M M' N N' : Type u} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
    [IsManifold (𝓑 n) ∞ M] [TopologicalSpace M']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M']
    [IsManifold (𝓑 n) ∞ M'] [TopologicalSpace N]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) N]
    [IsManifold (𝓑 n) ∞ N] [TopologicalSpace N']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) N']
    [IsManifold (𝓑 n) ∞ N'] {f : M → N} {g : M' → N'} (hf : ContMDiff (𝓑 n) (𝓑 n) ∞ f)
    (hg : ContMDiff (𝓑 n) (𝓑 n) ∞ g) (y : M') :
    ⇑(mfderiv (𝓑 n) (𝓑 n) (Sum.map f g) (Sum.inr y)) = ⇑(mfderiv (𝓑 n) (𝓑 n) g y) := by
  have hm : ContMDiff (𝓑 n) (𝓑 n) ∞ (Sum.map f g) :=
    ContMDiff.sumElim (ContMDiff.inl.comp hf) (ContMDiff.inr.comp hg)
  have key := mfderiv_comp (I' := 𝓑 n) (I'' := 𝓑 n) y
    ((hm (Sum.inr y)).mdifferentiableAt (by simp))
    ((ContMDiff.inr (I := 𝓑 n) (n := ∞) (M := M) y).mdifferentiableAt (by simp))
  have key' := mfderiv_comp (I' := 𝓑 n) (I'' := 𝓑 n) y
    ((ContMDiff.inr (I := 𝓑 n) (n := ∞) (M := N) (g y)).mdifferentiableAt (by simp))
    ((hg y).mdifferentiableAt (by simp))
  have hcomp : Sum.map f g ∘ Sum.inr = Sum.inr ∘ g := rfl
  rw [hcomp, key', mfderiv_sumInr, mfderiv_sumInr] at key
  exact (congrArg DFunLike.coe key).symm

theorem isGluing_cobordismSum
    {Y₀ Y₁ Y₂ Y₀' Y₁' Y₂' : ClosedOrientedManifold.{u} n} {W₁ : Cobordism Y₀ Y₁}
    {W₂ : Cobordism Y₁ Y₂} {V : Cobordism Y₀ Y₂} {W₁' : Cobordism Y₀' Y₁'}
    {W₂' : Cobordism Y₁' Y₂'} {V' : Cobordism Y₀' Y₂'} (h : W₁.IsGluing W₂ V)
    (h' : W₁'.IsGluing W₂' V') :
    (cobordismSum W₁ W₁').IsGluing (cobordismSum W₂ W₂') (cobordismSum V V') := by
  obtain ⟨j₁, j₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ := h
  obtain ⟨k₁, k₂, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀, g₁₁, g₁₂, g₁₃⟩ := h'
  have hce : ∀ {α β γ δ : Type u} [TopologicalSpace α] [TopologicalSpace β]
      [TopologicalSpace γ] [TopologicalSpace δ] {f : α → γ} {g : β → δ},
      IsClosedEmbedding f → IsClosedEmbedding g → IsClosedEmbedding (Sum.map f g) :=
    fun hf hg => .of_continuous_injective_isClosedMap (hf.continuous.sumMap hg.continuous)
      (Sum.map_injective.2 ⟨hf.injective, hg.injective⟩) (hf.isClosedMap.sumMap hg.isClosedMap)
  refine ⟨Sum.map j₁ k₁, Sum.map j₂ k₂,
    ContMDiff.sumElim (ContMDiff.inl.comp h₁) (ContMDiff.inr.comp g₁), hce h₂ g₂, ?_,
    ContMDiff.sumElim (ContMDiff.inl.comp h₄) (ContMDiff.inr.comp g₄), hce h₅ g₅, ?_,
    SumOrientation.isPreservedBy_sumMap h₁ g₁ h₇ g₇,
    SumOrientation.isPreservedBy_sumMap h₄ g₄ h₈ g₈, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | x)
    · exact (congrArg Function.Injective (mfderiv_sumMap_inl h₁ g₁ x)).mpr (h₃ x)
    · exact (congrArg Function.Injective (mfderiv_sumMap_inr h₁ g₁ x)).mpr (g₃ x)
  · rintro (x | x)
    · exact (congrArg Function.Injective (mfderiv_sumMap_inl h₄ g₄ x)).mpr (h₆ x)
    · exact (congrArg Function.Injective (mfderiv_sumMap_inr h₄ g₄ x)).mpr (g₆ x)
  · change range (Sum.map j₁ k₁) ∪ range (Sum.map j₂ k₂) = (univ : Set (V.W ⊕ V'.W))
    refine eq_univ_of_forall fun x => ?_
    rcases x with x | x
    · rw [mem_union, inl_mem_range_sumMap, inl_mem_range_sumMap]
      have : x ∈ range j₁ ∪ range j₂ := h₉ ▸ mem_univ x
      exact this
    · rw [mem_union, inr_mem_range_sumMap, inr_mem_range_sumMap]
      have : x ∈ range k₁ ∪ range k₂ := g₉ ▸ mem_univ x
      exact this
  · change range (Sum.map j₁ k₁) ∩ range (Sum.map j₂ k₂) =
      range (Sum.map j₁ k₁ ∘ Sum.map W₁.inclOut W₁'.inclOut)
    rw [Sum.map_comp_map]
    ext (x | x)
    · rw [mem_inter_iff, inl_mem_range_sumMap, inl_mem_range_sumMap, inl_mem_range_sumMap]
      exact Set.ext_iff.1 h₁₀ x
    · rw [mem_inter_iff, inr_mem_range_sumMap, inr_mem_range_sumMap, inr_mem_range_sumMap]
      exact Set.ext_iff.1 g₁₀ x
  · change Sum.map j₁ k₁ ∘ Sum.map W₁.inclOut W₁'.inclOut =
      Sum.map j₂ k₂ ∘ Sum.map W₂.inclIn W₂'.inclIn
    rw [Sum.map_comp_map, Sum.map_comp_map, h₁₁, g₁₁]
  · change Sum.map j₁ k₁ ∘ Sum.map W₁.inclIn W₁'.inclIn = Sum.map V.inclIn V'.inclIn
    rw [Sum.map_comp_map, h₁₂, g₁₂]
  · change Sum.map j₂ k₂ ∘ Sum.map W₂.inclOut W₂'.inclOut = Sum.map V.inclOut V'.inclOut
    rw [Sum.map_comp_map, h₁₃, g₁₃]

def tensorClass {X₀ X₁ X₀' X₁' : SmoothCob.{u} n} (a : X₀ ⟶ X₁) (b : X₀' ⟶ X₁') :
    sumObj X₀ X₀' ⟶ sumObj X₁ X₁' :=
  Quot.lift (fun W => Quot.lift (fun W' => (cobordismSum W W').toClass)
      (fun _ _ h => Quot.sound (diffeomorphic_cobordismSum
        ⟨Diffeomorph.refl _ _ _, SmoothCob.isPreservedBy_id W, rfl, rfl⟩ h)) b)
    (fun W V h => by
      induction b using Quot.ind with
      | mk W' => exact Quot.sound (diffeomorphic_cobordismSum h
          ⟨Diffeomorph.refl _ _ _, SmoothCob.isPreservedBy_id W', rfl, rfl⟩)) a

theorem tensorClass_toClass {X₀ X₁ X₀' X₁' : SmoothCob.{u} n}
    (W : Cobordism X₀.toManifold X₁.toManifold) (W' : Cobordism X₀'.toManifold X₁'.toManifold) :
    tensorClass (W.toClass : X₀ ⟶ X₁) (W'.toClass : X₀' ⟶ X₁') =
      ((cobordismSum W W').toClass : sumObj X₀ X₀' ⟶ sumObj X₁ X₁') :=
  rfl

theorem tensorClass_comp {X₀ X₁ X₂ X₀' X₁' X₂' : SmoothCob.{u} n} (a : X₀ ⟶ X₁)
    (b : X₁ ⟶ X₂) (a' : X₀' ⟶ X₁') (b' : X₁' ⟶ X₂') :
    tensorClass (a ≫ b) (a' ≫ b') = tensorClass a a' ≫ tensorClass b b' := by
  obtain ⟨W₁, rfl⟩ := Quot.exists_rep a
  obtain ⟨W₂, rfl⟩ := Quot.exists_rep b
  obtain ⟨W₁', rfl⟩ := Quot.exists_rep a'
  obtain ⟨W₂', rfl⟩ := Quot.exists_rep b'
  obtain ⟨V, hV, hc⟩ := exists_isGluing (X := X₀) (Y := X₁) (Z := X₂) W₁ W₂
  obtain ⟨V', hV', hc'⟩ := exists_isGluing (X := X₀') (Y := X₁') (Z := X₂') W₁' W₂'
  exact (congrArg₂ tensorClass hc hc').trans
    (comp_eq_of_isGluing (X := sumObj X₀ X₀') (Y := sumObj X₁ X₁') (Z := sumObj X₂ X₂')
      (isGluing_cobordismSum hV hV')).symm

end SumObject

namespace EmptyBordism

local instance chartedSpaceEmpty {n : ℕ} : ChartedSpace (EuclideanSpace ℝ (Fin n)) PEmpty.{u + 1} :=
  ChartedSpace.empty _ _

def empty (n : ℕ) : ClosedOrientedManifold.{u} n where
  carrier := PEmpty
  chartedSpace := chartedSpaceEmpty
  isManifold := IsManifold.empty ∞
  orientation := ⟨fun x => x.elim, fun x => x.elim⟩

theorem isEmpty_empty (n : ℕ) : IsEmpty (empty.{u} n) := inferInstanceAs (IsEmpty PEmpty)

def emptyObj (n : ℕ) : SmoothCob.{u} n := ⟨empty n⟩

end EmptyBordism

namespace SumOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' P P' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P'] {m : ℕ}

theorem isPreservedBy_id (o : TangentOrientation I M m) : o.IsPreservedBy o id := by
  intro x b b' hb
  have : b' = b := Basis.eq_of_apply_eq fun i => by
    rw [hb i]
    exact congrArg (fun L => L (b i)) (mfderiv_id (I := I) (x := x))
  rw [this]
  rfl

theorem isPreservedBy_sumElim {o : TangentOrientation I M m} {o' : TangentOrientation I M' m}
    {q : TangentOrientation I P m} {f : M → P} {g : M' → P}
    (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g) (h : o.IsPreservedBy q f)
    (h' : o'.IsPreservedBy q g) : (sum o o').IsPreservedBy q (Sum.elim f g) := by
  have hm : ContMDiff I I ∞ (Sum.elim f g) := ContMDiff.sumElim hf hg
  rintro (y | y) b b' hb
  · refine h y b b' fun i => ?_
    have key := mfderiv_comp (I' := I) (I'' := I) y
      ((hm (Sum.inl y)).mdifferentiableAt (by simp))
      ((ContMDiff.inl (I := I) (n := ∞) (M' := M') y).mdifferentiableAt (by simp))
    have hcomp : Sum.elim f g ∘ Sum.inl = f := rfl
    rw [hcomp, mfderiv_sumInl (p := Sum.inl y)] at key
    exact (hb i).trans (congrArg (fun L => L (b i)) key).symm
  · refine h' y b b' fun i => ?_
    have key := mfderiv_comp (I' := I) (I'' := I) y
      ((hm (Sum.inr y)).mdifferentiableAt (by simp))
      ((ContMDiff.inr (I := I) (n := ∞) (M := M) y).mdifferentiableAt (by simp))
    have hcomp : Sum.elim f g ∘ Sum.inr = g := rfl
    rw [hcomp, mfderiv_sumInr] at key
    exact (hb i).trans (congrArg (fun L => L (b i)) key).symm

theorem isPreservedBy_inl_comp {o : TangentOrientation I M m} {p : TangentOrientation I P m}
    (p' : TangentOrientation I P' m) {f : M → P} (hf : ContMDiff I I ∞ f)
    (h : o.IsPreservedBy p f) : o.IsPreservedBy (sum p p') (Sum.inl ∘ f) := by
  intro x b b' hb
  refine h x b b' fun i => ?_
  have key := mfderiv_comp x ((ContMDiff.inl (I := I) (n := ∞) (M' := P') (f x)).mdifferentiableAt
    (by simp)) ((hf x).mdifferentiableAt (by simp))
  rw [mfderiv_sumInl (p := Sum.inl (f x))] at key
  exact (hb i).trans (congrArg (fun L => L (b i)) key)

theorem isPreservedBy_inr_comp {o : TangentOrientation I M m} (p : TangentOrientation I P m)
    {p' : TangentOrientation I P' m} {f : M → P'} (hf : ContMDiff I I ∞ f)
    (h : o.IsPreservedBy p' f) : o.IsPreservedBy (sum p p') (Sum.inr ∘ f) := by
  intro x b b' hb
  refine h x b b' fun i => ?_
  have key := mfderiv_comp x ((ContMDiff.inr (I := I) (n := ∞) (M := P) (f x)).mdifferentiableAt
    (by simp)) ((hf x).mdifferentiableAt (by simp))
  rw [mfderiv_sumInr] at key
  exact (hb i).trans (congrArg (fun L => L (b i)) key)

omit [IsManifold I ∞ M] in
theorem isPreservedBy_of_isEmpty [IsEmpty M] (o : TangentOrientation I M m)
    (q : TangentOrientation I P m) (f : M → P) : o.IsPreservedBy q f :=
  fun x => isEmptyElim x

theorem isPreservedBy_sumAssoc (o : TangentOrientation I M m) (o' : TangentOrientation I M' m)
    (q : TangentOrientation I P m) :
    (sum (sum o o') q).IsPreservedBy (sum o (sum o' q)) (Equiv.sumAssoc M M' P) := by
  have : ⇑(Equiv.sumAssoc M M' P) = Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))
      (Sum.inr ∘ Sum.inr) := by
    funext x; rcases x with (x | x) | x <;> rfl
  rw [this]
  exact isPreservedBy_sumElim (ContMDiff.sumElim ContMDiff.inl (ContMDiff.inr.comp ContMDiff.inl))
    (ContMDiff.inr.comp ContMDiff.inr)
    (isPreservedBy_sumElim ContMDiff.inl (ContMDiff.inr.comp ContMDiff.inl)
      (isPreservedBy_inl _ _) (isPreservedBy_inr_comp _ ContMDiff.inl (isPreservedBy_inl _ _)))
    (isPreservedBy_inr_comp _ ContMDiff.inr (isPreservedBy_inr _ _))

theorem isPreservedBy_sumAssoc_symm (o : TangentOrientation I M m)
    (o' : TangentOrientation I M' m) (q : TangentOrientation I P m) :
    (sum o (sum o' q)).IsPreservedBy (sum (sum o o') q) (Equiv.sumAssoc M M' P).symm := by
  have : ⇑(Equiv.sumAssoc M M' P).symm = Sum.elim (Sum.inl ∘ Sum.inl)
      (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) := by
    funext x; rcases x with x | x | x <;> rfl
  rw [this]
  exact isPreservedBy_sumElim (ContMDiff.inl.comp ContMDiff.inl)
    (ContMDiff.sumElim (ContMDiff.inl.comp ContMDiff.inr) ContMDiff.inr)
    (isPreservedBy_inl_comp _ ContMDiff.inl (isPreservedBy_inl _ _))
    (isPreservedBy_sumElim (ContMDiff.inl.comp ContMDiff.inr) ContMDiff.inr
      (isPreservedBy_inl_comp _ ContMDiff.inr (isPreservedBy_inr _ _)) (isPreservedBy_inr _ _))

theorem isPreservedBy_swap (o : TangentOrientation I M m) (o' : TangentOrientation I M' m) :
    (sum o o').IsPreservedBy (sum o' o) Sum.swap := by
  have : (Sum.swap : M ⊕ M' → M' ⊕ M) = Sum.elim Sum.inr Sum.inl := by
    funext x; rcases x with x | x <;> rfl
  rw [this]
  exact isPreservedBy_sumElim ContMDiff.inr ContMDiff.inl (isPreservedBy_inr _ _)
    (isPreservedBy_inl _ _)

end SumOrientation

end SmoothCob
