import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Defs
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Order.CompletePartialOrder

noncomputable section
open Set Topology Manifold ClosedOrientedManifold
open scoped Manifold ContDiff
universe u
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "ℍ" n:max => ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)
namespace BordismConstruction
variable (n : ℕ)

section empty_gen

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H G : Type*} [TopologicalSpace H]
  [TopologicalSpace G] {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H M'] {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {k : ℕ∞ω}

theorem empty_lift_inl_mem [IsManifold I k M] [IsManifold I k M'] [Nonempty H]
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

theorem empty_immersion_inl [IsManifold I k M] [IsManifold I k M'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {ι : Y → M} (h : IsImmersionOfComplement F J I k ι) :
    IsImmersionOfComplement F J I k (Sum.inl (β := M') ∘ ι) := by
  intro x
  have hx := h x
  have : Nonempty H := ⟨chartAt H (ι x) (ι x)⟩
  refine IsImmersionAtOfComplement.mk_of_charts hx.equiv hx.domChart
    (hx.codChart.lift_openEmbedding (X' := M ⊕ M') IsOpenEmbedding.inl) hx.mem_domChart_source
    ⟨ι x, hx.mem_codChart_source, rfl⟩ hx.domChart_mem_maximalAtlas
    (empty_lift_inl_mem hx.codChart_mem_maximalAtlas) ?_ ?_
  · intro z hz
    exact ⟨ι z, hx.source_subset_preimage_source hz, rfl⟩
  · intro z hz
    have := hx.writtenInCharts hz
    simp only [Function.comp_apply] at this ⊢
    rw [← this, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe,
      Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.lift_openEmbedding_apply]

theorem empty_embedding_inl [IsManifold I k M] [IsManifold I k M'] {ι : Y → M}
    (h : IsSmoothEmbedding J I k ι) : IsSmoothEmbedding J I k (Sum.inl (β := M') ∘ ι) := by
  obtain ⟨⟨F, _, _, hF⟩, he⟩ := h
  exact ⟨⟨F, _, _, empty_immersion_inl hF⟩, IsEmbedding.inl.comp he⟩

theorem empty_lift_inr_mem [IsManifold I k M] [IsManifold I k M'] [Nonempty H]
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

theorem empty_immersion_inr [IsManifold I k M] [IsManifold I k M'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {ι : Y → M'} (h : IsImmersionOfComplement F J I k ι) :
    IsImmersionOfComplement F J I k (Sum.inr (α := M) ∘ ι) := by
  intro x
  have hx := h x
  have : Nonempty H := ⟨chartAt H (ι x) (ι x)⟩
  refine IsImmersionAtOfComplement.mk_of_charts hx.equiv hx.domChart
    (hx.codChart.lift_openEmbedding (X' := M ⊕ M') IsOpenEmbedding.inr) hx.mem_domChart_source
    ⟨ι x, hx.mem_codChart_source, rfl⟩ hx.domChart_mem_maximalAtlas
    (empty_lift_inr_mem hx.codChart_mem_maximalAtlas) ?_ ?_
  · intro z hz
    exact ⟨ι z, hx.source_subset_preimage_source hz, rfl⟩
  · intro z hz
    have := hx.writtenInCharts hz
    simp only [Function.comp_apply] at this ⊢
    rw [← this, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe,
      Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.lift_openEmbedding_apply]

theorem empty_embedding_inr [IsManifold I k M] [IsManifold I k M'] {ι : Y → M'}
    (h : IsSmoothEmbedding J I k ι) : IsSmoothEmbedding J I k (Sum.inr (α := M) ∘ ι) := by
  obtain ⟨⟨F, _, _, hF⟩, he⟩ := h
  exact ⟨⟨F, _, _, empty_immersion_inr hF⟩, IsEmbedding.inr.comp he⟩

end empty_gen

section empty_or

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M] [IsManifold I 1 M'] {m : ℕ}

/-- the orientation of a disjoint union, given on each summand -/
def empty_sumOr (o : TangentOrientation I M m) (o' : TangentOrientation I M' m) :
    TangentOrientation I (M ⊕ M') m where
  toFun z := Sum.rec (motive := fun z => Orientation ℝ (TangentSpace I z) (Fin m)) o.toFun
    o'.toFun z
  exists_frame z₀ := by
    cases z₀ with
    | inl a =>
      obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame a
      refine ⟨Sum.inl '' U, IsOpenEmbedding.inl.isOpenMap.image_mem_nhds hU,
        fun i => Sum.elim (fun w => tangentMap I I Sum.inl (v i w))
          (fun w => ⟨Sum.inr w, (0 : E)⟩), fun i => ?_, s, ?_⟩
      · rw [IsEmbedding.inl.isInducing.continuousOn_image_iff]
        exact ((ContMDiff.inl (n := 1)).continuous_tangentMap le_rfl).comp_continuousOn (hv i)
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨b, hb, hbo⟩ := h w hw
        refine ⟨b, fun i => ⟨?_, ?_⟩, hbo⟩
        · simp [tangentMap, (hb i).1]
        · simp only [Sum.elim_inl, tangentMap]
          rw [(hb i).1, mfderiv_sumInl]
          exacts [(hb i).2, Sum.inl w]
    | inr a =>
      obtain ⟨U, hU, v, hv, s, h⟩ := o'.exists_frame a
      refine ⟨Sum.inr '' U, IsOpenEmbedding.inr.isOpenMap.image_mem_nhds hU,
        fun i => Sum.elim (fun w => ⟨Sum.inl w, (0 : E)⟩)
          (fun w => tangentMap I I Sum.inr (v i w)), fun i => ?_, s, ?_⟩
      · rw [IsEmbedding.inr.isInducing.continuousOn_image_iff]
        exact ((ContMDiff.inr (n := 1)).continuous_tangentMap le_rfl).comp_continuousOn (hv i)
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨b, hb, hbo⟩ := h w hw
        refine ⟨b, fun i => ⟨?_, ?_⟩, hbo⟩
        · simp [tangentMap, (hb i).1]
        · simp only [Sum.elim_inr, tangentMap]
          rw [(hb i).1, mfderiv_sumInr]
          exact (hb i).2

omit [IsManifold I 1 M] [IsManifold I 1 M'] in
theorem empty_inj_inl (x : M) :
    Function.Injective (mfderiv I I (Sum.inl (β := M')) x) := by
  rw [mfderiv_sumInl]
  exacts [fun a b h => h, Sum.inl x]

omit [IsManifold I 1 M] [IsManifold I 1 M'] in
theorem empty_inj_inr (x : M') :
    Function.Injective (mfderiv I I (Sum.inr (α := M)) x) := by
  rw [mfderiv_sumInr]
  exact fun a b h => h

theorem empty_pres_inl (o : TangentOrientation I M m) (o' : TangentOrientation I M' m) :
    o.IsPreservedBy (empty_sumOr o o') Sum.inl := by
  intro x b b' hb
  have : b' = b := Module.Basis.eq_of_apply_eq fun i => by
    rw [hb i, mfderiv_sumInl]; exacts [rfl, Sum.inl x]
  rw [this]
  rfl

theorem empty_pres_inr (o : TangentOrientation I M m) (o' : TangentOrientation I M' m) :
    o'.IsPreservedBy (empty_sumOr o o') Sum.inr := by
  intro x b b' hb
  have : b' = b := Module.Basis.eq_of_apply_eq fun i => by rw [hb i, mfderiv_sumInr]; rfl
  rw [this]
  rfl

end empty_or

section empty_cob

variable {n : ℕ}

theorem empty_bdry_inl {W W' Y : Type u} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] [TopologicalSpace W'] [ChartedSpace (ℍ n) W'] [IsManifold (𝓑 n) ∞ W']
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (o : TangentOrientation (𝓑 n) W (n + 1)) (o' : TangentOrientation (𝓑 n) W' (n + 1))
    {ι : Y → W} (hι : ContMDiff (𝓡 n) (𝓑 n) ∞ ι)
    {σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    (h : o.IsBoundaryOrientation ι σ) :
    (empty_sumOr o o').IsBoundaryOrientation (Sum.inl ∘ ι) σ := by
  intro y c e hc hn
  have hd : mfderiv (𝓡 n) (𝓑 n) (Sum.inl (β := W') ∘ ι) y = mfderiv (𝓡 n) (𝓑 n) ι y := by
    rw [mfderiv_comp y ((ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp))
      (hι.mdifferentiableAt (by simp)), mfderiv_sumInl]
    exacts [rfl, Sum.inl (ι y)]
  exact h y c e (fun i => by have := hc i; rw [hd] at this; exact this) hn

theorem empty_bdry_inr {W W' Y : Type u} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] [TopologicalSpace W'] [ChartedSpace (ℍ n) W'] [IsManifold (𝓑 n) ∞ W']
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (o : TangentOrientation (𝓑 n) W (n + 1)) (o' : TangentOrientation (𝓑 n) W' (n + 1))
    {ι : Y → W'} (hι : ContMDiff (𝓡 n) (𝓑 n) ∞ ι)
    {σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    (h : o'.IsBoundaryOrientation ι σ) :
    (empty_sumOr o o').IsBoundaryOrientation (Sum.inr ∘ ι) σ := by
  intro y c e hc hn
  have hd : mfderiv (𝓡 n) (𝓑 n) (Sum.inr (α := W) ∘ ι) y = mfderiv (𝓡 n) (𝓑 n) ι y := by
    rw [mfderiv_comp y ((ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp))
      (hι.mdifferentiableAt (by simp)), mfderiv_sumInr]
    rfl
  exact h y c e (fun i => by have := hc i; rw [hd] at this; exact this) hn

variable {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}

/-- the disjoint union of two cobordisms along an empty middle end -/
def empty_sum [IsEmpty Y₁] (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) : Cobordism Y₀ Y₂ where
  W := W₁.W ⊕ W₂.W
  orientation := empty_sumOr W₁.orientation W₂.orientation
  inclIn := Sum.inl ∘ W₁.inclIn
  inclOut := Sum.inr ∘ W₂.inclOut
  isSmoothEmbedding_inclIn := empty_embedding_inl W₁.isSmoothEmbedding_inclIn
  isSmoothEmbedding_inclOut := empty_embedding_inr W₂.isSmoothEmbedding_inclOut
  disjoint_range := by
    rw [range_comp, range_comp]
    exact isCompl_range_inl_range_inr.disjoint.mono (image_subset_range _ _)
      (image_subset_range _ _)
  range_union := by
    rw [ModelWithCorners.boundary_disjointUnion, ← W₁.range_union, ← W₂.range_union,
      range_eq_empty W₁.inclOut, range_eq_empty W₂.inclIn, union_empty, empty_union,
      range_comp, range_comp]
  isBoundaryOrientation_in := empty_bdry_inl _ _ W₁.isSmoothEmbedding_inclIn.contMDiff
    W₁.isBoundaryOrientation_in
  isBoundaryOrientation_out := empty_bdry_inr _ _ W₂.isSmoothEmbedding_inclOut.contMDiff
    W₂.isBoundaryOrientation_out

theorem empty_glue : IsEmpty Y₁ → ∀ (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂),
    ∃ W : Cobordism Y₀ Y₂, W.W = (W₁.W ⊕ W₂.W) ∧ W₁.IsGluing W₂ W := by
  intro _ W₁ W₂
  refine ⟨empty_sum W₁ W₂, rfl, Sum.inl, Sum.inr, ContMDiff.inl, IsClosedEmbedding.inl,
    fun x => ?_, ContMDiff.inr, IsClosedEmbedding.inr, fun x => ?_,
    empty_pres_inl _ _, empty_pres_inr _ _, range_inl_union_range_inr, ?_,
    funext fun y => isEmptyElim y, rfl, rfl⟩
  · exact empty_inj_inl x
  · exact empty_inj_inr x
  · exact isCompl_range_inl_range_inr.disjoint.inter_eq.trans (range_eq_empty _).symm

theorem empty_pres_id {W : Type u} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] (o : TangentOrientation (𝓑 n) W (n + 1)) : o.IsPreservedBy o id := by
  intro x b b' hb
  have : b' = b := Module.Basis.eq_of_apply_eq fun i => by rw [hb i, mfderiv_id]; rfl
  rw [this]
  rfl

theorem empty_inj_id {W : Type u} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] (x : W) : Function.Injective (mfderiv (𝓑 n) (𝓑 n) (@id W) x) := by
  rw [mfderiv_id]
  exact fun a b h => h

/-- the discrete topology on the empty type -/
@[instance_reducible]
def empty_top : TopologicalSpace PEmpty.{u + 1} := ⊥

attribute [local instance] empty_top in
/-- the empty chart structure -/
@[instance_reducible]
def empty_cs : ChartedSpace (ℍ n) PEmpty.{u + 1} := ChartedSpace.empty _ _

attribute [local instance] empty_top empty_cs in
theorem empty_mf : IsManifold (𝓑 n) ∞ PEmpty.{u + 1} := IsManifold.empty _

attribute [local instance] empty_top in
theorem empty_t2 : T2Space PEmpty.{u + 1} := ⟨fun x => x.elim⟩

attribute [local instance] empty_top empty_cs empty_mf in
/-- the empty cobordism from an empty object to itself -/
def empty_empty (Y : ClosedOrientedManifold.{u} n) [IsEmpty Y] : Cobordism Y Y where
  W := PEmpty.{u + 1}
  topologicalSpace := empty_top
  chartedSpace := empty_cs
  isManifold := empty_mf
  compactSpace := Finite.compactSpace
  t2Space := empty_t2
  orientation := ⟨fun x => x.elim, fun x => x.elim⟩
  inclIn y := isEmptyElim y
  inclOut y := isEmptyElim y
  isSmoothEmbedding_inclIn :=
    ⟨⟨PUnit, inferInstance, inferInstance, fun y => isEmptyElim y⟩, .of_subsingleton _⟩
  isSmoothEmbedding_inclOut :=
    ⟨⟨PUnit, inferInstance, inferInstance, fun y => isEmptyElim y⟩, .of_subsingleton _⟩
  disjoint_range := by simp [range_eq_empty]
  range_union := by simp [Set.eq_empty_of_isEmpty]
  isBoundaryOrientation_in y := isEmptyElim y
  isBoundaryOrientation_out y := isEmptyElim y

theorem empty_units {Y : ClosedOrientedManifold.{u} n} : IsEmpty Y → ∃ U : Cobordism Y Y,
    IsEmpty U.W ∧ (∀ Y' (W : Cobordism Y Y'), U.IsGluing W W) ∧
      ∀ Y' (W : Cobordism Y' Y), W.IsGluing U W := by
  intro _
  have : IsEmpty (empty_empty Y).W := inferInstanceAs (IsEmpty PEmpty)
  refine ⟨empty_empty Y, this, fun Y' W => ?_, fun Y' W => ?_⟩
  · refine ⟨fun x => x.elim, id, fun x => x.elim, ⟨.of_subsingleton _, ?_⟩, fun x => x.elim,
      contMDiff_id, .id, empty_inj_id, fun x => x.elim, empty_pres_id _, ?_, ?_,
      funext fun y => isEmptyElim y, funext fun y => isEmptyElim y, rfl⟩
    · rw [range_eq_empty]; exact isClosed_empty
    · rw [range_id, union_univ]
    · ext z; simp
  · refine ⟨id, fun x => x.elim, contMDiff_id, .id, empty_inj_id, fun x => x.elim,
      ⟨.of_subsingleton _, ?_⟩, fun x => x.elim, empty_pres_id _, fun x => x.elim, ?_, ?_,
      funext fun y => isEmptyElim y, rfl, funext fun y => isEmptyElim y⟩
    · rw [range_eq_empty]; exact isClosed_empty
    · rw [range_id, univ_union]
    · ext z; simp

end empty_cob

end BordismConstruction
