import Canon.Geometry.Manifold.EmbeddedSubmanifold.DiffeoType

open Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold.DiffeoTypeSanity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (N : Type*) [TopologicalSpace N] [ChartedSpace H N]

/-- The empty atlas on an empty type. -/
abbrev chartedSpaceOfIsEmpty (G X : Type*) [TopologicalSpace G] [TopologicalSpace X] [IsEmpty X] :
    ChartedSpace G X where
  atlas := ∅
  chartAt x := isEmptyElim x
  mem_chart_source x := isEmptyElim x
  chart_mem_atlas x := isEmptyElim x

/-- An empty type with the empty atlas is a `C^∞` manifold. -/
theorem isManifold_of_isEmpty {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] (J : ModelWithCorners ℝ F G) (X : Type*) [TopologicalSpace X]
    [IsEmpty X] : @IsManifold ℝ _ F _ _ G _ J ∞ X _ (chartedSpaceOfIsEmpty G X) :=
  @isManifold_of_contDiffOn ℝ _ F _ _ G _ J ∞ X _ (chartedSpaceOfIsEmpty G X)
    fun _ _ he _ => (notMem_empty _ he).elim

instance {G : Type*} [TopologicalSpace G] : ChartedSpace G Empty := chartedSpaceOfIsEmpty G Empty

instance {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    (J : ModelWithCorners ℝ F G) : IsManifold J ∞ Empty :=
  isManifold_of_isEmpty J Empty

/-- Any map out of an empty manifold is a smooth embedding. -/
theorem isSmoothEmbedding_of_isEmpty {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] (J : ModelWithCorners ℝ F G) {X : Type*} [TopologicalSpace X]
    [ChartedSpace G X] [IsEmpty X] (f : X → N) : IsSmoothEmbedding J I ∞ f :=
  ⟨⟨ULift ℝ, inferInstance, inferInstance, fun x => isEmptyElim x⟩,
    (IsOpenEmbedding.of_isEmpty f).isEmbedding⟩

/-- Degenerate case `M = ∅`: `ψ_d^∅(N)` is the single point `∅` (the empty submanifold is in
`ψ_d(N)` and is the only image of the empty manifold). -/
theorem diffeoTypeSubmanifolds_empty (d : ℕ) :
    ∃ W, diffeoTypeSubmanifolds I d Empty N = {W} ∧ (W : Set N) = ∅ := by
  let _ := chartedSpaceOfIsEmpty (EuclideanSpace ℝ (Fin d)) (∅ : Set N)
  have hW : (∅ : Set N) ∈ embeddedSubmanifolds I N d :=
    ⟨isClosed_empty, Set.empty_disjoint _, inferInstance, isManifold_of_isEmpty _ _,
      isSmoothEmbedding_of_isEmpty I N _ _⟩
  refine ⟨⟨∅, hW⟩, Set.ext fun V => ⟨?_, ?_⟩, rfl⟩
  · rintro ⟨e, -, he⟩
    exact Subtype.ext ((range_eq_empty e).symm.trans he).symm
  · rintro rfl
    exact ⟨Empty.elim, isSmoothEmbedding_of_isEmpty I N _ _, range_eq_empty _⟩

/-- `ψ_0^{pt}(N)`: a submanifold diffeomorphic to a point has at most one point (a two-point
`0`-submanifold is in `ψ_0(N)` but not in `ψ_0^{pt}(N)`). -/
theorem diffeoTypeSubmanifolds_point_subsingleton
    (W : embeddedSubmanifolds I N 0)
    (hW : W ∈ diffeoTypeSubmanifolds I 0 (EuclideanSpace ℝ (Fin 0)) N) :
    (W : Set N).Subsingleton := by
  obtain ⟨e, -, he⟩ := hW
  rw [← he]
  exact subsingleton_range e

/-- Agreement: on a boundaryless model vector space `E` (e.g. `ℝ^p`), the identity is a point
of `Emb(E, E)`. -/
theorem exists_interiorEmbedding_id_self :
    ∃ e : InteriorEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) E E, e.toFun = id := by
  have hb : 𝓘(ℝ, E).boundary E = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  exact ⟨⟨id, .id, hb ▸ Set.disjoint_empty _⟩, rfl⟩

instance : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩

instance : Fact ((-1 : ℝ) ≤ 1) := ⟨by norm_num⟩

/-- Non-instance: the identity of `D¹ = [-1, 1]` is a smooth embedding but not a point of
`Emb(D¹, D¹)`, since its image meets `∂D¹ = {-1, 1}`. -/
theorem not_exists_interiorEmbedding_id_Icc :
    IsSmoothEmbedding (𝓡∂ 1) (𝓡∂ 1) ∞ (id : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1) ∧
      ¬ ∃ e : InteriorEmbedding (𝓡∂ 1) (𝓡∂ 1) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1), e.toFun = id := by
  refine ⟨.id, ?_⟩
  rintro ⟨e, he⟩
  have hb : (⊥ : Icc (-1 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (-1 : ℝ) 1) := by
    rw [boundary_Icc]; exact Or.inl rfl
  have h := e.disjoint_boundary
  rw [he] at h
  exact disjoint_left.1 h (mem_range_self ⊥) hb

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) (M : Type*) [TopologicalSpace M] [ChartedSpace G M]

/-- Characterisation: for every `m ∈ M`, evaluation `Emb(M, N) → N`, `e ↦ e m`, is continuous
for the plot topology. -/
theorem continuous_eval_interiorEmbedding (m : M) :
    Continuous fun e : InteriorEmbedding I J M N => e.toFun m := by
  refine continuous_iSup_dom.2 fun P => continuous_coinduced_dom.2 ?_
  exact continuous_snd.comp
    (P.isPlot.isEmbedding.continuous.comp (continuous_id.prodMk continuous_const))

/-- Degenerate case `M = ∅`: `Emb(∅, N)` has exactly one point, the empty embedding. -/
theorem nonempty_unique_interiorEmbedding_empty :
    Nonempty (Unique (InteriorEmbedding I J Empty N)) := by
  let e : InteriorEmbedding I J Empty N :=
    ⟨Empty.elim, isSmoothEmbedding_of_isEmpty I N J _, by
      rw [range_eq_empty]; exact Set.empty_disjoint _⟩
  refine ⟨⟨⟨e⟩, fun ⟨f, _, _⟩ => ?_⟩⟩
  obtain rfl : f = Empty.elim := funext fun x => x.elim
  rfl

end Manifold.DiffeoTypeSanity

namespace Manifold.DiffeoTypeSanity

namespace AxisPrep

/-- The line `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, the parameter manifold of the plot. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The axis translated to height `t`: `x ↦ (x, t)`. -/
def shiftedAxisIncl (t : ℝ) (x : ℝ) : ℝ × ℝ := (x, t)

/-- The vertical translation `(x, s) ↦ (x, s + c)` of `ℝ²`, as a chart with source and target
the whole plane. -/
def transChart (c : ℝ) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun q := (q.1, q.2 + c)
  invFun q := (q.1, q.2 - c)
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' q _ := Prod.ext rfl (add_sub_cancel_right q.2 c)
  right_inv' q _ := Prod.ext rfl (sub_add_cancel q.2 c)
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
  continuousOn_invFun := (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn

/-- The translation chart is `C^∞` with `C^∞` inverse, so it belongs to the maximal `C^∞` atlas
of the plane. -/
theorem transChart_mem_maximalAtlas (c : ℝ) :
    transChart c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ) := by
  refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid (G := contDiffGroupoid ∞ 𝓘(ℝ, ℝ × ℝ))
    (mem_groupoid_of_pregroupoid.2 ⟨?_, ?_⟩)
  · exact ((contDiff_fst.prodMk (contDiff_snd.add (contDiff_const (c := c)))).contDiffOn).congr
      fun q _ => rfl
  · exact ((contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const (c := c)))).contDiffOn).congr
      fun q _ => rfl

/-- `((t, x), s) ↦ (t, (x, s + t₀))`: the linear isomorphism `(ℝ¹ × ℝ) × ℝ ≃ ℝ¹ × ℝ²` carrying
the slice `s = 0` onto the image of the adjoint map `(t, x) ↦ (t, (x, t₀))`. -/
def axisFamilyEquiv : ((Line × ℝ) × ℝ) ≃L[ℝ] Line × (ℝ × ℝ) :=
  (ContinuousLinearEquiv.prodAssoc ℝ Line ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ Line).skewProd (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
      ((0 : Line →L[ℝ] ℝ).prod (PiLp.proj 2 (fun _ : Fin 1 => ℝ) (0 : Fin 1))))

/-- The translated axis `x ↦ (x, t)` as a point of `Emb(ℝ, ℝ²)`: an immersion in the identity
chart of `ℝ` and the translation chart `(x, s) ↦ (x, s - t)` of `ℝ²`, retracted by the first
projection; `∂ℝ² = ∅`.
Catalogue: qt-def-space-of-embeddings-2. -/
def shiftedAxisEmbedding (t : ℝ) : InteriorEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) where
  toFun := shiftedAxisIncl t
  isSmoothEmbedding :=
    ⟨(show IsImmersionOfComplement ℝ 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (shiftedAxisIncl t) from fun x =>
      IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
        (chartAt ℝ x) (transChart (-t)) (mem_chart_source _ _) (mem_univ _)
        (IsManifold.chart_mem_maximalAtlas x) (transChart_mem_maximalAtlas (-t))
        (fun _ _ => mem_univ _) fun y _ => by
          show (y, t + -t) = (y, (0 : ℝ))
          exact Prod.ext rfl (add_neg_cancel t)).isImmersion,
      Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
        (continuous_id.prodMk continuous_const)⟩
  disjoint_boundary := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact Set.disjoint_empty _

end AxisPrep

/-- The `x`-axis inclusion `ℝ → ℝ²`, `x ↦ (x, 0)`, as a point of `Emb(ℝ, ℝ²)`: a smooth
embedding of the line into the plane, whose image misses `∂ℝ² = ∅` (Definition B.2 with
`M = ℝ`, `N = ℝ²`).
Catalogue: qt-def-space-of-embeddings-2. -/
def axisEmbedding_prepWitness : InteriorEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) :=
  AxisPrep.shiftedAxisEmbedding 0

theorem axisEmbedding_prepWitness_toFun (x : ℝ) :
    axisEmbedding_prepWitness.toFun x = (x, 0) := rfl

/-- The axis embedding is not onto the plane — `(0, 1)` is not on the `x`-axis.
Catalogue: qt-def-space-of-embeddings-2. -/
theorem not_mem_range_axisEmbedding_prepWitness :
    ((0 : ℝ), (1 : ℝ)) ∉ range axisEmbedding_prepWitness.toFun := by
  rintro ⟨x, hx⟩
  exact zero_ne_one (congrArg Prod.snd hx : (0 : ℝ) = 1)

namespace AxisPrep

/-- The family `t ↦ (x ↦ (x, t))`, `t ∈ ℝ¹`, as a map `ℝ¹ → Emb(ℝ, ℝ²)`. -/
def axisFamily (t : Line) : InteriorEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) :=
  shiftedAxisEmbedding (t 0)

/-- The adjoint map `(t, x) ↦ (t, (x, t₀))` of the family is an immersion `ℝ¹ × ℝ → ℝ¹ × ℝ²`
with complement `ℝ`, in the identity charts. -/
theorem isImmersionOfComplement_axisFamilyAdjoint :
    IsImmersionOfComplement ℝ ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (fun q : Line × ℝ => (q.1, (axisFamily q.1).toFun q.2)) := fun q =>
  IsImmersionAtOfComplement.mk_of_charts axisFamilyEquiv (chartAt _ q)
    (chartAt _ (q.1, (axisFamily q.1).toFun q.2)) (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas q) (IsManifold.chart_mem_maximalAtlas _)
    (fun _ _ => ⟨trivial, trivial⟩) fun y _ => by
      show (y.1, (y.2, y.1 0)) = (y.1, (y.2 + 0, 0 + y.1 0))
      exact Prod.ext rfl (Prod.ext (add_zero y.2).symm (zero_add _).symm)

/-- The adjoint map is a topological embedding: `(t, (x, s)) ↦ (t, x)` retracts it. -/
theorem isEmbedding_axisFamilyAdjoint :
    IsEmbedding (fun q : Line × ℝ => (q.1, (axisFamily q.1).toFun q.2)) :=
  Function.LeftInverse.isEmbedding (f := fun q : Line × (ℝ × ℝ) => (q.1, q.2.1)) (fun _ => rfl)
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    (by
      show Continuous fun q : Line × ℝ => (q.1, (q.2, q.1 0))
      fun_prop)

/-- Definition B.2 for the family: `(t, x) ↦ (t, (x, t₀))` is a smooth embedding
`ℝ¹ × ℝ → ℝ¹ × ℝ²` over `ℝ¹`. -/
theorem isEmbeddingPlot_axisFamily :
    IsEmbeddingPlot 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) (k := 1) axisFamily :=
  ⟨isImmersionOfComplement_axisFamilyAdjoint.isImmersion, isEmbedding_axisFamilyAdjoint⟩

end AxisPrep

/-- The one-parameter family of translated axis inclusions `t ↦ (x ↦ (x, t))`, `t ∈ ℝ¹`: a plot
of `Emb(ℝ, ℝ²)` with parameter manifold `U = ℝ¹` (`k = 1`), its adjoint `(t, x) ↦ (t, (x, t))`
a smooth embedding `ℝ¹ × ℝ → ℝ¹ × ℝ²` over `ℝ¹` (Definition B.2 with `M = ℝ`, `N = ℝ²`).
Catalogue: qt-def-space-of-embeddings-2. -/
def axisFamilyPlot_prepWitness : EmbeddingPlot 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) where
  dim := 1
  Dom := AxisPrep.Line
  toFun := AxisPrep.axisFamily
  isPlot := AxisPrep.isEmbeddingPlot_axisFamily

/-- The plot is not constant — parameters of different heights give different
embeddings.
Catalogue: qt-def-space-of-embeddings-2. -/
theorem axisFamilyPlot_prepWitness_toFun_ne {t t' : AxisPrep.Line} (h : t 0 ≠ t' 0) :
    axisFamilyPlot_prepWitness.toFun t ≠ axisFamilyPlot_prepWitness.toFun t' := fun he =>
  h (congrArg (fun e : InteriorEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) => (e.toFun 0).2) he)

end Manifold.DiffeoTypeSanity

namespace Manifold.DiffeoTypeSanity

/-- `ψ_0^{pt}(ℝ⁰ ⊔ ℝ⁰)`: every member has at most one point — the whole two-point space lies in
`ψ_0(ℝ⁰ ⊔ ℝ⁰)` but is not the image of a point. -/
theorem diffeoTypeSubmanifolds_point_sumPoint_subsingleton :
    ∀ W ∈ diffeoTypeSubmanifolds (𝓡 0) 0 (EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)), W.1.Subsingleton :=
  fun W hW => diffeoTypeSubmanifolds_point_subsingleton _ _ W hW

/-- The identity of `[0, 1]` is not a point of `Emb([0, 1], [0, 1])`: it hits `∂[0, 1]`. -/
theorem not_exists_interiorEmbedding_id_unitIcc :
    ¬ ∃ e : InteriorEmbedding (𝓡∂ 1) (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1),
      e.toFun = id := by
  rintro ⟨e, he⟩
  have hb : (⊥ : Set.Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]; exact Or.inl rfl
  have h := e.disjoint_boundary
  rw [he] at h
  exact disjoint_left.1 h (mem_range_self ⊥) hb

/-- Evaluation at the point of `ℝ⁰`, `Emb(ℝ⁰, ℝ⁰ ⊔ ℝ⁰) → ℝ⁰ ⊔ ℝ⁰`, is continuous for the plot
topology. -/
theorem continuous_eval_interiorEmbedding_point_sumPoint :
    Continuous fun e : InteriorEmbedding (𝓡 0) (𝓡 0) (EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) => e.toFun 0 :=
  continuous_eval_interiorEmbedding _ _ _ _ 0

end Manifold.DiffeoTypeSanity

namespace Manifold.DiffeoTypeSanity

namespace DiscPrep

/-- The plane `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed unit disc `D² = closedBall 0 1 ⊆ ℝ²`, boundary circle included. -/
abbrev Disc : Type := Metric.closedBall (0 : Plane) 1

/-- The radial retraction `x ↦ x / max 1 ‖x‖` of `ℝ²` onto `D²`. -/
def discRetract (x : Plane) : Disc :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have h : 0 < max 1 ‖x‖ := lt_max_of_lt_left one_pos
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg h.le]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) h.le⟩

/-- The radial retraction is continuous. -/
theorem continuous_discRetract : Continuous discRetract :=
  Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_max_of_lt_left one_pos).ne').smul continuous_id) _

/-- The radial retraction fixes `D²`. -/
theorem discRetract_of_norm_le {x : Plane} (hx : ‖x‖ ≤ 1) : (discRetract x : Plane) = x := by
  simp [discRetract, max_eq_left hx]

/-- The inclusion `D² → ℝ²`, source `univ`, target `D²`, inverse the radial retraction. -/
def discPartialEquiv : PartialEquiv Disc Plane where
  toFun := Subtype.val
  invFun := discRetract
  source := univ
  target := Metric.closedBall 0 1
  map_source' x _ := x.2
  map_target' _ _ := mem_univ _
  left_inv' x _ := Subtype.ext (discRetract_of_norm_le (mem_closedBall_zero_iff.1 x.2))
  right_inv' _ hx := discRetract_of_norm_le (mem_closedBall_zero_iff.1 hx)

/-- `D²` as its own model space: the model with corners `D² ↪ ℝ²`, whose range `D²` is convex
with nonempty interior. -/
def discModel : ModelWithCorners ℝ Plane Disc :=
  ModelWithCorners.ofConvexRange discPartialEquiv rfl (convex_closedBall 0 1)
    continuous_subtype_val continuous_discRetract
    ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 one_pos)⟩

/-- Every model with corners `I : H → E` is a `C^∞` immersion into `E` (Mathlib's
`ModelWithCorners.isImmersionAtOfComplement`, stated there for finite `n`; helper). -/
theorem isImmersion_model {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) : IsImmersion I 𝓘(ℝ, E) ∞ I :=
  IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun _ =>
    IsImmersionAtOfComplement.mk_of_continuousAt I.continuousAt
      (.prodUnique _ _ _) (.refl _) (.refl _) (by simp) (by simp)
      (IsManifold.subset_maximalAtlas (by simp)) (IsManifold.subset_maximalAtlas (by simp))
      (by simp [Function.comp_def])

end DiscPrep

open DiscPrep

/-- The inclusion `D² → ℝ²` of the closed unit disc as a point of `Emb(D², ℝ²)`: a `C^∞`
immersion (in the model charts it is the model `D² ↪ ℝ²` itself) and a topological embedding,
whose image misses `∂ℝ² = ∅` (Definition B.2 with `M = D²`, `N = ℝ²`).
Catalogue: qt-def-space-of-embeddings-2. -/
def discEmbedding_prepWitness : InteriorEmbedding 𝓘(ℝ, Plane) discModel Disc Plane where
  toFun := Subtype.val
  isSmoothEmbedding := ⟨isImmersion_model discModel, IsEmbedding.subtypeVal⟩
  disjoint_boundary := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact disjoint_empty _

/-- The image of the disc embedding is the whole closed unit disc, circle included.
Catalogue: qt-def-space-of-embeddings-2. -/
theorem range_discEmbedding_prepWitness :
    range discEmbedding_prepWitness.toFun = Metric.closedBall 0 1 :=
  Subtype.range_coe

/-- The boundary of the source `D²` is the unit circle, so the source is closed, not an
open ball. -/
theorem boundary_discModel : discModel.boundary Disc = {x : Disc | ‖(x : Plane)‖ = 1} := by
  have hr : range discModel = Metric.closedBall (0 : Plane) 1 := Subtype.range_coe
  ext x
  simp only [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint, mem_ofPred_eq,
    extChartAt_self_apply, hr, frontier_closedBall (0 : Plane) one_ne_zero,
    mem_sphere_zero_iff_norm]
  rfl

/-- The point `(1, 0)` of `D²` lies on the boundary `∂D²`, which is therefore nonempty. -/
theorem single_mem_boundary_discModel :
    (⟨EuclideanSpace.single 0 1, by simp⟩ : Disc) ∈ discModel.boundary Disc := by
  rw [boundary_discModel]
  simp

end Manifold.DiffeoTypeSanity

