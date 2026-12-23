import Canon.Geometry.Manifold.Bordism.Corners.Colored
import Canon.Lemmas.ComplementaryLemmas.UnitCube.Cells
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Manifold.Instances.Icc

open Set Function Manifold ChartedSpace Filter Topology Bundle
open scoped ContDiff

noncomputable section

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "𝓒" j:max => ModelWithCorners.pi fun _ : Fin j => 𝓡∂ 1
local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

namespace ColoredSanity

theorem cornerIndex_le {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] (x : X) : cornerIndex (m := m) x ≤ m := by
  unfold cornerIndex OpenPartialHomeomorph.cornerIndex
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem bddAbove_cornerIndex {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] : BddAbove (range fun x : X => cornerIndex (m := m) x) :=
  ⟨m, by rintro _ ⟨x, rfl⟩; exact cornerIndex_le x⟩

theorem mem_depthStratum_zero {m : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanQuadrant m) Y] (h : depth (m := m) Y ≤ 0) (y : Y) :
    y ∈ depthStratum (m := m) Y 0 :=
  Nat.le_zero.1 ((le_ciSup bddAbove_cornerIndex y).trans h)

/-- The half-line as the half-space `{x₀ ≥ 0}` and as the quadrant `ℝ^1_+`. -/
def halfSpaceEquivQuadrant : EuclideanHalfSpace 1 ≃ₜ EuclideanQuadrant 1 where
  toFun x := ⟨x.1, fun i => by rw [Subsingleton.elim i 0]; exact x.2⟩
  invFun x := ⟨x.1, x.2 0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

instance : ChartedSpace (EuclideanQuadrant 1) (EuclideanHalfSpace 1) :=
  halfSpaceEquivQuadrant.isOpenEmbedding.singletonChartedSpace

/-- `[0,1]` on `ℝ^1_+`: Mathlib's two charts, followed by the identification. -/
instance : ChartedSpace (EuclideanQuadrant 1) (Icc (0 : ℝ) 1) :=
  ChartedSpace.comp _ (EuclideanHalfSpace 1) _

theorem cornerIndex_Icc (z : Icc (0 : ℝ) 1) :
    cornerIndex (m := 1) z = if (z : ℝ) = 0 ∨ (z : ℝ) = 1 then 1 else 0 := by
  have h : ∀ i, (chartAt (EuclideanQuadrant 1) z z).1 i =
      if (z : ℝ) < 1 then (z : ℝ) - 0 else 1 - z := fun i => by
    show ((chartAt (EuclideanHalfSpace 1) z) z).1 i = _
    rw [Icc_chartedSpaceChartAt]; split_ifs <;> rfl
  have h0 := z.2.1
  have h1 := z.2.2
  simp only [cornerIndex, OpenPartialHomeomorph.cornerIndex, h, Finset.univ_unique,
    Finset.filter_singleton]
  by_cases hz : (z : ℝ) < 1
  · by_cases hz0 : (z : ℝ) = 0 <;> simp [hz, hz0, hz.ne]
  · have : (z : ℝ) = 1 := le_antisymm h1 (not_lt.1 hz)
    simp [this]

theorem zero_coord {m : ℕ} (i : Fin m) : (0 : EuclideanQuadrant m).1 i = 0 := rfl

/-- The single chart of `ℝ^1_{x₀ ≥ 0}` in `ℝ^1_+`. -/
abbrev halfSpaceChart : OpenPartialHomeomorph (EuclideanHalfSpace 1) (EuclideanQuadrant 1) :=
  chartAt (EuclideanQuadrant 1) (0 : EuclideanHalfSpace 1)

/-- The inverse of the single chart is the inverse homeomorphism. -/
theorem halfSpaceChart_symm (z : EuclideanQuadrant 1) :
    (halfSpaceEquivQuadrant.isOpenEmbedding.toOpenPartialHomeomorph _).symm z =
      halfSpaceEquivQuadrant.symm z := by
  conv_lhs => rw [← halfSpaceEquivQuadrant.apply_symm_apply z]
  exact halfSpaceChart.left_inv (by simp [halfSpaceChart])

/-- On the common range, the inverse charts of the two models agree. -/
theorem quadrant_symm_eq (y : EuclideanSpace ℝ (Fin 1)) (hy : y ∈ range (𝓠 1)) :
    halfSpaceEquivQuadrant.symm ((𝓠 1).symm y) = (𝓡∂ 1).symm y := by
  obtain ⟨z, rfl⟩ := hy
  rw [ModelWithCorners.left_inv]
  exact ((𝓡∂ 1).left_inv (halfSpaceEquivQuadrant.symm z)).symm

/-- `ℝ^1_+` and `ℝ^1_{x₀ ≥ 0}` have the same image in `ℝ^1`. -/
theorem range_quadrant_one : range (𝓠 1) = range (𝓡∂ 1) := by
  show range Subtype.val = range Subtype.val
  rw [range_euclideanQuadrant, range_euclideanHalfSpace]
  ext y; simp [Fin.forall_fin_one]

/-- `[0,1]` on `ℝ^1_+` is a smooth manifold: its transition maps, read in `ℝ^1`, are Mathlib's
transition maps for the half-space model. -/
instance isManifold_Icc : IsManifold (𝓠 1) ∞ (Icc (0 : ℝ) 1) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, φ, hφ, rfl⟩ ⟨e', he', φ', hφ', rfl⟩
  obtain rfl : φ = halfSpaceChart := hφ
  obtain rfl : φ' = halfSpaceChart := hφ'
  have h := ((contDiffGroupoid ∞ (𝓡∂ 1)).compatible he he').1
  refine h.congr_mono ?_ ?_
  · rintro y ⟨hy, hr⟩
    simp only [mfld_simps, halfSpaceChart_symm, quadrant_symm_eq y hr]
    rfl
  · rintro y ⟨hy, hr⟩
    simp only [mfld_simps, halfSpaceChart_symm, quadrant_symm_eq y hr] at hy ⊢
    exact ⟨⟨hy.1.2, hy.2⟩, range_quadrant_one ▸ hr⟩

/-- The chart of `[0,1]` at `z`, in `ℝ^1_+`: `z ↦ z` near `0`, `z ↦ 1 - z` near `1`. -/
theorem chartAt_Icc_apply (z : Icc (0 : ℝ) 1) (i : Fin 1) :
    (chartAt (EuclideanQuadrant 1) z z).1 i = if (z : ℝ) < 1 then (z : ℝ) - 0 else 1 - z := by
  show ((chartAt (EuclideanHalfSpace 1) z) z).1 i = _
  rw [Icc_chartedSpaceChartAt]; split_ifs <;> rfl

/-- `M̊_{-1} = {0, 1}` for `M = [0,1]`. -/
theorem depthStratum_one_Icc :
    depthStratum (m := 1) (Icc (0 : ℝ) 1) 1 =
      {z : Icc (0 : ℝ) 1 | (z : ℝ) = 0 ∨ (z : ℝ) = 1} := by
  ext z
  show cornerIndex (m := 1) z = 1 ↔ (z : ℝ) = 0 ∨ (z : ℝ) = 1
  rw [cornerIndex_Icc]
  by_cases h : (z : ℝ) = 0 ∨ (z : ℝ) = 1
  · rw [if_pos h]
    exact iff_of_true rfl h
  · rw [if_neg h]
    exact iff_of_false zero_ne_one h

theorem cornerBoundary_Icc :
    cornerBoundary (m := 1) (Icc (0 : ℝ) 1) =
      {z : Icc (0 : ℝ) 1 | (z : ℝ) = 0 ∨ (z : ℝ) = 1} := by
  have hc : IsClosed {z : Icc (0 : ℝ) 1 | (z : ℝ) = 0 ∨ (z : ℝ) = 1} :=
    (isClosed_singleton.union isClosed_singleton).preimage continuous_subtype_val
  rw [cornerBoundary, depthFiltration, depthStratum_one_Icc, hc.closure_eq]

instance : Unique (Fin 0 → EuclideanSpace ℝ (Fin 1)) :=
  Pi.uniqueOfIsEmpty _

instance : T2Space (EuclideanQuadrant 0) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 0) // ∀ i, 0 ≤ x i})

instance : Subsingleton (EuclideanQuadrant 0) :=
  ⟨fun _ _ => EuclideanQuadrant.ext _ _ (Subsingleton.elim _ _)⟩

/-- An endpoint of `[0,1]` (a point whose chart value is `0`) is the image of a smooth embedding
of the point `[0,1]^0 × ℝ^0_+`. -/
theorem isSmoothEmbedding_const_Icc (z : Icc (0 : ℝ) 1)
    (hz : (chartAt (EuclideanQuadrant 1) z z).1 = 0) :
    IsSmoothEmbedding ((𝓒 0).prod (𝓠 0)) (𝓠 1) ∞
      (fun _ : (Fin 0 → unitInterval) × EuclideanQuadrant 0 => z) := by
  have : Unique ((Fin 0 → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 0)) :=
    { default := 0, uniq := fun _ => Subsingleton.elim _ _ }
  have : IsManifold ((𝓒 0).prod (𝓠 0)) ∞ ((Fin 0 → unitInterval) × EuclideanQuadrant 0) :=
    isManifold_of_contDiffOn _ _ _ fun _ _ _ _ => contDiff_of_subsingleton.contDiffOn
  refine ⟨⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun x => ?_⟩,
    IsEmbedding.of_subsingleton _⟩
  refine IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.uniqueProd ℝ _ _)
    (chartAt _ x) (chartAt _ z) (mem_chart_source _ x) (mem_chart_source _ z)
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas z)
    (fun _ _ => mem_chart_source (EuclideanQuadrant 1) z) ?_
  intro u _
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe]
  exact hz

/-- The chart of `[0,1]` at `0` sends `0` to `0`. -/
theorem chartAt_Icc_zero :
    (chartAt (EuclideanQuadrant 1) (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
      ⟨0, le_rfl, zero_le_one⟩).1 = 0 := by
  ext i; rw [chartAt_Icc_apply]; norm_num

/-- The chart of `[0,1]` at `1` sends `1` to `0`. -/
theorem chartAt_Icc_one :
    (chartAt (EuclideanQuadrant 1) (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)
      ⟨1, zero_le_one, le_rfl⟩).1 = 0 := by
  ext i; rw [chartAt_Icc_apply]; norm_num

theorem cornerBoundary_eq_empty_of_lt_one {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] (hm : m < 1) : cornerBoundary (m := m) X = ∅ := by
  have : depthStratum (m := m) X 1 = ∅ :=
    eq_empty_of_forall_notMem fun x hx => by
      have h := cornerIndex_le (m := m) x
      have h' : cornerIndex (m := m) x = 1 := hx
      omega
  rw [cornerBoundary, depthFiltration, this, closure_empty]

instance (q : ℕ) : ChartedSpace (EuclideanQuadrant q) PEmpty := ChartedSpace.empty _ _

/-- The point `ℝ^0_+` sent to an endpoint of `[0,1]` is a smooth embedding. -/
theorem isSmoothEmbedding_point_Icc (z : Icc (0 : ℝ) 1)
    (hz : (chartAt (EuclideanQuadrant 1) z z).1 = 0) :
    IsSmoothEmbedding (𝓠 0) (𝓠 1) ∞ (fun _ : EuclideanQuadrant 0 => z) := by
  have : Unique (EuclideanSpace ℝ (Fin 0)) :=
    { default := 0, uniq := fun _ => Subsingleton.elim _ _ }
  refine ⟨⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun x => ?_⟩,
    IsEmbedding.of_subsingleton _⟩
  refine IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.uniqueProd ℝ _ _)
    (chartAt _ x) (chartAt _ z) (mem_chart_source _ x) (mem_chart_source _ z)
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas z)
    (fun _ _ => mem_chart_source (EuclideanQuadrant 1) z) ?_
  intro u _
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe]
  exact hz

/-- A family of real vector spaces with a continuous global frame is a vector bundle. -/
theorem isRankVectorBundle_of_frame {B : Type*} [TopologicalSpace B] {m : ℕ} {V : B → Type*}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [TopologicalSpace (TotalSpace (𝔼 m) V)]
    (L : ∀ b, V b ≃ₗ[ℝ] 𝔼 m)
    (h : Continuous fun p : TotalSpace (𝔼 m) V => (p.proj, L p.proj p.2))
    (h' : Continuous fun q : B × 𝔼 m => (⟨q.1, (L q.1).symm q.2⟩ : TotalSpace (𝔼 m) V)) :
    IsRankVectorBundle m V where
  finiteDimensional b := (L b).symm.finiteDimensional
  finrank_eq b := (L b).finrank_eq.trans finrank_euclideanSpace_fin
  exists_trivialization b :=
    let φ : TotalSpace (𝔼 m) V ≃ₜ B × 𝔼 m :=
      { toFun := fun p => (p.proj, L p.proj p.2)
        invFun := fun q => ⟨q.1, (L q.1).symm q.2⟩
        left_inv := fun p => by simp
        right_inv := fun q => by simp
        continuous_toFun := h
        continuous_invFun := h' }
    ⟨{ φ.toOpenPartialHomeomorph with
        baseSet := univ
        open_baseSet := isOpen_univ
        source_eq := rfl
        target_eq := univ_prod_univ.symm
        proj_toFun := fun _ _ => rfl }, mem_univ b,
      ⟨fun c _ => ⟨fun v w => (L c).map_add v w, fun t v => (L c).map_smul t v⟩⟩⟩

section BoundaryTangentialStructure

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)]
  [∀ y, Module ℝ (ζ y)] [TopologicalSpace (TotalSpace (𝔼 (n + 1)) ζ)]
  [IsRankVectorBundle (n + 1) ζ]

/-- The boundary bundle is a bundle over its base: its projection is continuous. -/
theorem continuous_proj_bundle (S : BoundaryTangentialStructure n ζ) :
    Continuous (TotalSpace.proj : TotalSpace (𝔼 n) S.bundle → S.base) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨e, he, -⟩ :=
    IsRankVectorBundle.exists_trivialization (n := n) (V := S.bundle) p.proj
  exact e.continuousAt_proj (e.mem_source.2 he)

/-- The fibres of the boundary bundle have dimension `n`, one less than those of the bulk bundle. -/
theorem finrank_bundle (S : BoundaryTangentialStructure n ζ) (b : S.base) :
    Module.finrank ℝ (S.bundle b) + 1 = Module.finrank ℝ (ζ (S.toFun b)) := by
  rw [HasRank.finrank_eq (n := n) b, HasRank.finrank_eq (n := n + 1)]

/-- The normal `ν` is not in the model hyperplane `im ι` (so `(ξ, t) ↦ ιξ + tν` is onto). -/
theorem normal_not_mem_range (S : BoundaryTangentialStructure n ζ) :
    S.normal ∉ LinearMap.range S.inclusion.toLinearMap := by
  intro h
  have h0 : S.normal = 0 :=
    inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal h S.normal_mem)
  have h1 := S.norm_normal
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

end BoundaryTangentialStructure

/-- The model splitting `ℝⁿ × ℝ ≃ ℝⁿ⁺¹`, `(ξ, t) ↦ ιξ + t eₙ`. -/
def modelSplitting (n : ℕ) : (𝔼 n × ℝ) ≃ₗ[ℝ] 𝔼 (n + 1) where
  toFun p := EuclideanSpace.boundaryInclusion n p.1 + p.2 • EuclideanSpace.single (Fin.last n) 1
  invFun v := (WithLp.toLp 2 fun i => v (Fin.castSucc i), v (Fin.last n))
  map_add' p q := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [EuclideanSpace.boundaryInclusion, Fin.castSucc_ne_last]
  map_smul' c p := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [EuclideanSpace.boundaryInclusion, Fin.castSucc_ne_last]
  left_inv p := Prod.ext (by ext i; simp [EuclideanSpace.boundaryInclusion, Fin.castSucc_ne_last])
    (by simp [EuclideanSpace.boundaryInclusion])
  right_inv v := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [EuclideanSpace.boundaryInclusion, Fin.castSucc_ne_last]

/-- The standard framed boundary structure over a point, `ι(ξ) = (ξ, 0)`, `ν = eₙ`. -/
def standardBoundary (n : ℕ) : BoundaryTangentialStructure.{0} n (Trivial Unit (𝔼 (n + 1))) where
  base := Unit
  bundle := Trivial Unit (𝔼 n)
  inclusion := EuclideanSpace.boundaryInclusion n
  normal := EuclideanSpace.single (Fin.last n) 1
  normal_mem := (Submodule.mem_orthogonal _ _).2 fun u hu => by
    obtain ⟨ξ, rfl⟩ := LinearMap.mem_range.1 hu
    simp [EuclideanSpace.inner_single_right, EuclideanSpace.boundaryInclusion]
  norm_normal := by simp
  toFun := ContinuousMap.id Unit
  splitting _ := modelSplitting n
  continuous_splitting := by
    have hd := (FiberBundle.Prod.isInducing_diag (𝔼 n) (Trivial Unit (𝔼 n)) ℝ
      (Trivial Unit ℝ)).continuous
    have hfib : Continuous fun p : TotalSpace (𝔼 n × ℝ) (Trivial Unit (𝔼 n) ×ᵇ Trivial Unit ℝ) =>
        ((p.2.1, p.2.2) : 𝔼 n × ℝ) :=
      ((continuous_snd.comp (Bundle.Trivial.isInducing_toProd Unit (𝔼 n)).continuous).comp
        (continuous_fst.comp hd)).prodMk
      ((continuous_snd.comp (Bundle.Trivial.isInducing_toProd Unit ℝ).continuous).comp
        (continuous_snd.comp hd))
    rw [(inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff]
    refine Continuous.prodMk (continuous_of_const fun _ _ => rfl) ?_
    rw [(Bundle.Trivial.isInducing_toProd Unit (𝔼 (n + 1))).continuous_iff]
    exact Continuous.prodMk (continuous_of_const fun _ _ => rfl)
      ((modelSplitting n).toLinearMap.continuous_of_finiteDimensional.comp hfib)
  continuous_splitting_symm := by
    have hq : Continuous fun q : TotalSpace (𝔼 (n + 1))
        (⇑(ContinuousMap.id Unit) *ᵖ (Trivial Unit (𝔼 (n + 1)))) => (q.2 : 𝔼 (n + 1)) :=
      continuous_snd.comp ((Bundle.Trivial.isInducing_toProd Unit (𝔼 (n + 1))).continuous.comp
        (Pullback.continuous_lift _ _ _))
    have hs := (modelSplitting n).symm.toLinearMap.continuous_of_finiteDimensional.comp hq
    rw [(FiberBundle.Prod.isInducing_diag (𝔼 n) (Trivial Unit (𝔼 n)) ℝ
      (Trivial Unit ℝ)).continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · rw [(Bundle.Trivial.isInducing_toProd Unit (𝔼 n)).continuous_iff]
      exact Continuous.prodMk (continuous_of_const fun _ _ => rfl) (continuous_fst.comp hs)
    · rw [(Bundle.Trivial.isInducing_toProd Unit ℝ).continuous_iff]
      exact Continuous.prodMk (continuous_of_const fun _ _ => rfl) (continuous_snd.comp hs)

/-- Instance: `ℝⁿ ⊕ ℝ ≃ ℝⁿ⁺¹` with `ι(ξ) = (ξ, 0)`, `ν = eₙ` is a boundary tangential structure
(`(n)`-framed boundary of an `(n+1)`-framed bulk). -/
theorem nonempty_standardBoundary (n : ℕ) :
    Nonempty (BoundaryTangentialStructure.{0} n (Trivial Unit (𝔼 (n + 1)))) :=
  ⟨standardBoundary n⟩

section StiefelBoundary

open InnerProductSpace

universe v

variable (n : ℕ) (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The tautological bundle `ζ_f = f(ℝⁿ⁺¹)` over `St_{n+1}`. -/
abbrev tautological (f : Stiefel (n + 1) H) : Type _ :=
  LinearMap.range (f.1 : 𝔼 (n + 1) →ₗ[ℝ] H)

/-- The rank-`n` bundle `ζ₀_f = f(ℝⁿ × 0)` over `St_{n+1}`. -/
abbrev tautologicalBoundary (f : Stiefel (n + 1) H) : Type _ :=
  LinearMap.range ((f.1 : 𝔼 (n + 1) →ₗ[ℝ] H) ∘ₗ (EuclideanSpace.boundaryInclusion n).toLinearMap)

/-- The total space of `ζ` with the topology of `St_{n+1} × H`. -/
instance : TopologicalSpace (TotalSpace (𝔼 (n + 1)) (tautological n H)) :=
  .induced (fun p => (p.proj, (p.2 : H))) inferInstance

/-- The total space of `ζ₀` with the topology of `St_{n+1} × H`. -/
instance : TopologicalSpace (TotalSpace (𝔼 n) (tautologicalBoundary n H)) :=
  .induced (fun p => (p.proj, (p.2 : H))) inferInstance

variable {n H}

/-- `f : ℝⁿ⁺¹ ≃ ζ_f`. -/
def frameEquiv (f : Stiefel (n + 1) H) : 𝔼 (n + 1) ≃ₗ[ℝ] tautological n H f :=
  LinearEquiv.ofInjective _ f.2.injective

/-- `f ∘ ι : ℝⁿ ≃ ζ₀_f`. -/
def boundaryFrameEquiv (f : Stiefel (n + 1) H) : 𝔼 n ≃ₗ[ℝ] tautologicalBoundary n H f :=
  LinearEquiv.ofInjective _ (f.2.injective.comp (EuclideanSpace.boundaryInclusion n).injective)

/-- The splitting `ζ₀_f ⊕ ℝ ≃ ζ_f`, `(w, t) ↦ w + t f(eₙ)`. -/
def stiefelSplitting (f : Stiefel (n + 1) H) :
    (tautologicalBoundary n H f × ℝ) ≃ₗ[ℝ] tautological n H f :=
  ((boundaryFrameEquiv f).symm.prodCongr (LinearEquiv.refl ℝ ℝ)).trans
    ((modelSplitting n).trans (frameEquiv f))

/-- A Stiefel frame preserves inner products. -/
theorem inner_frame (f : Stiefel (n + 1) H) (x y : 𝔼 (n + 1)) :
    inner ℝ (f.1 x) (f.1 y) = inner ℝ x y :=
  LinearIsometry.inner_map_map
    ⟨(f.1 : 𝔼 (n + 1) →ₗ[ℝ] H), (AddMonoidHomClass.isometry_iff_norm f.1).1 f.2⟩ x y

/-- The coordinates of `f⁻¹ v` are `⟪f eᵢ, v⟫`. -/
theorem frameEquiv_symm_apply (f : Stiefel (n + 1) H) (v : tautological n H f) (i : Fin (n + 1)) :
    (frameEquiv f).symm v i = inner ℝ (f.1 (EuclideanSpace.single i 1)) (v : H) := by
  obtain ⟨u, rfl⟩ := (frameEquiv f).surjective v
  rw [LinearEquiv.symm_apply_apply, frameEquiv, LinearEquiv.ofInjective_apply,
    ContinuousLinearMap.coe_coe, inner_frame, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The coordinates of `(f ∘ ι)⁻¹ w` are `⟪f eᵢ, w⟫`. -/
theorem boundaryFrameEquiv_symm_apply (f : Stiefel (n + 1) H) (w : tautologicalBoundary n H f)
    (i : Fin n) : (boundaryFrameEquiv f).symm w i =
      inner ℝ (f.1 (EuclideanSpace.single (Fin.castSucc i) 1)) (w : H) := by
  obtain ⟨u, rfl⟩ := (boundaryFrameEquiv f).surjective w
  rw [LinearEquiv.symm_apply_apply, boundaryFrameEquiv, LinearEquiv.ofInjective_apply]
  show u i = inner ℝ (f.1 _) (f.1 (EuclideanSpace.boundaryInclusion n u))
  rw [inner_frame, EuclideanSpace.inner_single_left, map_one, one_mul]
  simp [EuclideanSpace.boundaryInclusion]

/-- The tautological bundle `ζ` is a vector bundle of rank `n + 1`, with the frame `f` over `f`. -/
instance : IsRankVectorBundle (n + 1) (tautological n H) := by
  have hp : Continuous fun p : TotalSpace (𝔼 (n + 1)) (tautological n H) => (p.proj, (p.2 : H)) :=
    continuous_induced_dom
  refine isRankVectorBundle_of_frame (fun f => (frameEquiv f).symm)
    ((continuous_fst.comp hp).prodMk ?_) (continuous_induced_rng.2 ?_)
  · refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (((continuous_subtype_val.comp (continuous_fst.comp hp)).clm_apply
        (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).inner
        (continuous_snd.comp hp)))).congr fun p => ?_
    ext i
    exact (frameEquiv_symm_apply p.proj p.2 i).symm
  · exact continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd)

/-- The bundle `ζ₀` is a vector bundle of rank `n`, with the frame `f ∘ ι` over `f`. -/
instance : IsRankVectorBundle n (tautologicalBoundary n H) := by
  have hp : Continuous fun p : TotalSpace (𝔼 n) (tautologicalBoundary n H) =>
      (p.proj, (p.2 : H)) := continuous_induced_dom
  refine isRankVectorBundle_of_frame (fun f => (boundaryFrameEquiv f).symm)
    ((continuous_fst.comp hp).prodMk ?_) (continuous_induced_rng.2 ?_)
  · refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (((continuous_subtype_val.comp (continuous_fst.comp hp)).clm_apply
        (continuous_const (y := EuclideanSpace.single (Fin.castSucc i) (1 : ℝ)))).inner
        (continuous_snd.comp hp)))).congr fun p => ?_
    ext i
    exact (boundaryFrameEquiv_symm_apply p.proj p.2 i).symm
  · exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_fst).clm_apply
      ((EuclideanSpace.boundaryInclusion n).continuous.comp continuous_snd))

/-- The splitting is `(w, t) ↦ w + t f(eₙ)`. -/
theorem stiefelSplitting_apply (f : Stiefel (n + 1) H) (w : tautologicalBoundary n H f)
    (t : ℝ) : (stiefelSplitting f (w, t) : H) =
      (w : H) + t • f.1 (EuclideanSpace.single (Fin.last n) 1) := by
  obtain ⟨ξ, rfl⟩ := (boundaryFrameEquiv f).surjective w
  simp only [stiefelSplitting, boundaryFrameEquiv, modelSplitting, frameEquiv,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.refl_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    Submodule.coe_add, LinearEquiv.ofInjective_apply, ContinuousLinearMap.coe_coe, SetLike.val_smul,
    LinearMap.coe_comp, LinearIsometry.coe_toLinearMap, comp_apply]

/-- The `ζ₀` component of the inverse splitting, in coordinates. -/
theorem stiefelSplitting_symm_fst (f : Stiefel (n + 1) H) (v : tautological n H f) :
    (((stiefelSplitting f).symm v).1 : H) = f.1 (EuclideanSpace.boundaryInclusion n
      (WithLp.toLp 2 fun i =>
        inner ℝ (f.1 (EuclideanSpace.single (Fin.castSucc i) 1)) (v : H))) := by
  simp only [stiefelSplitting, boundaryFrameEquiv, modelSplitting, LinearEquiv.trans_symm,
    LinearEquiv.symm_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.prodCongr_symm,
    LinearEquiv.symm_symm, LinearEquiv.refl_symm, LinearEquiv.trans_apply, LinearEquiv.coe_mk,
    frameEquiv_symm_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    LinearEquiv.ofInjective_apply, LinearMap.coe_comp, ContinuousLinearMap.coe_coe,
    LinearIsometry.coe_toLinearMap, comp_apply]

/-- The `ℝ` component of the inverse splitting is `⟪f eₙ, v⟫`. -/
theorem stiefelSplitting_symm_snd (f : Stiefel (n + 1) H) (v : tautological n H f) :
    ((stiefelSplitting f).symm v).2 =
      inner ℝ (f.1 (EuclideanSpace.single (Fin.last n) 1)) (v : H) := by
  simp only [stiefelSplitting, modelSplitting, LinearEquiv.trans_symm, LinearEquiv.symm_mk,
    LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.prodCongr_symm, LinearEquiv.symm_symm,
    LinearEquiv.refl_symm, LinearEquiv.trans_apply, LinearEquiv.coe_mk, frameEquiv_symm_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]

variable (n H)

/-- The framed boundary structure of Remark A.34 on `St_{n+1}`: the tautological bundles
`ζ_f = f(ℝⁿ⁺¹)`, `ζ₀_f = f(ℝⁿ × 0)`, `φ = id` and `(w, t) ↦ w + t f(eₙ)`. -/
def stiefelBoundary : BoundaryTangentialStructure n (tautological n H) where
  base := Stiefel (n + 1) H
  bundle := tautologicalBoundary n H
  inclusion := EuclideanSpace.boundaryInclusion n
  normal := EuclideanSpace.single (Fin.last n) 1
  normal_mem := (standardBoundary n).normal_mem
  norm_normal := (standardBoundary n).norm_normal
  toFun := ContinuousMap.id _
  splitting := stiefelSplitting
  continuous_splitting := by
    have hd := (FiberBundle.Prod.isInducing_diag (𝔼 n) (tautologicalBoundary n H) ℝ
      (Trivial (Stiefel (n + 1) H) ℝ)).continuous
    have hw : Continuous fun p : TotalSpace (𝔼 n × ℝ)
        (tautologicalBoundary n H ×ᵇ Trivial (Stiefel (n + 1) H) ℝ) => (p.proj, (p.2.1 : H)) :=
      continuous_induced_dom.comp (continuous_fst.comp hd)
    have ht : Continuous fun p : TotalSpace (𝔼 n × ℝ)
        (tautologicalBoundary n H ×ᵇ Trivial (Stiefel (n + 1) H) ℝ) => p.2.2 :=
      continuous_snd.comp ((Bundle.Trivial.isInducing_toProd _ ℝ).continuous.comp
        (continuous_snd.comp hd))
    rw [(inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff]
    refine (continuous_fst.comp hw).prodMk (continuous_induced_rng.2 ?_)
    refine (continuous_fst.comp hw).prodMk ?_
    show Continuous fun p : TotalSpace (𝔼 n × ℝ)
        (tautologicalBoundary n H ×ᵇ Trivial (Stiefel (n + 1) H) ℝ) =>
      (stiefelSplitting p.proj (p.2.1, p.2.2) : H)
    simp only [stiefelSplitting_apply]
    exact (continuous_snd.comp hw).add (ht.smul ((continuous_subtype_val.comp
      (continuous_fst.comp hw)).clm_apply continuous_const))
  continuous_splitting_symm := by
    have hq : Continuous fun q : TotalSpace (𝔼 (n + 1))
        (⇑(ContinuousMap.id (Stiefel (n + 1) H)) *ᵖ (tautological n H)) => (q.proj, (q.2.1 : H)) :=
      (continuous_induced_dom (t := (inferInstance : TopologicalSpace (Stiefel (n + 1) H × H)))
        (f := fun p : TotalSpace (𝔼 (n + 1)) (tautological n H) => (p.proj, (p.2 : H)))).comp
        (Pullback.continuous_lift (𝔼 (n + 1)) (tautological n H) (ContinuousMap.id _))
    have hf := continuous_subtype_val.comp (continuous_fst.comp hq)
    have hc (i : Fin (n + 1)) : Continuous fun q : TotalSpace (𝔼 (n + 1))
        (⇑(ContinuousMap.id (Stiefel (n + 1) H)) *ᵖ (tautological n H)) =>
          inner ℝ (q.proj.1 (EuclideanSpace.single i 1)) (q.2.1 : H) :=
      (hf.clm_apply continuous_const).inner (continuous_snd.comp hq)
    rw [(FiberBundle.Prod.isInducing_diag (𝔼 n) (tautologicalBoundary n H) ℝ
      (Trivial (Stiefel (n + 1) H) ℝ)).continuous_iff]
    refine Continuous.prodMk (continuous_induced_rng.2 ?_) ?_
    · refine (continuous_fst.comp hq).prodMk ?_
      exact (hf.clm_apply ((EuclideanSpace.boundaryInclusion n).continuous.comp
        (PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun i => hc _)))).congr
        fun q => (stiefelSplitting_symm_fst q.proj q.2).symm
    · rw [(Bundle.Trivial.isInducing_toProd _ ℝ).continuous_iff]
      refine (continuous_fst.comp hq).prodMk ?_
      exact (hc _).congr fun q => (stiefelSplitting_symm_snd q.proj q.2).symm

/-- Instance: the framed structure of Remark A.34 on `St_{n+1}` (tautological bundles, `φ = id`)
is a boundary tangential structure. -/
theorem nonempty_stiefelBoundary :
    Nonempty (BoundaryTangentialStructure.{v} n (tautological n H)) :=
  ⟨stiefelBoundary n H⟩

end StiefelBoundary

section Decomposition

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- Degenerate case: empty pieces and an empty colored boundary decompose `∂X` iff `∂X = ∅`. -/
theorem isColoredBoundaryDecomposition_of_isEmpty {P Q : Bool → ℕ → Type*} {B : Type*}
    (q r : ℕ → ℕ) (b : ℕ)
    [∀ δ j, TopologicalSpace (P δ j)] [∀ δ j, ChartedSpace (EuclideanQuadrant (q j)) (P δ j)]
    [∀ δ j, TopologicalSpace (Q δ j)] [∀ δ j, ChartedSpace (EuclideanQuadrant (r j)) (Q δ j)]
    [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant b) B]
    [∀ δ j, IsEmpty (P δ j)] [∀ δ j, IsEmpty (Q δ j)] [IsEmpty B]
    (ψ : ∀ δ j, (Fin j → unitInterval) × P δ j → X) (ι : B → X)
    (γ : ∀ δ j, (Fin j → unitInterval) × Q δ j → B) :
    IsColoredBoundaryDecomposition (m := m) q r b ψ ι γ ↔ cornerBoundary (m := m) X = ∅ := by
  constructor
  · rintro ⟨-, h⟩
    rw [← h]
    refine iUnion_eq_empty.2 fun a => eq_empty_of_forall_notMem fun x hx => ?_
    rcases a with ⟨δ, j⟩ | _ | ⟨δ, j⟩
    · obtain ⟨p, -, -⟩ := hx; exact isEmptyElim p.2
    · obtain ⟨z, -, -⟩ := hx; exact isEmptyElim z
    · obtain ⟨y, -, -⟩ := hx; exact isEmptyElim y
  · intro h
    refine ⟨fun a _ _ => Set.disjoint_left.2 fun x hx _ => ?_, ?_⟩
    · rcases a with ⟨δ, j⟩ | _ | ⟨δ, j⟩
      · obtain ⟨p, -, -⟩ := hx; exact isEmptyElim p.2
      · obtain ⟨z, -, -⟩ := hx; exact isEmptyElim z
      · obtain ⟨y, -, -⟩ := hx; exact isEmptyElim y
    · rw [h]
      refine iUnion_eq_empty.2 fun a => eq_empty_of_forall_notMem fun x hx => ?_
      rcases a with ⟨δ, j⟩ | _ | ⟨δ, j⟩
      · obtain ⟨p, -, -⟩ := hx; exact isEmptyElim p.2
      · obtain ⟨z, -, -⟩ := hx; exact isEmptyElim z
      · obtain ⟨y, -, -⟩ := hx; exact isEmptyElim y

/-- With an empty colored boundary the colored decompositions are the uncolored ones. -/
theorem isColoredBoundaryDecomposition_of_isEmpty_colored {P Q : Bool → ℕ → Type*} {B : Type*}
    {q r : ℕ → ℕ} {b : ℕ}
    [∀ δ j, TopologicalSpace (P δ j)] [∀ δ j, ChartedSpace (EuclideanQuadrant (q j)) (P δ j)]
    [∀ δ j, TopologicalSpace (Q δ j)] [∀ δ j, ChartedSpace (EuclideanQuadrant (r j)) (Q δ j)]
    [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant b) B] [IsEmpty B]
    {ψ : ∀ δ j, (Fin j → unitInterval) × P δ j → X} {ι : B → X}
    {γ : ∀ δ j, (Fin j → unitInterval) × Q δ j → B}
    (h : IsBoundaryDecomposition (m := m) q ψ) :
    IsColoredBoundaryDecomposition (m := m) q r b ψ ι γ := by
  refine ⟨?_, ?_⟩
  · rintro (a | _ | a) (a' | _ | a') hne
    · exact h.1 fun h => hne (congrArg _ h)
    · exact Set.disjoint_left.2 fun _ _ ⟨z, _⟩ => isEmptyElim z
    · exact Set.disjoint_left.2 fun _ _ ⟨z, _⟩ => isEmptyElim z
    · exact Set.disjoint_left.2 fun _ ⟨z, _⟩ _ => isEmptyElim z
    · exact Set.disjoint_left.2 fun _ ⟨z, _⟩ _ => isEmptyElim z
    · exact Set.disjoint_left.2 fun _ ⟨z, _⟩ _ => isEmptyElim z
    · exact Set.disjoint_left.2 fun _ ⟨z, _⟩ _ => isEmptyElim z
    · exact Set.disjoint_left.2 fun _ ⟨z, _⟩ _ => isEmptyElim z
    · exact Set.disjoint_left.2 fun _ ⟨z, _⟩ _ => isEmptyElim z
  · rw [← h.2]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨a | _ | a, hx⟩
      · exact ⟨a, hx⟩
      · obtain ⟨z, -⟩ := hx
        exact isEmptyElim z
      · obtain ⟨z, -⟩ := hx
        exact isEmptyElim z
    · rintro ⟨a, hx⟩
      exact ⟨.inl a, hx⟩

end Decomposition

theorem depthStratum_zero_point : (0 : EuclideanQuadrant 0) ∈
    depthStratum (m := 0) (EuclideanQuadrant 0) 0 :=
  Nat.le_zero.1 (cornerIndex_le (m := 0) (0 : EuclideanQuadrant 0))

/-- Non-instance: a piece point and a colored point on the same corner `0 ∈ ℝ^1_+` cover
`∂ℝ^1_+` but do not decompose it. -/
theorem not_isColoredBoundaryDecomposition_doubleCount :
    ¬IsColoredBoundaryDecomposition (m := 1) (P := fun _ _ => EuclideanQuadrant 0)
      (Q := fun _ _ => PEmpty) (B := EuclideanQuadrant 0) (fun _ => 0) (fun _ => 0) 0
      (fun _ _ _ => (0 : EuclideanQuadrant 1)) (fun _ => 0) (fun _ _ p => p.2.elim) := by
  rintro ⟨hd, -⟩
  have hd' := Set.disjoint_left.1 (hd (show (Sum.inl (false, 0) : (Bool × ℕ) ⊕ Option (Bool × ℕ)) ≠
      Sum.inr none from Sum.inl_ne_inr))
  exact hd' (a := (0 : EuclideanQuadrant 1))
    ⟨(Fin.elim0, 0), ⟨mem_univ _, depthStratum_zero_point⟩, rfl⟩ ⟨0, depthStratum_zero_point, rfl⟩

/-- The unit vector `∂/∂tₗ` at a point `t` of the cube, which points from `0` to `1` in the `l`-th
interval, has positive derivative in this direction. -/
theorem mfderiv_single_pos {j : ℕ} (t : Fin j → unitInterval) (l : Fin j) :
    (0 : ℝ) < mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) (t l)
      ((Pi.single l (1 : TangentSpace (𝓡∂ 1) (t l)) : Fin j → 𝔼 1) l) := by
  have h : (Pi.single l (1 : TangentSpace (𝓡∂ 1) (t l)) : Fin j → 𝔼 1) l =
      (1 : TangentSpace (𝓡∂ 1) (t l)) := Pi.single_eq_same _ _
  exact lt_of_lt_of_eq (zero_lt_one (α := ℝ)) ((congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
    (Subtype.val : unitInterval → ℝ) (t l)) h).trans (mfderiv_subtypeVal_Icc_one (t l))).symm

section ColoredDepthMorphism

variable {n k d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant k) X]
  [IsManifold (𝓠 k) ∞ X] [CompactSpace X] [T2Space X]

/-- Degenerate case: a `k`-morphism of depth `0` has empty colored boundary. -/
theorem isEmpty_colored_of_depth_zero (B : Bordism.ColoredDepthMorphism n k 0 X) :
    IsEmpty B.colored := by
  have hX : cornerBoundary (m := k) X = ∅ := by
    have : depthStratum (m := k) X 1 = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have h1 : cornerIndex (m := k) x = 1 := hx
      have h2 := (le_ciSup bddAbove_cornerIndex x).trans B.depth_le
      omega
    rw [cornerBoundary, depthFiltration, this, closure_empty]
  refine ⟨fun b => ?_⟩
  have hb : B.ι b ∈ cornerBoundary (m := k) X := by
    rw [← B.isColoredBoundaryDecomposition.2]
    exact mem_iUnion.2 ⟨.inr none, b, mem_depthStratum_zero B.depth_colored_le b, rfl⟩
  rw [hX] at hb
  exact hb

/-- A `1`-morphism of depth `1` of `Bord_{n,B}` has `∂X = X⁰_{-1} ∪ X¹_{-1} ∪ B_{-1}`. -/
theorem cornerBoundary_of_depth_one {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanQuadrant 1) Y] [IsManifold (𝓠 1) ∞ Y] [CompactSpace Y] [T2Space Y]
    (B : Bordism.ColoredDepthMorphism n 1 1 Y) :
    cornerBoundary (m := 1) Y = range (B.ψ false 0) ∪ range (B.ψ true 0) ∪ range B.ι := by
  rw [← B.isColoredBoundaryDecomposition.2]
  apply Subset.antisymm
  · refine iUnion_subset fun a => ?_
    rcases a with ⟨δ, _ | j⟩ | _ | ⟨δ, j⟩
    · cases δ
      · exact subset_union_of_subset_left (subset_union_of_subset_left
          (image_subset_range _ _) _) _
      · exact subset_union_of_subset_left (subset_union_of_subset_right
          (image_subset_range _ _) _) _
    · have := B.isEmpty_piece δ (j + 1) (by omega)
      rintro _ ⟨p, -, -⟩
      exact isEmptyElim p.2
    · exact subset_union_of_subset_right (image_subset_range _ _) _
    · have := B.isEmpty_coloredPiece δ j (by omega)
      rintro _ ⟨_, ⟨p, -, -⟩, -⟩
      exact isEmptyElim p.2
  · refine union_subset (union_subset ?_ ?_) ?_
    · rintro _ ⟨p, rfl⟩
      exact mem_iUnion.2 ⟨.inl (false, 0), p,
        ⟨mem_univ _, mem_depthStratum_zero (B.depth_piece_le false 0) p.2⟩, rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact mem_iUnion.2 ⟨.inl (true, 0), p,
        ⟨mem_univ _, mem_depthStratum_zero (B.depth_piece_le true 0) p.2⟩, rfl⟩
    · rintro _ ⟨b, rfl⟩
      exact mem_iUnion.2 ⟨.inr none, b, mem_depthStratum_zero B.depth_colored_le b, rfl⟩

/-- Characterisation: `T_{x,-2}X` is the whole image of `d(ι ∘ γ)` (no cube coordinate vanishes). -/
theorem coloredTangentFiltration_two (B : Bordism.ColoredDepthMorphism n k d X) (δ : Bool)
    (j : ℕ) (p : (Fin j → unitInterval) × B.coloredPiece δ j) :
    B.coloredTangentFiltration δ j p 2 = LinearMap.range
      (mfderiv ((𝓒 j).prod (𝓠 (k - (j + 2)))) (𝓠 k) (B.ι ∘ B.γ δ j) p).toLinearMap := by
  rw [Bordism.ColoredDepthMorphism.coloredTangentFiltration, if_neg (by omega), if_neg (by omega)]
  simp [Submodule.map_top]

/-- Characterisation: the filtration decreases from `i = 2` on, `T_{x,-(i+1)}X ≤ T_{x,-i}X`. -/
theorem coloredTangentFiltration_succ_le (B : Bordism.ColoredDepthMorphism n k d X) (δ : Bool)
    (j : ℕ) (p : (Fin j → unitInterval) × B.coloredPiece δ j) {i : ℕ} (hi : 2 ≤ i) :
    B.coloredTangentFiltration δ j p (i + 1) ≤ B.coloredTangentFiltration δ j p i := by
  rw [Bordism.ColoredDepthMorphism.coloredTangentFiltration,
    Bordism.ColoredDepthMorphism.coloredTangentFiltration, if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]
  exact Submodule.map_mono (le_iInf₂ fun l hl => iInf₂_le l (by omega))

/-- Characterisation: `T_{x,-2}X ≤ T_{x,-1}X`, i.e. `im d(ι ∘ γ) ≤ im dι` (chain rule). -/
theorem coloredTangentFiltration_two_le_one (B : Bordism.ColoredDepthMorphism n k d X)
    (δ : Bool) (j : ℕ) (p : (Fin j → unitInterval) × B.coloredPiece δ j) :
    B.coloredTangentFiltration δ j p 2 ≤ B.coloredTangentFiltration δ j p 1 := by
  rw [coloredTangentFiltration_two, Bordism.ColoredDepthMorphism.coloredTangentFiltration,
    if_neg one_ne_zero, if_pos rfl,
    mfderiv_comp p (B.isSmoothEmbedding_ι.contMDiff.mdifferentiableAt (by simp))
      ((B.isSmoothEmbedding_γ δ j).contMDiff.mdifferentiableAt (by simp))]
  rintro _ ⟨v, rfl⟩
  exact LinearMap.mem_range_self _ _

/-- Characterisation: the filtration stabilises at `T_{x,-(j+2)}X = d(ι ∘ γ)(0 ⊕ T B^δ)`, the
tangent space of `B^δ_{-(j+2)}`. -/
theorem coloredTangentFiltration_stable (B : Bordism.ColoredDepthMorphism n k d X) (δ : Bool)
    (j : ℕ) (p : (Fin j → unitInterval) × B.coloredPiece δ j) :
    B.coloredTangentFiltration δ j p (j + 2) = Submodule.map
      (mfderiv ((𝓒 j).prod (𝓠 (k - (j + 2)))) (𝓠 k) (B.ι ∘ B.γ δ j) p).toLinearMap
      (LinearMap.range (LinearMap.inr ℝ (Fin j → 𝔼 1) (𝔼 (k - (j + 2))))) := by
  rw [Bordism.ColoredDepthMorphism.coloredTangentFiltration, if_neg (by omega), if_neg (by omega)]
  congr 1
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h
    exact LinearMap.mem_range.2 ⟨v.2, Prod.ext (funext fun l => (h l (by omega)).symm) rfl⟩
  · rintro ⟨w, rfl⟩ l _
    rfl

/-- `d(ι ∘ γ)(∂/∂tₗ)` is a positive arrow of the graded line `l + 2`, for all values of `tₗ`. Here
`∂/∂tₗ` is the unit tangent vector of the interval that points from `0` to `1`. -/
theorem mfderiv_cube_mem_coloredArrowOfTime (B : Bordism.ColoredDepthMorphism n k d X)
    (out δ : Bool) (j : ℕ) (p : (Fin j → unitInterval) × B.coloredPiece δ j) (l : Fin j) :
    mfderiv ((𝓒 j).prod (𝓠 (k - (j + 2)))) (𝓠 k) (B.ι ∘ B.γ δ j) p
        (Pi.single l (1 : TangentSpace (𝓡∂ 1) (p.1 l)), 0) ∈
      B.coloredArrowOfTime out δ j p (l + 2) := by
  rw [Bordism.ColoredDepthMorphism.coloredArrowOfTime, if_neg (by omega), if_neg (by omega)]
  exact ⟨_, ⟨l, rfl, mfderiv_single_pos p.1 l, fun l' h => Pi.single_eq_of_ne h.ne _⟩, rfl⟩

/-- Each graded line along the cube has one positive direction: the opposite of a positive arrow is
not positive. -/
theorem neg_notMem_coloredArrowOfTime (B : Bordism.ColoredDepthMorphism n k d X) (out δ : Bool)
    (j : ℕ) (p : (Fin j → unitInterval) × B.coloredPiece δ j) (l : Fin j)
    (w : TangentSpace (𝓠 k) (B.ι (B.γ δ j p))) (hw : w ∈ B.coloredArrowOfTime out δ j p (l + 2)) :
    -w ∉ B.coloredArrowOfTime out δ j p (l + 2) := by
  rw [Bordism.ColoredDepthMorphism.coloredArrowOfTime, if_neg (by omega), if_neg (by omega),
    mfderiv_comp p (B.isSmoothEmbedding_ι.contMDiff.mdifferentiableAt (by simp))
      ((B.isSmoothEmbedding_γ δ j).contMDiff.mdifferentiableAt (by simp))] at hw ⊢
  rintro ⟨v', ⟨l', hl', h', -⟩, hv'⟩
  obtain ⟨v, ⟨l'', hl'', h, -⟩, rfl⟩ := hw
  obtain rfl : l' = l'' := Fin.ext (by omega)
  obtain rfl : v' = -v := ((B.isSmoothEmbedding_γ δ j).isImmersion.isImmersionAt
    p).mfderiv_injective (by simp) ((B.isSmoothEmbedding_ι.isImmersion.isImmersionAt
      _).mfderiv_injective (by simp) (hv'.trans (map_neg _ _).symm))
  exact (lt_of_lt_of_eq h' (map_neg _ _)).not_ge (neg_nonpos.2 h.le)

/-- For an incoming piece (`δ = 0`), `dι` of an inward vector of `B_{-1}` transverse to the image
of `γ` is a positive arrow of the line `1` (it leads into `B_{-1}`). -/
theorem mfderiv_inward_mem_coloredArrowOfTime_one (B : Bordism.ColoredDepthMorphism n k d X)
    (out : Bool) (j : ℕ) (p : (Fin j → unitInterval) × B.coloredPiece false j)
    (v : TangentSpace (𝓠 (k - 1)) (B.γ false j p))
    (hv : v ∈ inwardTangentCone (𝓠 (k - 1)) (B.γ false j p))
    (hv' : v ∉ LinearMap.range (mfderiv ((𝓒 j).prod (𝓠 (k - (j + 2)))) (𝓠 (k - 1))
      (B.γ false j) p).toLinearMap) :
    mfderiv (𝓠 (k - 1)) (𝓠 k) B.ι (B.γ false j p) v ∈ B.coloredArrowOfTime out false j p 1 := by
  rw [Bordism.ColoredDepthMorphism.coloredArrowOfTime, if_neg one_ne_zero, if_pos rfl]
  exact ⟨v, ⟨v, hv, hv', by simp⟩, rfl⟩

/-- Characterisation: `T_{x,-1}X` at `x = ψ(p)` is the whole image of `dψ` (no cube coordinate
vanishes). -/
theorem tangentFiltration_one (B : Bordism.ColoredDepthMorphism n k d X) (δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.piece δ j) :
    B.tangentFiltration δ j p 1 = LinearMap.range
      (mfderiv ((𝓒 j).prod (𝓠 (k - (j + 1)))) (𝓠 k) (B.ψ δ j) p).toLinearMap := by
  rw [Bordism.ColoredDepthMorphism.tangentFiltration, if_neg one_ne_zero]
  simp [Submodule.map_top]

/-- Characterisation: at `x = ψ(p)` the filtration decreases from `i = 1` on,
`T_{x,-(i+1)}X ≤ T_{x,-i}X`. -/
theorem tangentFiltration_succ_le (B : Bordism.ColoredDepthMorphism n k d X) (δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.piece δ j) {i : ℕ} (hi : 1 ≤ i) :
    B.tangentFiltration δ j p (i + 1) ≤ B.tangentFiltration δ j p i := by
  rw [Bordism.ColoredDepthMorphism.tangentFiltration,
    Bordism.ColoredDepthMorphism.tangentFiltration, if_neg (by omega), if_neg (by omega)]
  exact Submodule.map_mono (le_iInf₂ fun l hl => iInf₂_le l (by omega))

/-- Characterisation: at `x = ψ(p)` the filtration stabilises at `T_{x,-(j+1)}X = dψ(0 ⊕ T X^δ)`,
the tangent space of `X^δ_{-(j+1)}`. -/
theorem tangentFiltration_stable (B : Bordism.ColoredDepthMorphism n k d X) (δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.piece δ j) :
    B.tangentFiltration δ j p (j + 1) = Submodule.map
      (mfderiv ((𝓒 j).prod (𝓠 (k - (j + 1)))) (𝓠 k) (B.ψ δ j) p).toLinearMap
      (LinearMap.range (LinearMap.inr ℝ (Fin j → 𝔼 1) (𝔼 (k - (j + 1))))) := by
  rw [Bordism.ColoredDepthMorphism.tangentFiltration, if_neg (by omega)]
  congr 1
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h
    exact LinearMap.mem_range.2 ⟨v.2, Prod.ext (funext fun l => (h l (by omega)).symm) rfl⟩
  · rintro ⟨w, rfl⟩ l _
    rfl

/-- `dψ(∂/∂tₗ)` is a positive arrow of the graded line `l + 1`, for all values of `tₗ`. Here `∂/∂tₗ`
is the unit tangent vector of the interval that points from `0` to `1`. -/
theorem mfderiv_cube_mem_arrowOfTime (B : Bordism.ColoredDepthMorphism n k d X) (δ : Bool)
    (j : ℕ) (p : (Fin j → unitInterval) × B.piece δ j) (l : Fin j) :
    mfderiv ((𝓒 j).prod (𝓠 (k - (j + 1)))) (𝓠 k) (B.ψ δ j) p
        (Pi.single l (1 : TangentSpace (𝓡∂ 1) (p.1 l)), 0) ∈ B.arrowOfTime δ j p (l + 1) := by
  rw [Bordism.ColoredDepthMorphism.arrowOfTime, if_neg (by omega)]
  exact ⟨_, ⟨l, rfl, mfderiv_single_pos p.1 l, fun l' h => Pi.single_eq_of_ne h.ne _⟩, rfl⟩

/-- Each graded line along the cube has one positive direction: the opposite of a positive arrow is
not positive. -/
theorem neg_notMem_arrowOfTime (B : Bordism.ColoredDepthMorphism n k d X) (δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.piece δ j) (l : Fin j) (w : TangentSpace (𝓠 k) (B.ψ δ j p))
    (hw : w ∈ B.arrowOfTime δ j p (l + 1)) : -w ∉ B.arrowOfTime δ j p (l + 1) := by
  rw [Bordism.ColoredDepthMorphism.arrowOfTime, if_neg (by omega)] at hw ⊢
  rintro ⟨v', ⟨l', hl', h', -⟩, hv'⟩
  obtain ⟨v, ⟨l'', hl'', h, -⟩, rfl⟩ := hw
  obtain rfl : l' = l'' := Fin.ext (by omega)
  obtain rfl : v' = -v := ((B.isSmoothEmbedding_ψ δ j).isImmersion.isImmersionAt
    p).mfderiv_injective (by simp) (hv'.trans (map_neg _ _).symm)
  exact (lt_of_lt_of_eq h' (map_neg _ _)).not_ge (neg_nonpos.2 h.le)

/-- For an incoming piece (`δ = 0`), an inward vector of `X` at `x = ψ(p)` transverse to
`T_{x,-1}X` is a positive arrow of the normal line `0` (it leads into `X`). -/
theorem inward_mem_arrowOfTime_zero (B : Bordism.ColoredDepthMorphism n k d X) (j : ℕ)
    (p : (Fin j → unitInterval) × B.piece false j) (v : TangentSpace (𝓠 k) (B.ψ false j p))
    (hv : v ∈ inwardTangentCone (𝓠 k) (B.ψ false j p))
    (hv' : v ∉ B.tangentFiltration false j p 1) :
    v ∈ B.arrowOfTime false j p 0 := by
  rw [Bordism.ColoredDepthMorphism.arrowOfTime, if_pos rfl]
  exact ⟨v, hv, hv', by simp⟩

/-- A `k`-morphism of depth `d` of `Bord_n` is one of `Bord_{n,B}` with empty colored boundary. -/
def ofDepthMorphism (B : Bordism.DepthMorphism n k d X) : Bordism.ColoredDepthMorphism n k d X where
  pos_n := B.pos_n
  k_le_n := B.k_le_n
  d_le_k := B.d_le_k
  depth_le := B.depth_le
  piece := B.piece
  colored := PEmpty
  isManifoldColored := IsManifold.empty _
  coloredPiece _ _ := PEmpty
  isManifoldCP _ _ := IsManifold.empty _
  depth_piece_le := B.depth_piece_le
  depth_colored_le := ciSup_le' fun x => x.elim
  depth_coloredPiece_le _ _ := ciSup_le' fun x => x.elim
  isEmpty_piece := B.isEmpty_piece
  isEmpty_coloredPiece _ _ _ := inferInstanceAs (IsEmpty PEmpty)
  nonempty_top h := Or.inl ((B.nonempty_top h).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩)
  ψ := B.ψ
  ψPiece := B.ψPiece
  ι z := z.elim
  γ _ _ p := p.2.elim
  γPiece _ _ _ _ p := p.2.elim
  ιPiece _ _ z := z.elim
  isSmoothEmbedding_ψ := B.isSmoothEmbedding_ψ
  isSmoothEmbedding_ψPiece := B.isSmoothEmbedding_ψPiece
  isSmoothEmbedding_ι :=
    ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun z => z.elim⟩,
      IsEmbedding.of_subsingleton _⟩
  isSmoothEmbedding_γ _ _ :=
    ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun p => p.2.elim⟩,
      IsEmbedding.of_subsingleton _⟩
  isSmoothEmbedding_γPiece _ _ _ _ :=
    ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun p => p.2.elim⟩,
      IsEmbedding.of_subsingleton _⟩
  isSmoothEmbedding_ιPiece _ _ :=
    ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun z => z.elim⟩,
      IsEmbedding.of_subsingleton _⟩
  isColoredBoundaryDecomposition := isColoredBoundaryDecomposition_of_isEmpty_colored
    B.isBoundaryDecomposition
  isColoredBoundaryDecomposition_piece δ j := isColoredBoundaryDecomposition_of_isEmpty_colored
    (B.isBoundaryDecomposition_piece δ j)
  isBoundaryDecomposition_colored :=
    ⟨fun _ _ _ => Set.disjoint_left.2 fun x => x.elim, Subsingleton.elim _ _⟩
  isBoundaryDecomposition_coloredPiece _ _ :=
    ⟨fun _ _ _ => Set.disjoint_left.2 fun x => x.elim, Subsingleton.elim _ _⟩
  ψ_ψPiece := B.ψ_ψPiece
  γ_γPiece _ _ _ _ _ _ z := z.elim
  ψ_ιPiece _ _ _ z := z.elim

/-- With empty colored boundary the arrows of time are those of `Bord_n`. -/
theorem arrowOfTime_ofDepthMorphism (B : Bordism.DepthMorphism n k d X) (δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.piece δ j) (hp : B.IsInteriorRep δ j p) (i : ℕ) :
    (ofDepthMorphism B).arrowOfTime δ j p i = B.arrowOfTime δ j p hp i := rfl

end ColoredDepthMorphism

/-- The pieces: the incoming point `X⁰_{-1}`, all others empty. -/
def cPiece : Bool → ℕ → Type
  | false, 0 => EuclideanQuadrant 0
  | false, _ + 1 => PEmpty
  | true, _ => PEmpty

instance cPiece.topologicalSpace : ∀ δ j, TopologicalSpace (cPiece δ j)
  | false, 0 => inferInstanceAs (TopologicalSpace (EuclideanQuadrant 0))
  | false, _ + 1 => inferInstanceAs (TopologicalSpace PEmpty)
  | true, _ => inferInstanceAs (TopologicalSpace PEmpty)

theorem isEmpty_cPiece : ∀ δ j, (δ = true ∨ 1 ≤ j) → IsEmpty (cPiece δ j)
  | false, 0, h => by simp at h
  | false, _ + 1, _ => inferInstanceAs (IsEmpty PEmpty)
  | true, _, _ => inferInstanceAs (IsEmpty PEmpty)

instance cPiece.chartedSpace :
    ∀ δ j, ChartedSpace (EuclideanQuadrant (1 - (j + 1))) (cPiece δ j)
  | false, 0 => inferInstanceAs (ChartedSpace (EuclideanQuadrant 0) (EuclideanQuadrant 0))
  | false, j + 1 => @ChartedSpace.empty _ _ _ _ (isEmpty_cPiece false (j + 1) (Or.inr (by omega)))
  | true, j => @ChartedSpace.empty _ _ _ _ (isEmpty_cPiece true j (Or.inl rfl))

instance cPiece.isManifold : ∀ δ j, IsManifold (𝓠 (1 - (j + 1))) ∞ (cPiece δ j)
  | false, 0 => inferInstanceAs (IsManifold (𝓠 0) ∞ (EuclideanQuadrant 0))
  | false, j + 1 => by
    have := isEmpty_cPiece false (j + 1) (Or.inr (by omega))
    exact IsManifold.empty _
  | true, j => by
    have := isEmpty_cPiece true j (Or.inl rfl)
    exact IsManifold.empty _

instance cPiece.compactSpace : ∀ δ j, CompactSpace (cPiece δ j)
  | false, 0 => inferInstanceAs (CompactSpace (EuclideanQuadrant 0))
  | false, _ + 1 => inferInstanceAs (CompactSpace PEmpty)
  | true, _ => inferInstanceAs (CompactSpace PEmpty)

instance cPiece.t2Space : ∀ δ j, T2Space (cPiece δ j)
  | false, 0 => inferInstanceAs (T2Space (EuclideanQuadrant 0))
  | false, _ + 1 => inferInstanceAs (T2Space PEmpty)
  | true, _ => inferInstanceAs (T2Space PEmpty)

/-- The embedding of the incoming point at `0`. -/
def cψ : ∀ (δ : Bool) (j : ℕ), (Fin j → unitInterval) × cPiece δ j → Icc (0 : ℝ) 1
  | false, 0, _ => ⟨0, le_rfl, zero_le_one⟩
  | false, _ + 1, p => PEmpty.elim p.2
  | true, _, p => PEmpty.elim p.2

theorem cψ_spec : ∀ (δ : Bool) (j : ℕ) (p : (Fin j → unitInterval) × cPiece δ j),
    δ = false ∧ j = 0 ∧ ((cψ δ j p : Icc (0 : ℝ) 1) : ℝ) = 0
  | false, 0, _ => ⟨rfl, rfl, rfl⟩
  | false, _ + 1, p => PEmpty.elim p.2
  | true, _, p => PEmpty.elim p.2

/-- `[0,1]` from the point `0` (`X⁰_{-1}`) with the colored endpoint `B_{-1} = {1}`
. -/
def coloredInterval : Bordism.ColoredDepthMorphism 1 1 1 (Icc (0 : ℝ) 1) where
  pos_n := Nat.one_pos
  k_le_n := le_rfl
  d_le_k := le_rfl
  depth_le := (ciSup_le' fun z => cornerIndex_le z)
  piece := cPiece
  colored := EuclideanQuadrant 0
  chartedSpaceColored := inferInstanceAs (ChartedSpace (EuclideanQuadrant 0) (EuclideanQuadrant 0))
  isManifoldColored := inferInstanceAs (IsManifold (𝓠 0) ∞ (EuclideanQuadrant 0))
  coloredPiece _ _ := PEmpty
  isManifoldCP _ _ := IsManifold.empty _
  depth_piece_le _ _ := ciSup_le' fun x => cornerIndex_le x
  depth_colored_le := ciSup_le' fun x => cornerIndex_le (m := 0) x
  depth_coloredPiece_le _ _ := ciSup_le' fun x => x.elim
  isEmpty_piece δ j h := isEmpty_cPiece δ j (Or.inr h)
  isEmpty_coloredPiece _ _ _ := inferInstanceAs (IsEmpty PEmpty)
  nonempty_top _ := Or.inl ⟨false, ⟨(0 : EuclideanQuadrant 0)⟩⟩
  ψ := cψ
  ψPiece _ j ε l p := (isEmpty_cPiece ε (j + 1 + l) (Or.inr (by omega))).elim p.2
  ι _ := ⟨1, zero_le_one, le_rfl⟩
  γ _ _ p := p.2.elim
  γPiece _ _ _ _ p := p.2.elim
  ιPiece _ _ z := z.elim
  isSmoothEmbedding_ψ
    | false, 0 => isSmoothEmbedding_const_Icc _ chartAt_Icc_zero
    | false, j + 1 => by
      have := isEmpty_cPiece false (j + 1) (Or.inr (by omega))
      exact ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun p => isEmptyElim p.2⟩,
        IsEmbedding.of_subsingleton _⟩
    | true, j => by
      have := isEmpty_cPiece true j (Or.inl rfl)
      exact ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun p => isEmptyElim p.2⟩,
        IsEmbedding.of_subsingleton _⟩
  isSmoothEmbedding_ψPiece _ j ε l := by
    have := isEmpty_cPiece ε (j + 1 + l) (Or.inr (by omega))
    exact ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun p => isEmptyElim p.2⟩,
      IsEmbedding.of_subsingleton _⟩
  isSmoothEmbedding_ι := isSmoothEmbedding_point_Icc _ chartAt_Icc_one
  isSmoothEmbedding_γ _ _ :=
    ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun p => p.2.elim⟩,
      IsEmbedding.of_subsingleton _⟩
  isSmoothEmbedding_γPiece _ _ _ _ :=
    ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun p => p.2.elim⟩,
      IsEmbedding.of_subsingleton _⟩
  isSmoothEmbedding_ιPiece _ _ :=
    ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun z => z.elim⟩,
      IsEmbedding.of_subsingleton _⟩
  isColoredBoundaryDecomposition := by
    refine ⟨fun a b hab => Set.disjoint_left.2 fun x hxa hxb => hab ?_, ?_⟩
    · rcases a with ⟨δ, j⟩ | _ | ⟨δ, j⟩ <;> rcases b with ⟨δ', j'⟩ | _ | ⟨δ', j'⟩
      · obtain ⟨p, -, rfl⟩ := hxa
        obtain ⟨q, -, -⟩ := hxb
        obtain ⟨rfl, rfl, -⟩ := cψ_spec _ _ p
        obtain ⟨rfl, rfl, -⟩ := cψ_spec _ _ q
        rfl
      · obtain ⟨p, -, rfl⟩ := hxa
        obtain ⟨q, -, hq⟩ := hxb
        have h0 := (cψ_spec _ _ p).2.2
        rw [← hq] at h0
        exact absurd h0 one_ne_zero
      · obtain ⟨_, ⟨q, -, -⟩, -⟩ := hxb; exact q.2.elim
      · obtain ⟨q, -, hq⟩ := hxa
        obtain ⟨p, -, rfl⟩ := hxb
        have h0 := (cψ_spec _ _ p).2.2
        rw [← hq] at h0
        exact absurd h0 one_ne_zero
      · rfl
      · obtain ⟨_, ⟨q, -, -⟩, -⟩ := hxb; exact q.2.elim
      all_goals obtain ⟨_, ⟨q, -, -⟩, -⟩ := hxa; exact q.2.elim
    · rw [cornerBoundary_Icc]
      ext z
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨a, hz⟩
        rcases a with ⟨δ, j⟩ | _ | ⟨δ, j⟩
        · obtain ⟨p, -, rfl⟩ := hz
          exact Or.inl (cψ_spec _ _ p).2.2
        · obtain ⟨q, -, rfl⟩ := hz
          exact Or.inr rfl
        · obtain ⟨_, ⟨q, -, -⟩, -⟩ := hz; exact q.2.elim
      · rintro (h | h)
        · exact ⟨.inl (false, 0), (Fin.elim0, (0 : EuclideanQuadrant 0)),
            ⟨mem_univ _, depthStratum_zero_point⟩, Subtype.ext h.symm⟩
        · exact ⟨.inr none, (0 : EuclideanQuadrant 0), depthStratum_zero_point,
            Subtype.ext h.symm⟩
  isColoredBoundaryDecomposition_piece δ j := by
    have h : ∀ ε l, IsEmpty (cPiece ε (j + 1 + l)) := fun ε l =>
      isEmpty_cPiece ε _ (Or.inr (by omega))
    refine ⟨fun a _ _ => Set.disjoint_left.2 fun x hx _ => ?_, ?_⟩
    · rcases a with ⟨ε, l⟩ | _ | ⟨ε, l⟩
      · obtain ⟨p, -, -⟩ := hx; exact (h ε l).elim p.2
      · obtain ⟨z, -, -⟩ := hx; exact z.elim
      · obtain ⟨_, ⟨p, -, -⟩, -⟩ := hx; exact p.2.elim
    · rw [cornerBoundary_eq_empty_of_lt_one (by omega)]
      refine iUnion_eq_empty.2 fun a => eq_empty_of_forall_notMem fun x hx => ?_
      rcases a with ⟨ε, l⟩ | _ | ⟨ε, l⟩
      · obtain ⟨p, -, -⟩ := hx; exact (h ε l).elim p.2
      · obtain ⟨z, -, -⟩ := hx; exact z.elim
      · obtain ⟨_, ⟨p, -, -⟩, -⟩ := hx; exact p.2.elim
  isBoundaryDecomposition_colored := by
    refine ⟨fun a _ _ => Set.disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨p, -, -⟩; exact p.2.elim
    · rw [cornerBoundary_eq_empty_of_lt_one (by omega)]
      exact iUnion_eq_empty.2 fun a =>
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p _ => p.2.elim)
  isBoundaryDecomposition_coloredPiece _ _ := by
    refine ⟨fun a _ _ => Set.disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨p, -, -⟩; exact p.2.elim
    · rw [cornerBoundary_eq_empty_of_lt_one (by omega)]
      exact iUnion_eq_empty.2 fun a =>
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p _ => p.2.elim)
  ψ_ψPiece _ i ε l _ _ z := (isEmpty_cPiece ε (i + 1 + l) (Or.inr (by omega))).elim z
  γ_γPiece _ _ _ _ _ _ z := z.elim
  ψ_ιPiece _ _ _ z := z.elim

/-- Test, positive depth: `[0,1]` from the point `0` with the colored (boundary-theory)
endpoint `1` is a `1`-morphism of depth `1` of `Bord_{1,B}`. -/
theorem nonempty_coloredInterval :
    Nonempty (Bordism.ColoredDepthMorphism 1 1 1 (Icc (0 : ℝ) 1)) :=
  ⟨coloredInterval⟩

section Cube

open ComplementaryLemmas.UnitCube

/-- The unit cube `[0,1]^k` as a `k`-morphism of depth `k`: the side `1` of the last direction is
the colored boundary, and the other sides are the incoming and outgoing pieces. -/
def coloredCube (k : ℕ) : Bordism.ColoredDepthMorphism (k + 1) k k (Cell True k) where
  pos_n := k.succ_pos
  k_le_n := k.le_succ
  d_le_k := le_rfl
  depth_le := depth_cell_le
  piece δ j := Cell (j + 1 < k ∨ j + 1 = k ∧ δ = false) (k - (j + 1))
  colored := Cell (0 < k) (k - 1)
  coloredPiece _ j := Cell (j + 1 < k) (k - (j + 2))
  depth_piece_le _ _ := depth_cell_le
  depth_colored_le := depth_cell_le
  depth_coloredPiece_le _ _ := depth_cell_le
  isEmpty_piece _ _ h := ⟨fun x => by rcases x.2 with h' | h' <;> omega⟩
  isEmpty_coloredPiece _ j h := ⟨fun x => by have h' : j + 1 < k := x.2; omega⟩
  nonempty_top h := Or.inl ⟨false, ⟨⟨(fun _ => 0 : Fin _ → unitInterval), Or.inr ⟨by omega, rfl⟩⟩⟩⟩
  ψ δ j := insertEnd (fun _ => trivial) j δ
  ψPiece δ j ε l := insertEnd (fun h => Or.inl (by rcases h with h | h <;> omega)) l ε
  ι := appendOne fun _ => trivial
  γ δ j := insertEnd (fun h => by omega) j δ
  γPiece δ j ε l := insertEnd (fun h => by omega) l ε
  ιPiece δ j := appendOne fun h => Or.inl h
  isSmoothEmbedding_ψ δ j :=
    isSmoothEmbedding_insertEnd _ (fun h => by rcases h with h | h <;> omega) δ
  isSmoothEmbedding_ψPiece δ j ε l :=
    isSmoothEmbedding_insertEnd _ (fun h => by rcases h with h | h <;> omega) ε
  isSmoothEmbedding_ι := isSmoothEmbedding_appendOne _ fun h => by omega
  isSmoothEmbedding_γ δ j := isSmoothEmbedding_insertEnd _ (fun h => by omega) δ
  isSmoothEmbedding_γPiece δ j ε l := isSmoothEmbedding_insertEnd _ (fun h => by omega) ε
  isSmoothEmbedding_ιPiece δ j := isSmoothEmbedding_appendOne _ fun h => by omega
  isColoredBoundaryDecomposition := pairwise_disjoint_and_iUnion_eq
    (p := fun δ j => j + 1 < k ∨ j + 1 = k ∧ δ = false) (q := fun j => k - (j + 1))
    (c := fun j => j + 1 < k) (r := fun j => k - (j + 2)) (b := 0 < k)
    (fun _ _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩) (fun _ _ h => by rcases h with h | h <;> omega)
    ⟨fun h => ⟨trivial, h⟩, And.right⟩ (fun h => by omega)
    (fun _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩) (fun _ h => by omega) (fun _ => rfl)
    (fun _ => rfl) rfl
  isColoredBoundaryDecomposition_piece δ j := pairwise_disjoint_and_iUnion_eq
    (p := fun ε l => j + 1 + l + 1 < k ∨ j + 1 + l + 1 = k ∧ ε = false)
    (q := fun l => k - (j + 1 + l + 1)) (c := fun l => j + 1 + l + 1 < k)
    (r := fun l => k - (j + 1 + l + 2)) (b := j + 1 < k)
    (fun _ _ => ⟨fun h => ⟨Or.inl (by omega),
        h.imp (fun h => by omega) (.imp_left fun h => by omega)⟩,
      fun h => h.2.imp (fun h => by omega) (.imp_left fun h => by omega)⟩)
    (fun _ _ h => by rcases h with h | h <;> omega)
    ⟨fun h => ⟨Or.inl h, by omega⟩, fun h => by omega⟩ (fun h => by omega)
    (fun _ => ⟨fun h => ⟨Or.inl (by omega), by omega⟩, fun h => by omega⟩) (fun _ h => by omega)
    (fun _ => rfl) (fun _ => rfl) rfl
  isBoundaryDecomposition_colored := isBoundaryDecomposition_insertEnd (p := fun j => j + 1 < k)
    (fun _ => by constructor <;> intro h <;> omega) (fun _ h => by omega)
  isBoundaryDecomposition_coloredPiece δ j := isBoundaryDecomposition_insertEnd
    (p := fun l => j + 1 + l + 1 < k)
    (fun _ => by constructor <;> intro h <;> omega) (fun _ h => by omega)
  ψ_ψPiece δ i ε l t s z := insertEnd_insertEnd _ _ _ (fun h => by rcases h with h | h <;> omega)
    (fun h => by rcases h with h | h <;> omega) δ ε t s z
  γ_γPiece δ i ε l t s z := insertEnd_insertEnd _ _ _ (fun h => by omega) (fun h => by omega)
    δ ε t s z
  ψ_ιPiece δ j t z := insertEnd_appendOne _ _ _ _ (fun h => by omega) (fun h => by omega)
    (fun h => by omega) δ t z

/-- The colored boundary of the cube has pieces of each dimension below its own. -/
theorem nonempty_coloredPiece_coloredCube {k j : ℕ} (δ : Bool) (h : j + 1 < k) :
    Nonempty ((coloredCube k).coloredPiece δ j) :=
  ⟨⟨(fun _ => 0 : Fin _ → unitInterval), h⟩⟩

end Cube

open InnerProductSpace

/-- `ξ ↦ (ξ, 0)` (A.35): the first `n` coordinates are `ξ`, the new last one is `0`. -/
theorem boundaryInclusion_apply (n : ℕ) (ξ : 𝔼 n) (i : Fin n) :
    EuclideanSpace.boundaryInclusion n ξ (Fin.castSucc i) = ξ i ∧
      EuclideanSpace.boundaryInclusion n ξ (Fin.last n) = 0 := by
  simp [EuclideanSpace.boundaryInclusion]

/-- The reflection of `ℝⁿ⁺¹` in the last coordinate. -/
def lastReflection (n : ℕ) : 𝔼 (n + 1) ≃ₗᵢ[ℝ] 𝔼 (n + 1) :=
  Submodule.reflection (ℝ ∙ EuclideanSpace.single (Fin.last n) (1 : ℝ))ᗮ

/-- The identity frame of `ℝⁿ⁺¹`. -/
def idFrame (n : ℕ) : Stiefel (n + 1) (𝔼 (n + 1)) :=
  ⟨ContinuousLinearMap.id ℝ _, isometry_id⟩

/-- The reflected frame. -/
def reflFrame (n : ℕ) : Stiefel (n + 1) (𝔼 (n + 1)) :=
  ⟨(lastReflection n).toContinuousLinearEquiv.toContinuousLinearMap, (lastReflection n).isometry⟩

/-- Non-instance: the identity and reflected frames agree in `Gr_{n+1}` but not in `Gr̃_n`, which
remembers the normal `f(eₙ)`. -/
theorem reflFrame_grassmannian (n : ℕ) :
    (Quotient.mk _ (idFrame n) : Grassmannian (n + 1) (𝔼 (n + 1))) = Quotient.mk _ (reflFrame n) ∧
      (idFrame n).toBoundaryGrassmannian ≠ (reflFrame n).toBoundaryGrassmannian := by
  refine ⟨Quotient.sound ⟨lastReflection n, Subgroup.mem_top _, rfl⟩, fun h => ?_⟩
  obtain ⟨A, hA, hA'⟩ := Quotient.exact h
  have hA'' : A (EuclideanSpace.single (Fin.last n) 1) = EuclideanSpace.single (Fin.last n) 1 := hA
  have h3 : lastReflection n (EuclideanSpace.single (Fin.last n) 1) =
      A (EuclideanSpace.single (Fin.last n) 1) := congrFun hA' _
  rw [hA'', lastReflection, Submodule.reflection_orthogonalComplement_singleton_eq_neg] at h3
  have h4 := congrArg (fun v : 𝔼 (n + 1) => v (Fin.last n)) h3
  norm_num at h4

/-- Characterisation: `ρ_{n-1}(f)` determines the normal `f(eₙ)`. -/
theorem apply_last_eq_of_toBoundaryGrassmannian_eq {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : Stiefel (n + 1) H}
    (h : f.toBoundaryGrassmannian = g.toBoundaryGrassmannian) :
    f.1 (EuclideanSpace.single (Fin.last n) 1) = g.1 (EuclideanSpace.single (Fin.last n) 1) := by
  obtain ⟨A, hA, hA'⟩ := Quotient.exact h
  have hA'' : A (EuclideanSpace.single (Fin.last n) 1) = EuclideanSpace.single (Fin.last n) 1 := hA
  have h3 : g.1 (EuclideanSpace.single (Fin.last n) 1) =
      f.1 (A (EuclideanSpace.single (Fin.last n) 1)) := congrFun hA' _
  rw [h3, hA'']

/-- Characterisation: forgetting the normal sends `ρ_{n-1}(f) = [f]` to `[f ∘ ι]`, whichever
representative of `[f]` is used (an `A` fixing `eₙ` preserves `ℝⁿ × 0`). -/
theorem forget_toBoundaryGrassmannian {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : Stiefel (n + 1) H) :
    f.toBoundaryGrassmannian.forget = Quotient.mk _
      ⟨f.1.comp (EuclideanSpace.boundaryInclusion n).toContinuousLinearMap,
        f.2.comp (EuclideanSpace.boundaryInclusion n).isometry⟩ := by
  obtain ⟨A, hA, h⟩ :=
    Quotient.mk_out (s := Stiefel.orbitSetoid (H := H) (boundaryOrthogonalSubgroup n)) f
  refine Quotient.sound ?_
  set ι := EuclideanSpace.boundaryInclusion n
  have hA' : A (EuclideanSpace.single (Fin.last n) 1) = EuclideanSpace.single (Fin.last n) 1 :=
    hA
  have hlast (ξ : 𝔼 n) : A (ι ξ) (Fin.last n) = 0 := by
    have h := A.inner_map_map (EuclideanSpace.single (Fin.last n) 1) (ι ξ)
    rw [hA', EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at h
    simpa only [map_one, one_mul, ι, EuclideanSpace.boundaryInclusion, LinearIsometry.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Fin.snoc_last] using h
  let C : 𝔼 n →ₗ[ℝ] 𝔼 n :=
    { toFun := fun ξ => WithLp.toLp 2 fun i => A (ι ξ) (Fin.castSucc i)
      map_add' := fun ξ η => by ext i; simp only [map_add, PiLp.add_apply]
      map_smul' := fun c ξ => by
        ext i; simp only [map_smul, PiLp.smul_apply, RingHom.id_apply] }
  have hC (ξ : 𝔼 n) : ι (C ξ) = A (ι ξ) := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hlast]
      simp only [ι, EuclideanSpace.boundaryInclusion, LinearIsometry.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Fin.snoc_last]
    · simp only [ι, C, EuclideanSpace.boundaryInclusion, LinearIsometry.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Fin.snoc_castSucc]
  let B : 𝔼 n →ₗᵢ[ℝ] 𝔼 n :=
    ⟨C, fun ξ => by rw [← ι.norm_map, hC, A.norm_map, ι.norm_map]⟩
  refine ⟨B.toLinearIsometryEquiv rfl, Subgroup.mem_top _, funext fun ξ => ?_⟩
  show f.1 (ι ξ) = (Quotient.mk _ f).out.1 (ι (C ξ))
  rw [hC, h]; rfl

/-- The isometry of `ℝ²` swapping the two coordinates. -/
def swapCoords : 𝔼 2 ≃ₗᵢ[ℝ] 𝔼 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

/-- Test object: the frame `ξ ↦ (ξ, 0)` of the first coordinate line of `ℝ²`, in `St_1(ℝ²)`. -/
def lineFrame : Stiefel 1 (𝔼 2) :=
  ⟨(EuclideanSpace.boundaryInclusion 1).toContinuousLinearMap,
    (EuclideanSpace.boundaryInclusion 1).isometry⟩

/-- Test object: the frame `ξ ↦ (0, ξ)` of the second coordinate line of `ℝ²`, in `St_1(ℝ²)`. -/
def swapLineFrame : Stiefel 1 (𝔼 2) :=
  ⟨(swapCoords.toLinearIsometry.comp (EuclideanSpace.boundaryInclusion 1)).toContinuousLinearMap,
    (swapCoords.toLinearIsometry.comp (EuclideanSpace.boundaryInclusion 1)).isometry⟩

/-- The first line frame lands in the first coordinate line: its second coordinate vanishes. -/
theorem lineFrame_apply_one (ξ : 𝔼 1) : lineFrame.1 ξ 1 = 0 :=
  (boundaryInclusion_apply 1 ξ 0).2

/-- The swapped line frame carries `ξ` to the second coordinate. -/
theorem swapLineFrame_apply_one (ξ : 𝔼 1) : swapLineFrame.1 ξ 1 = ξ 0 :=
  (boundaryInclusion_apply 1 ξ 0).1

/-- Value check for `Gr̃_0(ℝ²) → Gr_1(ℝ²)`: the class of the line frame `ξ ↦ (ξ, 0)` goes to its
class in `Gr_1(ℝ²) = ℝP¹`, and the two coordinate lines of `ℝ²` go to different points of `ℝP¹`,
which rules out a constant (fallback) map.
Catalogue: qt-con-concrete-stiefel-grassmannian-model-of-n-framings-and-the-bo. -/
theorem toGrassmannian_lineFrame :
    BoundaryGrassmannian.toGrassmannian (Stiefel.toBoundaryGrassmannian (n := 0) lineFrame) =
        Quotient.mk _ lineFrame ∧
      BoundaryGrassmannian.toGrassmannian (Stiefel.toBoundaryGrassmannian (n := 0) lineFrame) ≠
        BoundaryGrassmannian.toGrassmannian
          (Stiefel.toBoundaryGrassmannian (n := 0) swapLineFrame) := by
  refine ⟨rfl, fun h => ?_⟩
  have h' : (Quotient.mk _ lineFrame : Grassmannian 1 (𝔼 2)) = Quotient.mk _ swapLineFrame := h
  obtain ⟨A, -, hA⟩ := Quotient.exact h'
  have h1 := congrArg (fun v : 𝔼 2 => v 1) (congrFun hA (EuclideanSpace.single 0 1))
  simp only [Function.comp_apply, swapLineFrame_apply_one, lineFrame_apply_one] at h1
  simp at h1

end ColoredSanity
