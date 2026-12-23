import Canon.Geometry.Manifold.Stratified.Bordism
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

noncomputable section

section

open Set Topology Manifold TopologicalSpace
open scoped Manifold ContDiff

/-- Not the library's main version. The structure of an `n`-dimensional stratified manifold with boundary with the boundary strata oriented with the outward normal first: a frame `(ν, dι e)`
of `M_{j+1}`, `ν` outward, is positive iff `e` is. -/
structure StratifiedManifoldWithBoundaryOld (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (HalfSpaceModel n) M] extends OrientedStrata halfSpaceModel M n where
  boundary_stratum (j : ℕ) : Subtype.val '' (halfSpaceModel j).boundary (toFiltration.stratum j) =
    toFiltration.stratum j ∩ (halfSpaceModel n).boundary M
  meets_interior : ∀ S ∈ toFiltration.strata, (S ∩ (halfSpaceModel n).interior M).Nonempty
  interior_isFrontierFinite :
    (toFiltration.restrict ((halfSpaceModel n).interior M)).IsFrontierFinite
  /-- Charts making `∂M` a topological `(n-1)`-manifold. -/
  boundaryCharts : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((halfSpaceModel n).boundary M)
  /-- The stratified boundary. -/
  boundary :
    OrientedStrata (H := fun j => EuclideanSpace ℝ (Fin j)) (fun j => 𝓡 j)
      ((halfSpaceModel n).boundary M) (n - 1)
  boundary_isFrontierFinite : boundary.IsFrontierFinite
  boundary_set (j : ℤ) : boundary.set j = Subtype.val ⁻¹' toFiltration.set (j + 1)
  boundary_incl (j : ℕ) : ∃ ι : boundary.stratum j → toFiltration.stratum (j + 1 : ℕ),
    (∀ y, (ι y : M) = y.1) ∧ IsSmoothEmbedding (𝓡 j) (halfSpaceModel (j + 1)) ∞ ι ∧
    ∀ y (c : Module.Basis (Fin (j + 1)) ℝ (TangentSpace (halfSpaceModel (j + 1)) (ι y)))
      (e : Module.Basis (Fin j) ℝ (TangentSpace (𝓡 j) y)),
      (∀ i, c i.succ = mfderiv (𝓡 j) (halfSpaceModel (j + 1)) ι y (e i)) →
      WithLp.ofLp (show EuclideanSpace ℝ (Fin (j + 1)) from c 0) 0 < 0 →
        (c.orientation = (orientation (j + 1)).toFun (ι y) ↔
          e.orientation = (boundary.orientation j).toFun y)

end

namespace StratifiedManifoldWithBoundaryOld

open Set Topology Manifold TopologicalSpace
open scoped Manifold ContDiff

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- As it stood:
With one chart for all points, a constant vector is a continuous section of `TM`. -/
theorem continuous_constSection [IsManifold I 1 M]
    (hc : ∀ x y : M, chartAt H x = chartAt H y)
    (w : E) : Continuous (fun x : M => (⟨x, w⟩ : TangentBundle I M)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => (FiberBundle.continuousAt_totalSpace E _).2
    ⟨continuousAt_id, ?_⟩
  refine (continuousAt_const (y := w)).congr (Filter.Eventually.of_forall fun x => ?_)
  show w = fderivWithin ℝ ((chartAt H x₀).extend I ∘ ((chartAt H x).extend I).symm) (range I)
    ((chartAt H x).extend I x) w
  rw [hc x₀ x]
  exact (tangentCoordChange_self (I := I) (mem_extChartAt_source x)).symm

/-- As it stood:
With one chart for all points, a basis `B` of the model orients `M` (the constant frame). -/
def constOrientation [IsManifold I 1 M] (hc : ∀ x y : M, chartAt H x = chartAt H y) {m : ℕ}
    (B : Module.Basis (Fin m) ℝ E) : TangentOrientation I M m where
  toFun _ := B.orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun i x => ⟨x, B i⟩,
    fun i => (continuous_constSection hc (B i)).continuousOn, true,
    fun _ _ => ⟨B, fun _ => ⟨rfl, rfl⟩, iff_of_true rfl rfl⟩⟩

end Helpers

/-- As it stood:
The single-chart manifold structure of an open embedding into the model. -/
theorem isManifold_singleton {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [Nonempty M]
    {f : M → H} (hf : IsOpenEmbedding f) :
    letI := hf.singletonChartedSpace; IsManifold I ∞ M :=
  letI := hf.singletonChartedSpace
  haveI := hf.singleton_hasGroupoid (contDiffGroupoid ∞ I)
  IsManifold.mk' I ∞ M

/-- As it stood:
`𝔼¹ × ℝ ≃ 𝔼²`, `(t, s) ↦ (s, t)`: the boundary line `x₀ = 0` and the normal direction. -/
def hpEquiv : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun p := !₂[p.2, p.1 0]
    invFun v := (!₂[v 1], v 0)
    map_add' p q := by ext i; fin_cases i <;> simp
    map_smul' a p := by ext i; fin_cases i <;> simp
    left_inv p := by
      ext i
      · fin_cases i; simp
      · simp
    right_inv v := by ext i; fin_cases i <;> simp }

/-- As it stood:
The map `hpEquiv`, pointwise. -/
theorem hpEquiv_apply (p : EuclideanSpace ℝ (Fin 1) × ℝ) : hpEquiv p = !₂[p.2, p.1 0] := rfl

/-- As it stood:
A map reading `z ↦ L z` in the extended charts is smooth, with differential `L`. -/
theorem contMDiff_of_extChartAt_linear {E E' H H' M M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    {f : M → M'} (hc : Continuous f) (L : E →L[ℝ] E')
    (hf : ∀ x y, extChartAt J (f x) (f y) = L (extChartAt I x y)) :
    ContMDiff I J ∞ f ∧ ∀ x v, (mfderiv I J f x v : E') = L v := by
  have key : ∀ x, writtenInExtChartAt I J x f =ᶠ[𝓝[range I] (extChartAt I x x)] L := fun x => by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
    simp only [writtenInExtChartAt, Function.comp_apply]
    rw [hf x, (extChartAt I x).right_inv hz]
  have hpt : ∀ x, writtenInExtChartAt I J x f (extChartAt I x x) = L (extChartAt I x x) :=
    fun x => by
      simp only [writtenInExtChartAt, Function.comp_apply]
      rw [extChartAt_to_inv, hf x]
  have hcont : ContMDiff I J ∞ f := fun x => contMDiffAt_iff.2 ⟨hc.continuousAt,
    L.contDiff.contDiffWithinAt.congr_of_eventuallyEq (key x) (hpt x)⟩
  refine ⟨hcont, fun x v => ?_⟩
  rw [((hcont x).mdifferentiableAt (by simp)).mfderiv, (key x).fderivWithin_eq (hpt x),
    L.hasFDerivWithinAt.fderivWithin
      (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))]
  rfl

/-- As it stood:
A filtration of a preconnected space whose strata are all empty or everything satisfies the
frontier and finiteness conditions. -/
theorem isFrontierFinite_of_stratum {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {m : ℕ} (F : Filtration X m) (h : ∀ j, F.stratum j = univ ∨ F.stratum j = ∅) :
    F.IsFrontierFinite := by
  have hsub : F.strata ⊆ {univ} := by
    rintro S ⟨j, x, hx, rfl⟩
    rcases h j with h | h
    · rw [h, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      rfl
    · rw [h] at hx
      exact absurd hx (notMem_empty x)
  refine ⟨fun S hS T hT _ => ?_, (finite_singleton _).subset hsub⟩
  rw [mem_singleton_iff.1 (hsub hS), mem_singleton_iff.1 (hsub hT), closure_univ]

/-- As it stood:
The half-plane charted on its own model `HalfSpaceModel 2`. -/
@[instance_reducible]
def halfPlaneChartedSpace : ChartedSpace (HalfSpaceModel 2) (EuclideanHalfSpace 2) :=
  chartedSpaceSelf (EuclideanHalfSpace 2)

attribute [local instance] halfPlaneChartedSpace

/-- As it stood:
Interior points of the half-plane: `x₀ > 0`. -/
theorem hp_mem_interior (x : EuclideanHalfSpace 2) :
    x ∈ (halfSpaceModel 2).interior (EuclideanHalfSpace 2) ↔ 0 < x.val 0 := by
  show (𝓡∂ 2) x ∈ interior (range (𝓡∂ 2)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- As it stood:
Boundary points of the half-plane: `x₀ = 0`. -/
theorem hp_mem_boundary (x : EuclideanHalfSpace 2) :
    x ∈ (halfSpaceModel 2).boundary (EuclideanHalfSpace 2) ↔ x.val 0 = 0 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, hp_mem_interior]
  exact ⟨fun h => le_antisymm (not_lt.1 h) x.2, fun h => by rw [h]; exact lt_irrefl 0⟩

/-- As it stood:
The filtration sets `F_0 = F_1 = ∅ ⊆ F_2 = {x₀ ≥ 0}`. -/
def hpSet (j : ℤ) : Set (EuclideanHalfSpace 2) := if j < 2 then ∅ else univ

/-- As it stood:
The trivial filtration of the half-plane: a single `2`-stratum. -/
def hpFiltration : Filtration (EuclideanHalfSpace 2) 2 where
  set := hpSet
  monotone a b hab := by
    simp only [hpSet]
    split_ifs <;> first | exact empty_subset _ | exact subset_univ _ | exact subset_rfl |
      (exfalso; omega)
  set_neg_one := by simp [hpSet]
  set_top := by simp [hpSet]

/-- As it stood:
The strata of the trivial filtration. -/
theorem hpFiltration_stratum (j : ℤ) :
    hpFiltration.stratum j = if j = 2 then univ else ∅ := by
  simp only [Filtration.stratum, hpFiltration, hpSet]
  split_ifs <;> first | omega | simp

/-- As it stood:
Every point lies in the `2`-stratum. -/
theorem mem_hpFiltration_stratum_two (x : EuclideanHalfSpace 2) :
    x ∈ hpFiltration.stratum ((2 : ℕ) : ℤ) := by
  rw [hpFiltration_stratum]; simp

/-- As it stood:
The other strata are empty. -/
theorem isEmpty_hpFiltration_stratum {j : ℕ} (hj : j ≠ 2) :
    IsEmpty (hpFiltration.stratum j) :=
  ⟨fun x => by
    have := (Set.ext_iff.1 (hpFiltration_stratum _) x.1).1 x.2
    rw [if_neg (by omega)] at this
    exact this⟩

/-- As it stood:
The `0`-stratum is empty. -/
instance : IsEmpty (hpFiltration.stratum ((0 : ℕ) : ℤ)) :=
  isEmpty_hpFiltration_stratum (by omega)

/-- As it stood:
The `1`-stratum is empty. -/
instance : IsEmpty (hpFiltration.stratum ((1 : ℕ) : ℤ)) :=
  isEmpty_hpFiltration_stratum (by omega)

/-- As it stood:
The strata above `2` are empty. -/
instance (j : ℕ) : IsEmpty (hpFiltration.stratum ((j + 3 : ℕ) : ℤ)) :=
  isEmpty_hpFiltration_stratum (by omega)

/-- As it stood:
The `2`-stratum is not empty. -/
instance : Nonempty (hpFiltration.stratum ((2 : ℕ) : ℤ)) :=
  ⟨⟨⟨0, le_rfl⟩, mem_hpFiltration_stratum_two _⟩⟩

/-- As it stood:
The `2`-stratum is open in the model. -/
theorem isOpenEmbedding_hpTwo :
    IsOpenEmbedding (fun x : hpFiltration.stratum ((2 : ℕ) : ℤ) => (x.1 : HalfSpaceModel 2)) :=
  IsOpen.isOpenEmbedding_subtypeVal (by rw [hpFiltration_stratum]; simp)

/-- As it stood:
The charts of the strata: the `2`-stratum charted by its inclusion. -/
@[instance_reducible]
def hpCharts : ∀ j : ℕ, ChartedSpace (HalfSpaceModel j) (hpFiltration.stratum j)
  | 0 => ChartedSpace.empty _ _
  | 1 => ChartedSpace.empty _ _
  | 2 => isOpenEmbedding_hpTwo.singletonChartedSpace
  | _ + 3 => ChartedSpace.empty _ _

/-- As it stood:
The strata are smooth. -/
theorem hpIsManifold : ∀ j : ℕ, letI := hpCharts j
    IsManifold (halfSpaceModel j) ∞ (hpFiltration.stratum j)
  | 0 => letI := hpCharts 0; IsManifold.empty ∞
  | 1 => letI := hpCharts 1; IsManifold.empty ∞
  | 2 => isManifold_singleton (I := halfSpaceModel 2) isOpenEmbedding_hpTwo
  | j + 3 => letI := hpCharts (j + 3); IsManifold.empty ∞

/-- As it stood:
The half-plane oriented as `ℝ²`. -/
def hpOrientation : ∀ j : ℕ, letI := hpCharts j; haveI := hpIsManifold j
    TangentOrientation (halfSpaceModel j) (hpFiltration.stratum j) j
  | 0 => letI := hpCharts 0; haveI := hpIsManifold 0
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | 1 => letI := hpCharts 1; haveI := hpIsManifold 1
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | 2 => letI := hpCharts 2; haveI := hpIsManifold 2
    constOrientation (fun _ _ => rfl) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  | j + 3 => letI := hpCharts (j + 3); haveI := hpIsManifold (j + 3)
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- As it stood:
The boundary line `{x₀ = 0}` of the half-plane, charted by `x₁`. -/
def hpBdHomeo : (halfSpaceModel 2).boundary (EuclideanHalfSpace 2) ≃ₜ EuclideanSpace ℝ (Fin 1)
    where
  toFun y := (hpEquiv.symm y.1.val).1
  invFun t := ⟨⟨hpEquiv (t, 0), by simp [hpEquiv_apply]⟩,
    (hp_mem_boundary _).2 (by simp [hpEquiv_apply])⟩
  left_inv y := by
    have h0 := (hp_mem_boundary _).1 y.2
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i
    · simpa [hpEquiv_apply] using h0.symm
    · rfl
  right_inv t := by
    ext i
    fin_cases i
    rfl
  continuous_toFun := continuous_fst.comp
    (hpEquiv.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
    (hpEquiv.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ => by simp [hpEquiv_apply]) fun _ => (hp_mem_boundary _).2 (by simp [hpEquiv_apply])

/-- As it stood:
The inverse of `hpEquiv`, pointwise. -/
theorem hpEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 2)) : hpEquiv.symm v = (!₂[v 1], v 0) :=
  rfl

/-- As it stood:
The boundary line is not empty. -/
instance : Nonempty ((halfSpaceModel 2).boundary (EuclideanHalfSpace 2)) :=
  ⟨hpBdHomeo.symm 0⟩

/-- As it stood:
The boundary's filtration: `∂M ∩ F_{j+1}`. -/
def hpBdFiltration :
    Filtration ((halfSpaceModel 2).boundary (EuclideanHalfSpace 2)) (2 - 1) where
  set j := Subtype.val ⁻¹' hpSet (j + 1)
  monotone a b hab := preimage_mono (hpFiltration.monotone (by omega : a + 1 ≤ b + 1))
  set_neg_one := by simp [hpSet]
  set_top := by simp [hpSet]

/-- As it stood:
The strata of the boundary's filtration. -/
theorem hpBdFiltration_stratum (j : ℤ) :
    hpBdFiltration.stratum j = if j = 1 then univ else ∅ := by
  simp only [Filtration.stratum, hpBdFiltration, hpSet]
  split_ifs <;> first | omega | simp

/-- As it stood:
The boundary's strata other than the `1`-stratum are empty. -/
theorem isEmpty_hpBdFiltration_stratum {j : ℕ} (hj : j ≠ 1) :
    IsEmpty (hpBdFiltration.stratum j) :=
  ⟨fun x => by
    have := (Set.ext_iff.1 (hpBdFiltration_stratum _) x.1).1 x.2
    rw [if_neg (by omega)] at this
    exact this⟩

/-- As it stood:
The boundary's `0`-stratum is empty. -/
instance : IsEmpty (hpBdFiltration.stratum ((0 : ℕ) : ℤ)) :=
  isEmpty_hpBdFiltration_stratum (by omega)

/-- As it stood:
The boundary's strata above `1` are empty. -/
instance (j : ℕ) : IsEmpty (hpBdFiltration.stratum ((j + 2 : ℕ) : ℤ)) :=
  isEmpty_hpBdFiltration_stratum (by omega)

/-- As it stood:
The boundary's `1`-stratum is not empty. -/
instance : Nonempty (hpBdFiltration.stratum ((1 : ℕ) : ℤ)) :=
  ⟨⟨hpBdHomeo.symm 0, by rw [hpBdFiltration_stratum]; simp⟩⟩

/-- As it stood:
The boundary's `1`-stratum, charted by `x₁`, is an open embedding. -/
theorem isOpenEmbedding_hpBdOne :
    IsOpenEmbedding (fun y : hpBdFiltration.stratum ((1 : ℕ) : ℤ) => hpBdHomeo y.1) :=
  hpBdHomeo.isOpenEmbedding.comp
    (IsOpen.isOpenEmbedding_subtypeVal (by rw [hpBdFiltration_stratum]; simp))

/-- As it stood:
The charts of the boundary's strata: the line charted by `x₁`. -/
@[instance_reducible]
def hpBdCharts : ∀ j : ℕ, ChartedSpace (EuclideanSpace ℝ (Fin j)) (hpBdFiltration.stratum j)
  | 0 => ChartedSpace.empty _ _
  | 1 => isOpenEmbedding_hpBdOne.singletonChartedSpace
  | _ + 2 => ChartedSpace.empty _ _

/-- As it stood:
The boundary's strata are smooth. -/
theorem hpBdIsManifold : ∀ j : ℕ, letI := hpBdCharts j
    IsManifold (𝓡 j) ∞ (hpBdFiltration.stratum j)
  | 0 => letI := hpBdCharts 0; IsManifold.empty ∞
  | 1 => isManifold_singleton isOpenEmbedding_hpBdOne
  | j + 2 => letI := hpBdCharts (j + 2); IsManifold.empty ∞

/-- As it stood:
The boundary line oriented by `-∂/∂x₁` (outward normal `-e₀` first). -/
def hpBdOrientation : ∀ j : ℕ, letI := hpBdCharts j; haveI := hpBdIsManifold j
    TangentOrientation (𝓡 j) (hpBdFiltration.stratum j) j
  | 0 => letI := hpBdCharts 0; haveI := hpBdIsManifold 0
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | 1 => letI := hpBdCharts 1; haveI := hpBdIsManifold 1
    (constOrientation (fun _ _ => rfl) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis).neg
  | j + 2 => letI := hpBdCharts (j + 2); haveI := hpBdIsManifold (j + 2)
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- As it stood:
The stratified boundary line, oriented by `-∂/∂x₁`. -/
def hpBdStrata : OrientedStrata (H := fun j => EuclideanSpace ℝ (Fin j)) (fun j => 𝓡 j)
    ((halfSpaceModel 2).boundary (EuclideanHalfSpace 2)) (2 - 1) where
  toFiltration := hpBdFiltration
  chartedSpace := hpBdCharts
  isManifold := hpBdIsManifold
  orientation := hpBdOrientation

/-- As it stood:
Every stratum of the half-plane meets its interior. -/
theorem hp_meets_interior : ∀ S ∈ hpFiltration.strata,
    (S ∩ (halfSpaceModel 2).interior (EuclideanHalfSpace 2)).Nonempty := by
  rintro S ⟨j, x, hx, rfl⟩
  rw [hpFiltration_stratum] at hx ⊢
  split_ifs at hx ⊢
  · rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ, univ_inter]
    exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, (hp_mem_interior _).2 (by simp)⟩
  · exact absurd hx (notMem_empty x)

/-- As it stood:
The interior of the half-plane is preconnected. -/
theorem hp_interior_preconnected :
    PreconnectedSpace ((halfSpaceModel 2).interior (EuclideanHalfSpace 2)) := by
  rw [← isPreconnected_iff_preconnectedSpace]
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have : Subtype.val '' (halfSpaceModel 2).interior (EuclideanHalfSpace 2) =
      {y : EuclideanSpace ℝ (Fin 2) |
        0 < (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hp_mem_interior x).1 hx
    · intro hy
      exact ⟨⟨y, le_of_lt hy⟩, (hp_mem_interior _).2 hy, rfl⟩
  have h := (convex_halfSpace_gt
    (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap.isLinear 0).isPreconnected
  exact this ▸ h

/-- As it stood:
The interior's filtration satisfies the frontier and finiteness conditions. -/
theorem hp_interior_isFrontierFinite :
    (hpFiltration.restrict ((halfSpaceModel 2).interior (EuclideanHalfSpace 2))).IsFrontierFinite :=
  haveI := hp_interior_preconnected
  isFrontierFinite_of_stratum _ fun j => by
    show Subtype.val ⁻¹' hpFiltration.stratum j = _ ∨ Subtype.val ⁻¹' hpFiltration.stratum j = _
    rw [hpFiltration_stratum]
    split_ifs
    · exact Or.inl preimage_univ
    · exact Or.inr preimage_empty

/-- As it stood:
The boundary's filtration satisfies the frontier and finiteness conditions. -/
theorem hp_boundary_isFrontierFinite : hpBdStrata.IsFrontierFinite :=
  haveI : PreconnectedSpace ((halfSpaceModel 2).boundary (EuclideanHalfSpace 2)) :=
    hpBdHomeo.symm.surjective.denseRange.preconnectedSpace hpBdHomeo.symm.continuous
  isFrontierFinite_of_stratum hpBdFiltration fun j => by
    rw [hpBdFiltration_stratum]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- As it stood:
With the outward normal `c₀` (`c₀ 0 < 0`) first and `c₁ = (0, e₀)`, `c` is positive iff `e` is
negative: the boundary line is oriented by `-∂/∂x₁`. -/
theorem hp_orientation_iff (c : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) (hc1 : c 1 = hpEquiv (e 0, 0))
    (hneg : c 0 0 < 0) :
    c.orientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation ↔
      e.orientation = -(EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation := by
  have ha : e 0 0 ≠ 0 := fun h => e.ne_zero 0 (by ext i; fin_cases i; exact h)
  have hdetc : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det c = c 0 0 * e 0 0 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, hc1, hpEquiv_apply]
  have hdete : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det e = e 0 0 := by
    rw [Module.Basis.det_apply, Matrix.det_unique]
    simp [Module.Basis.toMatrix_apply]
  have h1 : c.orientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation ↔
      0 < c 0 0 * e 0 0 := by
    rw [← hdetc]
    exact eq_comm.trans ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation_eq_iff_det_pos c)
  have h2 : e.orientation = -(EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation ↔
      ¬ 0 < e 0 0 := by
    rw [← hdete, ← (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation_eq_iff_det_pos e,
      ← Orientation.ne_iff_eq_neg _ _ (by simp), ne_comm]
  refine h1.trans (Iff.trans ?_ h2.symm)
  constructor
  · intro h h'
    nlinarith
  · intro h
    rcases lt_or_gt_of_ne ha with h' | h'
    · nlinarith
    · exact absurd h' h

/-- Not the library's main version. The closed half-plane `{x₀ ≥ 0}`, trivially stratified (one `2`-stratum
oriented as `ℝ²`), its boundary the line `{x₀ = 0}` charted by `x₁` and oriented by `-∂/∂x₁`
(outward normal first). -/
def halfPlaneOld : StratifiedManifoldWithBoundaryOld 2 (EuclideanHalfSpace 2) where
  toFiltration := hpFiltration
  chartedSpace := hpCharts
  isManifold := hpIsManifold
  orientation := hpOrientation
  boundary_stratum j := by
    rcases j with _ | _ | _ | j
    · ext x
      exact ⟨fun ⟨p, _, _⟩ => isEmptyElim p, fun ⟨h, _⟩ =>
        isEmptyElim (⟨x, h⟩ : hpFiltration.stratum ((0 : ℕ) : ℤ))⟩
    · ext x
      exact ⟨fun ⟨p, _, _⟩ => (isEmpty_hpFiltration_stratum (j := 1) (by omega)).elim p,
        fun ⟨h, _⟩ => isEmptyElim (⟨x, h⟩ : hpFiltration.stratum ((1 : ℕ) : ℤ))⟩
    · ext x
      exact ⟨fun ⟨p, hp, hpx⟩ => hpx ▸ ⟨p.2, hp⟩, fun ⟨h, hb⟩ => ⟨⟨x, h⟩, hb, rfl⟩⟩
    · ext x
      exact ⟨fun ⟨p, _, _⟩ => isEmptyElim p, fun ⟨h, _⟩ =>
        isEmptyElim (⟨x, h⟩ : hpFiltration.stratum ((j + 3 : ℕ) : ℤ))⟩
  meets_interior := hp_meets_interior
  interior_isFrontierFinite := hp_interior_isFrontierFinite
  boundaryCharts := hpBdHomeo.isOpenEmbedding.singletonChartedSpace
  boundary := hpBdStrata
  boundary_isFrontierFinite := hp_boundary_isFrontierFinite
  boundary_set _ := rfl
  boundary_incl j := by
    rcases j with _ | _ | j
    · have _ : IsEmpty (hpBdStrata.stratum ((0 : ℕ) : ℤ)) :=
        inferInstanceAs (IsEmpty (hpBdFiltration.stratum ((0 : ℕ) : ℤ)))
      have _ : IsEmpty (hpFiltration.stratum ((0 + 1 : ℕ) : ℤ)) :=
        isEmpty_hpFiltration_stratum (by omega)
      let _ : ChartedSpace (HalfSpaceModel (0 + 1))
          (hpFiltration.stratum ((0 + 1 : ℕ) : ℤ)) := hpCharts 1
      exact ⟨fun y => isEmptyElim y, fun y => isEmptyElim y,
        ⟨⟨ℝ, inferInstance, inferInstance, fun y => isEmptyElim y⟩, IsEmbedding.of_subsingleton _⟩,
        fun y => isEmptyElim y⟩
    · let _ : ChartedSpace (HalfSpaceModel (1 + 1)) (hpFiltration.stratum ((1 + 1 : ℕ) : ℤ)) :=
        hpCharts 2
      have _ : IsManifold (halfSpaceModel (1 + 1)) ∞ (hpFiltration.stratum ((1 + 1 : ℕ) : ℤ)) :=
        hpIsManifold 2
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (hpBdStrata.stratum ((1 : ℕ) : ℤ)) :=
        hpBdCharts 1
      have _ : IsManifold (𝓡 1) ∞ (hpBdStrata.stratum ((1 : ℕ) : ℤ)) := hpBdIsManifold 1
      let ι : hpBdStrata.stratum ((1 : ℕ) : ℤ) → hpFiltration.stratum ((1 + 1 : ℕ) : ℤ) :=
        fun y => ⟨y.1.1, mem_hpFiltration_stratum_two _⟩
      let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (hpEquiv : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (ContinuousLinearMap.inl ℝ _ _)
      have hf : ∀ y z, extChartAt (halfSpaceModel (1 + 1)) (ι y) (ι z) =
          L (extChartAt (𝓡 1) y z) := fun y z => by
        have h0 := (hp_mem_boundary _).1 z.1.2
        show z.1.1.val = hpEquiv (hpBdHomeo z.1, 0)
        ext i
        fin_cases i
        · simpa [hpEquiv_apply] using h0
        · simp [hpEquiv_apply, hpEquiv_symm_apply, hpBdHomeo]
      have hcont : Continuous ι :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      obtain ⟨_, hd⟩ := contMDiff_of_extChartAt_linear hcont L hf
      refine ⟨ι, fun _ => rfl, ⟨⟨ℝ, inferInstance, inferInstance, fun y => ?_⟩,
        IsEmbedding.of_comp hcont continuous_subtype_val
          (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
            IsEmbedding (Subtype.val ∘ Subtype.val :
              hpBdStrata.stratum ((1 : ℕ) : ℤ) → EuclideanHalfSpace 2))⟩, ?_⟩
      · refine IsImmersionAtOfComplement.mk_of_charts hpEquiv
          (chartAt (EuclideanSpace ℝ (Fin 1)) y)
          (chartAt (HalfSpaceModel (1 + 1)) (ι y)) (mem_chart_source _ _)
          (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
          (IsManifold.chart_mem_maximalAtlas _) (fun z _ =>
            show ι z ∈ (chartAt (HalfSpaceModel (1 + 1)) (ι z)).source from
              mem_chart_source _ _) ?_
        intro u hu
        exact (hf y _).trans (congrArg L ((extChartAt (𝓡 1) y).right_inv hu))
      · intro y c e hce hneg
        exact hp_orientation_iff c e ((hce 0).trans (hd y (e 0))) hneg
    · have _ : IsEmpty (hpBdStrata.stratum ((j + 2 : ℕ) : ℤ)) :=
        inferInstanceAs (IsEmpty (hpBdFiltration.stratum ((j + 2 : ℕ) : ℤ)))
      let _ : ChartedSpace (HalfSpaceModel (j + 2 + 1))
          (hpFiltration.stratum ((j + 2 + 1 : ℕ) : ℤ)) := hpCharts (j + 3)
      exact ⟨fun y => isEmptyElim y, fun y => isEmptyElim y,
        ⟨⟨ℝ, inferInstance, inferInstance, fun y => isEmptyElim y⟩, IsEmbedding.of_subsingleton _⟩,
        fun y => isEmptyElim y⟩

/-- As it stood:
The proposition at boundary dimension `j = 1`: the trivially stratified closed half-plane
`{x₀ ≥ 0}`, its `2`-stratum charted by the inclusion and oriented as `ℝ²`, is a stratified manifold
with boundary whose boundary line `{x₀ = 0}`, charted by `x₁`, is oriented by `-∂/∂x₁` (outward
normal `-e₀` first, CMS p. 7; the outward normal last would give `+∂/∂x₁`). -/
theorem exists_halfPlane_old :
    ∃ S : StratifiedManifoldWithBoundaryOld 2 (EuclideanHalfSpace 2),
      S.stratum ((2 : ℕ) : ℤ) = univ ∧ S.boundary.stratum ((1 : ℕ) : ℤ) = univ ∧
      (∀ x z : S.stratum ((2 : ℕ) : ℤ),
        extChartAt (halfSpaceModel 2) x z = (z.1.val : EuclideanSpace ℝ (Fin 2))) ∧
      (∀ y z : S.boundary.stratum ((1 : ℕ) : ℤ),
        extChartAt (𝓡 1) y z 0 = (z.1.1.val : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ x, (S.orientation 2).toFun x = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) ∧
      ∀ y, (S.boundary.orientation 1).toFun y =
        -(EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation :=
  ⟨halfPlaneOld, (hpFiltration_stratum _).trans (if_pos (by simp)),
    (hpBdFiltration_stratum _).trans (if_pos (by simp)), fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

end StratifiedManifoldWithBoundaryOld

end
