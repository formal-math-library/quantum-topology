/-
Manifolds with corners on a quadrant: manifolds of depth zero, and the interval.
-/
import Canon.Geometry.Manifold.Bordism.Corners.Depth
import Canon.Manifold.Orientation.Interval

/-!
# Closed manifolds and the interval as manifolds with corners on a quadrant

The boundary data `Bordism.DepthMorphism` of a manifold with corners modelled on a quadrant
`ℝ^k_+` are built here in the two simplest cases.

* A manifold all of whose points have corner index `0` has empty boundary, and the data of depth
  `0`, with no pieces at all, fit it (`Bordism.Corners.closedMorphism`). This covers the empty
  manifold and the point `ℝ^0_+`.
* The interval `[0, 1]` is charted on the quadrant `ℝ^1_+` by Mathlib's two charts `s ↦ s` and
  `s ↦ 1 - s`, followed by the identification of the half line `{x₀ ≥ 0}` with `ℝ^1_+`. It is a
  smooth manifold with corners of depth `1`, its boundary is `{0, 1}`, and the two end points are
  its source and target pieces (`Bordism.Corners.intervalMorphism`). The changes of
  coordinates of its tangent bundle are those of Mathlib's structure on the half line
  (`Bordism.Corners.tangentCoordChange_Icc`), so the standard orientation of the segment
  is an orientation for the quadrant model as well (`Bordism.Corners.intervalOrientation`).

The charts of `[0, 1]` and of the empty manifold on a quadrant are not global instances: a file
that uses them makes `Bordism.Corners.iccCharted`, `Bordism.Corners.isManifold_Icc`,
`Bordism.Corners.emptyCharted` and `Bordism.Corners.emptyIsManifold` local instances.
-/

open Set Function Manifold ChartedSpace Filter Topology
open scoped ContDiff

noncomputable section

namespace ChartedSpace

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- The corner index of a point of a manifold modelled on `ℝ^m_+` is at most `m`. -/
theorem cornerIndex_le (x : X) : cornerIndex (m := m) x ≤ m := by
  unfold cornerIndex OpenPartialHomeomorph.cornerIndex
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The corner indices of the points of a manifold modelled on `ℝ^m_+` are bounded. -/
theorem bddAbove_cornerIndex : BddAbove (range fun x : X => cornerIndex (m := m) x) :=
  ⟨m, by rintro _ ⟨x, rfl⟩; exact cornerIndex_le x⟩

/-- In a manifold of depth `0` every point has corner index `0`. -/
theorem mem_depthStratum_zero (h : depth (m := m) X ≤ 0) (x : X) :
    x ∈ depthStratum (m := m) X 0 :=
  Nat.le_zero.1 ((le_ciSup bddAbove_cornerIndex x).trans h)

/-- A manifold of depth `0` has empty boundary. -/
theorem cornerBoundary_eq_empty_of_depth_le_zero (h : depth (m := m) X ≤ 0) :
    cornerBoundary (m := m) X = ∅ := by
  have hs : depthStratum (m := m) X 1 = ∅ :=
    eq_empty_of_forall_notMem fun x hx => by
      have h0 : cornerIndex (m := m) x = 0 := mem_depthStratum_zero h x
      have h1 : cornerIndex (m := m) x = 1 := hx
      omega
  rw [cornerBoundary, depthFiltration, hs, closure_empty]

/-- Below dimension `1` there are no points of positive corner index, so the boundary is
empty. -/
theorem cornerBoundary_eq_empty_of_lt_one (hm : m < 1) : cornerBoundary (m := m) X = ∅ :=
  cornerBoundary_eq_empty_of_depth_le_zero
    (ciSup_le' fun x => (cornerIndex_le x).trans (Nat.lt_one_iff.1 hm).le)

end ChartedSpace

namespace Bordism

namespace Corners

/-- The empty manifold, charted on the quadrant `ℝ^q_+`. -/
abbrev emptyCharted (q : ℕ) : ChartedSpace (EuclideanQuadrant q) PEmpty :=
  ChartedSpace.empty _ _

attribute [local instance] emptyCharted

/-- The empty manifold is a smooth manifold with corners on every quadrant. -/
theorem emptyIsManifold (q : ℕ) :
    IsManifold (modelWithCornersEuclideanQuadrant q) ∞ PEmpty :=
  IsManifold.empty _

attribute [local instance] emptyIsManifold

/-- A compact Hausdorff smooth manifold with corners all of whose points have corner index `0`,
with the boundary data of depth `0`: there are no pieces. -/
def closedMorphism (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant k) X] [IsManifold (modelWithCornersEuclideanQuadrant k) ∞ X]
    [CompactSpace X] [T2Space X] (hX : depth (m := k) X ≤ 0) : DepthMorphism n k 0 X where
  pos_n := hn
  k_le_n := hk
  d_le_k := Nat.zero_le _
  depth_le := hX
  piece _ _ := PEmpty
  topologicalSpace _ _ := inferInstance
  chartedSpace _ _ := inferInstance
  isManifold _ _ := inferInstance
  compactSpace _ _ := inferInstance
  t2Space _ _ := inferInstance
  depth_piece_le _ _ := ciSup_le' fun x => x.elim
  isEmpty_piece _ _ _ := inferInstance
  nonempty_top h := absurd h (Nat.lt_irrefl 0)
  ψ _ _ p := p.2.elim
  ψPiece _ _ _ _ p := p.2.elim
  isSmoothEmbedding_ψ _ _ :=
    ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun p => p.2.elim⟩,
      IsEmbedding.of_subsingleton _⟩
  isSmoothEmbedding_ψPiece _ _ _ _ :=
    ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun p => p.2.elim⟩,
      IsEmbedding.of_subsingleton _⟩
  isBoundaryDecomposition :=
    ⟨fun _ _ _ => Set.disjoint_left.2 fun _ ⟨p, _, _⟩ => p.2.elim, by
      rw [cornerBoundary_eq_empty_of_depth_le_zero hX]
      exact iUnion_eq_empty.2 fun _ => image_eq_empty.2
        (eq_empty_of_forall_notMem fun p _ => p.2.elim)⟩
  isBoundaryDecomposition_piece _ _ :=
    ⟨fun _ _ _ => Set.disjoint_left.2 fun x => x.elim, Set.ext fun x => x.elim⟩
  ψ_ψPiece _ _ _ _ _ _ z := z.elim


/-- The half line as the half space `{x₀ ≥ 0}` and as the quadrant `ℝ^1_+`. -/
def halfSpaceEquivQuadrant : EuclideanHalfSpace 1 ≃ₜ EuclideanQuadrant 1 where
  toFun x := ⟨x.1, fun i => by rw [Subsingleton.elim i 0]; exact x.2⟩
  invFun x := ⟨x.1, x.2 0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The half line `{x₀ ≥ 0}`, charted on the quadrant `ℝ^1_+` by the identification. -/
abbrev halfSpaceCharted : ChartedSpace (EuclideanQuadrant 1) (EuclideanHalfSpace 1) :=
  halfSpaceEquivQuadrant.isOpenEmbedding.singletonChartedSpace

attribute [local instance] halfSpaceCharted

/-- `[0, 1]` charted on `ℝ^1_+`: Mathlib's two charts, followed by the identification. -/
abbrev iccCharted : ChartedSpace (EuclideanQuadrant 1) (Icc (0 : ℝ) 1) :=
  ChartedSpace.comp _ (EuclideanHalfSpace 1) _

attribute [local instance] iccCharted

/-- The chart of `[0, 1]` at `z`, in `ℝ^1_+`: `s ↦ s` away from `1`, `s ↦ 1 - s` at `1`. -/
theorem chartAt_Icc_apply (z : Icc (0 : ℝ) 1) (i : Fin 1) :
    (chartAt (EuclideanQuadrant 1) z z).1 i = if (z : ℝ) < 1 then (z : ℝ) - 0 else 1 - z := by
  show ((chartAt (EuclideanHalfSpace 1) z) z).1 i = _
  rw [Icc_chartedSpaceChartAt]; split_ifs <;> rfl

/-- The corner index of a point of `[0, 1]`: `1` at the two end points, `0` elsewhere. -/
theorem cornerIndex_Icc (z : Icc (0 : ℝ) 1) :
    cornerIndex (m := 1) z = if (z : ℝ) = 0 ∨ (z : ℝ) = 1 then 1 else 0 := by
  have h0 := z.2.1
  have h1 := z.2.2
  simp only [cornerIndex, OpenPartialHomeomorph.cornerIndex, chartAt_Icc_apply,
    Finset.univ_unique, Finset.filter_singleton]
  by_cases hz : (z : ℝ) < 1
  · by_cases hz0 : (z : ℝ) = 0 <;> simp [hz, hz0, hz.ne]
  · have : (z : ℝ) = 1 := le_antisymm h1 (not_lt.1 hz)
    simp [this]

/-- The single chart of `{x₀ ≥ 0}` in `ℝ^1_+`. -/
abbrev halfSpaceChart : OpenPartialHomeomorph (EuclideanHalfSpace 1) (EuclideanQuadrant 1) :=
  chartAt (EuclideanQuadrant 1) (0 : EuclideanHalfSpace 1)

/-- The inverse of the single chart is the inverse homeomorphism. -/
theorem halfSpaceChart_symm (z : EuclideanQuadrant 1) :
    (halfSpaceEquivQuadrant.isOpenEmbedding.toOpenPartialHomeomorph _).symm z =
      halfSpaceEquivQuadrant.symm z := by
  conv_lhs => rw [← halfSpaceEquivQuadrant.apply_symm_apply z]
  exact halfSpaceChart.left_inv (by simp [halfSpaceChart])

/-- On the common range, the inverse charts of the two models agree. -/
theorem quadrant_symm_eq (y : EuclideanSpace ℝ (Fin 1))
    (hy : y ∈ range (modelWithCornersEuclideanQuadrant 1)) :
    halfSpaceEquivQuadrant.symm ((modelWithCornersEuclideanQuadrant 1).symm y) =
      (𝓡∂ 1).symm y := by
  obtain ⟨z, rfl⟩ := hy
  rw [ModelWithCorners.left_inv]
  exact ((𝓡∂ 1).left_inv (halfSpaceEquivQuadrant.symm z)).symm

/-- `ℝ^1_+` and `{x₀ ≥ 0}` have the same image in `ℝ^1`. -/
theorem range_quadrant_one : range (modelWithCornersEuclideanQuadrant 1) = range (𝓡∂ 1) := by
  show range Subtype.val = range Subtype.val
  rw [range_euclideanQuadrant, range_euclideanHalfSpace]
  ext y; simp [Fin.forall_fin_one]

/-- `[0, 1]` on `ℝ^1_+` is a smooth manifold: its transition maps, read in `ℝ^1`, are Mathlib's
transition maps for the half-space model. -/
theorem isManifold_Icc :
    IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ (Icc (0 : ℝ) 1) := by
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

attribute [local instance] isManifold_Icc

/-- The points of `[0, 1]` of corner index `1` are `0` and `1`. -/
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

/-- `[0, 1]` has depth `1`: it is a manifold with boundary and no corners. -/
theorem depth_Icc : depth (m := 1) (Icc (0 : ℝ) 1) = 1 :=
  le_antisymm (ciSup_le' fun z => cornerIndex_le z)
    (le_ciSup_of_le bddAbove_cornerIndex ⟨0, le_rfl, zero_le_one⟩ (by rw [cornerIndex_Icc]; simp))

/-- The boundary of `[0, 1]` is `{0, 1}`. -/
theorem cornerBoundary_Icc :
    cornerBoundary (m := 1) (Icc (0 : ℝ) 1) =
      {z : Icc (0 : ℝ) 1 | (z : ℝ) = 0 ∨ (z : ℝ) = 1} := by
  have hc : IsClosed {z : Icc (0 : ℝ) 1 | (z : ℝ) = 0 ∨ (z : ℝ) = 1} :=
    (isClosed_singleton.union isClosed_singleton).preimage continuous_subtype_val
  rw [cornerBoundary, depthFiltration, depthStratum_one_Icc, hc.closure_eq]

/-- The model vector space of the cube `[0, 1]^0` is a point. -/
abbrev uniqueCubeZero : Unique (Fin 0 → EuclideanSpace ℝ (Fin 1)) :=
  Pi.uniqueOfIsEmpty _

/-- The quadrant `ℝ^0_+` is Hausdorff. -/
theorem t2Space_quadrant_zero : T2Space (EuclideanQuadrant 0) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 0) // ∀ i, 0 ≤ x i})

/-- The quadrant `ℝ^0_+` is a point. -/
theorem subsingleton_quadrant_zero : Subsingleton (EuclideanQuadrant 0) :=
  ⟨fun _ _ => EuclideanQuadrant.ext _ _ (Subsingleton.elim _ _)⟩

attribute [local instance] uniqueCubeZero t2Space_quadrant_zero subsingleton_quadrant_zero

/-- An end point of `[0, 1]` (a point whose chart value is `0`) is the image of a smooth
embedding of the point `[0, 1]^0 × ℝ^0_+`. -/
theorem isSmoothEmbedding_const_Icc (z : Icc (0 : ℝ) 1)
    (hz : (chartAt (EuclideanQuadrant 1) z z).1 = 0) :
    IsSmoothEmbedding ((ModelWithCorners.pi fun _ : Fin 0 => 𝓡∂ 1).prod
        (modelWithCornersEuclideanQuadrant 0)) (modelWithCornersEuclideanQuadrant 1) ∞
      (fun _ : (Fin 0 → unitInterval) × EuclideanQuadrant 0 => z) := by
  have : Unique ((Fin 0 → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 0)) :=
    { default := 0, uniq := fun _ => Subsingleton.elim _ _ }
  have : IsManifold ((ModelWithCorners.pi fun _ : Fin 0 => 𝓡∂ 1).prod
      (modelWithCornersEuclideanQuadrant 0)) ∞ ((Fin 0 → unitInterval) × EuclideanQuadrant 0) :=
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

/-- The chart of `[0, 1]` at `0` sends `0` to `0`. -/
theorem chartAt_Icc_zero :
    (chartAt (EuclideanQuadrant 1) (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
      ⟨0, le_rfl, zero_le_one⟩).1 = 0 := by
  ext i; rw [chartAt_Icc_apply]; norm_num

/-- The chart of `[0, 1]` at `1` sends `1` to `0`. -/
theorem chartAt_Icc_one :
    (chartAt (EuclideanQuadrant 1) (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)
      ⟨1, zero_le_one, le_rfl⟩).1 = 0 := by
  ext i; rw [chartAt_Icc_apply]; norm_num

/-- The pieces of `[0, 1]` as a manifold with corners of depth `1`: a point for `j = 0`, empty
for `j ≥ 1`. -/
def intervalPiece : ℕ → Type
  | 0 => EuclideanQuadrant 0
  | _ + 1 => PEmpty

/-- The topology of the pieces of `[0, 1]`. -/
instance intervalPiece.topologicalSpace : ∀ j, TopologicalSpace (intervalPiece j)
  | 0 => inferInstanceAs (TopologicalSpace (EuclideanQuadrant 0))
  | _ + 1 => inferInstanceAs (TopologicalSpace PEmpty)

/-- The pieces of `[0, 1]` are empty from `j = 1` on. -/
theorem isEmpty_intervalPiece : ∀ j, 1 ≤ j → IsEmpty (intervalPiece j)
  | _ + 1, _ => inferInstanceAs (IsEmpty PEmpty)

/-- The charts of the pieces of `[0, 1]`: the point is `ℝ^0_+`. -/
instance intervalPiece.chartedSpace :
    ∀ j, ChartedSpace (EuclideanQuadrant (1 - (j + 1))) (intervalPiece j)
  | 0 => inferInstanceAs (ChartedSpace (EuclideanQuadrant 0) (EuclideanQuadrant 0))
  | j + 1 => @ChartedSpace.empty _ _ _ _ (isEmpty_intervalPiece (j + 1) (by omega))

/-- The pieces of `[0, 1]` are smooth manifolds with corners. -/
instance intervalPiece.isManifold :
    ∀ j, IsManifold (modelWithCornersEuclideanQuadrant (1 - (j + 1))) ∞ (intervalPiece j)
  | 0 => inferInstanceAs
      (IsManifold (modelWithCornersEuclideanQuadrant 0) ∞ (EuclideanQuadrant 0))
  | j + 1 => by
    have := isEmpty_intervalPiece (j + 1) (by omega)
    exact IsManifold.empty _

/-- The pieces of `[0, 1]` are compact. -/
instance intervalPiece.compactSpace : ∀ j, CompactSpace (intervalPiece j)
  | 0 => inferInstanceAs (CompactSpace (EuclideanQuadrant 0))
  | _ + 1 => inferInstanceAs (CompactSpace PEmpty)

/-- The pieces of `[0, 1]` are Hausdorff. -/
instance intervalPiece.t2Space : ∀ j, T2Space (intervalPiece j)
  | 0 => inferInstanceAs (T2Space (EuclideanQuadrant 0))
  | _ + 1 => inferInstanceAs (T2Space PEmpty)

/-- The embeddings of the pieces of `[0, 1]`: the source point goes to `0`, the target point
to `1`. -/
def intervalψ : ∀ (_ : Bool) (j : ℕ), (Fin j → unitInterval) × intervalPiece j → Icc (0 : ℝ) 1
  | false, 0, _ => ⟨0, le_rfl, zero_le_one⟩
  | true, 0, _ => ⟨1, zero_le_one, le_rfl⟩
  | _, _ + 1, p => PEmpty.elim p.2

/-- `[0, 1]` with its two end points, as a manifold with corners of depth `1` with the boundary
data of a `1`-morphism: the source piece is a point, sent to `0`, and the target piece is a
point, sent to `1`. -/
def intervalMorphism (n : ℕ) (hn : 1 ≤ n) : DepthMorphism n 1 1 (Icc (0 : ℝ) 1) where
  pos_n := hn
  k_le_n := hn
  d_le_k := le_rfl
  depth_le := depth_Icc.le
  piece _ := intervalPiece
  depth_piece_le _ _ := ciSup_le' fun x => cornerIndex_le x
  isEmpty_piece _ := isEmpty_intervalPiece
  nonempty_top _ := Or.inl ⟨(0 : EuclideanQuadrant 0)⟩
  ψ := intervalψ
  ψPiece _ j _ l p := (isEmpty_intervalPiece (j + 1 + l) (by omega)).elim p.2
  isSmoothEmbedding_ψ
    | false, 0 => isSmoothEmbedding_const_Icc _ chartAt_Icc_zero
    | true, 0 => isSmoothEmbedding_const_Icc _ chartAt_Icc_one
    | _, j + 1 => by
      have := isEmpty_intervalPiece (j + 1) (by omega)
      exact ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun p => isEmptyElim p.2⟩,
        IsEmbedding.of_subsingleton _⟩
  isSmoothEmbedding_ψPiece _ j _ l := by
    have := isEmpty_intervalPiece (j + 1 + l) (by omega)
    exact ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun p => isEmptyElim p.2⟩,
      IsEmbedding.of_subsingleton _⟩
  isBoundaryDecomposition := by
    refine ⟨?_, ?_⟩
    · rintro ⟨δ, _ | j⟩ ⟨δ', _ | j'⟩ hab
      · refine Set.disjoint_left.2 ?_
        rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
        cases δ <;> cases δ' <;>
          first | exact hab rfl | exact absurd (congrArg Subtype.val h) (by norm_num [intervalψ])
      all_goals
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
        first | exact PEmpty.elim p.2 | exact PEmpty.elim q.2
    · rw [cornerBoundary_Icc]
      ext z
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨δ, _ | j⟩, p, -, rfl⟩
        · cases δ
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact PEmpty.elim p.2
      · have hp : ((Fin.elim0, (0 : EuclideanQuadrant 0)) :
            (Fin 0 → unitInterval) × intervalPiece 0) ∈
            univ ×ˢ depthStratum (m := 1 - (0 + 1)) (intervalPiece 0) 0 :=
          ⟨mem_univ _, Nat.le_zero.1 (cornerIndex_le (m := 0) (0 : EuclideanQuadrant 0))⟩
        rintro (h | h)
        · exact ⟨(false, 0), _, hp, Subtype.ext h.symm⟩
        · exact ⟨(true, 0), _, hp, Subtype.ext h.symm⟩
  isBoundaryDecomposition_piece _ j := by
    have h : ∀ l, IsEmpty (intervalPiece (j + 1 + l)) := fun l =>
      isEmpty_intervalPiece (j + 1 + l) (by omega)
    refine ⟨fun a _ _ => Set.disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨p, -, -⟩
      exact (h a.2).elim p.2
    · rw [cornerBoundary_eq_empty_of_lt_one (by omega)]
      refine iUnion_eq_empty.2 fun a => image_eq_empty.2 ?_
      exact eq_empty_of_forall_notMem fun p _ => (h a.2).elim p.2
  ψ_ψPiece _ i _ l _ _ z := (isEmpty_intervalPiece (i + 1 + l) (by omega)).elim z

/-- The changes of coordinates of the tangent bundle of `[0, 1]` charted on `ℝ^1_+` are those of
Mathlib's structure on the half line. -/
theorem tangentCoordChange_Icc (x y z : Icc (0 : ℝ) 1) :
    tangentCoordChange (modelWithCornersEuclideanQuadrant 1) x y z =
      tangentCoordChange (𝓡∂ 1) x y z := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  have hpt : extChartAt (modelWithCornersEuclideanQuadrant 1) x z = extChartAt (𝓡∂ 1) x z := rfl
  rw [hpt, range_quadrant_one]
  refine fderivWithin_congr (fun u hu => ?_) ?_
  · have hu' : u ∈ range (modelWithCornersEuclideanQuadrant 1) := range_quadrant_one ▸ hu
    show extChartAt (modelWithCornersEuclideanQuadrant 1) y
        ((extChartAt (modelWithCornersEuclideanQuadrant 1) x).symm u) =
      extChartAt (𝓡∂ 1) y ((extChartAt (𝓡∂ 1) x).symm u)
    have hs : (extChartAt (modelWithCornersEuclideanQuadrant 1) x).symm u =
        (extChartAt (𝓡∂ 1) x).symm u := by
      show (chartAt (EuclideanHalfSpace 1) x).symm
          ((halfSpaceEquivQuadrant.isOpenEmbedding.toOpenPartialHomeomorph _).symm
            ((modelWithCornersEuclideanQuadrant 1).symm u)) = _
      rw [halfSpaceChart_symm, quadrant_symm_eq u hu']
      rfl
    rw [hs]
    rfl
  · have hu' : extChartAt (𝓡∂ 1) x z ∈ range (modelWithCornersEuclideanQuadrant 1) :=
      range_quadrant_one ▸ mem_range_self _
    show extChartAt (modelWithCornersEuclideanQuadrant 1) y
        ((extChartAt (modelWithCornersEuclideanQuadrant 1) x).symm (extChartAt (𝓡∂ 1) x z)) =
      extChartAt (𝓡∂ 1) y ((extChartAt (𝓡∂ 1) x).symm (extChartAt (𝓡∂ 1) x z))
    have hs : (extChartAt (modelWithCornersEuclideanQuadrant 1) x).symm
        (extChartAt (𝓡∂ 1) x z) = (extChartAt (𝓡∂ 1) x).symm (extChartAt (𝓡∂ 1) x z) := by
      show (chartAt (EuclideanHalfSpace 1) x).symm
          ((halfSpaceEquivQuadrant.isOpenEmbedding.toOpenPartialHomeomorph _).symm
            ((modelWithCornersEuclideanQuadrant 1).symm (extChartAt (𝓡∂ 1) x z))) = _
      rw [halfSpaceChart_symm, quadrant_symm_eq _ hu']
      rfl
    rw [hs]
    rfl

/-- The standard orientation of `[0, 1]` charted on `ℝ^1_+`: the direction of increasing
parameter is positive. It is `Manifold.Orientation.icc 0 1`, read for the quadrant model; the
tangent spaces and the changes of coordinates are the same for the two models. -/
def intervalOrientation :
    Manifold.Orientation (modelWithCornersEuclideanQuadrant 1) (Icc (0 : ℝ) 1) where
  toFun := (Manifold.Orientation.icc 0 1).toFun
  locally_const x₀ := by
    filter_upwards [(Manifold.Orientation.icc 0 1).locally_const x₀] with x hx
    obtain ⟨A, hA, h⟩ := hx
    exact ⟨A, fun v => (hA v).trans (by rw [tangentCoordChange_Icc]), h⟩

/-- The standard orientation of `[0, 1]` is `Manifold.Orientation.line` away from `1` and its
opposite at `1`, where the chart reverses the parameter. -/
theorem intervalOrientation_toFun (z : Icc (0 : ℝ) 1) :
    intervalOrientation.toFun z =
      if (z : ℝ) < 1 then Manifold.Orientation.line else -Manifold.Orientation.line :=
  rfl

end Corners

end Bordism
