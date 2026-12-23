import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation
import Canon.Models.BoundaryOrientation.HalfLine
import Canon.Models.BoundaryOrientation.Interval

namespace Manifold

section Agreement

open scoped Manifold ContDiff

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

variable (n M) in
/-- With the restricted charts `boundaryChartedSpace n M`, `∂M` is a smooth
`(n - 1)`-manifold. -/
theorem isManifold_boundaryChartedSpace :
    letI := boundaryChartedSpace n M
    IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M) :=
  BoundaryChart.isManifold_boundary n M

variable (n M) in
/-- The charts of `boundaryChartedSpace n M` are the charts of `M` restricted to `∂M`, with the
first coordinate dropped, and its atlas holds only these charts. -/
theorem chartsRestrict_boundaryChartedSpace :
    BoundaryStatement.ChartsRestrict (n := n) (M := M) (boundaryChartedSpace n M) :=
  BoundaryChart.chartsRestrict_boundaryChartedSpace n M

variable (n M) in
/-- With the restricted charts `boundaryChartedSpace n M`, the inclusion `∂M → M` is smooth. -/
theorem contMDiff_subtypeVal_boundaryChartedSpace :
    letI := boundaryChartedSpace n M
    ContMDiff (𝓡 (n - 1)) (𝓡∂ n) ∞ (Subtype.val : (𝓡∂ n).boundary M → M) :=
  BoundaryChart.contMDiff_subtypeVal _ (chartsRestrict_boundaryChartedSpace n M)

variable (n M) in
/-- The boundary `∂M` is closed in `M`. -/
theorem isClosed_boundary_boundaryChartedSpace : IsClosed ((𝓡∂ n).boundary M) :=
  ModelWithCorners.isClosed_boundary (I := 𝓡∂ n) (M := M) (n := ∞) (by simp)

/-- `toBoundaryHyperplane` is the header's `toHyperplane`. -/
theorem toBoundaryHyperplane_eq (m : ℕ) :
    toBoundaryHyperplane m = BoundaryStatement.toHyperplane m := rfl

/-- Agreement with the standing pointwise declaration: at each boundary point `y`, a frame `w`
of `ℝ^{n-1}` is positive for `boundaryOrientation o` iff the frame `(0, w)` of `T_y∂M` is
positive for `FormOrientation.boundary o y`. -/
theorem FormOrientation.boundaryOrientation_pos_iff [T2Space M] [SigmaCompactSpace M]
    (o : FormOrientation (𝓡∂ n) M n) :
    letI := boundaryChartedSpace n M
    haveI : IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M) := BoundaryChart.isManifold_boundary n M
    ∀ (α' : VolumeForm (𝓡 (n - 1)) ((𝓡∂ n).boundary M) (n - 1)) (y : (𝓡∂ n).boundary M)
      (β : boundaryHyperplane (n - 1) [⋀^Fin (n - 1)]→ₗ[ℝ] ℝ) (hβ : β ≠ 0),
      Quotient.mk _ α' = FormOrientation.boundaryOrientation o →
      rayOfNeZero ℝ β hβ = o.boundary y →
      ∀ w : Fin (n - 1) → EuclideanSpace ℝ (Fin (n - 1)),
        (0 < α'.toFun y w ↔ 0 < β fun i => toBoundaryHyperplane (n - 1) (w i)) :=
  InducedOrientation.inducedBy_boundaryOrientation o

/-- The unfolded statement above is the header's `InducedBy` for the leaf's declarations. -/
theorem FormOrientation.inducedBy_iff_boundaryOrientation_pos_iff [T2Space M]
    [SigmaCompactSpace M] (o : FormOrientation (𝓡∂ n) M n) :
    BoundaryStatement.InducedBy (boundaryChartedSpace n M) (BoundaryChart.isManifold_boundary n M) o
      (FormOrientation.boundaryOrientation o) ↔
    (letI := boundaryChartedSpace n M
    haveI : IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M) := BoundaryChart.isManifold_boundary n M
    ∀ (α' : VolumeForm (𝓡 (n - 1)) ((𝓡∂ n).boundary M) (n - 1)) (y : (𝓡∂ n).boundary M)
      (β : boundaryHyperplane (n - 1) [⋀^Fin (n - 1)]→ₗ[ℝ] ℝ) (hβ : β ≠ 0),
      Quotient.mk _ α' = FormOrientation.boundaryOrientation o →
      rayOfNeZero ℝ β hβ = o.boundary y →
      ∀ w : Fin (n - 1) → EuclideanSpace ℝ (Fin (n - 1)),
        (0 < α'.toFun y w ↔ 0 < β fun i => toBoundaryHyperplane (n - 1) (w i))) :=
  Iff.rfl

/-- Uniqueness: an orientation of `∂M`, with the restricted charts, that is positive on the
same frames as the pointwise `FormOrientation.boundary o` is `boundaryOrientation o`. -/
theorem FormOrientation.eq_boundaryOrientation_of_pos_iff [T2Space M] [SigmaCompactSpace M]
    (o : FormOrientation (𝓡∂ n) M n)
    {o' : letI := boundaryChartedSpace n M
      haveI : IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M) := BoundaryChart.isManifold_boundary n M
      FormOrientation (𝓡 (n - 1)) ((𝓡∂ n).boundary M) (n - 1)}
    (h : BoundaryStatement.InducedBy (boundaryChartedSpace n M)
      (BoundaryChart.isManifold_boundary n M) o o') :
    o' = FormOrientation.boundaryOrientation o :=
  InducedOrientation.eq_boundaryOrientation_of_inducedBy o h

end Agreement

section HalfLine

open scoped Manifold ContDiff

/-- `H¹` is Hausdorff, as a subspace of `ℝ¹`. -/
local instance t2SpaceHalfLine : T2Space (EuclideanHalfSpace 1) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})

/-- `H¹` is σ-compact, as a closed subspace of `ℝ¹`. -/
local instance sigmaCompactSpaceHalfLine : SigmaCompactSpace (EuclideanHalfSpace 1) :=
  Topology.IsClosedEmbedding.sigmaCompactSpace (e := fun x : EuclideanHalfSpace 1 =>
    (x.1 : EuclideanSpace ℝ (Fin 1)))
    (IsClosed.isClosedEmbedding_subtypeVal (isClosed_le continuous_const
      (EuclideanSpace.proj (0 : Fin 1)).continuous))

/-- The source's rule at the half-line: with `H¹` oriented by `[v ↦ v₁]`, the outward normal
`-e₁` at the boundary point `0` is negative, so the induced orientation of `∂H¹ = {0}` is `-1`.
-/
theorem boundaryOrientation_halfLine :
    FormOrientation.boundaryOrientation (n := 1) (Quotient.mk _ BoundaryChartChange.HalfLine.volH) =
      Quotient.mk _ (InducedOrientation.HalfLine.volR (-1) (by norm_num)) :=
  InducedOrientation.HalfLine.boundaryOrientation_volH

/-- Separation: the induced orientation of `∂H¹` is not the orientation `+1`, so the two
orientations of the point are told apart. -/
theorem boundaryOrientation_halfLine_ne :
    FormOrientation.boundaryOrientation (n := 1) (Quotient.mk _ BoundaryChartChange.HalfLine.volH) ≠
      Quotient.mk _ (InducedOrientation.HalfLine.volR 1 one_ne_zero) :=
  InducedOrientation.HalfLine.boundaryOrientation_volH_ne

end HalfLine

section Interval

open scoped Manifold ContDiff

open InducedOrientation.Interval in
/-- The check on `[0, 1]` with its standard orientation `dt`: the induced orientation of the
two end points is `+1` at `1` and `-1` at `0`. -/
theorem boundaryOrientation_interval :
    FormOrientation.boundaryOrientation (n := 1) (Quotient.mk _ volI) = Quotient.mk _ volE :=
  boundaryOrientation_volI

open InducedOrientation.Interval in
/-- The check on `[0, 1]`, read on the values: every `0`-form that represents the induced
orientation of `∂[0, 1]` is positive at `1` and negative at `0`. -/
theorem boundaryOrientation_interval_sign :
    letI := boundaryChartedSpace 1 (Set.Icc (0 : ℝ) 1)
    haveI := isManifold_boundaryChartedSpace 1 (Set.Icc (0 : ℝ) 1)
    ∀ α' : VolumeForm (𝓡 (1 - 1)) B (1 - 1),
      Quotient.mk _ α' = FormOrientation.boundaryOrientation (n := 1) (Quotient.mk _ volI) →
      ∀ w : Fin (1 - 1) → EuclideanSpace ℝ (Fin (1 - 1)),
        0 < α'.toFun top w ∧ α'.toFun bot w < 0 :=
  boundaryOrientation_volI_sign

end Interval

section Empty

open scoped Manifold ContDiff

attribute [local instance] ChartedSpace.empty

/-- Degenerate case: the empty manifold has empty boundary, and every orientation of it is the
induced one. -/
theorem boundaryOrientation_empty (o : FormOrientation (𝓡∂ 1) Empty 1)
    (o' : letI := boundaryChartedSpace 1 Empty
      haveI : IsManifold (𝓡 (1 - 1)) ∞ ((𝓡∂ 1).boundary Empty) :=
        isManifold_boundaryChartedSpace 1 Empty
      FormOrientation (𝓡 (1 - 1)) ((𝓡∂ 1).boundary Empty) (1 - 1)) :
    FormOrientation.boundaryOrientation o = o' :=
  Quotient.inductionOn₂ (FormOrientation.boundaryOrientation o) o' fun _ _ =>
    Quotient.sound fun y => isEmptyElim y.1

end Empty

/-- `toBoundaryHyperplane` puts `0` first and keeps the coordinates of `z` in order: the unit
vector of `ℝ¹` goes to the second unit vector of `ℝ²`. -/
theorem toBoundaryHyperplane_single :
    ((toBoundaryHyperplane 1 (EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin 2)) 1 = 1) ∧
      ((toBoundaryHyperplane 1 (EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin 2)) 0 = 0) := by
  simp [toBoundaryHyperplane]

open scoped Manifold in
/-- On the closed half-plane `H² = {x ∈ ℝ² | 0 ≤ x₁}`, charted by itself, every chart of
`boundaryChartedSpace` is global: at each boundary point its source is all of `∂H²` and its
target is all of `ℝ¹`.
Catalogue: ht-def-boundary-of-a-manifold-with-boundary-as-a-smooth-manifold. -/
theorem boundaryChartedSpace_halfPlane_source_target
    (y : (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    ((boundaryChartedSpace 2 (EuclideanHalfSpace 2)).chartAt y).source = Set.univ ∧
      ((boundaryChartedSpace 2 (EuclideanHalfSpace 2)).chartAt y).target = Set.univ := by
  constructor
  · rw [((chartsRestrict_boundaryChartedSpace 2 (EuclideanHalfSpace 2)).1 y).1]
    simp [chartAt_self_eq]
  · change (BoundaryChart.boundaryChart y.1 y).target = Set.univ
    rw [BoundaryChart.boundaryChart_target, extChartAt_target]
    ext w
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    refine ⟨?_, BoundaryChart.insertZero_mem_range w⟩
    simp [chartAt_self_eq]

open scoped Manifold in
/-- On the closed half-plane `H² = {x ∈ ℝ² | 0 ≤ x₁}`, charted by itself, the chart of
`boundaryChartedSpace` at any boundary point sends a boundary point `z = (0, t)` to `t`: the
first coordinate is dropped, and the second is kept, with its sign.
Catalogue: ht-def-boundary-of-a-manifold-with-boundary-as-a-smooth-manifold. -/
theorem boundaryChartedSpace_halfPlane_chartAt_apply
    (y z : (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    (boundaryChartedSpace 2 (EuclideanHalfSpace 2)).chartAt y z (0 : Fin 1) =
      z.1.1 1 := by
  obtain ⟨hs, hv⟩ := (chartsRestrict_boundaryChartedSpace 2 (EuclideanHalfSpace 2)).1 y
  have hz : z ∈ ((boundaryChartedSpace 2 (EuclideanHalfSpace 2)).chartAt y).source := by
    rw [hs]
    simp [chartAt_self_eq]
  rw [hv z hz]
  simp [BoundaryStatement.boundaryChartFun, BoundaryStatement.dropZero, chartAt_self_eq]

end Manifold
