/-
Boundary points, outward vectors and differentials in manifolds modelled on quadrants.
-/
import Canon.Manifold.SpinBoundary
import Canon.Lemmas.Bordism.Corners.Square
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Manifolds on quadrants: boundary points and outward vectors

A point of a manifold modelled on the quadrant `ℝ^k_+` is a boundary point exactly when one of
its chart coordinates vanishes, and a tangent vector points outward exactly when, at such a
point, all the components along the vanishing coordinates are negative. These criteria are
worked out for the segment and for the square, and the differential of a map that is affine in
charts is computed.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Bordism.Corners

variable {k : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanQuadrant k) W]

/-- The interior of the quadrant in `ℝ^k`: all coordinates positive. -/
theorem interior_range_quadrant :
    interior (range (modelWithCornersEuclideanQuadrant k)) =
      {y : EuclideanSpace ℝ (Fin k) | ∀ i, 0 < y i} := by
  show interior (range (Subtype.val : EuclideanQuadrant k → _)) = _
  rw [range_euclideanQuadrant]
  exact interior_euclideanQuadrant k 2 0

/-- The coordinates of a point in the chart at it are nonnegative. -/
theorem chartAt_nonneg (p : W) (i : Fin k) : 0 ≤ (chartAt (EuclideanQuadrant k) p p).1 i :=
  (chartAt (EuclideanQuadrant k) p p).2 i

/-- A boundary point is a point with a vanishing coordinate in the chart at it. -/
theorem isBoundaryPoint_iff_exists_eq_zero (p : W) :
    (modelWithCornersEuclideanQuadrant k).IsBoundaryPoint p ↔
      ∃ i, (chartAt (EuclideanQuadrant k) p p).1 i = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.IsInteriorPoint, interior_range_quadrant]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h fun i => lt_of_le_of_ne (chartAt_nonneg p i) (Ne.symm (h' i))
  · rintro ⟨i, hi⟩ h
    exact (h i).ne' hi

/-- A tangent vector at a boundary point points outward exactly when its components along the
vanishing coordinates are negative. -/
theorem isOutwardPointing_iff_quadrant (p : W) (v : EuclideanSpace ℝ (Fin k)) :
    Manifold.IsOutwardPointing (modelWithCornersEuclideanQuadrant k) p v ↔
      (∃ i, (chartAt (EuclideanQuadrant k) p p).1 i = 0) ∧
        ∀ i, (chartAt (EuclideanQuadrant k) p p).1 i = 0 → v i < 0 := by
  unfold Manifold.IsOutwardPointing
  rw [isBoundaryPoint_iff_exists_eq_zero, interior_range_quadrant]
  refine and_congr_right fun _ => ?_
  set a : EuclideanSpace ℝ (Fin k) := (chartAt (EuclideanQuadrant k) p p).1 with ha
  have ha0 : ∀ i, 0 ≤ a i := chartAt_nonneg p
  change (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → ∀ i, 0 < (a - t • v) i) ↔ _
  constructor
  · rintro ⟨ε, hε, h⟩ i hi
    have := h (ε / 2) (by positivity) (by linarith) i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hi, zero_sub] at this
    nlinarith
  · intro h
    have he : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (a - t • v) i := fun i => by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rcases (ha0 i).eq_or_lt with hi | hi
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : v i < 0 := h i hi.symm
        have ht' : (0 : ℝ) < t := ht
        nlinarith
      · have hc : Tendsto (fun t : ℝ => a i - t * v i) (𝓝[>] 0) (𝓝 (a i)) := by
          have : Continuous fun t : ℝ => a i - t * v i := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        exact hc.eventually (eventually_gt_nhds hi)
    obtain ⟨ε, hε, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 he)
    exact ⟨ε, hε, fun t h1 h2 => hsub ⟨h1, h2⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A continuous map that is affine in the charts at a point has the linear part as its
differential there. -/
theorem hasMFDerivAt_of_affine {f : M → N} {x : M} (hf : ContinuousAt f x) (L : E →L[ℝ] E')
    (c : E') (h : writtenInExtChartAt I J x f =ᶠ[𝓝[range I] (extChartAt I x x)] fun u => L u + c) :
    HasMFDerivAt I J f x L :=
  ⟨hf, (L.hasFDerivAt.add_const c).hasFDerivWithinAt.congr_of_eventuallyEq h
    (h.eq_of_nhdsWithin (mem_range_self _))⟩

/-- A continuous map that is affine in the charts at a point is smooth there. -/
theorem contMDiffAt_of_affine [IsManifold I 1 M] {f : M → N} {x : M} (hf : ContinuousAt f x)
    (L : E →L[ℝ] E') (c : E')
    (h : writtenInExtChartAt I J x f =ᶠ[𝓝[range I] (extChartAt I x x)] fun u => L u + c) :
    ContMDiffAt I J ∞ f x :=
  contMDiffAt_iff.2 ⟨hf, (L.contDiff.add contDiff_const).contDiffWithinAt.congr_of_eventuallyEq h
    (h.eq_of_nhdsWithin (mem_range_self _))⟩

/-- A map whose differential is given and injective has injective differential. -/
theorem injective_mfderiv_of_hasMFDerivAt {f : M → N} {x : M} {L : E →L[ℝ] E'}
    (h : HasMFDerivAt I J f x L) (hL : Function.Injective L) :
    Function.Injective (mfderiv I J f x) := fun v w hvw =>
  hL (((DFunLike.congr_fun h.mfderiv v).symm.trans hvw).trans (DFunLike.congr_fun h.mfderiv w))

end Bordism.Corners

namespace Bordism.Corners

attribute [local instance] halfSpaceCharted iccCharted isManifold_Icc

/-- The boundary points of `[0, 1]`, charted on `ℝ^1_+`, are its two ends. -/
theorem boundary_Icc_zero_one :
    (modelWithCornersEuclideanQuadrant 1).boundary (Icc (0 : ℝ) 1) =
      {z : Icc (0 : ℝ) 1 | (z : ℝ) = 0 ∨ (z : ℝ) = 1} := by
  ext z
  change (modelWithCornersEuclideanQuadrant 1).IsBoundaryPoint z ↔ _
  rw [isBoundaryPoint_iff_exists_eq_zero, Fin.exists_fin_one, chartAt_Icc_apply]
  have h0 := z.2.1
  have h1 := z.2.2
  simp only [mem_ofPred_eq]
  split_ifs with h
  · constructor
    · intro hz; exact Or.inl (by linarith)
    · rintro (hz | hz) <;> linarith
  · constructor
    · intro hz; exact Or.inr (by linarith)
    · rintro (hz | hz) <;> linarith

/-- At either end of `[0, 1]` a vector points outward exactly when, in the chart at that end, it
is negative. -/
theorem isOutwardPointing_Icc {z : Icc (0 : ℝ) 1} (hz : (z : ℝ) = 0 ∨ (z : ℝ) = 1)
    (v : EuclideanSpace ℝ (Fin 1)) :
    Manifold.IsOutwardPointing (modelWithCornersEuclideanQuadrant 1) z v ↔ v 0 < 0 := by
  have hb : z ∈ (modelWithCornersEuclideanQuadrant 1).boundary (Icc (0 : ℝ) 1) := by
    rw [boundary_Icc_zero_one]; exact hz
  obtain ⟨i, hi⟩ := (isBoundaryPoint_iff_exists_eq_zero z).1 hb
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [isOutwardPointing_iff_quadrant]
  simp only [Fin.exists_fin_one, Fin.forall_fin_one, hi, true_and, forall_const]

/-- A basis of the line has the standard orientation exactly when its vector is positive. -/
theorem orientation_eq_line_iff
    (c : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (EuclideanSpace ℝ (Fin 1))) :
    c.orientation = Manifold.Orientation.line ↔
      0 < c ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))).symm 0) 0 := by
  rw [Manifold.Orientation.line, eq_comm, Module.Basis.orientation_eq_iff_det_pos,
    Module.Basis.det_reindex, Module.Basis.det_apply, Matrix.det_fin_one,
    Module.Basis.toMatrix_apply]
  simp [EuclideanSpace.basisFun_repr]

/-- The coordinate of the chart of `[0, 1]` at a point: `t` away from `1`, `1 - t` at `1`. -/
def iccCoord (z : Icc (0 : ℝ) 1) (t : ℝ) : ℝ :=
  if (z : ℝ) < 1 then t else 1 - t

/-- The sign of the coordinate of the chart of `[0, 1]` at a point. -/
def iccSign (z : Icc (0 : ℝ) 1) : ℝ :=
  if (z : ℝ) < 1 then 1 else -1

/-- The extended chart of `[0, 1]` at `z` on `ℝ^1_+` reads a point in the coordinate of `z`. -/
theorem extChartAt_Icc_apply (z w : Icc (0 : ℝ) 1) :
    extChartAt (modelWithCornersEuclideanQuadrant 1) z w 0 = iccCoord z w := by
  show ((chartAt (EuclideanHalfSpace 1) z) w).1 0 = _
  rw [Icc_chartedSpaceChartAt, iccCoord]
  split_ifs
  · exact sub_zero _
  · rfl

/-- Near a point of the chart the inverse of the chart of `[0, 1]` is the coordinate again. -/
theorem iccCoord_extChartAt_symm (z : Icc (0 : ℝ) 1) :
    ∀ᶠ u in 𝓝[range (modelWithCornersEuclideanQuadrant 1)]
        (extChartAt (modelWithCornersEuclideanQuadrant 1) z z),
      ((extChartAt (modelWithCornersEuclideanQuadrant 1) z).symm u : ℝ) = iccCoord z (u 0) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin z] with u hu
  have h := (extChartAt (modelWithCornersEuclideanQuadrant 1) z).right_inv hu
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  simp only [extChartAt_Icc_apply] at h'
  rw [← h', iccCoord, iccCoord]
  split_ifs
  · rfl
  · ring

/-- An affine map of `[0, 1]` into itself, read in the charts, is affine near every point. -/
theorem writtenInExtChartAt_Icc_affine {f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {r s : ℝ}
    (hf : ∀ t, (f t : ℝ) = r * t + s) (z : Icc (0 : ℝ) 1) :
    ∃ c, writtenInExtChartAt (modelWithCornersEuclideanQuadrant 1)
        (modelWithCornersEuclideanQuadrant 1) z f =ᶠ[
          𝓝[range (modelWithCornersEuclideanQuadrant 1)]
            (extChartAt (modelWithCornersEuclideanQuadrant 1) z z)]
      fun u => ((iccSign (f z) * r * iccSign z) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) u + c := by
  refine ⟨WithLp.toLp 2 fun _ => iccCoord (f z) (r * iccCoord z 0 + s), ?_⟩
  filter_upwards [iccCoord_extChartAt_symm z] with u hu
  ext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [writtenInExtChartAt, comp_apply, extChartAt_Icc_apply, hf, hu]
  simp only [iccCoord, iccSign]
  split_ifs <;> simp <;> ring

/-- An affine map of `[0, 1]` into itself is smooth. -/
theorem contMDiff_Icc_affine {f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {r s : ℝ}
    (hf : ∀ t, (f t : ℝ) = r * t + s) :
    ContMDiff (modelWithCornersEuclideanQuadrant 1) (modelWithCornersEuclideanQuadrant 1) ∞ f := by
  intro z
  obtain ⟨c, hc⟩ := writtenInExtChartAt_Icc_affine hf z
  have hcont : Continuous f := by
    refine continuous_induced_rng.2 ?_
    rw [show (Subtype.val ∘ f) = fun t : Icc (0 : ℝ) 1 => r * (t : ℝ) + s from funext hf]
    fun_prop
  rw [contMDiffAt_iff]
  refine ⟨hcont.continuousAt, ?_⟩
  exact (((iccSign (f z) * r * iccSign z) •
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).contDiff.add contDiff_const
      ).contDiffWithinAt.congr_of_eventuallyEq hc (hc.eq_of_nhdsWithin (mem_range_self _))

/-- An increasing affine map of `[0, 1]` into itself preserves the standard orientation. -/
theorem preserves_Icc_affine {f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {r s : ℝ} (hr : 0 < r)
    (hf : ∀ t, (f t : ℝ) = r * t + s) :
    intervalOrientation.Preserves intervalOrientation f := by
  intro z
  obtain ⟨c, hc⟩ := writtenInExtChartAt_Icc_affine hf z
  have hd := hasMFDerivAt_of_affine (contMDiff_Icc_affine hf).continuous.continuousAt _ c hc
  set m : ℝ := iccSign (f z) * r * iccSign z with hm
  have hm0 : m ≠ 0 := by
    simp only [hm, iccSign]
    split_ifs <;> simp [hr.ne']
  let A : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) m hm0
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [hd.mfderiv]
    rfl
  · have hcast : finCongr A.finrank_eq = Equiv.refl _ := Equiv.ext fun i => Fin.ext rfl
    have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = m := by
      have : (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = m • LinearMap.id :=
        LinearMap.ext fun v => by simp [A]
      rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one,
        show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 from finrank_euclideanSpace_fin,
        pow_one]
    suffices _root_.Orientation.map _ A (intervalOrientation.toFun z) =
        intervalOrientation.toFun (f z) by
      refine (congrArg (fun e => _root_.Orientation.reindex ℝ _ e
        (_root_.Orientation.map _ A (intervalOrientation.toFun z))) hcast).trans ?_
      rw [_root_.Orientation.reindex_refl]
      exact this
    rw [intervalOrientation_toFun, intervalOrientation_toFun]
    have hfin : Fintype.card (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := Fintype.card_fin _
    simp only [hm, iccSign] at hdet
    split_ifs at hdet ⊢ with h1 h2 h2
    · exact (_root_.Orientation.map_eq_iff_det_pos _ _ hfin).2 (hdet ▸ by linarith)
    · exact (_root_.Orientation.map_eq_neg_iff_det_neg _ _ hfin).2 (hdet ▸ by linarith)
    · rw [_root_.Orientation.map_neg]
      rw [(_root_.Orientation.map_eq_neg_iff_det_neg Manifold.Orientation.line A hfin).2
        (hdet ▸ by linarith)]
      exact neg_neg (G := Module.Ray ℝ (EuclideanSpace ℝ (Fin 1)
        [⋀^Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))]→ₗ[ℝ] ℝ)) Manifold.Orientation.line
    · rw [_root_.Orientation.map_neg]
      exact congrArg (fun o => -o)
        ((_root_.Orientation.map_eq_iff_det_pos Manifold.Orientation.line A hfin).2
          (hdet ▸ by linarith))

/-- Two bases of a line have the same orientation exactly when a coordinate equal to `1` on the
second is positive on the first. -/
theorem orientation_eq_iff_of_finrank_one {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (hn : n = 1) (b c : Module.Basis (Fin n) ℝ V) (ℓ : V →ₗ[ℝ] ℝ) (i : Fin n) (hc : ℓ (c i) = 1) :
    b.orientation = c.orientation ↔ 0 < ℓ (b i) := by
  subst hn
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_one, Module.Basis.toMatrix_apply]
  have h : ℓ (b 0) = c.repr (b 0) 0 := by
    conv_lhs => rw [← c.sum_repr (b 0)]
    rw [Fin.sum_univ_one, map_smul, hc, smul_eq_mul, mul_one]
  rw [h]

end Bordism.Corners

namespace Bordism.Corners

open ColoredSquareModel CornerSquareModel
attribute [local instance] squareCharted squareIsManifold

attribute [local instance] halfSpaceCharted iccCharted isManifold_Icc

/-- A basis at a point of the square is positive for the standard orientation exactly when its
determinant, with the signs of the chart, is positive. -/
theorem orientation_eq_square_iff (y : unitInterval × unitInterval)
    (c : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2))) :
    c.orientation = squareOrientation.toFun y ↔
      0 < sg (side y.1) * sg (side y.2) *
        (c ((finCongr finrank_plane).symm 0) 0 * c ((finCongr finrank_plane).symm 1) 1 -
          c ((finCongr finrank_plane).symm 0) 1 * c ((finCongr finrank_plane).symm 1) 0) := by
  set B : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := coordBasis y with hB
  set C : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    c.reindex (finCongr finrank_plane) with hC
  have hCi : ∀ i, C i = c ((finCongr finrank_plane).symm i) := fun i => by
    rw [hC, Module.Basis.reindex_apply]
  have hsg : ∀ b, sg b * sg b = 1 := fun b => by cases b <;> norm_num [sg]
  have hrepr : ∀ v : EuclideanSpace ℝ (Fin 2), v = (sg (side y.1) * v 0) • B 0 +
      (sg (side y.2) * v 1) • B 1 := fun v => by
    have e0 : B 0 = pt (sg (side y.1)) 0 := (coordBasis_apply y 0).trans (by
      simp [coordFrame, squareFrame]; rfl)
    have e1 : B 1 = pt 0 (sg (side y.2)) := (coordBasis_apply y 1).trans (by
      simp [coordFrame, squareFrame]; rfl)
    rw [e0, e1]
    ext i
    fin_cases i <;> simp [mul_right_comm, hsg]
  have hM : ∀ v, B.repr v 0 = sg (side y.1) * v 0 ∧ B.repr v 1 = sg (side y.2) * v 1 := fun v => by
    constructor <;> conv_lhs => rw [hrepr v]
    · simp
    · simp
  have hdet : (B.reindex (finCongr finrank_plane).symm).det c = B.det C := by
    rw [Module.Basis.det_reindex]
    congr 1
    funext i
    exact (hCi i).symm
  change c.orientation = (B.reindex (finCongr finrank_plane.symm)).orientation ↔ _
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos,
    show (B.reindex (finCongr finrank_plane.symm)).det c = B.det C from hdet,
    Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, (hM _).1, (hM _).2, hCi]
  constructor <;> intro h <;> linarith

/-- An end of the segment. -/
def segEnd (d : Bool) : unitInterval :=
  bif d then 1 else 0

/-- The chart coordinate of an end, on its own side, vanishes. -/
theorem jj_side_segEnd (d : Bool) : jj (side (segEnd d)) (segEnd d) = 0 := by
  cases d <;> norm_num [segEnd, jj, side]

/-- The sign of the chart coordinate at an end: `1` at `0`, `-1` at `1`. -/
theorem sg_side_segEnd (d : Bool) : sg (side (segEnd d)) = bif d then -1 else 1 := by
  cases d <;> norm_num [segEnd, sg, side]

/-- The embedding of the line as one of the two axes of the plane, with a factor. -/
def axisMap (i : Fin 2) (m : ℝ) : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (EuclideanSpace.single i m)

/-- `jj` is affine. -/
theorem jj_eq (b : Bool) (t : ℝ) : jj b t = sg b * t + jj b 0 := by
  cases b <;> simp [jj, sg]; ring

/-- The coordinate of the chart of the segment is affine. -/
theorem iccCoord_eq (z : Icc (0 : ℝ) 1) (t : ℝ) :
    iccCoord z t = iccSign z * t + iccCoord z 0 := by
  simp only [iccCoord, iccSign]
  split_ifs <;> ring

/-- An edge parallel to the second axis, read in the charts, is affine. -/
theorem writtenInExtChartAt_edge (d : Bool) (x : Icc (0 : ℝ) 1) :
    ∃ c, writtenInExtChartAt (modelWithCornersEuclideanQuadrant 1)
        (modelWithCornersEuclideanQuadrant 2) x
        (fun w : Icc (0 : ℝ) 1 => (segEnd d, (w : unitInterval))) =ᶠ[
          𝓝[range (modelWithCornersEuclideanQuadrant 1)]
            (extChartAt (modelWithCornersEuclideanQuadrant 1) x x)]
      fun u => axisMap 1 (sg (side x) * iccSign x) u + c := by
  refine ⟨pt 0 (sg (side x) * iccCoord x 0 + jj (side x) 0), ?_⟩
  filter_upwards [iccCoord_extChartAt_symm x] with u hu
  change pt (jj (side (segEnd d)) (segEnd d)) (jj (side x)
    ((extChartAt (modelWithCornersEuclideanQuadrant 1) x).symm u : ℝ)) = _
  rw [jj_side_segEnd, hu, jj_eq, iccCoord_eq]
  ext i
  fin_cases i <;> simp [axisMap]
  ring

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanQuadrant 0) P]

/-- An edge parallel to the first axis, read in the charts, is affine. -/
theorem writtenInExtChartAt_sideEdge (d : Bool) (q : Icc (0 : ℝ) 1 × P) :
    ∃ c, writtenInExtChartAt ((𝓡∂ 1).prod (modelWithCornersEuclideanQuadrant 0))
        (modelWithCornersEuclideanQuadrant 2) q
        (fun w : Icc (0 : ℝ) 1 × P => ((w.1 : unitInterval), segEnd d)) =ᶠ[
          𝓝[range ((𝓡∂ 1).prod (modelWithCornersEuclideanQuadrant 0))]
            (extChartAt ((𝓡∂ 1).prod (modelWithCornersEuclideanQuadrant 0)) q q)]
      fun u => (axisMap 0 (sg (side q.1) * iccSign q.1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 0))) u + c := by
  refine ⟨pt (sg (side q.1) * iccCoord q.1 0 + jj (side q.1) 0) 0, ?_⟩
  filter_upwards [extChartAt_target_mem_nhdsWithin q] with u hu
  rw [extChartAt_prod, PartialEquiv.prod_target, mem_prod] at hu
  have h := (extChartAt (𝓡∂ 1) q.1).right_inv hu.1
  have h' : (chartAt (EuclideanHalfSpace 1) q.1 ((extChartAt (𝓡∂ 1) q.1).symm u.1)).1 0 = u.1 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  have h'' : ((extChartAt (𝓡∂ 1) q.1).symm u.1 : ℝ) = iccCoord q.1 (u.1 0) := by
    rw [← h', chartAt_half_apply, iccCoord]
    split_ifs <;> ring
  simp only [writtenInExtChartAt, comp_apply, extChartAt_prod, PartialEquiv.prod_symm,
    PartialEquiv.prod_coe]
  change pt (jj (side q.1) ((extChartAt (𝓡∂ 1) q.1).symm u.1 : ℝ))
    (jj (side (segEnd d)) (segEnd d)) = _
  rw [jj_side_segEnd, h'', jj_eq, iccCoord_eq]
  ext i
  fin_cases i <;> simp [axisMap]
  ring

/-- The boundary of the square is its four edges. -/
theorem boundary_square :
    (modelWithCornersEuclideanQuadrant 2).boundary (unitInterval × unitInterval) =
      {p | (p.1 = 0 ∨ p.1 = 1) ∨ (p.2 = 0 ∨ p.2 = 1)} := by
  ext p
  change (modelWithCornersEuclideanQuadrant 2).IsBoundaryPoint p ↔ _
  rw [isBoundaryPoint_iff_exists_eq_zero, Fin.exists_fin_two]
  change jj (side p.1) p.1 = 0 ∨ jj (side p.2) p.2 = 0 ↔ _
  rw [jj_side_eq_zero_iff, jj_side_eq_zero_iff]
  rfl

/-- The linear map multiplying the first coordinate of the plane by `m`. -/
def scaleFirst (m : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 m) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)

/-- The coordinates of `scaleFirst m v` are `m v₀` and `v₁`. -/
theorem scaleFirst_apply (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    scaleFirst m v 0 = m * v 0 ∧ scaleFirst m v 1 = v 1 := by
  simp [scaleFirst, mul_comm]

/-- An affine map of the first coordinate of the square, read in the charts, is affine near every
point. -/
theorem writtenInExtChartAt_square_affine {f : unitInterval → unitInterval} {r s : ℝ}
    (hf : ∀ t, (f t : ℝ) = r * t + s) (p : unitInterval × unitInterval) :
    ∃ c, writtenInExtChartAt (modelWithCornersEuclideanQuadrant 2)
        (modelWithCornersEuclideanQuadrant 2) p
        (fun q : unitInterval × unitInterval => (f q.1, q.2)) =ᶠ[
          𝓝[range (modelWithCornersEuclideanQuadrant 2)]
            (extChartAt (modelWithCornersEuclideanQuadrant 2) p p)]
      fun u => scaleFirst (sg (side (f p.1)) * r * sg (side p.1)) u + c := by
  refine ⟨pt (sg (side (f p.1)) * r * jj (side p.1) 0 + sg (side (f p.1)) * s +
    jj (side (f p.1)) 0) 0, ?_⟩
  filter_upwards [extChartAt_target_mem_nhdsWithin p] with u hu
  set w := (extChartAt (modelWithCornersEuclideanQuadrant 2) p).symm u
  have h : pt (jj (side p.1) w.1) (jj (side p.2) w.2) = u :=
    (extChartAt (modelWithCornersEuclideanQuadrant 2) p).right_inv hu
  have h0 : jj (side p.1) w.1 = u 0 := by
    rw [← h]
    rfl
  have h1 : jj (side p.2) w.2 = u 1 := by
    rw [← h]
    rfl
  have hw : (w.1 : ℝ) = jj (side p.1) (u 0) := by rw [← h0, jj_jj]
  change pt (jj (side (f p.1)) (f w.1)) (jj (side p.2) w.2) = _
  rw [h1, hf, hw, jj_eq (side (f p.1)), jj_eq (side p.1)]
  ext i
  fin_cases i <;> simp [(scaleFirst_apply _ u).1, (scaleFirst_apply _ u).2] <;> ring

/-- An affine map of the first coordinate of the square is continuous. -/
theorem continuous_square_affine {f : unitInterval → unitInterval} {r s : ℝ}
    (hf : ∀ t, (f t : ℝ) = r * t + s) :
    Continuous fun q : unitInterval × unitInterval => (f q.1, q.2) := by
  refine Continuous.prodMk ?_ continuous_snd
  refine continuous_induced_rng.2 ?_
  rw [show (Subtype.val ∘ fun q : unitInterval × unitInterval => f q.1) =
    fun q => r * (q.1 : ℝ) + s from funext fun q => hf q.1]
  fun_prop

/-- An affine map of the first coordinate of the square is smooth. -/
theorem contMDiff_square_affine {f : unitInterval → unitInterval} {r s : ℝ}
    (hf : ∀ t, (f t : ℝ) = r * t + s) :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) ∞
      fun q : unitInterval × unitInterval => (f q.1, q.2) := fun p => by
  obtain ⟨c, hc⟩ := writtenInExtChartAt_square_affine hf p
  exact contMDiffAt_of_affine (continuous_square_affine hf).continuousAt _ c hc

/-- An increasing affine map of the first coordinate preserves the orientation of the square. -/
theorem preserves_square_affine {f : unitInterval → unitInterval} {r s : ℝ} (hr : 0 < r)
    (hf : ∀ t, (f t : ℝ) = r * t + s) :
    squareOrientation.Preserves squareOrientation
      fun q : unitInterval × unitInterval => (f q.1, q.2) := fun p => by
  obtain ⟨c, hc⟩ := writtenInExtChartAt_square_affine hf p
  have hd := hasMFDerivAt_of_affine (continuous_square_affine hf).continuousAt _ c hc
  set m : ℝ := sg (side (f p.1)) * r * sg (side p.1) with hm
  have hm0 : m ≠ 0 := mul_ne_zero (mul_ne_zero (sg_ne_zero _) hr.ne') (sg_ne_zero _)
  have hinj : Function.Injective (scaleFirst m) := fun v w h => by
    have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
    simp only [(scaleFirst_apply m v).1, (scaleFirst_apply m v).2, (scaleFirst_apply m w).1,
      (scaleFirst_apply m w).2] at e0 e1
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hm0 e0
    · exact e1
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofInjectiveEndo (scaleFirst m).toLinearMap hinj
  have hA : ∀ v, A v = scaleFirst m v := fun v => rfl
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [hd.mfderiv]
    rfl
  · have hcast : finCongr A.finrank_eq = Equiv.refl _ := Equiv.ext fun i => Fin.ext rfl
    refine (congrArg (fun e => _root_.Orientation.reindex ℝ _ e
      (_root_.Orientation.map _ A (squareOrientation.toFun p))) hcast).trans ?_
    rw [_root_.Orientation.reindex_refl]
    set B : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)) := (coordBasis p).reindex (finCongr finrank_plane.symm) with hB
    have hp : B.orientation = squareOrientation.toFun p := rfl
    refine Eq.trans ?_ ((orientation_eq_square_iff (f p.1, p.2) (B.map A)).2 ?_)
    · exact (congrArg (_root_.Orientation.map _ A) hp.symm).trans (B.orientation_map A).symm
    · have hpos := (orientation_eq_square_iff p B).1 hp
      simp only [Module.Basis.map_apply, hA, (scaleFirst_apply m _).1, (scaleFirst_apply m _).2]
      have e : ∀ a b d g : ℝ, sg (side (f p.1)) * sg (side p.2) * (m * a * b - d * (m * g)) =
          r * (sg (side (f p.1)) * sg (side (f p.1))) *
            (sg (side p.1) * sg (side p.2) * (a * b - d * g)) := fun a b d g => by
        rw [hm]; ring
      rw [e]
      have : sg (side (f p.1)) * sg (side (f p.1)) = 1 := by
        cases side (f p.1) <;> norm_num [sg]
      rw [this, mul_one]
      positivity

/-- From a point of the quadrant a short step in the direction `w` stays inside exactly when `w` is
nonnegative in the vanishing coordinates. -/
theorem exists_add_smul_mem_quadrant_iff {k : ℕ} (a w : EuclideanSpace ℝ (Fin k))
    (ha : ∀ i, 0 ≤ a i) :
    (∃ t : ℝ, 0 < t ∧ a + t • w ∈ range (modelWithCornersEuclideanQuadrant k)) ↔
      ∀ i, a i = 0 → 0 ≤ w i := by
  have hr : range (modelWithCornersEuclideanQuadrant k) = {y | ∀ i, 0 ≤ y i} := by
    show range (Subtype.val : EuclideanQuadrant k → _) = _
    rw [range_euclideanQuadrant]
  rw [hr]
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨t, ht, h⟩ i hi
    have := h i
    rw [hi, zero_add] at this
    exact nonneg_of_mul_nonneg_right this ht
  · intro h
    have he : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ a i + t * w i := fun i => by
      rcases (ha i).eq_or_lt with hi | hi
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [← hi, zero_add]
        exact mul_nonneg (le_of_lt ht) (h i hi.symm)
      · have hc : Tendsto (fun t : ℝ => a i + t * w i) (𝓝[>] 0) (𝓝 (a i)) := by
          have : Continuous fun t : ℝ => a i + t * w i := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        exact hc.eventually (eventually_ge_nhds hi)
    obtain ⟨t, ht, ht'⟩ := ((eventually_all.2 he).and self_mem_nhdsWithin).exists
    exact ⟨t, ht', ht⟩

/-- The two coordinates of a point of the segment vanish together, and there the signs agree. -/
theorem iccCoord_eq_zero_iff (x : unitInterval) :
    (iccCoord x x = 0 ↔ jj (side x) x = 0) ∧
      (jj (side x) x = 0 → sg (side x) * iccSign x = 1) := by
  have h0 : iccCoord x x = 0 ↔ x = 0 ∨ x = 1 := by
    rw [iccCoord]
    constructor
    · intro h
      split_ifs at h with h1
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (show (x : ℝ) = 1 by linarith))
    · rintro (rfl | rfl) <;> simp
  refine ⟨h0.trans (jj_side_eq_zero_iff x).symm, fun h => ?_⟩
  rcases (jj_side_eq_zero_iff x).1 h with rfl | rfl <;> norm_num [sg, side, iccSign]

end Bordism.Corners
