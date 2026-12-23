import Canon.Lemmas.ComplementaryLemmas.QuadrantOrientation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Manifolds with boundary, with charts in a quadrant

A manifold with boundary has its charts in the half-space `{x | 0 ≤ x₀}` of `ℝⁿ`.
`ComplementaryLemmas.OverQuadrant` is the same manifold with charts in the quadrant: the first coordinate
is kept and the exponential is applied to the others.

## Main definitions and results

* `ComplementaryLemmas.OverQuadrant n M`, `ComplementaryLemmas.OverQuadrant.diffeomorph`.
* `ComplementaryLemmas.OverQuadrant.mk_mem_boundary_iff`: the boundary is the same.
* `ComplementaryLemmas.OverQuadrant.orientation`, `ComplementaryLemmas.OverQuadrant.quadrantOrientation_eq_iff`:
  the orientation is the same.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module Topology

noncomputable section

namespace ComplementaryLemmas

/-- Multiplying the coordinates by positive numbers keeps the orientations. -/
theorem map_eq_self_of_pos {n : ℕ} {ι : Type*} [Fintype ι]
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hA : ∀ v, A v = WithLp.toLp 2 fun i => c i * v i)
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) ι)
      (h : Fintype.card ι = finrank ℝ (EuclideanSpace ℝ (Fin n))) :
    _root_.Orientation.map ι A o = o := by
  rw [Orientation.map_eq_iff_det_pos _ _ h,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = Matrix.diagonal c := by
    ext i j
    by_cases hij : i = j <;> simp [LinearMap.toMatrix_apply, hA, hij]
  rw [this, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => hc i

variable (n : ℕ) [NeZero n]

/-- The half-space as the part of the quadrant where all coordinates but the first are positive:
the first coordinate is kept and the exponential is applied to the others. -/
def halfSpaceQuadrant : OpenPartialHomeomorph (EuclideanHalfSpace n) (EuclideanQuadrant n) where
  toFun x := ⟨WithLp.toLp 2 fun i => if i = 0 then x.val i else Real.exp (x.val i), fun i => by
    by_cases h : i = 0
    · subst h
      simpa using x.property
    · simpa [h] using (Real.exp_pos _).le⟩
  invFun y := ⟨WithLp.toLp 2 fun i => if i = 0 then y.val i else Real.log (y.val i), by
    simpa using y.property 0⟩
  source := univ
  target := {y | ∀ i, i ≠ 0 → 0 < y.val i}
  map_source' x _ i hi := by simpa [hi] using Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    ext i
    by_cases h : i = 0 <;> simp [h]
  right_inv' y hy := by
    ext i
    by_cases h : i = 0
    · simp [h]
    · simpa [h] using Real.exp_log (hy i h)
  open_source := isOpen_univ
  open_target := by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _)
    have hi : Continuous fun x : EuclideanHalfSpace n => x.val i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    by_cases h : i = 0
    · simpa only [h, if_true] using h ▸ hi
    · simp only [h, if_false]
      exact Real.continuous_exp.comp hi
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2
      ((PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_))
    have hi : Continuous fun x : EuclideanQuadrant n => x.val i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    by_cases h : i = 0
    · simpa only [h, if_true] using (h ▸ hi).continuousOn
    · simp only [h, if_false]
      exact hi.continuousOn.log fun y hy => (hy i h).ne'

/-- The change from the half-space to the quadrant is smooth. -/
theorem contMDiffOn_halfSpaceQuadrant (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ n) (modelWithCornersEuclideanQuadrant n) k (halfSpaceQuadrant n)
      (halfSpaceQuadrant n).source := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun x : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 fun i => if i = 0 then x i else Real.exp
      (x i))
    (halfSpaceQuadrant n).continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  by_cases h : i = 0
  · simpa only [h, if_true] using contDiff_piLp_apply 2
  · simp only [h, if_false]
    exact Real.contDiff_exp.comp (contDiff_piLp_apply 2)

/-- The inverse change is smooth where it is defined. -/
theorem contMDiffOn_halfSpaceQuadrant_symm (k : WithTop ℕ∞) :
    ContMDiffOn (modelWithCornersEuclideanQuadrant n) (𝓡∂ n) k (halfSpaceQuadrant n).symm
      (halfSpaceQuadrant n).target := by
  refine contMDiffOn_of_model_eq (U := {y : EuclideanSpace ℝ (Fin n) | ∀ i, i ≠ 0 → 0 < y i})
    (Φ := fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 fun i => if i = 0 then y i else Real.log
      (y i))
    (halfSpaceQuadrant n).symm.continuousOn ?_ ?_ fun x _ => rfl
  · refine contDiffOn_euclidean.2 fun i => ?_
    by_cases h : i = 0
    · simpa only [h, if_true] using (contDiff_piLp_apply 2).contDiffOn
    · simp only [h, if_false]
      exact (contDiff_piLp_apply 2).contDiffOn.log fun y hy => (hy i h).ne'
  · rintro _ ⟨x, hx, rfl⟩
    exact hx

/-- The change is defined everywhere, as `Manifold.ModelChange` asks. -/
theorem chartAt_mem_source_halfSpaceQuadrant (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (x : M) :
    chartAt (EuclideanHalfSpace n) x x ∈ (halfSpaceQuadrant n).source :=
  mem_univ _

/-- A manifold with boundary, with charts in the quadrant. -/
abbrev OverQuadrant (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] :
    Type _ :=
  ModelChange (halfSpaceQuadrant n) M (chartAt_mem_source_halfSpaceQuadrant n M)

namespace OverQuadrant

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

/-- The point `x`. -/
def mk (x : M) : OverQuadrant n M :=
  ModelChange.equiv _ M (chartAt_mem_source_halfSpaceQuadrant n M) x

/-- A manifold with boundary is smooth with its charts in the quadrant. -/
instance isManifold {k : WithTop ℕ∞} [IsManifold (𝓡∂ n) k M] :
    IsManifold (modelWithCornersEuclideanQuadrant n) k (OverQuadrant n M) :=
  ModelChange.isManifold (𝓡∂ n) (modelWithCornersEuclideanQuadrant n)
    (contMDiffOn_halfSpaceQuadrant n k)
    (contMDiffOn_halfSpaceQuadrant_symm n k) M _

variable (M) in
/-- The identity is a diffeomorphism. -/
def diffeomorph (k : WithTop ℕ∞) [IsManifold (𝓡∂ n) k M] :
    M ≃ₘ^k⟮𝓡∂ n, modelWithCornersEuclideanQuadrant n⟯ OverQuadrant n M :=
  ModelChange.diffeomorph (𝓡∂ n) (modelWithCornersEuclideanQuadrant n)
    (contMDiffOn_halfSpaceQuadrant n k)
    (contMDiffOn_halfSpaceQuadrant_symm n k) M _

/-- The diffeomorphism is the identity. -/
@[simp]
theorem diffeomorph_apply (k : WithTop ℕ∞) [IsManifold (𝓡∂ n) k M] (x : M) :
    diffeomorph n M k x = mk n x :=
  rfl

/-- The inverse of the diffeomorphism is the identity. -/
@[simp]
theorem diffeomorph_symm_mk (k : WithTop ℕ∞) [IsManifold (𝓡∂ n) k M] (x : M) :
    (diffeomorph n M k).symm (mk n x) = x :=
  rfl

/-- The boundary is the same. -/
theorem mk_mem_boundary_iff [IsManifold (𝓡∂ n) 1 M] (x : M) :
    mk n x ∈ (modelWithCornersEuclideanQuadrant n).boundary (OverQuadrant n M) ↔ x ∈ (𝓡∂ n).boundary
      M := by
  rw [ModelChange.boundary_eq (I := 𝓡∂ n) (n := 1) (contMDiffOn_halfSpaceQuadrant n 1)
    (contMDiffOn_halfSpaceQuadrant_symm n 1) one_ne_zero M, mk,
    (ModelChange.equiv _ _ _).injective.mem_set_image]

/-- A manifold without boundary has none with its charts in the quadrant. -/
instance boundarylessManifold [IsManifold (𝓡∂ n) 1 M] [BoundarylessManifold (𝓡∂ n) M] :
    BoundarylessManifold (modelWithCornersEuclideanQuadrant n) (OverQuadrant n M) :=
  ModelWithCorners.Boundaryless.of_boundary_eq_empty (eq_empty_of_forall_notMem fun x hx => by
    have h := (mk_mem_boundary_iff n ((ModelChange.equiv _ M _).symm x)).1 hx
    rwa [ModelWithCorners.Boundaryless.boundary_eq_empty] at h)

/-- The orientation of a manifold with boundary, with its charts in the quadrant. -/
def orientation [IsManifold (𝓡∂ n) 1 M] (o : Manifold.Orientation (𝓡∂ n) M) :
    Manifold.Orientation (modelWithCornersEuclideanQuadrant n) (OverQuadrant n M) :=
  ModelChange.orientation (contMDiffOn_halfSpaceQuadrant n 1)
    (contMDiffOn_halfSpaceQuadrant_symm n 1) o

/-- The differential of the identity multiplies the coordinates by positive numbers. -/
theorem exists_mfderiv_equiv [IsManifold (𝓡∂ n) 1 M] (x : M) : ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧
    ∀ v : EuclideanSpace ℝ (Fin n), mfderiv (𝓡∂ n) (modelWithCornersEuclideanQuadrant n)
      (ModelChange.equiv _ M (chartAt_mem_source_halfSpaceQuadrant n M)) x v =
        WithLp.toLp 2 fun i => c i * v i := by
  set z : EuclideanSpace ℝ (Fin n) := (chartAt (EuclideanHalfSpace n) x x).val with hz
  let c : Fin n → ℝ := fun i => if i = 0 then 1 else Real.exp (z i)
  refine ⟨c, fun i => ?_, ?_⟩
  · by_cases h : i = 0
    · simp [c, h]
    · simpa [c, h] using Real.exp_pos _
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => c i * v i
      map_add' := fun v w => by ext i; simp [mul_add]
      map_smul' := fun r v => by ext i; simp; ring }
  have hd : MDifferentiableAt (𝓡∂ n) (modelWithCornersEuclideanQuadrant n)
      (ModelChange.equiv _ M (chartAt_mem_source_halfSpaceQuadrant n M)) x :=
    (diffeomorph n M 1).mdifferentiable one_ne_zero x
  have heq : EqOn (modelWithCornersEuclideanQuadrant n ∘ halfSpaceQuadrant n ∘ (𝓡∂ n).symm)
      (fun y => WithLp.toLp 2 fun i => if i = 0 then y i else Real.exp (y i)) (range (𝓡∂ n)) := by
    rintro _ ⟨z, rfl⟩
    have hz := (𝓡∂ n).left_inv z
    exact congrArg (fun z => (halfSpaceQuadrant n z).val) hz
  have hL : HasFDerivWithinAt
      (fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 fun i => if i = 0 then y i else Real.exp
        (y i)) L
      (range (𝓡∂ n)) z := by
    refine hasFDerivWithinAt_euclidean.2 fun i => HasFDerivAt.hasFDerivWithinAt ?_
    have hi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
      (PiLp.proj 2 (fun _ => ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) z :=
      (PiLp.proj 2 (fun _ => ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
    by_cases h : i = 0
    · simp only [h, if_true] at hi ⊢
      refine hi.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [L, c]
    · simp only [h, if_false]
      refine hi.exp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [L, c, h]
  intro v
  rw [mfderiv_modelChange_equiv hd]
  have hmem := mem_range_self (f := 𝓡∂ n) (chartAt (EuclideanHalfSpace n) x x)
  have h := (hL.congr heq (heq hmem)).fderivWithin ((𝓡∂ n).uniqueDiffOn _ hmem)
  exact DFunLike.congr_fun h v

/-- The orientation is the same. -/
theorem quadrantOrientation_eq_iff [IsManifold (𝓡∂ n) 1 M] (o : Manifold.Orientation (𝓡∂ n) M)
    (x : M) : quadrantOrientation (orientation n o) (mk n x) =
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation ↔
      o.toFun x = (finrankBasis n).orientation := by
  obtain ⟨A, hA, h⟩ := ModelChange.preserves_equiv (contMDiffOn_halfSpaceQuadrant n 1)
    (contMDiffOn_halfSpaceQuadrant_symm n 1) o (h := chartAt_mem_source_halfSpaceQuadrant n M) x
  obtain ⟨c, hc, hc'⟩ := exists_mfderiv_equiv n x
  refine reindex_eq_standard_iff.trans (Eq.congr_left ?_)
  refine h.symm.trans ((Orientation.reindex_finCongr_rfl _ _).trans ?_)
  exact map_eq_self_of_pos A hc (fun v => (hA v).trans (hc' v)) _ (by simp)

end OverQuadrant

end ComplementaryLemmas
