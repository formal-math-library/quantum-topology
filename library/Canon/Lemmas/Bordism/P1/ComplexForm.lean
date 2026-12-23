/-
The Pontryagin form of a complex connection from those of three real ones.
-/
import Canon.Lemmas.Bordism.P1.ComplexDensity
import Canon.Lemmas.Bordism.P1.SmoothBilinear
import Canon.Lemmas.Manifold.Pontryagin.PlaneTensor

/-!
# The Pontryagin form of a complex connection

Let `∇ + i B` be a connection on the complexified tangent bundle of a four-manifold.  In a chart its
form is a one-form with values in the endomorphisms of `ℂ⁴`, and the real part of its Pontryagin
form is `2 P (∇) - (P (∇ + B) + P (∇ - B)) / 2` for the forms `P` of the real connections `∇`,
`∇ + B` and `∇ - B`.

## Main definitions

* `BordismB.matrixEnd`: the endomorphism of a complex matrix, as a real map.
* `BordismB.complexify`: the complexification of a real endomorphism of the model space.
* `BordismB.complexForm`: the form of the connection in a chart.

## Main results

* `BordismB.complexPontryaginForm_apply`: the value of the form on any four vectors.
* `BordismB.complexPontryaginForm_eq`: the formula.
* `BordismB.continuousInCharts_complexPontryaginForm`: the form is continuous in charts.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

/-- The real-linear endomorphisms of `ℂⁿ`. -/
abbrev ComplexEnd (n : ℕ) : Type := (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)

/-- The endomorphism of `ℂⁿ` given by a matrix, as a real map. -/
def matrixEnd (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ComplexEnd n where
  toFun A := LinearMap.toContinuousLinearMap (A.mulVecLin.restrictScalars ℝ)
  map_add' A B := ContinuousLinearMap.ext fun c => Matrix.add_mulVec A B c
  map_smul' r A := ContinuousLinearMap.ext fun c => Matrix.smul_mulVec r A c

/-- The value of the endomorphism. -/
theorem matrixEnd_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) :
    matrixEnd n A c = A.mulVec c := rfl

/-- The endomorphism of a product. -/
theorem matrixEnd_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixEnd n (A * B) = matrixEnd n A * matrixEnd n B :=
  ContinuousLinearMap.ext fun c => (Matrix.mulVec_mulVec c A B).symm

/-- The real part of the complex trace of a complex-linear endomorphism, written with the real
trace. -/
def reTrace (n : ℕ) : ComplexEnd n →L[ℝ] ℝ := (1 / 2 : ℝ) • clmTrace (Fin n → ℂ)

/-- The trace of a product does not depend on the order. -/
theorem reTrace_mul_comm {n : ℕ} (A B : ComplexEnd n) : reTrace n (A * B) = reTrace n (B * A) :=
  congrArg ((1 / 2 : ℝ) * ·) (clmTrace_mul_comm A B)

/-- The real part of the trace of a complex matrix. -/
theorem reTrace_matrixEnd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    reTrace n (matrixEnd n A) = A.trace.re := by
  have h := PlaneProjection.trace_restrictScalars A.mulVecLin
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq] at h
  show 1 / 2 * LinearMap.trace ℝ (Fin n → ℂ) (A.mulVecLin.restrictScalars ℝ) = _
  rw [← Matrix.toLin'_apply', h]
  ring

/-- The complex matrix of an endomorphism of the model space. -/
def complexMatrix (X : BoundingModel →L[ℝ] BoundingModel) : Matrix (Fin 4) (Fin 4) ℂ :=
  (LinearMap.toMatrix boundingBasis boundingBasis
    (X : BoundingModel →ₗ[ℝ] BoundingModel)).map (algebraMap ℝ ℂ)

/-- The entries of the matrix. -/
theorem complexMatrix_apply (X : BoundingModel →L[ℝ] BoundingModel) (i j : Fin 4) :
    complexMatrix X i j = (boundingBasis.repr (X (boundingBasis j)) i : ℂ) := by
  rw [complexMatrix, Matrix.map_apply, LinearMap.toMatrix_apply]
  rfl

/-- The matrix of a product. -/
theorem complexMatrix_mul (X Y : BoundingModel →L[ℝ] BoundingModel) :
    complexMatrix (X * Y) = complexMatrix X * complexMatrix Y := by
  rw [complexMatrix, complexMatrix, complexMatrix, ← Matrix.map_mul]
  exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.map (algebraMap ℝ ℂ))
    (LinearMap.toMatrix_comp boundingBasis boundingBasis boundingBasis _ _)

/-- The matrix of a sum. -/
theorem complexMatrix_add (X Y : BoundingModel →L[ℝ] BoundingModel) :
    complexMatrix (X + Y) = complexMatrix X + complexMatrix Y := by
  ext i j
  simp [complexMatrix_apply]

/-- The matrix of a difference. -/
theorem complexMatrix_sub (X Y : BoundingModel →L[ℝ] BoundingModel) :
    complexMatrix (X - Y) = complexMatrix X - complexMatrix Y := by
  ext i j
  simp [complexMatrix_apply]

/-- The matrix of a multiple. -/
theorem complexMatrix_smul (r : ℝ) (X : BoundingModel →L[ℝ] BoundingModel) :
    complexMatrix (r • X) = r • complexMatrix X := by
  ext i j
  simp [complexMatrix_apply]

/-- The complex trace of the matrix is real. -/
theorem trace_complexMatrix (X : BoundingModel →L[ℝ] BoundingModel) :
    (complexMatrix X).trace = (clmTrace BoundingModel X : ℂ) := by
  rw [clmTrace_apply, LinearMap.trace_eq_matrix_trace ℝ boundingBasis, complexMatrix]
  exact (AddMonoidHom.map_trace (algebraMap ℝ ℂ : ℝ →+ ℂ) _).symm

/-- The multiple by `a` of the complexification of an endomorphism of the model space. -/
def complexifyMul (a : ℂ) : (BoundingModel →L[ℝ] BoundingModel) →L[ℝ] ComplexEnd 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => matrixEnd 4 (a • complexMatrix X)
      map_add' := fun X Y => by
        rw [complexMatrix_add, smul_add, map_add]
      map_smul' := fun r X => by
        rw [complexMatrix_smul, smul_comm, map_smul, RingHom.id_apply] }

/-- The complexification of an endomorphism of the model space. -/
abbrev complexify : (BoundingModel →L[ℝ] BoundingModel) →L[ℝ] ComplexEnd 4 := complexifyMul 1

/-- The value of the complexification. -/
theorem complexifyMul_apply (a : ℂ) (X : BoundingModel →L[ℝ] BoundingModel) :
    complexifyMul a X = matrixEnd 4 (a • complexMatrix X) := rfl

/-- The multiple of a complexification on a complexification. -/
theorem complexifyMul_mul (a : ℂ) (X Y : BoundingModel →L[ℝ] BoundingModel) :
    complexifyMul a (X * Y) = complexifyMul a X * complexify Y := by
  rw [complexifyMul_apply, complexifyMul_apply, complexifyMul_apply, ← matrixEnd_mul,
    complexMatrix_mul, one_smul, smul_mul_assoc]

/-- A complexification on the multiple of a complexification. -/
theorem complexify_mul_complexifyMul (a : ℂ) (X Y : BoundingModel →L[ℝ] BoundingModel) :
    complexifyMul a (X * Y) = complexify X * complexifyMul a Y := by
  rw [complexifyMul_apply, complexifyMul_apply, complexifyMul_apply, ← matrixEnd_mul,
    complexMatrix_mul, one_smul, mul_smul_comm]

/-- The complexification of the identity. -/
theorem complexify_one : complexify 1 = 1 := by
  rw [complexifyMul_apply, one_smul, complexMatrix]
  refine ContinuousLinearMap.ext fun c => ?_
  rw [matrixEnd_apply, show LinearMap.toMatrix boundingBasis boundingBasis
    ((1 : BoundingModel →L[ℝ] BoundingModel) : BoundingModel →ₗ[ℝ] BoundingModel) = 1 from
    LinearMap.toMatrix_id boundingBasis, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec]
  rfl

/-- The complexification and its multiple by `i` multiply as real and imaginary part. -/
theorem isComplexification_complexify :
    IsComplexification complexify (complexifyMul Complex.I) := fun p q p' q' => by
  rw [complexifyMul_apply, complexifyMul_apply, complexifyMul_apply, complexifyMul_apply,
    complexifyMul_apply, complexifyMul_apply, ← map_add, ← map_add, ← map_add, ← matrixEnd_mul,
    complexMatrix_sub, complexMatrix_add, complexMatrix_mul, complexMatrix_mul, complexMatrix_mul,
    complexMatrix_mul]
  congr 1
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul Complex.I Complex.I,
    Complex.I_mul_I]
  simp only [one_smul, neg_smul, smul_add]
  abel

/-- The real part of the trace of a complexification. -/
theorem reTrace_complexify (p q : BoundingModel →L[ℝ] BoundingModel) :
    reTrace 4 (complexify p + complexifyMul Complex.I q) = clmTrace BoundingModel p := by
  rw [complexifyMul_apply, complexifyMul_apply, ← map_add, reTrace_matrixEnd, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, trace_complexMatrix, trace_complexMatrix]
  simp

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  (cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x))
  (B : (x : W) → TangentSpace boundingCorners x →ₗ[ℝ]
    TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x)

/-- The field of bilinear maps in a chart, as a continuous map. -/
def bilinearForm (c : W) : BoundingModel → BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel :=
  connectionForm (addBilinear cov B) c - connectionForm cov c

/-- The form of the connection `∇ + i B` in a chart, as a continuous map. -/
def complexForm (c : W) (z : BoundingModel) : BoundingModel →L[ℝ] ComplexEnd 4 :=
  complexify.comp (connectionForm cov c z) + (complexifyMul Complex.I).comp (bilinearForm cov B c z)

/-- The field of bilinear maps in a chart on the coordinate vectors. -/
theorem bilinearForm_basis (c : W) (z w : BoundingModel) (j : Fin 4) :
    bilinearForm cov B c z w (boundingBasis j) = chartBilinear B c z w (boundingBasis j) := by
  show connectionForm (addBilinear cov B) c z w (boundingBasis j) -
    connectionForm cov c z w (boundingBasis j) = _
  rw [connectionForm_addBilinear_basis, add_sub_cancel_left]

/-- The field of bilinear maps in a chart, at a point of the chart and on any vectors. -/
theorem bilinearForm_apply {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source)
    (w v : BoundingModel) :
    bilinearForm cov B c (extChartAt boundingCorners c p) w v =
      tangentCoordChange boundingCorners p c p
        (B p (tangentCoordChange boundingCorners c p p w) (coordField c v p)) := by
  show connectionForm (addBilinear cov B) c (extChartAt boundingCorners c p) w v -
    connectionForm cov c (extChartAt boundingCorners c p) w v = _
  rw [connectionForm_addBilinear_apply cov B hp, add_sub_cancel_left]

/-- The continuous form is the form of the connection. -/
theorem complexForm_apply (c : W) (z w : BoundingModel) :
    complexForm cov B c z w = matrixEnd 4 (complexOneForm cov B c z w) := by
  show complexify (connectionForm cov c z w) +
    complexifyMul Complex.I (bilinearForm cov B c z w) = _
  rw [complexifyMul_apply, complexifyMul_apply, ← map_add]
  congr 1
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, complexMatrix_apply,
    complexMatrix_apply, bilinearForm_basis, one_smul]
  rfl

/-- The form of the connection `∇ + B`. -/
theorem connectionForm_addBilinear (c : W) :
    connectionForm (addBilinear cov B) c = connectionForm cov c + bilinearForm cov B c := by
  rw [bilinearForm]
  abel

/-- The form of the connection `∇ - B`. -/
theorem connectionForm_addBilinear_neg (c : W) :
    connectionForm (addBilinear cov (-B)) c = connectionForm cov c - bilinearForm cov B c := by
  refine funext fun z => ContinuousLinearMap.ext fun w => ContinuousLinearMap.coe_injective
    (boundingBasis.ext fun j => ?_)
  show connectionForm (addBilinear cov (-B)) c z w (boundingBasis j) =
    connectionForm cov c z w (boundingBasis j) - bilinearForm cov B c z w (boundingBasis j)
  rw [connectionForm_addBilinear_basis, bilinearForm_basis, sub_eq_add_neg]
  congr 1
  exact map_neg (tangentCoordChange boundingCorners ((extChartAt boundingCorners c).symm z) c
    ((extChartAt boundingCorners c).symm z)) _

variable {cov B}

/-- The curvature of the connection `∇ + i B` is that of its form in the chart. -/
theorem matrixEnd_complexCurvature {x : W}
    (hA : DifferentiableWithinAt ℝ (connectionForm cov x) (range boundingCorners)
      (extChartAt boundingCorners x x))
    (hb : DifferentiableWithinAt ℝ (bilinearForm cov B x) (range boundingCorners)
      (extChartAt boundingCorners x x)) (u v : BoundingModel) :
    matrixEnd 4 (complexCurvature cov B x u v) =
      localCurvature (complexForm cov B x) (range boundingCorners)
        (extChartAt boundingCorners x x) u v := by
  set z := extChartAt boundingCorners x x
  have hu : UniqueDiffWithinAt ℝ (range boundingCorners) z :=
    boundingCorners.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have hC := hasFDerivWithinAt_complex complexify (complexifyMul Complex.I) hA hb
  let N : BoundingModel → BoundingModel → Matrix (Fin 4) (Fin 4) ℂ := fun p q =>
    (1 : ℂ) • complexMatrix (fderivWithin ℝ (connectionForm cov x) (range boundingCorners) z p q) +
      Complex.I • complexMatrix
        (fderivWithin ℝ (bilinearForm cov B x) (range boundingCorners) z p q)
  have hN : ∀ p q, fderivWithin ℝ (complexForm cov B x) (range boundingCorners) z p q =
      matrixEnd 4 (N p q) := fun p q => by
    refine (congrArg (fun L => L p q) (hC.fderivWithin hu)).trans ?_
    exact (map_add (matrixEnd 4) _ _).symm
  have hentry : ∀ (p q : BoundingModel) (i j : Fin 4), fderivWithin ℝ
      (fun y => complexOneForm cov B x y q i j) (range boundingCorners) z p = N p q i j := by
    intro p q i j
    let ε : ComplexEnd 4 →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) (Pi.single j 1))
    have hε : ∀ A : Matrix (Fin 4) (Fin 4) ℂ, ε (matrixEnd 4 A) = A i j := fun A => by
      show (A.mulVec (Pi.single j 1)) i = A i j
      rw [Matrix.mulVec_single_one]
      rfl
    have hf : (fun y => complexOneForm cov B x y q i j) = fun y => ε (complexForm cov B x y q) :=
      funext fun y => by rw [complexForm_apply, hε]
    rw [hf, ← hε (N p q), ← hN]
    exact fderivWithin_comp_apply hu hC.differentiableWithinAt ε p q
  rw [localCurvature, hN, hN, complexForm_apply, complexForm_apply, ← matrixEnd_mul,
    ← matrixEnd_mul, ← map_sub, ← map_sub, ← map_add]
  congr 1
  rw [complexCurvature]
  congr 1
  ext i j
  rw [Matrix.of_apply, hentry, hentry, Matrix.sub_apply]

variable [T2Space W]

/-- The imaginary part of the form is differentiable. -/
theorem differentiableWithinAt_bilinearForm
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source) :
    DifferentiableWithinAt ℝ (bilinearForm cov B c) (range boundingCorners)
      (extChartAt boundingCorners c p) := by
  rw [bilinearForm]
  exact differentiableWithinAt_sub_form (differentiableWithinAt_connectionForm
    (contMDiffCovariantDerivative_addBilinear hcov hB) hp)
      (differentiableWithinAt_connectionForm hcov hp)

omit [T2Space W] in
/-- The field `-B` is smooth with `B`. -/
theorem IsSmoothBilinear.neg (hB : IsSmoothBilinear B) : IsSmoothBilinear (-B) :=
  fun v s hv hs => (hB v s hv hs).neg_section

/-- **The Pontryagin form of a complex connection** from those of three real ones. -/
theorem complexPontryaginForm_eq
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    (x : W) (v : Fin 4 → BoundingModel) :
    complexPontryaginForm cov B x v = 2 * pontryaginForm cov x v -
      (1 / 2) * (pontryaginForm (addBilinear cov B) x v +
        pontryaginForm (addBilinear cov (-B)) x v) := by
  have hx := mem_extChartAt_source (I := boundingCorners) x
  have hA := differentiableWithinAt_connectionForm hcov hx
  have hb := differentiableWithinAt_bilinearForm hcov hB hx
  have hz : UniqueDiffWithinAt ℝ (range boundingCorners) (extChartAt boundingCorners x x) :=
    boundingCorners.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have h := pontryaginDensity_complex isComplexification_complexify clmTrace_mul_comm
    reTrace_complexify hz hA hb boundingBasis
  have hd : complexPontryaginForm cov B x v = -(1 / (32 * Real.pi ^ 2)) *
      pontryaginDensity (reTrace 4) (complexForm cov B x) (range boundingCorners) boundingBasis
        (extChartAt boundingCorners x x) * boundingBasis.det v := by
    show (_ • boundingVolume) v = _
    rw [ContinuousAlternatingMap.smul_apply, boundingVolume_apply, smul_eq_mul]
    congr 2
    refine congrArg altSum (funext fun σ => ?_)
    rw [← matrixEnd_complexCurvature hA hb, ← matrixEnd_complexCurvature hA hb, ← matrixEnd_mul,
      reTrace_matrixEnd]
  rw [hd, pontryaginForm_apply hcov, pontryaginForm_apply
    (contMDiffCovariantDerivative_addBilinear hcov hB), pontryaginForm_apply
    (contMDiffCovariantDerivative_addBilinear hcov hB.neg), connectionForm_addBilinear,
    connectionForm_addBilinear_neg, pontryaginDensity_eq_det _ _ _ boundingBasis v,
    pontryaginDensity_eq_det _ _ _ boundingBasis v, pontryaginDensity_eq_det _ _ _ boundingBasis v]
  show -(1 / (32 * Real.pi ^ 2)) * pontryaginDensity (reTrace 4) (fun y =>
    complexify.comp (connectionForm cov x y) +
      (complexifyMul Complex.I).comp (bilinearForm cov B x y)) _ _ _ * _ = _
  rw [h]
  ring

/-- **The value of the Pontryagin form on any four vectors.** -/
theorem complexPontryaginForm_apply
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    (x : W) (v : Fin 4 → BoundingModel) :
    complexPontryaginForm cov B x v = -(1 / (32 * Real.pi ^ 2)) *
      pontryaginDensity (reTrace 4) (complexForm cov B x) (range boundingCorners) v
        (extChartAt boundingCorners x x) := by
  have hx := mem_extChartAt_source (I := boundingCorners) x
  have hA := differentiableWithinAt_connectionForm hcov hx
  have hb := differentiableWithinAt_bilinearForm hcov hB hx
  have hz : UniqueDiffWithinAt ℝ (range boundingCorners) (extChartAt boundingCorners x x) :=
    boundingCorners.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have h := pontryaginDensity_complex isComplexification_complexify clmTrace_mul_comm
    reTrace_complexify hz hA hb v
  rw [complexPontryaginForm_eq hcov hB, pontryaginForm_apply hcov, pontryaginForm_apply
    (contMDiffCovariantDerivative_addBilinear hcov hB), pontryaginForm_apply
    (contMDiffCovariantDerivative_addBilinear hcov hB.neg), connectionForm_addBilinear,
    connectionForm_addBilinear_neg]
  refine Eq.trans ?_ (congrArg (-(1 / (32 * Real.pi ^ 2)) * ·) h.symm)
  ring

/-- **The Pontryagin form of a smooth complex connection is continuous in charts.** -/
theorem continuousInCharts_complexPontryaginForm
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B) :
    ContinuousInCharts boundingCorners (complexPontryaginForm cov B) := fun c v =>
  ((continuousOn_const.mul (continuousInCharts_pontryaginForm hcov c v)).sub
    (continuousOn_const.mul ((continuousInCharts_pontryaginForm
      (contMDiffCovariantDerivative_addBilinear hcov hB) c v).add
        (continuousInCharts_pontryaginForm
          (contMDiffCovariantDerivative_addBilinear hcov hB.neg) c v)))).congr
    fun x _ => complexPontryaginForm_eq hcov hB x _

/-- Where the field of bilinear maps vanishes the real Pontryagin form is unchanged. -/
theorem pontryaginForm_addBilinear_eq
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    {q : W} (h : ∀ᶠ y in 𝓝 q, B y = 0) :
    pontryaginForm (addBilinear cov B) q = pontryaginForm cov q := by
  set e := extChartAt boundingCorners q
  have hqs : q ∈ e.source := mem_extChartAt_source q
  have hev : ∀ᶠ y in 𝓝[range boundingCorners] (e q),
      connectionForm (addBilinear cov B) q y = connectionForm cov q y := by
    have ht : Tendsto e.symm (𝓝[range boundingCorners] (e q)) (𝓝 q) := by
      have h := continuousAt_extChartAt_symm' (I := boundingCorners) hqs
      rw [ContinuousAt, e.left_inv hqs] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually h, eventually_mem_set.2 (extChartAt_target_mem_nhdsWithin' hqs)]
      with y hy hyt
    refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun x => ?_
    rw [← e.right_inv hyt, connectionForm_addBilinear_apply cov B (e.map_target hyt), hy]
    exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pontryaginForm_apply (contMDiffCovariantDerivative_addBilinear hcov hB) q v,
    pontryaginForm_apply hcov q v]
  refine congrArg _ (congrArg altSum (funext fun σ => ?_))
  exact congrArg (clmTrace BoundingModel) (congrArg₂ (· * ·)
    (localCurvature_congr hev (extChartAt_target_subset_range q (e.map_source hqs)) _ _)
    (localCurvature_congr hev (extChartAt_target_subset_range q (e.map_source hqs)) _ _))

/-- Where the imaginary part vanishes the Pontryagin form is that of the real part. -/
theorem complexPontryaginForm_eq_of_eventually_eq_zero
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    {q : W} (h : ∀ᶠ y in 𝓝 q, B y = 0) : complexPontryaginForm cov B q = pontryaginForm cov q := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (complexPontryaginForm_eq hcov hB q v).trans ?_
  rw [pontryaginForm_addBilinear_eq hcov hB h, pontryaginForm_addBilinear_eq hcov hB.neg
    (h.mono fun y hy => by rw [Pi.neg_apply, hy, neg_zero])]
  ring

end BordismB

end
