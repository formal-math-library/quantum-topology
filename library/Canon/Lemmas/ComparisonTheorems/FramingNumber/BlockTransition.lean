/-
The change between two complex frames with two forms in common.
-/
import Canon.Lemmas.Bordism.P1.FrameTransition
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SphereDirection
import Canon.Lemmas.Gauge.CheegerChernSimons.UnitColumn

/-!
# The change between two frames with two forms in common

Two complex coframes of a four-manifold with the same determinant have their last two forms in
common.  The change of frame then has the cubic form `Re trace (g⁻¹ dg)³` of its upper left block, a
map to `SL(2, ℂ)`, and the integral of that form over a cycle is twelve times the integral of the
volume form of the three-sphere along the coefficients of the second form of one coframe at the
first two forms of the other.

## Main definitions

* `ComparisonTheorems.FramingNumber.upperBlock`: the upper left block.
* `ComparisonTheorems.FramingNumber.secondRow`: the coefficients of the second form.

## Main results

* `ComparisonTheorems.FramingNumber.chainIntegral_realCubicForm_of_two`: the periods of maps to
  `SL(2, ℂ)`.
* `ComparisonTheorems.FramingNumber.exists_blockTransition`: the cubic form of the change of frame.
* `ComparisonTheorems.FramingNumber.chainIntegral_realCubicForm_eq`: its periods.
-/

open Set Filter Module Manifold TopologicalSpace RadialCone
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator Quaternion Real
open BordismB Manifold3.KKT

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- The reflection of `ℝ⁴` which exchanges the two pairs of coordinates and changes one sign. -/
def exchangeReflection : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ![y 2, -y 3, y 0, y 1]
      map_add' := fun y z => by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun r y => by
        ext i
        fin_cases i <;> simp }

/-- The coordinates of the image. -/
theorem exchangeReflection_apply (y : Fin 4 → ℝ) :
    exchangeReflection y = ![y 2, -y 3, y 0, y 1] := rfl

/-- The reflection changes the sign of the determinant. -/
theorem detForm_exchangeReflection (v : Fin 4 → Fin 4 → ℝ) :
    detForm (fun i => exchangeReflection (v i)) = -detForm v := by
  rw [detForm_apply, detForm_apply, Module.Basis.det_apply, Module.Basis.det_apply]
  simp [Module.Basis.toMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
    exchangeReflection_apply]
  ring

/-- The unit quaternion of the first column `(a, b)` of a matrix and the direction of `(-b, a)`. -/
theorem sphereDirection_eq (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    sphereDirection ![-Y 1 0, Y 0 0] =
      exchangeReflection (Quaternion.coordinates (Gauge.unitColumn Y)) := by
  have h : ‖Gauge.columnQuaternionCLM Y‖ = √(‖Y 1 0‖ ^ 2 + ‖Y 0 0‖ ^ 2) := by
    refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _)).2 ?_ |>.symm
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      Gauge.columnQuaternionCLM_apply, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    ring
  rw [Gauge.unitColumn, map_smul, h, sphereDirection, map_smul]
  congr 1
  simp

section Periods

open Matrix Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The volume form of the sphere pulled back through the reflection. -/
theorem pullback_exchangeReflection {q : M → Fin 4 → ℝ} {x : M}
    (hq : MDifferentiableAt I 𝓘(ℝ, Fin 4 → ℝ) q x) :
    Manifold.pullback I 𝓘(ℝ, Fin 4 → ℝ) (fun y => exchangeReflection (q y))
        (Manifold.coordForm sphereForm) x =
      -Manifold.pullback I 𝓘(ℝ, Fin 4 → ℝ) q (Manifold.coordForm sphereForm) x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hB : ∀ w : TangentSpace I x, mvfderiv I (fun y => exchangeReflection (q y)) x w =
      exchangeReflection (mvfderiv I q x w) := fun w =>
    congrArg (fun T : TangentSpace I x →L[ℝ] (Fin 4 → ℝ) => T w)
      (Manifold.mvfderiv_clm_comp exchangeReflection hq)
  show detForm (Matrix.vecCons (exchangeReflection (q x))
      fun j => mvfderiv I (fun y => exchangeReflection (q y)) x (v j)) =
    -detForm (Matrix.vecCons (q x) fun j => mvfderiv I q x (v j))
  rw [← detForm_exchangeReflection]
  refine congrArg detForm (funext fun j => ?_)
  cases j using Fin.cases with
  | zero => rfl
  | succ j => exact hB (v j)

variable [IsManifold I ∞ M]

/-- **The periods for `SL(2, ℂ)` are those of the three-sphere.** -/
theorem chainIntegral_realCubicForm_of_two (g : GaugeTransformation I M (specialLinearMker 2))
    {z : Manifold.SmoothSimplex I M 3 →₀ ℤ} (hz : Manifold.chainBoundary 2 z = 0) :
    Manifold.chainIntegral I (realCubicForm Complex.reCLM g) z =
      -12 * Manifold.chainIntegral I (Manifold.pullback I 𝓘(ℝ, Fin 4 → ℝ)
        (fun x => Quaternion.coordinates (unitColumn (g x)))
          (Manifold.coordForm sphereForm)) z := by
  have hd : ∀ x, (g x).det ≠ 0 := fun x => by rw [g.det_eq_one]; exact one_ne_zero
  let q : M → ℍ[ℝ] := fun x => unitColumn (g x)
  have hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q := fun x =>
    (contDiffAt_unitColumn (hd x)).contMDiffAt.comp x (g.smooth' x)
  have hq1 : ∀ x, ‖q x‖ = 1 := fun x => norm_unitColumn (hd x)
  let K := g.compMap (fun Y => Quaternion.toMatrixCLM (unitColumn Y))
    (fun x => Quaternion.toMatrixCLM.contDiff.contDiffAt.comp (g x) (contDiffAt_unitColumn (hd x)))
    fun x => by
      show (Quaternion.toMatrix (q x)).det = 1
      rw [Quaternion.det_toMatrix, Quaternion.normSq_eq_norm_mul_self, hq1]
      simp
  have hT : ∀ x, ((K.invSL.mulSL g) x).BlockTriangular id := by
    intro x i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    show ((Quaternion.toMatrix (unitColumn (g x))).adjugate * g x) 1 0 = 0
    rw [adjugate_toMatrix, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.toMatrix_apply]
    apply Complex.ext <;> simp [unitColumn] <;> rw [columnQuaternionCLM_apply] <;> ring
  have hsum : cubicPeriod g z = cubicPeriod K z := by
    rw [← cubicPeriod_congr_fun (g := K.mulSL (K.invSL.mulSL g)) (g' := g) (fun x => ?_) z,
      cubicPeriod_mulSL _ _ hz,
      cubicPeriod_of_blockTriangular Function.injective_id _ hT, add_zero]
    show K x * ((K x).adjugate * g x) = g x
    rw [← mul_assoc, K.mul_adjugate_self, one_mul]
  refine (congrArg Complex.re hsum).trans ?_
  show Manifold.chainIntegral I (realCubicForm Complex.reCLM K) z = _
  rw [realCubicForm_toMatrix _ hq hq1 K fun _ => rfl, Manifold.chainIntegral_const_smul]
  simp [q]

/-- The periods for `SL(2, ℂ)` along the direction of `(-b, a)`, where `(a, b)` is the first
column. -/
theorem chainIntegral_realCubicForm_eq_direction
    (g : GaugeTransformation I M (specialLinearMker 2)) {z : Manifold.SmoothSimplex I M 3 →₀ ℤ}
    (hz : Manifold.chainBoundary 2 z = 0) :
    Manifold.chainIntegral I (realCubicForm Complex.reCLM g) z =
      12 * Manifold.chainIntegral I (Manifold.pullback I 𝓘(ℝ, Fin 4 → ℝ)
        (fun x => sphereDirection ![-g x 1 0, g x 0 0]) (Manifold.coordForm sphereForm)) z := by
  have hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => unitColumn (g x) := fun x =>
    (contDiffAt_unitColumn (by rw [g.det_eq_one]; exact one_ne_zero)).contMDiffAt.comp x
      (g.smooth' x)
  have hform : Manifold.pullback I 𝓘(ℝ, Fin 4 → ℝ)
      (fun x => sphereDirection ![-g x 1 0, g x 0 0]) (Manifold.coordForm sphereForm) =
        (-1 : ℝ) • Manifold.pullback I 𝓘(ℝ, Fin 4 → ℝ)
          (fun x => Quaternion.coordinates (unitColumn (g x)))
            (Manifold.coordForm sphereForm) := by
    funext x
    rw [Pi.smul_apply, neg_one_smul]
    simp only [sphereDirection_eq]
    exact pullback_exchangeReflection
      ((Quaternion.coordinates.contMDiff.comp hq).mdifferentiableAt (by simp))
  rw [chainIntegral_realCubicForm_of_two g hz, hform, Manifold.chainIntegral_const_smul]
  ring

end Periods

/-- The cubic trace of matrices with two zero rows is that of their blocks. -/
theorem trace_cubic_block {A : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ}
    {B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} (h2 : ∀ l j, A l 2 j = 0) (h3 : ∀ l j, A l 3 j = 0)
    (h : ∀ l i j, A l (Fin.castAdd 2 i) (Fin.castAdd 2 j) = B l i j) :
    (A 0 * (A 1 * A 2 - A 2 * A 1)).trace = (B 0 * (B 1 * B 2 - B 2 * B 1)).trace := by
  have h00 : ∀ l, A l 0 0 = B l 0 0 := fun l => h l 0 0
  have h01 : ∀ l, A l 0 1 = B l 0 1 := fun l => h l 0 1
  have h10 : ∀ l, A l 1 0 = B l 1 0 := fun l => h l 1 0
  have h11 : ∀ l, A l 1 1 = B l 1 1 := fun l => h l 1 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Fin.sum_univ_four, Fin.sum_univ_two, h2, h3, h00, h01, h10, h11]
  ring

/-- The cubic form of a map to `SL(4, ℂ)` whose Maurer–Cartan form has two zero rows. -/
theorem realCubicForm_eq_of_block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : Gauge.GaugeTransformation I M (Gauge.specialLinearMker 4)}
    {g₀ : Gauge.GaugeTransformation I M (Gauge.specialLinearMker 2)}
    (h2 : ∀ x v j, g.maurerCartan x ![v] 2 j = 0) (h3 : ∀ x v j, g.maurerCartan x ![v] 3 j = 0)
    (h : ∀ x v i j, g.maurerCartan x ![v] (Fin.castAdd 2 i) (Fin.castAdd 2 j) =
      g₀.maurerCartan x ![v] i j) (L : ℂ →L[ℝ] ℝ) :
    Gauge.realCubicForm L g = Gauge.realCubicForm L g₀ := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Gauge.realCubicForm_apply, Gauge.realCubicForm_apply]
  exact congrArg (fun t : ℂ => L ((3 : ℝ) • t)) (trace_cubic_block
    (A := fun l => g.maurerCartan x ![v l]) (B := fun l => g₀.maurerCartan x ![v l])
    (fun l => h2 x (v l)) (fun l => h3 x (v l)) fun l => h x (v l))

/-- The upper left block of the matrix of an endomorphism of `ℂ⁴`. -/
def upperBlock : ComplexEnd 4 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.of fun i j => A (Pi.single (Fin.castAdd 2 j) 1) (Fin.castAdd 2 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The entries of the block. -/
theorem upperBlock_apply (A : ComplexEnd 4) (i j : Fin 2) :
    upperBlock A i j = A (Pi.single (Fin.castAdd 2 j) 1) (Fin.castAdd 2 i) := rfl

/-- The block of a product whose second factor maps the first two basis vectors to their span. -/
theorem upperBlock_mul {A B : ComplexEnd 4}
    (h2 : ∀ j : Fin 2, B (Pi.single (Fin.castAdd 2 j) 1) 2 = 0)
    (h3 : ∀ j : Fin 2, B (Pi.single (Fin.castAdd 2 j) 1) 3 = 0)
    (hA : matrixEnd 4 (endMatrix 4 A) = A) :
    upperBlock (A * B) = upperBlock A * upperBlock B := by
  rw [← hA]
  ext i j
  rw [upperBlock_apply, Matrix.mul_apply, Fin.sum_univ_two]
  show matrixEnd 4 (endMatrix 4 A) (B (Pi.single (Fin.castAdd 2 j) 1)) (Fin.castAdd 2 i) = _
  rw [matrixEnd_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h2, h3]
  simp only [upperBlock_apply, matrixEnd_apply, Matrix.mulVec_single_one]
  simp

/-- The determinant of a matrix whose last two rows are those of the identity. -/
theorem det_eq_det_block {M : Matrix (Fin 4) (Fin 4) ℂ} (h2 : ∀ j, M 2 j = if j = 2 then 1 else 0)
    (h3 : ∀ j, M 3 j = if j = 3 then 1 else 0) :
    M.det = (Matrix.of fun i j : Fin 2 => M (Fin.castAdd 2 i) (Fin.castAdd 2 j)).det := by
  rw [Matrix.det_fin_two, Matrix.det_succ_row M 3, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, h2, h3, Fin.succAbove, Even.neg_one_pow (by decide : Even 6)]

variable {W : Type} {T T' : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)}

/-- The change of frame between two frames is the endomorphism of a matrix, whose determinant is the
quotient of theirs. -/
theorem matrixEnd_frameChange {x : W}
    (h0 : (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0) :
    matrixEnd 4 (endMatrix 4 (frameChange T T' x)) = frameChange T T' x ∧
      (endMatrix 4 (frameChange T T' x)).det * (Matrix.of fun i j => T x (boundingBasis j) i).det =
        (Matrix.of fun i j => T' x (boundingBasis j) i).det := by
  have h : frameChange T T' x = matrixEnd 4 ((Matrix.of fun i j => T' x (boundingBasis j) i) *
      (Matrix.of fun i j => T x (boundingBasis j) i)⁻¹) := by
    rw [frameChange, coframeEnd_apply, coframeEnd_apply, (inverse_matrixEnd h0).2, ← matrixEnd_mul]
  rw [h, endMatrix_matrixEnd, Matrix.det_mul, mul_assoc, ← Matrix.det_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0), Matrix.det_one, mul_one]
  exact ⟨rfl, rfl⟩

/-- A coordinate in which two frames agree is kept by the change of frame. -/
theorem frameChange_apply_of_eq {x : W} (hu : IsUnit (coframeEnd (T x))) {k : Fin 4}
    (h : ∀ v, T' x v k = T x v k) (c : Fin 4 → ℂ) : frameChange T T' x c k = c k := by
  have hk : ∀ a, coframeEnd (T' x) a k = coframeEnd (T x) a k := fun a => by
    simp only [coframeEnd_apply, matrixEnd_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, h]
  refine (hk _).trans ?_
  exact congrFun (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) c) k

variable (T T') in
/-- The coefficients of the second form of `T` at the first two forms of `T'`. -/
def secondRow (x : W) : Fin 2 → ℂ := fun j => upperBlock (frameChange T' T x) 1 j

variable [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W] {U : Opens W}

/-- **The change between two frames with two forms in common** has the cubic form of a map to
`SL(2, ℂ)`. -/
theorem exists_blockTransition (hT : ∀ x ∈ U, IsSmoothCoframeAt boundingCorners T x)
    (hT' : ∀ x ∈ U, IsSmoothCoframeAt boundingCorners T' x)
    (h0 : ∀ x ∈ U, (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0)
    (hd : ∀ x ∈ U, (Matrix.of fun i j => T' x (boundingBasis j) i).det =
      (Matrix.of fun i j => T x (boundingBasis j) i).det)
    (h2 : ∀ x ∈ U, ∀ v, T' x v 2 = T x v 2) (h3 : ∀ x ∈ U, ∀ v, T' x v 3 = T x v 3)
    {g : Gauge.GaugeTransformation boundingCorners U (Gauge.specialLinearMker 4)}
    (hg : ∀ (x : U) (v : TangentSpace boundingCorners x),
      matrixEnd 4 (g.maurerCartan x ![v]) = changeForm T T' x.1 v) :
    ∃ g₀ : Gauge.GaugeTransformation boundingCorners U (Gauge.specialLinearMker 2),
      (∀ x, g₀ x = upperBlock (frameChange T T' x)) ∧
        ∀ L, Gauge.realCubicForm L g = Gauge.realCubicForm L g₀ := by
  have hu : ∀ x ∈ U, IsUnit (coframeEnd (T x)) := fun x hx => (inverse_matrixEnd (h0 x hx)).1
  have hF2 : ∀ x ∈ U, ∀ c, frameChange T T' x c 2 = c 2 := fun x hx =>
    frameChange_apply_of_eq (hu x hx) (h2 x hx)
  have hF3 : ∀ x ∈ U, ∀ c, frameChange T T' x c 3 = c 3 := fun x hx =>
    frameChange_apply_of_eq (hu x hx) (h3 x hx)
  have hs : ∀ x ∈ U, ContMDiffAt boundingCorners 𝓘(ℝ, ComplexEnd 4) ∞ (frameChange T T') x :=
    fun x hx => contMDiffAt_frameChange (hT x hx) (hu x hx) (hT' x hx)
  have hdet : ∀ x ∈ U, (endMatrix 4 (frameChange T T' x)).det = 1 := fun x hx =>
    mul_right_cancel₀ (h0 x hx) (by rw [(matrixEnd_frameChange (h0 x hx)).2, hd x hx, one_mul])
  have hm : ContMDiff boundingCorners 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      fun x : U => upperBlock (frameChange T T' x) := fun x =>
    upperBlock.contDiff.comp_contMDiffAt ((hs x x.2).comp x contMDiff_subtype_val.contMDiffAt)
  have hd1 : ∀ x : U, (upperBlock (frameChange T T' x)).det = 1 := fun x => by
    refine (det_eq_det_block (M := endMatrix 4 (frameChange T T' x)) (fun j => ?_)
      fun j => ?_).symm.trans (hdet x x.2)
    · exact (hF2 x x.2 _).trans (by rw [Pi.single_apply]; simp [eq_comm])
    · exact (hF3 x x.2 _).trans (by rw [Pi.single_apply]; simp [eq_comm])
  let g₀ : Gauge.GaugeTransformation boundingCorners U (Gauge.specialLinearMker 2) :=
    .ofDet _ hm hd1
  refine ⟨g₀, fun x => rfl, fun L => ?_⟩
  have hθ : ∀ (x : U) (v : TangentSpace boundingCorners x) (i j : Fin 4),
      g.maurerCartan x ![v] i j = changeForm T T' x.1 v (Pi.single j 1) i := fun x v i j => by
    rw [← hg, matrixEnd_apply, Matrix.mulVec_single_one]
    rfl
  have hD : ∀ (x : U) (v : TangentSpace boundingCorners x), frameChange T T' x *
      changeForm T T' x.1 v = mvfderiv boundingCorners (frameChange T T') x.1 v := fun x v => by
    have h1 : IsUnit (frameChange T T' x) := by
      rw [← (matrixEnd_frameChange (T' := T') (h0 x x.2)).1]
      exact (inverse_matrixEnd (by rw [hdet x x.2]; exact one_ne_zero)).1
    exact (mul_assoc _ _ _).symm.trans
      ((congrArg (· * _) (Ring.mul_inverse_cancel _ h1)).trans (one_mul _))
  have hk : ∀ k : Fin 4, (∀ x ∈ U, ∀ c, frameChange T T' x c k = c k) →
      ∀ (x : U) (v : TangentSpace boundingCorners x) c, changeForm T T' x.1 v c k = 0 :=
    fun k hF x v c => by
      refine (hF x x.2 _).symm.trans ((congrFun (DFunLike.congr_fun (hD x v) c) k).trans ?_)
      let P : ComplexEnd 4 →L[ℝ] ℂ := (ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) c)
      have h1 : mvfderiv boundingCorners (fun y => P (frameChange T T' y)) x.1 v =
          P (mvfderiv boundingCorners (frameChange T T') x.1 v) :=
        congrArg (fun S : TangentSpace boundingCorners x.1 →L[ℝ] ℂ => S v)
          (mvfderiv_clm_comp P ((hs x x.2).mdifferentiableAt (by simp)))
      refine h1.symm.trans ?_
      have h2 : (fun y => P (frameChange T T' y)) =ᶠ[𝓝 x.1] fun _ => c k := by
        filter_upwards [U.isOpen.mem_nhds x.2] with y hy
        exact hF y hy c
      rw [mvfderiv, h2.mfderiv_eq, mfderiv_const]
      rfl
  refine realCubicForm_eq_of_block (fun x v j => (hθ x v 2 j).trans (hk 2 hF2 x v _))
    (fun x v j => (hθ x v 3 j).trans (hk 3 hF3 x v _)) (fun x v i j => ?_) L
  refine (hθ x v _ _).trans ?_
  rw [Gauge.GaugeTransformation.maurerCartan_apply,
    Gauge.GaugeTransformation.differentialForm_apply]
  have hF := ((hs x x.2).mdifferentiableAt (by simp)).hasMFDerivAt
  set D : BoundingModel →L[ℝ] ComplexEnd 4 := mfderiv boundingCorners 𝓘(ℝ, ComplexEnd 4)
    (frameChange T T') x.1
  have h1 : mfderiv boundingCorners 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun x : U => upperBlock (frameChange T T' x)) x = upperBlock.comp D := by
    have h := upperBlock.hasMFDerivAt.comp x.1 hF
    have h' := h.comp x ((contMDiff_subtype_val (I := boundingCorners) (n := ∞)
      (U := U)).mdifferentiable (by simp) x).hasMFDerivAt
    rw [mfderiv_opens_subtype_val] at h'
    exact h'.mfderiv
  have h2 : upperBlock (D v) = g₀ x * upperBlock (changeForm T T' x.1 v) :=
    (congrArg upperBlock (hD x v)).symm.trans (upperBlock_mul (fun j => hk 2 hF2 x v _)
      (fun j => hk 3 hF3 x v _) (matrixEnd_frameChange (h0 x x.2)).1)
  have h3 : (g₀ x).adjugate * upperBlock (D v) = upperBlock (changeForm T T' x.1 v) := by
    rw [h2, ← mul_assoc, g₀.adjugate_mul_self, one_mul]
  refine (congrFun (congrFun h3 i) j).symm.trans ?_
  exact congrArg (fun S : BoundingModel →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ =>
    ((g₀ x).adjugate * S v) i j) h1.symm

/-- **The cubic form of the change between two frames with two forms in common** has the periods of
the sphere form along the coefficients of the second form. -/
theorem chainIntegral_realCubicForm_eq (hT : ∀ x ∈ U, IsSmoothCoframeAt boundingCorners T x)
    (hT' : ∀ x ∈ U, IsSmoothCoframeAt boundingCorners T' x)
    (h0 : ∀ x ∈ U, (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0)
    (hd : ∀ x ∈ U, (Matrix.of fun i j => T' x (boundingBasis j) i).det =
      (Matrix.of fun i j => T x (boundingBasis j) i).det)
    (h2 : ∀ x ∈ U, ∀ v, T' x v 2 = T x v 2) (h3 : ∀ x ∈ U, ∀ v, T' x v 3 = T x v 3)
    {g : Gauge.GaugeTransformation boundingCorners U (Gauge.specialLinearMker 4)}
    (hg : ∀ (x : U) (v : TangentSpace boundingCorners x),
      matrixEnd 4 (g.maurerCartan x ![v]) = changeForm T T' x.1 v)
    {z : SmoothSimplex boundingCorners U 3 →₀ ℤ} (hz : chainBoundary 2 z = 0) :
    chainIntegral boundingCorners (Gauge.realCubicForm Complex.reCLM g) z =
      12 * chainIntegral boundingCorners (pullback boundingCorners 𝓘(ℝ, Fin 4 → ℝ)
        (fun x : U => sphereDirection (secondRow T T' x)) (coordForm sphereForm)) z := by
  obtain ⟨g₀, hg₀, h⟩ := exists_blockTransition hT hT' h0 hd h2 h3 hg
  have hrow : ∀ x : U, secondRow T T' x = ![-g₀ x 1 0, g₀ x 0 0] := fun x => by
    have h0' : (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0 := by
      rw [hd x x.2]
      exact h0 x x.2
    have hu : IsUnit (coframeEnd (T x)) := (inverse_matrixEnd (h0 x x.2)).1
    have hu' : IsUnit (coframeEnd (T' x)) := (inverse_matrixEnd h0').1
    have h1 : frameChange T' T x * frameChange T T' x = 1 := by
      rw [frameChange, frameChange, mul_assoc, ← mul_assoc _ (coframeEnd (T' x)),
        Ring.inverse_mul_cancel _ hu', one_mul, Ring.mul_inverse_cancel _ hu]
    have hb : upperBlock (frameChange T' T x) * g₀ x = 1 := by
      rw [hg₀, ← upperBlock_mul (fun j => ?_) (fun j => ?_) (matrixEnd_frameChange h0').1, h1]
      · ext i j
        rw [upperBlock_apply, Matrix.one_apply]
        fin_cases i <;> fin_cases j <;> rfl
      · rw [frameChange_apply_of_eq hu (h2 x x.2)]
        fin_cases j <;> rfl
      · rw [frameChange_apply_of_eq hu (h3 x x.2)]
        fin_cases j <;> rfl
    have ha : upperBlock (frameChange T' T x) = (g₀ x).adjugate := by
      rw [← mul_one (upperBlock _), ← g₀.mul_adjugate_self x, ← mul_assoc, hb, one_mul]
    funext j
    rw [secondRow, ha, Matrix.adjugate_fin_two]
    fin_cases j <;> rfl
  rw [h, chainIntegral_realCubicForm_eq_direction g₀ hz]
  simp only [hrow]

end ComparisonTheorems.FramingNumber
