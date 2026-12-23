/-
The curvature of a connection is smooth and its first Pontryagin form is closed.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ConnectionChange
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CurvatureExamples
import Canon.Lemmas.ComparisonTheorems.FramingNumber.MetricConnection

/-!
# The first Pontryagin form is closed

The curvature `R` of a smooth connection turns smooth vector fields into a smooth field `R(X, Y) Z`.
By the second Bianchi identity the first Pontryagin form of the connection `d + A` of a normed space
is closed.  On a compact four-manifold the forms of two connections which agree near the boundary
differ by the exterior derivative of a form which vanishes near the boundary.

## Main results

* `ComparisonTheorems.FramingNumber.IsCurvature.contMDiff_apply`: the curvature is smooth.
* `ComparisonTheorems.FramingNumber.fderiv_localCurvature_cyclic`: the second Bianchi identity.
* `ComparisonTheorems.FramingNumber.extDeriv_pontryaginForm_eq_zero`: the form is closed.
* `ComparisonTheorems.FramingNumber.IsCurvature.exists_extDeriv_eq_sub`: the forms of two connections.
-/

open Manifold Set VectorField
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- **The curvature is smooth**: it turns smooth vector fields into a smooth vector field. -/
theorem IsCurvature.contMDiff_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {cov : CovariantDerivative I E (fun x : M => TangentSpace I x)}
    {R : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)}
    (hR : IsCurvature cov R) {X Y Z : (x : M) → TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    CMDiff ∞ (T% (fun x => R x ![X x, Y x] (Z x))) := by
  refine (((contMDiff_cov_apply hR.1 hX (contMDiff_cov_apply hR.1 hY hZ)).sub_section
    (contMDiff_cov_apply hR.1 hY (contMDiff_cov_apply hR.1 hX hZ))).sub_section
      (contMDiff_cov_apply hR.1 (contMDiff_mlieBracket hX hY) hZ)).congr fun x => ?_
  exact congrArg (Bundle.TotalSpace.mk x)
    (hR.2 x X Y Z hX.contMDiffAt hY.contMDiffAt hZ.contMDiffAt)

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Algebra

variable {S : Type*} [NormedRing S] [NormedAlgebra ℝ S] {A : E → E →L[ℝ] S}

/-- The curvature `dA + A ∧ A` of a smooth one-form is smooth. -/
theorem contDiff_localCurvature (hA : ContDiff ℝ ∞ A) (u v : E) :
    ContDiff ℝ ∞ fun x => localCurvature A univ x u v := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ A) := hA.fderiv_right (by simp)
  simp only [localCurvature, fderivWithin_univ]
  exact (((h1.clm_apply contDiff_const).clm_apply contDiff_const).sub
    ((h1.clm_apply contDiff_const).clm_apply contDiff_const)).add
    (((hA.clm_apply contDiff_const).mul (hA.clm_apply contDiff_const)).sub
      ((hA.clm_apply contDiff_const).mul (hA.clm_apply contDiff_const)))

/-- **The second Bianchi identity** `dF = F ∧ A - A ∧ F` for `F = dA + A ∧ A`. -/
theorem fderiv_localCurvature_cyclic (hA : ContDiff ℝ ∞ A) (x u v w : E) :
    fderiv ℝ (fun y => localCurvature A univ y v w) x u +
      fderiv ℝ (fun y => localCurvature A univ y w u) x v +
      fderiv ℝ (fun y => localCurvature A univ y u v) x w =
        (localCurvature A univ x v w * A x u - A x u * localCurvature A univ x v w) +
        (localCurvature A univ x w u * A x v - A x v * localCurvature A univ x w u) +
        (localCurvature A univ x u v * A x w - A x w * localCurvature A univ x u v) := by
  have h1 : HasFDerivAt A (fderiv ℝ A x) x := (hA.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ A) (fderiv ℝ (fderiv ℝ A) x) x :=
    ((hA.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h3 : ∀ u v, fderiv ℝ (fderiv ℝ A) x u v = fderiv ℝ (fderiv ℝ A) x v u :=
    second_derivative_symmetric (fun y => (hA.differentiable (by simp) y).hasFDerivAt) h2
  have e1 : ∀ u, HasFDerivAt (fun y => A y u) _ x := fun u => h1.clm_apply (hasFDerivAt_const u x)
  have e2 : ∀ u v, HasFDerivAt (fun y => fderiv ℝ A y u v) _ x := fun u v =>
    (h2.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  have e3 : ∀ u v w, fderiv ℝ (fun y => localCurvature A univ y u v) x w =
      fderiv ℝ (fderiv ℝ A) x w u v - fderiv ℝ (fderiv ℝ A) x w v u +
        (fderiv ℝ A x w u * A x v + A x u * fderiv ℝ A x w v -
          (fderiv ℝ A x w v * A x u + A x v * fderiv ℝ A x w u)) := fun u v w => by
    simp only [localCurvature, fderivWithin_univ]
    refine (DFunLike.congr_fun (((e2 u v).sub (e2 v u)).add
      (((e1 u).mul' (e1 v)).sub ((e1 v).mul' (e1 u)))).fderiv w).trans ?_
    simp
    abel
  rw [e3, e3, e3, h3 v u, h3 w u, h3 w v]
  simp only [localCurvature, fderivWithin_univ]
  noncomm_ring

/-- The four-form `T (F ∧ F)` is closed if `T` is a trace and `F = dA + A ∧ A`. -/
theorem extDeriv_eq_zero_of_trace_localCurvature (T : S →L[ℝ] ℝ)
    (hT : ∀ p q, T (p * q) = T (q * p)) (hA : ContDiff ℝ ∞ A) {P : E → E [⋀^Fin 4]→L[ℝ] ℝ}
    (hP : ∀ x a b c d, P x ![a, b, c, d] =
      T (localCurvature A univ x a b * localCurvature A univ x c d) -
        T (localCurvature A univ x a c * localCurvature A univ x b d) +
        T (localCurvature A univ x a d * localCurvature A univ x b c)) :
    _root_.extDeriv P = 0 := by
  refine funext fun x => ContinuousAlternatingMap.ext fun v => ?_
  by_cases hPx : DifferentiableAt ℝ P x
  swap
  · rw [_root_.extDeriv, fderiv_zero_of_not_differentiableAt hPx]
    exact congrArg (fun α : E [⋀^Fin 5]→L[ℝ] ℝ => α v)
      (map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ))
  let f (u v : E) : S := localCurvature A univ x u v
  let D (u v w : E) : S := fderiv ℝ (fun y => localCurvature A univ y v w) x u
  have hf : ∀ u v y, localCurvature A univ y v u = -localCurvature A univ y u v := fun u v y => by
    simp only [localCurvature]
    abel
  have hD : ∀ u v w, D u w v = -D u v w := fun u v w => by
    simp only [D, hf v w]
    rw [fderiv_fun_neg]
    rfl
  have hB : ∀ u v w p r, T (D u v w * f p r) - T (D v u w * f p r) + T (D w u v * f p r) =
      T (A x u * (f p r * f v w)) - T (A x u * (f v w * f p r)) -
        (T (A x v * (f p r * f u w)) - T (A x v * (f u w * f p r))) +
        (T (A x w * (f p r * f u v)) - T (A x w * (f u v * f p r))) := fun u v w p r => by
    have h := congrArg (fun a => T (a * f p r)) (fderiv_localCurvature_cyclic hA x u v w)
    have e : ∀ i j k, T (f i j * A x k * f p r) = T (A x k * (f p r * f i j)) := fun i j k => by
      rw [mul_assoc, hT, mul_assoc]
    have e' : ∀ i j k, T (A x k * f i j * f p r) = T (A x k * (f i j * f p r)) := fun i j k => by
      rw [mul_assoc]
    have h1 : fderiv ℝ (fun y => localCurvature A univ y w u) x v = -D v u w := hD v u w
    rw [h1, hf u w x] at h
    simp only [add_mul, sub_mul, neg_mul, mul_neg, map_add, map_sub, map_neg] at h
    linarith [e v w u, e' v w u, e u w v, e' u w v, e u v w, e' u v w]
  have hd : ∀ (b : Fin 4 → E) (w : E), fderiv ℝ (fun y => P y b) x w =
      T (D w (b 0) (b 1) * f (b 2) (b 3)) + T (D w (b 2) (b 3) * f (b 0) (b 1)) -
      (T (D w (b 0) (b 2) * f (b 1) (b 3)) + T (D w (b 1) (b 3) * f (b 0) (b 2))) +
      (T (D w (b 0) (b 3) * f (b 1) (b 2)) + T (D w (b 1) (b 2) * f (b 0) (b 3))) := fun b w => by
    have hb : b = ![b 0, b 1, b 2, b 3] := by
      funext i
      fin_cases i <;> rfl
    have e : ∀ i j, HasFDerivAt (fun y => localCurvature A univ y (b i) (b j)) _ x := fun i j =>
      ((contDiff_localCurvature hA (b i) (b j)).differentiable (by simp) x).hasFDerivAt
    have e2 : ∀ i j k l, HasFDerivAt (fun y => T (localCurvature A univ y (b i) (b j) *
        localCurvature A univ y (b k) (b l))) _ x := fun i j k l =>
      T.hasFDerivAt.comp x ((e i j).mul' (e k l))
    have h : (fun y => P y b) = _ := funext fun y => (congrArg (P y) hb).trans (hP y _ _ _ _)
    rw [h]
    refine (DFunLike.congr_fun (((e2 0 1 2 3).sub (e2 0 2 1 3)).add (e2 0 3 1 2)).fderiv w).trans ?_
    simp [D, f, hT (localCurvature _ _ _ _ _) (fderiv _ _ _ _)]
    ring
  refine (extDeriv_apply hPx v).trans ((Fin.sum_univ_five _).trans ?_)
  simp only [hd]
  simp [Fin.removeNth, Fin.succAbove]
  linear_combination hB (v 0) (v 1) (v 2) (v 3) (v 4) - hB (v 0) (v 1) (v 3) (v 2) (v 4) +
    hB (v 0) (v 1) (v 4) (v 2) (v 3) + hB (v 0) (v 2) (v 3) (v 1) (v 4) -
    hB (v 0) (v 2) (v 4) (v 1) (v 3) + hB (v 0) (v 3) (v 4) (v 1) (v 2) -
    hB (v 1) (v 2) (v 3) (v 0) (v 4) + hB (v 1) (v 2) (v 4) (v 0) (v 3) -
    hB (v 1) (v 3) (v 4) (v 0) (v 2) + hB (v 2) (v 3) (v 4) (v 0) (v 1)

end Algebra

/-- **The first Pontryagin form of the connection `d + A` is closed.** -/
theorem extDeriv_pontryaginForm_eq_zero [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E →L[ℝ] E}
    (hA : ContDiff ℝ ∞ A) {R : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ]
      (TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)}
    (hR : IsCurvature (spaceConnection A) R) :
    extDeriv 𝓘(ℝ, E) (pontryaginForm R) = 0 := by
  refine (extDeriv_self (E := E) fun x => pontryaginForm R x).trans
    (extDeriv_eq_zero_of_trace_localCurvature (-(1 / (4 * Real.pi ^ 2)) • clmTrace E)
      (fun p q => congrArg (-(1 / (4 * Real.pi ^ 2)) * ·) (clmTrace_mul_comm p q)) hA
      fun x a b c d => ?_)
  have h (u v : E) : curvatureTwoForm (fderiv ℝ A x) (A x) ![u, v] =
      localCurvature A univ x u v := by
    rw [curvatureTwoForm_apply, localCurvature, fderivWithin_univ]
  refine (pontryaginForm_space (r := curvatureTwoForm (fderiv ℝ A x) (A x))
    (congrFun ((isCurvature_spaceConnection_iff hA).1 hR) x) _).trans ?_
  rw [clmTrace_wedgeAt_four, h, h, h, h, h, h]
  simp only [smul_apply, smul_eq_mul]
  ring

end Space

section Bounding

variable {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) W]
  [IsManifold boundingCorners ∞ W]
  {cov cov' : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x)}

/-- Connections which agree at a point have the same one-form there in every chart. -/
theorem connectionForm_congr {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source)
    (h : ∀ Z : (x : W) → TangentSpace boundingCorners x,
      MDifferentiableAt boundingCorners boundingCorners.tangent
        (fun x => (⟨x, Z x⟩ : TangentBundle boundingCorners W)) p → cov' Z p = cov Z p) :
    connectionForm cov' c (extChartAt boundingCorners c p) =
      connectionForm cov c (extChartAt boundingCorners c p) :=
  ContinuousLinearMap.ext fun w => ContinuousLinearMap.coe_injective <|
    boundingBasis.ext fun j => by
      refine (connectionForm_basis cov' hp w j).trans (Eq.trans ?_
        (connectionForm_basis cov hp w j).symm)
      rw [h _ (mdifferentiableAt_coordField hp _)]

/-- **The first Pontryagin forms of two connections** on a compact four-manifold which agree on a
neighbourhood `U` of the boundary differ by the exterior derivative of a form which vanishes on
`U`. -/
theorem IsCurvature.exists_extDeriv_eq_sub [T2Space W] [CompactSpace W]
    {R R' : (x : W) → TangentSpace boundingCorners x [⋀^Fin 2]→L[ℝ]
      (TangentSpace boundingCorners x →L[ℝ] TangentSpace boundingCorners x)}
    (hR : IsCurvature cov R) (hR' : IsCurvature cov' R') {U : Set W} (hU : IsOpen U)
    (hb : boundingCorners.boundary W ⊆ U)
    (h : ∀ x ∈ U, ∀ Z : (x : W) → TangentSpace boundingCorners x,
      MDifferentiableAt boundingCorners boundingCorners.tangent
        (fun x => (⟨x, Z x⟩ : TangentBundle boundingCorners W)) x → cov' Z x = cov Z x) :
    ∃ η : (x : W) → TangentSpace boundingCorners x [⋀^Fin 3]→L[ℝ] ℝ,
      IsSmoothForm boundingCorners η ∧ (∀ x ∈ U, η x = 0) ∧ ∀ x, extDeriv boundingCorners η x =
        ComparisonTheorems.FramingNumber.pontryaginForm R' x -
          ComparisonTheorems.FramingNumber.pontryaginForm R x := by
  rw [(isCurvature_iff hR.1).1 hR, (isCurvature_iff hR'.1).1 hR', pontryaginForm_curvatureForm hR.1,
    pontryaginForm_curvatureForm hR'.1]
  exact exists_extDeriv_eq_pontryaginForm_sub hR.1 hR'.1 hU hb fun c x hx hxU =>
    connectionForm_congr hx (h x hxU)

end Bounding

end ComparisonTheorems.FramingNumber
