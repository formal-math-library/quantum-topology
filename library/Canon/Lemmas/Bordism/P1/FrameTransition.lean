/-
The change of frame between two complex coframes as a map to the special linear group.
-/
import Canon.Lemmas.Bordism.P1.TwoFrameDensity
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicClosed
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.Manifold.SuperPoint.Monomial

/-!
# The Pontryagin form between two frames is exact on the overlap

Two complex coframes of equal determinant, invertible on an open set `U` of a four-manifold, differ
there by a map `g` to `SL(4, ℂ)`.  For the connection which a function `l` interpolates between the
two frames the Pontryagin form on `U` is `d (Φ(l) Re tr (g⁻¹ dg)³)`, with the derivative
`(t - t²) / 4π²` of `Φ`.

## Main definitions

* `BordismB.endMatrix`: the matrix of an endomorphism of `ℂⁿ`.
* `BordismB.transitionFunction`: the function `Φ`.

## Main results

* `BordismB.altSum_mul_trace`: an alternating sum over four letters as a sum over the first of them.
* `BordismB.exists_frameTransition`: the change of frame as a map to `SL(4, ℂ)`.
* `BordismB.pullback_eq_extDeriv_realCubicForm`: the Pontryagin form on the overlap.
-/

open Set Filter Module Manifold TopologicalSpace
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace BordismB

open Manifold3.KKT

/-- An alternating sum over the permutations of three letters. -/
theorem sum_sign_three (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ e : Equiv.Perm (Fin 3), ((Equiv.Perm.sign e : ℤ) : ℝ) * f (e 0) (e 1) (e 2) =
      f 0 1 2 + f 1 2 0 + f 2 0 1 - f 0 2 1 - f 1 0 2 - f 2 1 0 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2,
      Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [Equiv.swap_apply_def]
  ring

/-- An alternating sum of a functional times the trace of a product of three factors. -/
theorem altSum_mul_trace {R : Type*} [Ring R] {T : R → ℝ} (hadd : ∀ a b, T (a - b) = T a - T b)
    (hT : ∀ a b, T (a * b) = T (b * a)) (κ : Fin 4 → ℝ) (θ : Fin 4 → R) :
    altSum (fun σ => κ (σ 0) * T (θ (σ 1) * θ (σ 2) * θ (σ 3))) =
      ∑ i : Fin 4, (-1) ^ (i : ℕ) * κ i * (3 * T (i.removeNth θ 0 *
        (i.removeNth θ 1 * i.removeNth θ 2 - i.removeNth θ 2 * i.removeNth θ 1))) := by
  have hs : ∀ a b c : R, 3 * T (a * (b * c - c * b)) = T (a * b * c) + T (b * c * a) +
      T (c * a * b) - T (a * c * b) - T (b * a * c) - T (c * b * a) := fun a b c => by
    have hc : ∀ a b c : R, T (a * b * c) = T (b * c * a) := fun a b c => by rw [mul_assoc, hT]
    rw [mul_sub, hadd, ← mul_assoc, ← mul_assoc]
    linarith [hc a b c, hc b c a, hc a c b, hc c b a]
  have hp : ∀ p : Fin 4, ∑ e : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (p, e)) : ℤ) : ℝ) *
        (κ (Equiv.Perm.decomposeFin.symm (p, e) 0) * T (θ (Equiv.Perm.decomposeFin.symm (p, e) 1) *
          θ (Equiv.Perm.decomposeFin.symm (p, e) 2) * θ (Equiv.Perm.decomposeFin.symm (p, e) 3))) =
      (if p = 0 then 1 else -1) * κ p * (3 * T (θ (Equiv.swap 0 p 1) *
        (θ (Equiv.swap 0 p 2) * θ (Equiv.swap 0 p 3) -
          θ (Equiv.swap 0 p 3) * θ (Equiv.swap 0 p 2)))) := fun p => by
    rw [hs, mul_assoc]
    refine Eq.trans ?_ (congrArg (fun s => (if p = 0 then 1 else -1) * (κ p * s)) (sum_sign_three
      fun a b c => T (θ (Equiv.swap 0 p a.succ) * θ (Equiv.swap 0 p b.succ) *
        θ (Equiv.swap 0 p c.succ))))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Equiv.Perm.decomposeFin.symm_sign, Equiv.Perm.decomposeFin_symm_apply_zero,
      show (1 : Fin 4) = Fin.succ 0 from rfl, show (2 : Fin 4) = Fin.succ 1 from rfl,
      show (3 : Fin 4) = Fin.succ 2 from rfl, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.decomposeFin_symm_apply_succ]
    split_ifs <;> push_cast <;> ring
  rw [altSum, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  simp only [hp]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  show (if (0 : Fin 4) = 0 then 1 else -1) * κ 0 * (3 * T (θ 1 * (θ 2 * θ 3 - θ 3 * θ 2))) +
      (if (1 : Fin 4) = 0 then 1 else -1) * κ 1 * (3 * T (θ 0 * (θ 2 * θ 3 - θ 3 * θ 2))) +
      (if (2 : Fin 4) = 0 then 1 else -1) * κ 2 * (3 * T (θ 1 * (θ 0 * θ 3 - θ 3 * θ 0))) +
      (if (3 : Fin 4) = 0 then 1 else -1) * κ 3 * (3 * T (θ 1 * (θ 2 * θ 0 - θ 0 * θ 2))) =
    (-1) ^ 0 * κ 0 * (3 * T (θ 1 * (θ 2 * θ 3 - θ 3 * θ 2))) +
      (-1) ^ 1 * κ 1 * (3 * T (θ 0 * (θ 2 * θ 3 - θ 3 * θ 2))) +
      (-1) ^ 2 * κ 2 * (3 * T (θ 0 * (θ 1 * θ 3 - θ 3 * θ 1))) +
      (-1) ^ 3 * κ 3 * (3 * T (θ 0 * (θ 1 * θ 2 - θ 2 * θ 1)))
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  linear_combination -κ 2 * (hs (θ 0) (θ 1) (θ 3) + hs (θ 1) (θ 0) (θ 3)) +
    κ 3 * (hs (θ 0) (θ 1) (θ 2) - hs (θ 1) (θ 2) (θ 0))

/-- The matrix of an endomorphism of `ℂⁿ`. -/
def endMatrix (n : ℕ) : ComplexEnd n →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.of fun i j => A (Pi.single j 1) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The matrix of the endomorphism of a matrix. -/
theorem endMatrix_matrixEnd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    endMatrix n (matrixEnd n M) = M := by
  ext i j
  show matrixEnd n M (Pi.single j 1) i = M i j
  rw [matrixEnd_apply, Matrix.mulVec_single_one]
  rfl

/-- The endomorphism of an invertible matrix. -/
theorem inverse_matrixEnd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.det ≠ 0) :
    IsUnit (matrixEnd n A) ∧ Ring.inverse (matrixEnd n A) = matrixEnd n A⁻¹ := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 h
  have h1 : matrixEnd n 1 = 1 := ContinuousLinearMap.ext fun c => Matrix.one_mulVec c
  let u : (ComplexEnd n)ˣ := ⟨matrixEnd n A, matrixEnd n A⁻¹,
    by rw [← matrixEnd_mul, Matrix.mul_nonsing_inv _ hu, h1],
    by rw [← matrixEnd_mul, Matrix.nonsing_inv_mul _ hu, h1]⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  {T T' : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)} {U : Opens W}

/-- **The change of frame as a map to `SL(4, ℂ)`.** -/
theorem exists_frameTransition (hT : ∀ x ∈ U, IsSmoothCoframeAt boundingCorners T x)
    (hT' : ∀ x ∈ U, IsSmoothCoframeAt boundingCorners T' x)
    (h0 : ∀ x ∈ U, (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0)
    (hd : ∀ x ∈ U, (Matrix.of fun i j => T' x (boundingBasis j) i).det =
      (Matrix.of fun i j => T x (boundingBasis j) i).det) :
    ∃ g : Gauge.GaugeTransformation boundingCorners U (Gauge.specialLinearMker 4),
      ∀ (x : U) (v : TangentSpace boundingCorners x),
        matrixEnd 4 (g.maurerCartan x ![v]) = changeForm T T' x.1 v := by
  have hg : ∀ x ∈ U, frameChange T T' x = matrixEnd 4 (endMatrix 4 (frameChange T T' x)) ∧
      (endMatrix 4 (frameChange T T' x)).det = 1 := fun x hx => by
    have h : frameChange T T' x = matrixEnd 4 ((Matrix.of fun i j => T' x (boundingBasis j) i) *
        (Matrix.of fun i j => T x (boundingBasis j) i)⁻¹) := by
      rw [frameChange, coframeEnd_apply, coframeEnd_apply, (inverse_matrixEnd (h0 x hx)).2,
        ← matrixEnd_mul]
    rw [h, endMatrix_matrixEnd, Matrix.det_mul, hd x hx, ← Matrix.det_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h0 x hx)), Matrix.det_one]
    exact ⟨rfl, rfl⟩
  have hs : ∀ x ∈ U, ContMDiffAt boundingCorners 𝓘(ℝ, ComplexEnd 4) ∞ (frameChange T T') x :=
    fun x hx => contMDiffAt_frameChange (hT x hx) (inverse_matrixEnd (h0 x hx)).1 (hT' x hx)
  have hm : ContMDiff boundingCorners 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℂ) ∞
      fun x : U => endMatrix 4 (frameChange T T' x) := fun x =>
    (endMatrix 4).contDiff.comp_contMDiffAt ((hs x x.2).comp x contMDiff_subtype_val.contMDiffAt)
  refine ⟨.ofDet _ hm fun x => (hg x x.2).2, fun x v => ?_⟩
  have hF := ((hs x x.2).mdifferentiableAt (by simp)).hasMFDerivAt
  set D : BoundingModel →L[ℝ] ComplexEnd 4 := mfderiv boundingCorners 𝓘(ℝ, ComplexEnd 4)
    (frameChange T T') x.1
  have h1 : mfderiv boundingCorners 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℂ)
      (fun x : U => endMatrix 4 (frameChange T T' x)) x = (endMatrix 4).comp D := by
    have h := (endMatrix 4).hasMFDerivAt.comp x.1 hF
    have h' := h.comp x ((contMDiff_subtype_val (I := boundingCorners) (n := ∞)
      (U := U)).mdifferentiable (by simp) x).hasMFDerivAt
    rw [mfderiv_opens_subtype_val] at h'
    exact h'.mfderiv
  have h2 : ((matrixEnd 4).toContinuousLinearMap.comp (endMatrix 4)).comp D = D := by
    have h := ((matrixEnd 4).toContinuousLinearMap.comp (endMatrix 4)).hasMFDerivAt.comp x.1 hF
    refine hasMFDerivAt_unique (h.congr_of_eventuallyEq ?_) hF
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (hg y hy).1
  have h3 : Ring.inverse (frameChange T T' x) =
      matrixEnd 4 (endMatrix 4 (frameChange T T' x)).adjugate := by
    have hdet := (hg x x.2).2
    conv_lhs => rw [(hg x x.2).1]
    rw [(inverse_matrixEnd (hdet ▸ one_ne_zero)).2, Matrix.inv_def, hdet, Ring.inverse_one,
      one_smul]
  rw [Gauge.GaugeTransformation.maurerCartan_apply,
    Gauge.GaugeTransformation.differentialForm_apply]
  refine (matrixEnd_mul _ _).trans (congrArg₂ (fun a b : ComplexEnd 4 => a * b) h3.symm ?_)
  exact (congrArg (matrixEnd 4) (DFunLike.congr_fun h1 v)).trans (DFunLike.congr_fun h2 v)

variable {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x)}
  {B : (x : W) → TangentSpace boundingCorners x →ₗ[ℝ]
    TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x}

/-- The function with the derivative `(t - t²) / 4π²`. -/
def transitionFunction (t : ℝ) : ℝ := (t ^ 2 / 2 - t ^ 3 / 3) / (4 * Real.pi ^ 2)

/-- The derivative of the function. -/
theorem hasDerivAt_transitionFunction (t : ℝ) :
    HasDerivAt transitionFunction (1 / (4 * Real.pi ^ 2) * (t - t ^ 2)) t := by
  have h := ((((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3)).div_const
    (4 * Real.pi ^ 2))
  refine h.congr_deriv ?_
  push_cast
  ring

/-- **The Pontryagin form between two frames is exact where both are invertible.** -/
theorem pullback_eq_extDeriv_realCubicForm
    {g : Gauge.GaugeTransformation boundingCorners U (Gauge.specialLinearMker 4)}
    (hg : ∀ (x : U) (v : TangentSpace boundingCorners x),
      matrixEnd 4 (g.maurerCartan x ![v]) = changeForm T T' x.1 v)
    {l : W → ℝ} (hl : ContMDiff boundingCorners 𝓘(ℝ, ℝ) ∞ l)
    {η : (x : W) → TangentSpace boundingCorners x [⋀^Fin 4]→L[ℝ] ℝ} {x : U}
    (hη : ∀ v, η x.1 v = 1 / (4 * Real.pi ^ 2) * (l x - l x ^ 2) *
      altSum fun σ => mvfderiv boundingCorners l x.1 (v (σ 0)) *
        reTrace 4 (changeForm T T' x.1 (v (σ 1)) * changeForm T T' x.1 (v (σ 2)) *
          changeForm T T' x.1 (v (σ 3)))) :
    pullback boundingCorners boundingCorners (Subtype.val : U → W) η x =
      extDeriv boundingCorners
        (fun y : U => transitionFunction (l y) • Gauge.realCubicForm Complex.reCLM g y) x := by
  have hΦ : ContDiff ℝ ∞ transitionFunction := by
    unfold transitionFunction
    fun_prop
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hc : ∀ w : Fin 3 → TangentSpace boundingCorners x,
      Gauge.realCubicForm Complex.reCLM g x w = 3 * reTrace 4 (changeForm T T' x.1 (w 0) *
        (changeForm T T' x.1 (w 1) * changeForm T T' x.1 (w 2) -
          changeForm T T' x.1 (w 2) * changeForm T T' x.1 (w 1))) := fun w => by
    rw [Gauge.realCubicForm_apply, ← hg x (w 0), ← hg x (w 1), ← hg x (w 2)]
    refine Eq.trans ?_ (congrArg (fun A : ComplexEnd 4 => 3 * reTrace 4 A)
      ((matrixEnd_mul _ _).trans
        (congrArg (fun A : ComplexEnd 4 => matrixEnd 4 (g.maurerCartan x ![w 0]) * A)
          ((map_sub (matrixEnd 4) _ _).trans (congrArg₂ (fun a b : ComplexEnd 4 => a - b)
            (matrixEnd_mul _ _) (matrixEnd_mul _ _))))))
    rw [reTrace_matrixEnd]
    simp
  have hd : ∀ w : TangentSpace boundingCorners x,
      mvfderiv boundingCorners (fun y : U => transitionFunction (l y)) x w =
        1 / (4 * Real.pi ^ 2) * (l x - l x ^ 2) * mvfderiv boundingCorners l x.1 w := fun w => by
    have h1 := (hasDerivAt_transitionFunction (l x)).hasFDerivAt.hasMFDerivAt.comp x.1
      ((hl x.1).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := h1.comp x ((contMDiff_subtype_val (I := boundingCorners) (n := ∞)
      (U := U)).mdifferentiable (by simp) x).hasMFDerivAt
    rw [mfderiv_opens_subtype_val] at h2
    refine (DFunLike.congr_fun h2.mfderiv w).trans ?_
    exact mul_comm (mvfderiv boundingCorners l x.1 w) (1 / (4 * Real.pi ^ 2) * (l x - l x ^ 2))
  rw [pullback_subtypeVal_apply]
  refine Eq.trans ?_ (extDeriv_fun_smul_of_closed (⟨fun y : U => transitionFunction (l y),
    hΦ.contMDiff.comp (hl.comp contMDiff_subtype_val)⟩ : C^∞⟮boundingCorners, U; ℝ⟯)
    (Gauge.isSmoothForm_realCubicForm _ g) (Gauge.extDeriv_realCubicForm _ g) x v).symm
  refine (hη v).trans ?_
  have h := altSum_mul_trace (T := reTrace 4) (map_sub (reTrace 4)) reTrace_mul_comm
    (fun i => mvfderiv boundingCorners l x.1 (v i)) fun i => changeForm T T' x.1 (v i)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (congrArg₂ (fun a b : ℝ => (-1) ^ (i : ℕ) * a * b) (hd (v i))
    (hc (i.removeNth v))).symm
  exact (by intro a b c d; ring : ∀ a b c d : ℝ, a * (b * c * d) = b * (a * c) * d) _ _ _ _

end BordismB
end
