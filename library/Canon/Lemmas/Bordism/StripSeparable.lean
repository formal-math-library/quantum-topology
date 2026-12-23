/-
Functions on the square of the form `A(t) + W(s) B(t)`: derivative and Hessian in the charts.
-/
import Canon.Lemmas.Bordism.OpenClosedStrip
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Separable polynomial functions on the unit square

For real polynomials `A`, `W`, `B` the function `(s, t) ↦ A(t) + W(s) B(t)` on the unit square
is smooth.  This file computes its derivative and its Hessian in the preferred chart at every
point of the square, corners and edges included, and reads off which points are critical in
the sense of the inward tangent cone when the derivative along the height does not vanish or
the whole derivative does.

* `OpenClosedStrip.sepFun A W B`: the function.
* `OpenClosedStrip.mfderiv_sepFun_apply`, `OpenClosedStrip.hessian_sepFun_apply`: its
  derivative and its Hessian, in the coordinates of the chart.
* `OpenClosedStrip.not_isConeCriticalPoint_sepFun`,
  `OpenClosedStrip.isConeCriticalPoint_sepFun`, `OpenClosedStrip.notMem_criticalSet_sepFun`:
  critical points.
* `OpenClosedStrip.isNondegenerateConeCriticalPoint_sepFun`,
  `OpenClosedStrip.not_isNondegenerateConeCriticalPoint_sepFun`: the Hessian test at a point
  where the whole derivative vanishes.
* `OpenClosedStrip.horizontal_mem_inwardTangentCone`,
  `OpenClosedStrip.apply_zero_nonneg_of_mem_inwardTangentCone`: horizontal vectors lie in the
  inward tangent cone off the left and right edges, and on the left edge the cone lies in the
  half-plane of non-negative first coordinate.
* `OpenClosedStrip.not_isConeCriticalPoint_sepFun_of_ds`,
  `OpenClosedStrip.isConeCriticalPoint_sepFun_of_left`,
  `OpenClosedStrip.isNondegenerateConeCriticalPoint_sepFun_of_ds`: critical points on the left
  edge where the derivative does not vanish.
-/

open Set Filter Topology Manifold SquareTwoBordism ColouredUnitSquare Polynomial
open scoped ContDiff

noncomputable section

namespace OpenClosedStrip

variable (A W B : ℝ[X])

/-- The function `(s, t) ↦ A(t) + W(s) B(t)` on the unit square. -/
def sepFun (y : Sq) : ℝ := A.eval (tc y : ℝ) + W.eval (sc y : ℝ) * B.eval (tc y : ℝ)

/-- The function `A(t) + W(s) B(t)` read in the chart of the square at `x`, on the whole
plane. -/
def sepPlane (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  A.eval (chartCoord (tc x) (w 1)) +
    W.eval (chartCoord (sc x) (w 0)) * B.eval (chartCoord (tc x) (w 1))

/-- The coefficient of the first coordinate in the derivative of `OpenClosedStrip.sepPlane`. -/
def sepPlaneDs (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  W.derivative.eval (chartCoord (sc x) (w 0)) * B.eval (chartCoord (tc x) (w 1)) *
    ((chartSign (sc x) : ℝˣ) : ℝ)

/-- The coefficient of the second coordinate in the derivative of
`OpenClosedStrip.sepPlane`. -/
def sepPlaneDt (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (A.derivative.eval (chartCoord (tc x) (w 1)) +
      W.eval (chartCoord (sc x) (w 0)) * B.derivative.eval (chartCoord (tc x) (w 1))) *
    ((chartSign (tc x) : ℝˣ) : ℝ)

/-- The first derivative of `OpenClosedStrip.sepPlane`. -/
def sepPlaneDeriv (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  sepPlaneDs W B x w • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
    sepPlaneDt A W B x w • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)

/-- The derivative of `OpenClosedStrip.sepPlaneDs`. -/
def sepPlaneDsDeriv (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (W.derivative.derivative.eval (chartCoord (sc x) (w 0)) * B.eval (chartCoord (tc x) (w 1)) *
      ((chartSign (sc x) : ℝˣ) : ℝ) * ((chartSign (sc x) : ℝˣ) : ℝ)) •
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
    (W.derivative.eval (chartCoord (sc x) (w 0)) *
      B.derivative.eval (chartCoord (tc x) (w 1)) *
      ((chartSign (sc x) : ℝˣ) : ℝ) * ((chartSign (tc x) : ℝˣ) : ℝ)) •
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)

/-- The derivative of `OpenClosedStrip.sepPlaneDt`. -/
def sepPlaneDtDeriv (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (W.derivative.eval (chartCoord (sc x) (w 0)) *
      B.derivative.eval (chartCoord (tc x) (w 1)) *
      ((chartSign (sc x) : ℝˣ) : ℝ) * ((chartSign (tc x) : ℝˣ) : ℝ)) •
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
    ((A.derivative.derivative.eval (chartCoord (tc x) (w 1)) +
        W.eval (chartCoord (sc x) (w 0)) *
          B.derivative.derivative.eval (chartCoord (tc x) (w 1))) *
      ((chartSign (tc x) : ℝˣ) : ℝ) * ((chartSign (tc x) : ℝˣ) : ℝ)) •
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)

/-- The second derivative of `OpenClosedStrip.sepPlane`. -/
def sepPlaneHess (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (sepPlaneDsDeriv W B x w)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
    ContinuousLinearMap.smulRight (sepPlaneDtDeriv A W B x w)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)

/-- A polynomial in a chart coordinate of the plane, differentiated. -/
theorem hasFDerivAt_eval_chartCoord (P : ℝ[X]) (u : unitInterval) (i : Fin 2)
    (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => P.eval (chartCoord u (w i)))
      ((P.derivative.eval (chartCoord u (w i)) * ((chartSign u : ℝˣ) : ℝ)) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) w := by
  have h1 : HasDerivAt (fun r : ℝ => P.eval (chartCoord u r))
      (P.derivative.eval (chartCoord u (w i)) * ((chartSign u : ℝˣ) : ℝ)) (w i) :=
    HasDerivAt.comp (w i) (P.hasDerivAt _) (hasDerivAt_chartCoord u (w i))
  exact h1.comp_hasFDerivAt w
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

/-- The derivative of `OpenClosedStrip.sepPlane`. -/
theorem hasFDerivAt_sepPlane (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (sepPlane A W B x) (sepPlaneDeriv A W B x w) w := by
  have hA := hasFDerivAt_eval_chartCoord A (tc x) 1 w
  have hW := hasFDerivAt_eval_chartCoord W (sc x) 0 w
  have hB := hasFDerivAt_eval_chartCoord B (tc x) 1 w
  refine (hA.add (hW.mul hB)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [sepPlaneDeriv, sepPlaneDs, sepPlaneDt, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The derivative of `OpenClosedStrip.sepPlaneDs`. -/
theorem hasFDerivAt_sepPlaneDs (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (sepPlaneDs W B x) (sepPlaneDsDeriv W B x w) w := by
  have hW' := hasFDerivAt_eval_chartCoord W.derivative (sc x) 0 w
  have hB := hasFDerivAt_eval_chartCoord B (tc x) 1 w
  refine ((hW'.mul hB).mul_const ((chartSign (sc x) : ℝˣ) : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp only [sepPlaneDsDeriv, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The derivative of `OpenClosedStrip.sepPlaneDt`. -/
theorem hasFDerivAt_sepPlaneDt (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (sepPlaneDt A W B x) (sepPlaneDtDeriv A W B x w) w := by
  have hA' := hasFDerivAt_eval_chartCoord A.derivative (tc x) 1 w
  have hW := hasFDerivAt_eval_chartCoord W (sc x) 0 w
  have hB' := hasFDerivAt_eval_chartCoord B.derivative (tc x) 1 w
  refine ((hA'.add (hW.mul hB')).mul_const ((chartSign (tc x) : ℝˣ) : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp only [sepPlaneDtDeriv, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The derivative of the derivative of `OpenClosedStrip.sepPlane`. -/
theorem hasFDerivAt_sepPlaneDeriv (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (sepPlaneDeriv A W B x) (sepPlaneHess A W B x w) w :=
  ((hasFDerivAt_sepPlaneDs W B x w).smul_const
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).add
    ((hasFDerivAt_sepPlaneDt A W B x w).smul_const
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))

/-- The function `A(t) + W(s) B(t)` read in the chart at `x` is `OpenClosedStrip.sepPlane`
after the chart, on the whole square. -/
theorem sepFun_eq_sepPlane (x p : Sq) :
    sepFun A W B p =
      sepPlane A W B x (extChartAt (modelWithCornersEuclideanQuadrant 2) x p) := by
  show _ = sepPlane A W B x ((chartAt (EuclideanQuadrant 2) x).extend
    (modelWithCornersEuclideanQuadrant 2) p)
  rw [extend_chartAt_apply]
  simp [sepPlane, sepFun, chartCoord_chartCoord_self]

/-- The function `A(t) + W(s) B(t)` is smooth on the square. -/
theorem contMDiff_sepFun :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ (sepFun A W B) := by
  intro x₀
  have hP : ∀ (P : ℝ[X]) (u : unitInterval) (i : Fin 2),
      ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => P.eval (chartCoord u (w i)) := by
    intro P u i
    have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w i :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hc : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => chartCoord u (w i) := by
      unfold chartCoord
      split_ifs
      · exact h0
      · exact contDiff_const.sub h0
    have hp : ContDiff ℝ ∞ fun r : ℝ => P.eval r := by
      simpa using P.contDiff_aeval (𝕜 := ℝ) ∞
    exact hp.comp hc
  have hS : ContDiff ℝ ∞ (sepPlane A W B x₀) :=
    (hP A (tc x₀) 1).add ((hP W (sc x₀) 0).mul (hP B (tc x₀) 1))
  have he : sepFun A W B =
      sepPlane A W B x₀ ∘ extChartAt (modelWithCornersEuclideanQuadrant 2) x₀ :=
    funext fun p => sepFun_eq_sepPlane A W B x₀ p
  rw [he]
  exact hS.contMDiff.contMDiffAt.comp x₀ contMDiffAt_extChartAt

/-- The image of a point of the square in its own chart. -/
theorem extChartAt_self (x : Sq) :
    extChartAt (modelWithCornersEuclideanQuadrant 2) x x =
      WithLp.toLp 2 ![chartCoord (sc x) (sc x), chartCoord (tc x) (tc x)] := by
  show (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x = _
  rw [extend_chartAt_apply]

/-- The image of a point of the square in its own chart lies below `1` in both coordinates. -/
theorem extChartAt_self_lt (x : Sq) :
    extChartAt (modelWithCornersEuclideanQuadrant 2) x x 0 < 1 ∧
      extChartAt (modelWithCornersEuclideanQuadrant 2) x x 1 < 1 := by
  rw [extChartAt_self]
  exact ⟨chartCoord_self_lt_one _, chartCoord_self_lt_one _⟩

/-- The part of the plane below `1` in both coordinates is open. -/
theorem isOpen_chartBox : IsOpen {w : EuclideanSpace ℝ (Fin 2) | w 0 < 1 ∧ w 1 < 1} :=
  (isOpen_lt ((PiLp.continuous_apply 2 _ 0)) continuous_const).inter
    (isOpen_lt ((PiLp.continuous_apply 2 _ 1)) continuous_const)

/-- Within the quadrant and below `1` in both coordinates, the function `A(t) + W(s) B(t)`
read in the chart at `x` is `OpenClosedStrip.sepPlane`. -/
theorem writtenInExtChartAt_sepFun (x : Sq) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ range (modelWithCornersEuclideanQuadrant 2)) (h0 : w 0 < 1) (h1 : w 1 < 1) :
    writtenInExtChartAt (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) x (sepFun A W B) w =
      sepPlane A W B x w := by
  have hr : range (modelWithCornersEuclideanQuadrant 2) =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ y i} := by
    change range (Subtype.val : EuclideanQuadrant 2 → _) = _
    exact range_euclideanQuadrant 2
  rw [hr] at hw
  simp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
  rw [extend_chartAt_symm_apply x w (hw 0) (hw 1) h0.le h1.le]
  rfl

/-- Within the quadrant and below `1` in both coordinates, the derivative of the function
`A(t) + W(s) B(t)` read in the chart at `x` is `OpenClosedStrip.sepPlaneDeriv`. -/
theorem fderivWithin_writtenInExtChartAt_sepFun (x : Sq) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ range (modelWithCornersEuclideanQuadrant 2)) (h0 : w 0 < 1) (h1 : w 1 < 1) :
    fderivWithin ℝ
        (writtenInExtChartAt (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) x (sepFun A W B))
        (range (modelWithCornersEuclideanQuadrant 2)) w = sepPlaneDeriv A W B x w := by
  have hev : writtenInExtChartAt (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) x
      (sepFun A W B) =ᶠ[𝓝[range (modelWithCornersEuclideanQuadrant 2)] w]
      sepPlane A W B x := by
    filter_upwards [inter_mem_nhdsWithin (range (modelWithCornersEuclideanQuadrant 2))
      (isOpen_chartBox.mem_nhds (show w ∈ {w : EuclideanSpace ℝ (Fin 2) | w 0 < 1 ∧ w 1 < 1}
        from ⟨h0, h1⟩)), self_mem_nhdsWithin] with w' hw' hwr'
    exact writtenInExtChartAt_sepFun A W B x hwr' hw'.2.1 hw'.2.2
  rw [hev.fderivWithin_eq (writtenInExtChartAt_sepFun A W B x hw h0 h1)]
  exact (hasFDerivAt_sepPlane A W B x w).hasFDerivWithinAt.fderivWithin
    ((modelWithCornersEuclideanQuadrant 2).uniqueDiffOn _ hw)

/-- The derivative of `A(t) + W(s) B(t)` at `x`, in the chart at `x`. -/
theorem mfderiv_sepFun (x : Sq) :
    (mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (sepFun A W B) x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
      sepPlaneDeriv A W B x (extChartAt (modelWithCornersEuclideanQuadrant 2) x x) := by
  have hmd : MDifferentiableAt (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ)
      (sepFun A W B) x := (contMDiff_sepFun A W B).mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  exact fderivWithin_writtenInExtChartAt_sepFun A W B x (mem_range_self _)
    (extChartAt_self_lt x).1 (extChartAt_self_lt x).2

/-- The Hessian of `A(t) + W(s) B(t)` at `x`, in the chart at `x`. -/
theorem hessian_sepFun (x : Sq) :
    hessian (modelWithCornersEuclideanQuadrant 2) (sepFun A W B) x =
      sepPlaneHess A W B x (extChartAt (modelWithCornersEuclideanQuadrant 2) x x) := by
  have hz := extChartAt_self_lt x
  have hev : fderivWithin ℝ
      (writtenInExtChartAt (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) x (sepFun A W B))
      (range (modelWithCornersEuclideanQuadrant 2))
      =ᶠ[𝓝[range (modelWithCornersEuclideanQuadrant 2)]
        (extChartAt (modelWithCornersEuclideanQuadrant 2) x x)] sepPlaneDeriv A W B x := by
    filter_upwards [inter_mem_nhdsWithin (range (modelWithCornersEuclideanQuadrant 2))
      (isOpen_chartBox.mem_nhds (show extChartAt (modelWithCornersEuclideanQuadrant 2) x x ∈
        {w : EuclideanSpace ℝ (Fin 2) | w 0 < 1 ∧ w 1 < 1} from hz)),
      self_mem_nhdsWithin] with w' hw' hwr'
    exact fderivWithin_writtenInExtChartAt_sepFun A W B x hwr' hw'.2.1 hw'.2.2
  unfold hessian
  rw [hev.fderivWithin_eq
    (fderivWithin_writtenInExtChartAt_sepFun A W B x (mem_range_self _) hz.1 hz.2)]
  exact (hasFDerivAt_sepPlaneDeriv A W B x _).hasFDerivWithinAt.fderivWithin
    ((modelWithCornersEuclideanQuadrant 2).uniqueDiffOn _ (mem_range_self _))

/-- The derivative of `A(t) + W(s) B(t)` at `x` on a vector, in the chart at `x`: the partial
derivatives `W'(s) B(t)` and `A'(t) + W(s) B'(t)`, each with the sign of its chart. -/
theorem mfderiv_sepFun_apply (x : Sq) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (sepFun A W B) x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v =
      W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) * ((chartSign (sc x) : ℝˣ) : ℝ) * v 0 +
        (A.derivative.eval (tc x : ℝ) + W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ)) *
          ((chartSign (tc x) : ℝˣ) : ℝ) * v 1 := by
  rw [mfderiv_sepFun, extChartAt_self]
  simp [sepPlaneDeriv, sepPlaneDs, sepPlaneDt, chartCoord_chartCoord_self]
  rfl

/-- The Hessian of `A(t) + W(s) B(t)` at `x` on two vectors, in the chart at `x`: the second
partial derivatives `W''(s) B(t)`, `W'(s) B'(t)` and `A''(t) + W(s) B''(t)`, each with the
signs of its charts. -/
theorem hessian_sepFun_apply (x : Sq) (v v' : EuclideanSpace ℝ (Fin 2)) :
    hessian (modelWithCornersEuclideanQuadrant 2) (sepFun A W B) x v v' =
      W.derivative.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) *
          ((chartSign (sc x) : ℝˣ) : ℝ) * ((chartSign (sc x) : ℝˣ) : ℝ) * (v 0 * v' 0) +
        W.derivative.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) *
          ((chartSign (sc x) : ℝˣ) : ℝ) * ((chartSign (tc x) : ℝˣ) : ℝ) *
          (v 0 * v' 1 + v 1 * v' 0) +
        (A.derivative.derivative.eval (tc x : ℝ) +
            W.eval (sc x : ℝ) * B.derivative.derivative.eval (tc x : ℝ)) *
          ((chartSign (tc x) : ℝˣ) : ℝ) * ((chartSign (tc x) : ℝˣ) : ℝ) * (v 1 * v' 1) := by
  rw [hessian_sepFun, extChartAt_self]
  simp [sepPlaneHess, sepPlaneDsDeriv, sepPlaneDtDeriv, chartCoord_chartCoord_self]
  ring

/-- Where `A'(t) + W(s) B'(t)` does not vanish the function `A(t) + W(s) B(t)` has a
surjective derivative. -/
theorem notMem_criticalSet_sepFun (x : Sq)
    (h : A.derivative.eval (tc x : ℝ) + W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) ≠ 0) :
    x ∉ criticalSet (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (sepFun A W B) := by
  have hσ : ((chartSign (tc x) : ℝˣ) : ℝ) ≠ 0 := (chartSign (tc x)).ne_zero
  show ¬¬@Function.Surjective (EuclideanSpace ℝ (Fin 2)) ℝ (fun v : EuclideanSpace ℝ (Fin 2) =>
    ((mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (sepFun A W B) x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v : ℝ))
  refine not_not.2 fun (r : ℝ) => ⟨(!₂[0, r / ((A.derivative.eval (tc x : ℝ) +
    W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ)) * ((chartSign (tc x) : ℝˣ) : ℝ))] :
    EuclideanSpace ℝ (Fin 2)), ?_⟩
  have hv := mfderiv_sepFun_apply A W B x (!₂[0, r / ((A.derivative.eval (tc x : ℝ) +
    W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ)) * ((chartSign (tc x) : ℝˣ) : ℝ))] :
    EuclideanSpace ℝ (Fin 2))
  refine hv.trans ?_
  simp
  field_simp

/-- Strictly between the bottom and top edges, where `A'(t) + W(s) B'(t)` does not vanish the
function `A(t) + W(s) B(t)` has no critical point in the sense of the inward tangent cone. -/
theorem not_isConeCriticalPoint_sepFun (x : Sq)
    (h : A.derivative.eval (tc x : ℝ) + W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) ≠ 0)
    (h0 : 0 < (tc x : ℝ)) (h1 : (tc x : ℝ) < 1) :
    ¬IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) (sepFun A W B) x := by
  have hσ : ((chartSign (tc x) : ℝˣ) : ℝ) = 1 := by
    rw [chartSign, if_pos h1]
    rfl
  refine not_not.2 fun r => ⟨(!₂[0, r / (A.derivative.eval (tc x : ℝ) +
    W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ))] : EuclideanSpace ℝ (Fin 2)),
    vertical_mem_inwardTangentCone x h0 h1 _, ?_⟩
  have hv := mfderiv_sepFun_apply A W B x (!₂[0, r / (A.derivative.eval (tc x : ℝ) +
    W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ))] : EuclideanSpace ℝ (Fin 2))
  refine hv.trans ?_
  rw [hσ]
  simp
  field_simp

/-- Where both partial derivatives of `A(t) + W(s) B(t)` vanish, its derivative vanishes. -/
theorem mfderiv_sepFun_eq_zero (x : Sq)
    (hs : W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) = 0)
    (ht : A.derivative.eval (tc x : ℝ) + W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) = 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (sepFun A W B) x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v = (0 : ℝ) := by
  have h := mfderiv_sepFun_apply A W B x v
  rw [hs, ht, zero_mul, zero_mul, zero_mul, zero_mul, add_zero] at h
  exact h

/-- Where both partial derivatives of `A(t) + W(s) B(t)` vanish the point is critical in the
sense of the inward tangent cone. -/
theorem isConeCriticalPoint_sepFun (x : Sq)
    (hs : W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) = 0)
    (ht : A.derivative.eval (tc x : ℝ) + W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) = 0) :
    IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) (sepFun A W B) x := by
  intro h
  obtain ⟨v, -, hv⟩ := h 1
  have hv' : ((mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (sepFun A W B) x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v : ℝ) = (1 : ℝ) := hv
  exact zero_ne_one (α := ℝ) ((mfderiv_sepFun_eq_zero A W B x hs ht v).symm.trans hv')

/-- A point where both partial derivatives of `A(t) + W(s) B(t)` vanish and the determinant
`f_ss f_tt - f_st²` of the second partial derivatives does not is a non-degenerate critical
point. -/
theorem isNondegenerateConeCriticalPoint_sepFun (x : Sq)
    (hs : W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) = 0)
    (ht : A.derivative.eval (tc x : ℝ) + W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) = 0)
    (hdet : W.derivative.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) *
        (A.derivative.derivative.eval (tc x : ℝ) +
          W.eval (sc x : ℝ) * B.derivative.derivative.eval (tc x : ℝ)) -
      (W.derivative.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ)) ^ 2 ≠ 0) :
    HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) (sepFun A W B) x := by
  refine ⟨isConeCriticalPoint_sepFun A W B x hs ht, fun v _ hv => ?_⟩
  have hS : ((chartSign (sc x) : ℝˣ) : ℝ) = 1 ∨ ((chartSign (sc x) : ℝˣ) : ℝ) = -1 := by
    unfold chartSign
    split_ifs <;> simp
  have hT : ((chartSign (tc x) : ℝˣ) : ℝ) = 1 ∨ ((chartSign (tc x) : ℝˣ) : ℝ) = -1 := by
    unfold chartSign
    split_ifs <;> simp
  have e0 := hv (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) (mfderiv_sepFun_eq_zero A W B x hs ht _)
  have e1 := hv (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) (mfderiv_sepFun_eq_zero A W B x hs ht _)
  rw [hessian_sepFun_apply] at e0 e1
  have c00 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 = (1 : ℝ) := by simp
  have c01 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 1 = (0 : ℝ) := by simp
  have c10 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 0 = (0 : ℝ) := by simp
  have c11 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 1 = (1 : ℝ) := by simp
  rw [c00, c01] at e0
  rw [c10, c11] at e1
  have h0 : v 0 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hdet
    rcases hS with hS | hS <;> rcases hT with hT | hT <;> rw [hS, hT] at e0 e1
    · linear_combination (A.derivative.derivative.eval (tc x : ℝ) +
        W.eval (sc x : ℝ) * B.derivative.derivative.eval (tc x : ℝ)) * e0 -
        W.derivative.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) * e1
    · linear_combination (A.derivative.derivative.eval (tc x : ℝ) +
        W.eval (sc x : ℝ) * B.derivative.derivative.eval (tc x : ℝ)) * e0 +
        W.derivative.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) * e1
    · linear_combination (A.derivative.derivative.eval (tc x : ℝ) +
        W.eval (sc x : ℝ) * B.derivative.derivative.eval (tc x : ℝ)) * e0 +
        W.derivative.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) * e1
    · linear_combination (A.derivative.derivative.eval (tc x : ℝ) +
        W.eval (sc x : ℝ) * B.derivative.derivative.eval (tc x : ℝ)) * e0 -
        W.derivative.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) * e1
  have h1 : v 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hdet
    rcases hS with hS | hS <;> rcases hT with hT | hT <;> rw [hS, hT] at e0 e1
    · linear_combination W.derivative.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) * e1 -
        W.derivative.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) * e0
    · linear_combination W.derivative.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) * e1 +
        W.derivative.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) * e0
    · linear_combination W.derivative.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) * e1 +
        W.derivative.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) * e0
    · linear_combination W.derivative.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) * e1 -
        W.derivative.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) * e0
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A point where both partial derivatives of `A(t) + W(s) B(t)` vanish together with the
second partial derivatives `f_ss` and `f_st` is a degenerate critical point. -/
theorem not_isNondegenerateConeCriticalPoint_sepFun (x : Sq)
    (hs : W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) = 0)
    (ht : A.derivative.eval (tc x : ℝ) + W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) = 0)
    (hss : W.derivative.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) = 0)
    (hst : W.derivative.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) = 0) :
    ¬HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2)
      (sepFun A W B) x := by
  intro h
  have c01 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 1 = (0 : ℝ) := by simp
  have h10 := h.2 (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
    (mfderiv_sepFun_eq_zero A W B x hs ht _) (fun w _ => by
      rw [hessian_sepFun_apply, hss, hst, c01]
      simp)
  have c00 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 = (1 : ℝ) := by simp
  rw [h10] at c00
  exact zero_ne_one c00

/-! ### Vectors of the inward tangent cone -/

/-- The horizontal path `τ ↦ (s x + u τ, t x)` through `x`, clamped to the square. -/
def horizontalPath (x : Sq) (u τ : ℝ) : Sq := γt (tc x) ((sc x : ℝ) + u * τ)

/-- In the chart at `y`, the horizontal path through `x` reads
`τ ↦ (s x + u τ, t x)` in the chart coordinates of `y`, where it is not clamped. -/
theorem extChartAt_horizontalPath (y x : Sq) (u : ℝ) {τ : ℝ}
    (hτ : (sc x : ℝ) + u * τ ∈ Icc (0 : ℝ) 1) :
    extChartAt (modelWithCornersEuclideanQuadrant 2) y (horizontalPath x u τ) =
      WithLp.toLp 2 ![chartCoord (sc y) ((sc x : ℝ) + u * τ), chartCoord (tc y) (tc x)] := by
  show (chartAt (EuclideanQuadrant 2) y).extend (modelWithCornersEuclideanQuadrant 2)
    (horizontalPath x u τ) = _
  rw [extend_chartAt_apply]
  have h : ((sc (horizontalPath x u τ) : unitInterval) : ℝ) = (sc x : ℝ) + u * τ := by
    show ((projIcc (0 : ℝ) 1 zero_le_one ((sc x : ℝ) + u * τ) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem _ hτ]
  rw [h]
  rfl

/-- Strictly between the left and right edges of the square, every horizontal vector `(u, 0)`
lies in the inward tangent cone: the horizontal path through the point stays in the square for
a short time. -/
theorem horizontal_mem_inwardTangentCone (x : Sq) (h0 : 0 < (sc x : ℝ)) (h1 : (sc x : ℝ) < 1)
    (u : ℝ) :
    (!₂[u, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      inwardTangentCone (modelWithCornersEuclideanQuadrant 2) x := by
  obtain ⟨ε, hε, hεu⟩ : ∃ ε > (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) ε,
      (sc x : ℝ) + u * τ ∈ Icc (0 : ℝ) 1 := by
    have hm : 0 < min (sc x : ℝ) (1 - (sc x : ℝ)) := lt_min h0 (by linarith)
    refine ⟨min (sc x : ℝ) (1 - (sc x : ℝ)) / (|u| + 1), by positivity, fun τ hτ => ?_⟩
    have hτu : |u * τ| ≤ min (sc x : ℝ) (1 - (sc x : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hτ.1]
      calc |u| * τ ≤ |u| * (min (sc x : ℝ) (1 - (sc x : ℝ)) / (|u| + 1)) :=
            mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg u)
        _ = min (sc x : ℝ) (1 - (sc x : ℝ)) * (|u| / (|u| + 1)) := by ring
        _ ≤ min (sc x : ℝ) (1 - (sc x : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hm.le
        _ = min (sc x : ℝ) (1 - (sc x : ℝ)) := mul_one _
    have h2 := abs_le.1 hτu
    constructor
    · linarith [min_le_left (sc x : ℝ) (1 - (sc x : ℝ))]
    · linarith [min_le_right (sc x : ℝ) (1 - (sc x : ℝ))]
  have hγ0 : horizontalPath x u 0 = x := by
    refine ext_coord ?_ rfl
    show ((projIcc (0 : ℝ) 1 zero_le_one ((sc x : ℝ) + u * 0) : unitInterval) : ℝ) = _
    rw [mul_zero, add_zero, projIcc_of_mem _ (sc x).2]
  have hcont : Continuous (horizontalPath x u) :=
    (continuous_γt (tc x)).comp (continuous_const.add (continuous_const.mul continuous_id))
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) ∞
      (horizontalPath x u) (Icc 0 ε) := by
    intro τ₀ _
    rw [contMDiffWithinAt_iff_target]
    refine ⟨hcont.continuousWithinAt, ?_⟩
    have hA : ContDiff ℝ ∞ fun τ : ℝ =>
        (WithLp.toLp 2 ![chartCoord (sc (horizontalPath x u τ₀)) ((sc x : ℝ) + u * τ),
          chartCoord (tc (horizontalPath x u τ₀)) (tc x)] :
          EuclideanSpace ℝ (Fin 2)) := by
      have hlin : ContDiff ℝ ∞ fun τ : ℝ => (sc x : ℝ) + u * τ :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · show ContDiff ℝ ∞ fun τ : ℝ =>
          chartCoord (sc (horizontalPath x u τ₀)) ((sc x : ℝ) + u * τ)
        unfold chartCoord
        split_ifs
        · exact hlin
        · exact contDiff_const.sub hlin
      · exact contDiff_const
    exact hA.contMDiff.contMDiffAt.contMDiffWithinAt.congr
      (fun τ hτ => extChartAt_horizontalPath _ x u (hεu τ hτ))
      (extChartAt_horizontalPath _ x u (hεu τ₀ ‹_›))
  refine ⟨ε, hε, horizontalPath x u, hγ0, hsmooth, ?_⟩
  have h0ε : (0 : ℝ) ∈ Icc (0 : ℝ) ε := left_mem_Icc.2 hε.le
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2)
      (horizontalPath x u) (Icc 0 ε) 0 := (hsmooth 0 h0ε).mdifferentiableWithinAt (by simp)
  have hD := hmd.hasMFDerivWithinAt.2
  have hset : (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm ⁻¹' Icc 0 ε ∩ range 𝓘(ℝ, ℝ) = Icc 0 ε := by
    simp [chartAt_self_eq]
  rw [hset] at hD
  have hW : ∀ τ ∈ Icc (0 : ℝ) ε,
      writtenInExtChartAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) (0 : ℝ)
        (horizontalPath x u) τ =
      τ • (!₂[u, 0] : EuclideanSpace ℝ (Fin 2)) + !₂[(sc x : ℝ), chartCoord (tc x) (tc x)] := by
    intro τ hτ
    have e1 : chartCoord (sc x) ((sc x : ℝ) + u * τ) = (sc x : ℝ) + u * τ := by
      rw [chartCoord, if_pos h1]
    show extChartAt (modelWithCornersEuclideanQuadrant 2) (horizontalPath x u 0)
      (horizontalPath x u τ) = _
    rw [hγ0, extChartAt_horizontalPath x x u (hεu τ hτ), e1]
    ext i
    fin_cases i
    · simp
      ring
    · simp
  exact apply_one_eq_of_eq_affine hε hD hW

/-- A path in the plane whose first coordinate is least at time `0` has, at time `0` within
`[0, ε]`, a velocity with non-negative first coordinate. -/
theorem apply_zero_nonneg_of_forall_le {F : ℝ → EuclideanSpace ℝ (Fin 2)}
    {F' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} {ε : ℝ} (hε : 0 < ε)
    (hD : HasFDerivWithinAt F F' (Icc 0 ε) 0) (hmin : ∀ τ, F 0 0 ≤ F τ 0) : 0 ≤ F' 1 0 := by
  have hg := (EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt (0 : ℝ) hD
  have hmin' : IsLocalMinOn ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∘ F) (Icc 0 ε) 0 :=
    Filter.Eventually.of_forall fun τ => hmin τ
  have hy : ε ∈ posTangentConeAt (Icc (0 : ℝ) ε) 0 :=
    mem_posTangentConeAt_of_segment_subset (by rw [zero_add, segment_eq_Icc hε.le])
  have h := hmin'.hasFDerivWithinAt_nonneg hg hy
  have e : F' ε = ε • F' 1 := by
    rw [← map_smul]
    simp
  have h2 : ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp F') ε =
      ε * F' 1 0 := by
    show (F' ε) 0 = _
    rw [e]
    rfl
  rw [h2] at h
  exact (mul_nonneg_iff_of_pos_left hε).1 h

/-- On the left edge of the square the vectors of the inward tangent cone have a non-negative
first coordinate: a path that starts on the edge stays in the square. -/
theorem apply_zero_nonneg_of_mem_inwardTangentCone (x : Sq) (hs : (sc x : ℝ) = 0)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ inwardTangentCone (modelWithCornersEuclideanQuadrant 2) x) : 0 ≤ v 0 := by
  obtain ⟨ε, hε, γ, hγ0, hsmooth, rfl⟩ := hv
  have h0ε : (0 : ℝ) ∈ Icc (0 : ℝ) ε := left_mem_Icc.2 hε.le
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2)
      γ (Icc 0 ε) 0 := (hsmooth 0 h0ε).mdifferentiableWithinAt (by simp)
  have hD := hmd.hasMFDerivWithinAt.2
  have hset : (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm ⁻¹' Icc 0 ε ∩ range 𝓘(ℝ, ℝ) = Icc 0 ε := by
    simp [chartAt_self_eq]
  rw [hset] at hD
  have hx1 : ((sc (γ 0) : unitInterval) : ℝ) < 1 := by rw [hγ0, hs]; exact one_pos
  have hW : ∀ τ : ℝ, (writtenInExtChartAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2)
      (0 : ℝ) γ τ) 0 = (sc (γ τ) : ℝ) := by
    intro τ
    show ((chartAt (EuclideanQuadrant 2) (γ 0)).extend (modelWithCornersEuclideanQuadrant 2)
      (γ τ)) 0 = _
    rw [extend_chartAt_apply]
    show chartCoord (sc (γ 0)) (sc (γ τ)) = _
    rw [chartCoord, if_pos hx1]
  refine apply_zero_nonneg_of_forall_le hε hD fun τ => ?_
  rw [hW, hW, hγ0, hs]
  exact (sc (γ τ)).2.1

/-! ### Critical points where the derivative does not vanish -/

/-- Strictly between the left and right edges, where `W'(s) B(t)` does not vanish the function
`A(t) + W(s) B(t)` has no critical point in the sense of the inward tangent cone. -/
theorem not_isConeCriticalPoint_sepFun_of_ds (x : Sq)
    (h : W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) ≠ 0)
    (h0 : 0 < (sc x : ℝ)) (h1 : (sc x : ℝ) < 1) :
    ¬IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) (sepFun A W B) x := by
  have hσ : ((chartSign (sc x) : ℝˣ) : ℝ) = 1 := by
    rw [chartSign, if_pos h1]
    rfl
  have c0 : ∀ a : ℝ, (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) 0 = a := fun a => by simp
  have c1 : ∀ a : ℝ, (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) 1 = (0 : ℝ) := fun a => by simp
  refine not_not.2 fun r => ⟨(!₂[r / (W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ)), 0] :
    EuclideanSpace ℝ (Fin 2)), horizontal_mem_inwardTangentCone x h0 h1 _, ?_⟩
  refine (mfderiv_sepFun_apply A W B x
    (!₂[r / (W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ)), 0] :
      EuclideanSpace ℝ (Fin 2))).trans ?_
  rw [hσ, c0, c1, mul_one, mul_zero, add_zero]
  exact mul_div_cancel₀ r h

/-- Where `W'(s) B(t)` does not vanish the function `A(t) + W(s) B(t)` has a surjective
derivative. -/
theorem notMem_criticalSet_sepFun_of_ds (x : Sq)
    (h : W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) ≠ 0) :
    x ∉ criticalSet (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (sepFun A W B) := by
  have hσ : W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) *
      ((chartSign (sc x) : ℝˣ) : ℝ) ≠ 0 := mul_ne_zero h (chartSign (sc x)).ne_zero
  have c0 : ∀ a : ℝ, (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) 0 = a := fun a => by simp
  have c1 : ∀ a : ℝ, (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) 1 = (0 : ℝ) := fun a => by simp
  show ¬¬@Function.Surjective (EuclideanSpace ℝ (Fin 2)) ℝ (fun v : EuclideanSpace ℝ (Fin 2) =>
    ((mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (sepFun A W B) x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v : ℝ))
  refine not_not.2 fun (r : ℝ) => ⟨(!₂[r / (W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) *
    ((chartSign (sc x) : ℝˣ) : ℝ)), 0] : EuclideanSpace ℝ (Fin 2)), ?_⟩
  refine (mfderiv_sepFun_apply A W B x _).trans ?_
  rw [c0, c1, mul_zero, add_zero]
  exact mul_div_cancel₀ r hσ

/-- On the left edge, a point where `A'(t) + W(s) B'(t)` vanishes is a critical point of
`A(t) + W(s) B(t)` in the sense of the inward tangent cone: the derivative takes one sign
only on the cone. -/
theorem isConeCriticalPoint_sepFun_of_left (x : Sq) (hs : (sc x : ℝ) = 0)
    (ht : A.derivative.eval (tc x : ℝ) + W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) = 0) :
    IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) (sepFun A W B) x := by
  have hσ : ((chartSign (sc x) : ℝˣ) : ℝ) = 1 := by
    rw [chartSign, if_pos (by rw [hs]; exact one_pos)]
    rfl
  have key : ∀ v : EuclideanSpace ℝ (Fin 2),
      v ∈ inwardTangentCone (modelWithCornersEuclideanQuadrant 2) x →
      ∀ r : ℝ, (mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (sepFun A W B) x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v = r →
      W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) * v 0 = r ∧ 0 ≤ v 0 := by
    intro v hv r hr
    have h := (mfderiv_sepFun_apply A W B x v).symm.trans hr
    rw [ht, hσ, zero_mul, zero_mul, add_zero, mul_one] at h
    exact ⟨h, apply_zero_nonneg_of_mem_inwardTangentCone x hs hv⟩
  intro h
  rcases le_total 0 (W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ)) with hd | hd
  · obtain ⟨v, hv, hv'⟩ := h (-1)
    obtain ⟨h1, h2⟩ := key v hv _ hv'
    linarith [mul_nonneg hd h2]
  · obtain ⟨v, hv, hv'⟩ := h 1
    obtain ⟨h1, h2⟩ := key v hv _ hv'
    linarith [mul_nonpos_of_nonpos_of_nonneg hd h2]

/-- A critical point of `A(t) + W(s) B(t)` where `W'(s) B(t)` does not vanish,
`A'(t) + W(s) B'(t)` does and `A''(t) + W(s) B''(t)` does not is non-degenerate: the kernel of
the derivative is the vertical line, on which the Hessian is `A''(t) + W(s) B''(t)`. -/
theorem isNondegenerateConeCriticalPoint_sepFun_of_ds (x : Sq)
    (hc : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) (sepFun A W B) x)
    (hds : W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) ≠ 0)
    (ht : A.derivative.eval (tc x : ℝ) + W.eval (sc x : ℝ) * B.derivative.eval (tc x : ℝ) = 0)
    (htt : A.derivative.derivative.eval (tc x : ℝ) +
      W.eval (sc x : ℝ) * B.derivative.derivative.eval (tc x : ℝ) ≠ 0) :
    HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) (sepFun A W B) x := by
  have hS : ((chartSign (sc x) : ℝˣ) : ℝ) ≠ 0 := (chartSign (sc x)).ne_zero
  have hT : ((chartSign (tc x) : ℝˣ) : ℝ) ≠ 0 := (chartSign (tc x)).ne_zero
  have c10 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 0 = (0 : ℝ) := by simp
  have c11 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 1 = (1 : ℝ) := by simp
  have hk : (mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (sepFun A W B) x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = (0 : ℝ) := by
    refine (mfderiv_sepFun_apply A W B x _).trans ?_
    rw [ht, c10, mul_zero, zero_mul, zero_mul, add_zero]
  refine ⟨hc, fun v hv0 hv => ?_⟩
  have e0 : W.derivative.eval (sc x : ℝ) * B.eval (tc x : ℝ) * ((chartSign (sc x) : ℝˣ) : ℝ) *
      v 0 = (0 : ℝ) := by
    have h := (mfderiv_sepFun_apply A W B x v).symm.trans hv0
    rw [ht, zero_mul, zero_mul, add_zero] at h
    exact h
  have h0 : v 0 = 0 := (mul_eq_zero.1 e0).resolve_left (mul_ne_zero hds hS)
  have e1 := (hessian_sepFun_apply A W B x v (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).symm.trans
    (hv (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) hk)
  rw [c10, c11, h0] at e1
  have e1' : (A.derivative.derivative.eval (tc x : ℝ) +
      W.eval (sc x : ℝ) * B.derivative.derivative.eval (tc x : ℝ)) *
      ((chartSign (tc x) : ℝˣ) : ℝ) * ((chartSign (tc x) : ℝˣ) : ℝ) * v 1 = 0 := by
    linear_combination e1
  have h1 : v 1 = 0 :=
    (mul_eq_zero.1 e1').resolve_left (mul_ne_zero (mul_ne_zero htt hT) hT)
  ext i
  fin_cases i
  · exact h0
  · exact h1

end OpenClosedStrip
