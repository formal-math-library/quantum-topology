/-
Tests for continuation maps of the instanton complexes.
-/
import Canon.InstantonFloer.Closed.Complex.Sanity
import Canon.InstantonFloer.Closed.Continuation
import Canon.InstantonFloer.Closed.Trajectory.Sanity
import Canon.Lemmas.GaugeAnalysis.ClosedHomotopyExists
import Canon.Lemmas.GaugeAnalysis.ClosedIndexZeroTorus
import Canon.Lemmas.GaugeAnalysis.ClosedMovedGradient
import Canon.Lemmas.GaugeAnalysis.ClosedRegauge
import Canon.Lemmas.GaugeAnalysis.ClosedRegaugeExists
import Canon.Lemmas.GaugeAnalysis.ClosedReversedSource
import Canon.Lemmas.GaugeAnalysis.ClosedShearHomotopy
import Canon.Lemmas.GaugeAnalysis.ClosedShearRest
import Canon.Lemmas.GaugeAnalysis.ClosedSolutionEnds
import Canon.Lemmas.GaugeAnalysis.ConstantSolutionSign
import Canon.Lemmas.GaugeAnalysis.InstantonClosed.GradedHomology
import Canon.Lemmas.GaugeAnalysis.MovedEndSolution
import Canon.Lemmas.InstantonFloer.ComplexFraming
import Canon.Lemmas.InstantonFloer.ScaledTorus
import Canon.Lemmas.FurtherNotions.InstantonFloer.QuotientAdmissible
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Tests for continuation maps

* Interpolating data: the constant data and data with a bump in the coefficients are examples;
  coefficients that are constant and not zero, that jump, or of infinite norm, are none.  Data
  between perturbations of one family for one metric can be reversed.  Before the time `0` the
  gradient is that of the first perturbation, after the time `1` that of the second in its own
  frame.
* The equation: for constant data it is that of `InstantonFloer.Closed.IsFlowLine`, after the time
  `1` that of the second choice; a form at rest in a fixed frame moves by `Ṫ T⁻¹` in the moving one.
  The constant path at a connection that is not flat is no solution.
* Regularity: for constant data it is transversality of all trajectories between critical points; it
  holds on the Poincaré sphere and fails on the flat torus.  For all data it concerns every
  solution, as the ends of a solution are critical points of the first and of the second choice.
* Quasi-isomorphisms of the graded complexes: the identity is one, they compose, they induce
  isomorphisms of the graded homology, and the zero map is none where the homology is not zero.
* At a non-degenerate irreducible point the constant solution of constant data has the sign `1`
  and no other, and their continuation map fixes the generator; the Poincaré sphere is an example.
  There the end of a solution matters up to gauge alone, and a generator can go to minus itself.
  For all data other representatives of the target, oriented accordingly, give the same map.
* On the perturbed flat torus a trajectory of index one solves the equation of constant data and
  is not counted as a solution of index zero.
* In the sheared frames of the torus flat connections stay solutions, constants carried with the
  frame are in the kernel, and gradients go over by the cofactors.
* On the empty manifold every continuation map is the identity of the one generator.
-/

namespace InstantonFloer.Closed

open scoped Manifold ContDiff Quaternion
open Set Filter Topology
open SingularInstanton (Border TransportSign)

noncomputable section

/-! ### Matrices acting on forms -/

section Pointwise

variable {M : Type*}

/-- Matrices compose as their action on forms. -/
theorem matForm_matForm (S T : M → Matrix (Fin 3) (Fin 3) ℝ) (A : Form M) :
    matForm S (matForm T A) = matForm (fun x => S x * T x) A := by
  funext a x
  simp only [matForm, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- The unit matrix fixes every form. -/
theorem matForm_one (A : Form M) : matForm (fun _ => 1) A = A := by
  funext a x
  simp [matForm, Matrix.one_apply, ite_smul]

/-- The zero matrix kills every form. -/
theorem matForm_zero (A : Form M) : matForm (fun _ => 0) A = 0 := by
  funext a x
  simp [matForm]

/-- The rows of the matrix act: a cyclic permutation moves the components up. -/
theorem matForm_cycle :
    matForm (fun _ : Unit => !![0, 1, 0; 0, 0, 1; 1, 0, 0])
      (fun a _ => ((a : ℕ) : ℍ[ℝ]) : Form Unit) 0 () = 1 := by
  simp [matForm, Fin.sum_univ_three]

end Pointwise

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The transition is the transposed matrix of the second basis in the first. -/
theorem transition_eq_toMatrix (e f : OrientedFrame o) (x : M) :
    e.transition f x = ((e.isFrame.toBasisAt (mem_univ x)).toMatrix
      (f.isFrame.toBasisAt (mem_univ x))).transpose := by
  ext a b
  simp [OrientedFrame.transition, Module.Basis.toMatrix_apply]

/-- A frame has the unit matrix in itself. -/
theorem transition_self (e : OrientedFrame o) (x : M) : e.transition e x = 1 := by
  rw [transition_eq_toMatrix, Module.Basis.toMatrix_self, Matrix.transpose_one]

/-- The unit matrix, as a field of matrices. -/
theorem transition_self_fun (e : OrientedFrame o) : e.transition e = fun _ => 1 :=
  funext (transition_self e)

/-- Transitions compose. -/
theorem transition_mul (e f g : OrientedFrame o) (x : M) :
    f.transition g x * e.transition f x = e.transition g x := by
  simp only [transition_eq_toMatrix, ← Matrix.transpose_mul,
    Module.Basis.toMatrix_mul_toMatrix]

/-- Transitions are invertible. -/
theorem isUnit_det_transition (e f : OrientedFrame o) (x : M) :
    IsUnit (e.transition f x).det := by
  refine IsUnit.of_mul_eq_one (f.transition e x).det ?_
  rw [← Matrix.det_mul, transition_mul, transition_self_fun, Matrix.det_one]

variable [MeasurableSpace M] [BorelSpace M]

/-! ### Examples of interpolating data -/

/-- The constant data from a choice to itself. -/
def constantHomotopy {e : OrientedFrame o} (P : PerturbationFamily e) (π : P.Element) :
    Homotopy P π P π where
  frame _ := e
  coeff _ _ := 0
  frame_left _ _ := rfl
  frame_right _ _ := rfl
  smooth_frame a b := by
    simp only [transition_self]
    exact contMDiff_const
  smooth_coeff _ := contDiff_const
  coeff_support _ _ := rfl
  coeff_bound k := ⟨0, fun t => by simp [summable_zero]⟩

/-- A bump in the time supported inside `[0, 1]`. -/
def unitBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The bump is `0` outside `[0, 1]`. -/
theorem unitBump_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : unitBump t = 0 := by
  refine unitBump.zero_of_le_dist ?_
  change (1 / 2 : ℝ) ≤ dist t (1 / 2)
  rw [Real.dist_eq]
  by_contra h
  obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 h)
  exact ht ⟨by linarith, by linarith⟩

/-- It is `1` at the time one half. -/
theorem unitBump_half : unitBump (1 / 2 : ℝ) = 1 :=
  unitBump.one_of_mem_closedBall (Metric.mem_closedBall_self unitBump.rIn_pos.le)

/-- Each derivative of the bump is bounded. -/
theorem exists_bound_iteratedDeriv_unitBump (k : ℕ) :
    ∃ K, ∀ t, |iteratedDeriv k unitBump t| ≤ K := by
  have hs : HasCompactSupport (iteratedDeriv k (unitBump : ℝ → ℝ)) := by
    rw [iteratedDeriv_eq_iterate]
    induction k with
    | zero => exact unitBump.hasCompactSupport
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv
  obtain ⟨K, hK⟩ := ((unitBump.contDiff (n := k)).continuous_iteratedDeriv k
    le_rfl).bounded_above_of_compact_support hs
  exact ⟨K, fun t => by simpa [Real.norm_eq_abs] using hK t⟩

/-- Data whose first extra coefficient is a bump: an example that is not constant. -/
def bumpHomotopy {e : OrientedFrame o} (P : PerturbationFamily e) (π : P.Element) :
    Homotopy P π P π :=
  { constantHomotopy P π with
    coeff := fun t i => if i = 0 then unitBump t else 0
    smooth_coeff := fun i => by
      rcases eq_or_ne i 0 with rfl | hi
      · simpa using unitBump.contDiff
      · simpa [hi] using contDiff_const
    coeff_support := fun t ht => funext fun i => by simp [unitBump_eq_zero ht]
    coeff_bound := fun k => by
      obtain ⟨K, hK⟩ := exists_bound_iteratedDeriv_unitBump k
      have h : ∀ t, ∀ i, i ≠ 0 →
          P.weight i * |iteratedDeriv k (fun s => if i = 0 then unitBump s else (0 : ℝ)) t| = 0 :=
        fun t i hi => by simp [hi]
      refine ⟨P.weight 0 * K, fun t => ⟨summable_of_ne_finset_zero (s := {0})
        fun i hi => h t i (by simpa using hi), ?_⟩⟩
      rw [tsum_eq_single 0 (h t)]
      simpa using mul_le_mul_of_nonneg_left (hK t) (P.weight_pos 0).le }

/-- The data with the bump are not the constant ones. -/
theorem bumpHomotopy_coeff_ne {e : OrientedFrame o} (P : PerturbationFamily e) (π : P.Element) :
    (bumpHomotopy P π).coeff ≠ (constantHomotopy P π).coeff := fun h => by
  have h' := congrFun (congrFun h (1 / 2)) 0
  simp only [bumpHomotopy, constantHomotopy, if_pos, unitBump_half] at h'
  exact one_ne_zero h'

variable {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- Interpolating data exist exactly between frames joined by a smooth path of frames at rest
outside the unit interval: for two frames that are not homotopic there are none, whatever the
perturbations. -/
theorem nonempty_homotopy_iff_joined :
    Nonempty (Homotopy P π P' π') ↔
      ∃ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = e) ∧ (∀ t, 1 ≤ t → F t = e') ∧
        ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          fun p : ℝ × M => e.transition (F p.1) p.2 a b :=
  GaugeAnalysis.ClosedHomotopyExists.nonempty_homotopy_iff P π P' π'

/-- Non-example: no data have a constant extra coefficient that is not zero. -/
theorem not_exists_homotopy_const_coeff (c : ℕ → ℝ) (hc : c ≠ 0) :
    ¬ ∃ H : Homotopy P π P' π', H.coeff = fun _ => c :=
  fun ⟨H, h⟩ => hc ((congrFun h 2).symm.trans (H.coeff_support 2 (by simp)))

/-- Non-example: no data have a bump of size one in every weighted coefficient, a path of
infinite norm. -/
theorem not_exists_homotopy_infinite_norm :
    ¬ ∃ H : Homotopy P π P' π', H.coeff = fun t i => unitBump t / P.weight i := by
  rintro ⟨H, h⟩
  obtain ⟨K, hK⟩ := H.coeff_bound 0
  have h1 : Summable fun _ : ℕ => (1 : ℝ) := by
    refine (hK (1 / 2)).1.congr fun i => ?_
    simp only [iteratedDeriv_zero, h, unitBump_half, abs_div, abs_one,
      abs_of_pos (P.weight_pos i)]
    field_simp [(P.weight_pos i).ne']
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).1 h1)

/-- Non-example: no data have a first extra coefficient that jumps, from `0` to `1` at the time `0`
and back at the time `1`. -/
theorem not_exists_homotopy_jump :
    ¬ ∃ H : Homotopy P π P' π',
      H.coeff = fun t i => if i = 0 ∧ t ∈ Icc (0 : ℝ) 1 then 1 else 0 := by
  rintro ⟨H, h⟩
  have h1 := (isOpen_Ioi (a := (0 : ℝ))).preimage (H.smooth_coeff 0).continuous
  have h2 : (fun t => H.coeff t 0) ⁻¹' Ioi 0 = Icc (0 : ℝ) 1 := by
    ext t
    simp only [h, true_and, mem_preimage]
    split_ifs with ht
    exacts [iff_of_true (mem_Ioi.2 one_pos) ht, iff_of_false self_notMem_Ioi ht]
  rw [h2, ← interior_eq_iff_isOpen, interior_Icc] at h1
  exact absurd (h1 ▸ left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Ioo (0 : ℝ) 1) (by simp)

/-- Data between perturbations of one family for one metric, run backwards. -/
def Homotopy.reverse {π' : P.Element} (H : Homotopy P π P π') : Homotopy P π' P π where
  frame t := H.frame (1 - t)
  coeff t := H.coeff (1 - t)
  frame_left t ht := H.frame_right _ (by linarith)
  frame_right t ht := H.frame_left _ (by linarith)
  smooth_frame a b := (H.smooth_frame a b).comp
    (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  smooth_coeff i := (H.smooth_coeff i).comp (contDiff_const.sub contDiff_id)
  coeff_support t ht := H.coeff_support _ fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
  coeff_bound k := by
    obtain ⟨K, hK⟩ := H.coeff_bound k
    refine ⟨K, fun t => ?_⟩
    have h : ∀ i, |iteratedDeriv k (fun s => H.coeff (1 - s) i) t| =
        |iteratedDeriv k (fun s => H.coeff s i) (1 - t)| := fun i => by
      rw [iteratedDeriv_comp_const_sub (f := fun s => H.coeff s i)]
      simp [abs_mul]
    simpa [h] using hK (1 - t)

variable (H : Homotopy P π P' π')

/-- The extra coefficients vanish before the time `0` and after the time `1`. -/
theorem coeff_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) : H.coeff t = 0 :=
  H.coeff_support t fun h => by rcases ht with ht | ht <;> linarith [h.1, h.2]

/-- The cut-off of the time is symmetric about one half. -/
theorem smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have h := Real.smoothTransition.pos_denom x
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - x)), eq_sub_iff_add_eq, ← add_div, add_comm]
  exact div_self h.ne'

/-! ### The gradient -/

/-- For constant data the gradient is that of the perturbation. -/
theorem gradient_constantHomotopy (t : ℝ) (A : Form M) :
    (constantHomotopy P π).gradient t A = P.gradient π A := by
  simp only [Homotopy.gradient, Homotopy.baseGradient, Homotopy.matrix, constantHomotopy,
    transition_self_fun, Matrix.det_one, inv_one, one_smul, Matrix.transpose_one, matForm_one,
    zero_smul, tsum_zero]
  rw [← add_smul, sub_add_cancel, one_smul]
  funext a x
  exact add_zero _

/-- Before the time `0` the gradient is that of the first perturbation. -/
theorem gradient_of_neg {t : ℝ} (ht : t < 0) (A : Form M) :
    H.gradient t A = P.gradient π A := by
  simp only [Homotopy.gradient, Homotopy.baseGradient, Homotopy.matrix,
    coeff_eq_zero H (Or.inl ht), H.frame_left t ht.le, transition_self_fun, Matrix.det_one, inv_one,
    one_smul, Matrix.transpose_one, matForm_one, Real.smoothTransition.zero_of_nonpos ht.le,
    sub_zero, zero_smul, add_zero, Pi.zero_apply, tsum_zero]
  funext a x
  exact add_zero _

/-- After the time `1` the gradient is that of the second perturbation, in its own frame. -/
theorem gradient_of_one_lt {t : ℝ} (ht : 1 < t) (A : Form M) :
    H.gradient t A = P'.gradient π' A := by
  have hu : ∀ x, IsUnit (e.transition e' x).det := isUnit_det_transition e e'
  have h1 : matForm (e.transition e') (matForm (fun x => (e.transition e' x)⁻¹) A) = A := by
    rw [matForm_matForm]
    simp only [Matrix.mul_nonsing_inv _ (hu _), matForm_one]
  have hb : H.baseGradient t (matForm (fun x => (H.matrix t x)⁻¹) A) =
      matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x).transpose)
        (P'.gradient π' A) := by
    simp only [Homotopy.baseGradient, Homotopy.matrix, coeff_eq_zero H (Or.inr ht),
      H.frame_right t ht.le, Real.smoothTransition.one_of_one_le ht.le, sub_self, zero_smul,
      one_smul, Pi.zero_apply, tsum_zero, zero_add]
    rw [h1]
    exact add_zero _
  rw [Homotopy.gradient, hb, matForm_matForm]
  simp only [Homotopy.matrix, H.frame_right t ht.le]
  have h2 : ∀ x, ((e.transition e' x).det • (e.transition e' x).transpose⁻¹) *
      (((e.transition e' x).det)⁻¹ • (e.transition e' x).transpose) = 1 := fun x => by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hu x).ne_zero, one_smul,
      Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact hu x)]
  simp only [h2, matForm_one]

/-- With the frame fixed the gradient is the cut-off sum of the two gradients and the gradient of
the extra coefficients. -/
theorem gradient_of_frame_eq {π' : P.Element} (H : Homotopy P π P π') {t : ℝ}
    (ht : H.frame t = e) (A : Form M) :
    H.gradient t A = (1 - Real.smoothTransition t) • P.gradient π A +
      Real.smoothTransition t • P.gradient π' A +
        fun a x => ∑' i, H.coeff t i • P.grad i A a x := by
  simp only [Homotopy.gradient, Homotopy.baseGradient, Homotopy.matrix, ht, transition_self,
    Matrix.det_one, inv_one, one_smul, Matrix.transpose_one, matForm_one, transition_self_fun]

/-- Running the data backwards runs the gradient backwards. -/
theorem gradient_reverse {π' : P.Element} (H : Homotopy P π P π') {t : ℝ}
    (ht : H.frame (1 - t) = e) (A : Form M) :
    H.reverse.gradient t A = H.gradient (1 - t) A := by
  rw [gradient_of_frame_eq H ht, gradient_of_frame_eq H.reverse ht, smoothTransition_one_sub]
  simp only [Homotopy.reverse, sub_sub_cancel]
  rw [add_comm ((1 - Real.smoothTransition t) • P.gradient π' A)]

/-! ### The moving frame and the equation -/

/-- The frame does not move after the time `1`. -/
theorem frameVelocity_of_one_lt {t : ℝ} (ht : 1 < t) (x : M) : H.frameVelocity t x = 0 := by
  have h : ∀ a b, deriv (fun s => H.matrix s x a b) t = 0 := fun a b => by
    have he : (fun s => H.matrix s x a b) =ᶠ[𝓝 t] fun _ => e.transition e' x a b :=
      (eventually_gt_nhds ht).mono fun s hs => by
        simp only [Homotopy.matrix, H.frame_right s hs.le]
    exact he.deriv_eq.trans (_root_.deriv_const t _)
  simp only [Homotopy.frameVelocity, h]
  rw [show Matrix.of (fun _ _ => (0 : ℝ)) = (0 : Matrix (Fin 3) (Fin 3) ℝ) from rfl,
    Matrix.zero_mul]

/-- For constant data the frame does not move. -/
theorem frameVelocity_constantHomotopy (t : ℝ) :
    (constantHomotopy P π).frameVelocity t = fun _ => 0 := by
  funext x
  simp only [Homotopy.frameVelocity, Homotopy.matrix, constantHomotopy, _root_.deriv_const]
  rw [show Matrix.of (fun _ _ => (0 : ℝ)) = (0 : Matrix (Fin 3) (Fin 3) ℝ) from rfl,
    Matrix.zero_mul]

/-- A form at rest in the frame `e` moves in the moving frame by the velocity `Ṫ T⁻¹`: this is
the first term of the equation. -/
theorem deriv_matForm_matrix (B : Form M) (t : ℝ) (a : Fin 3) (x : M) :
    deriv (fun s => matForm (H.matrix s) B a x) t =
      matForm (H.frameVelocity t) (matForm (H.matrix t) B) a x := by
  have hd : ∀ b, DifferentiableAt ℝ (fun s => H.matrix s x a b) t := fun b =>
    ((((H.smooth_frame a b).comp (contMDiff_id.prodMk contMDiff_const)).contDiff).differentiable
      (by simp)).differentiableAt
  rw [matForm_matForm]
  simp only [matForm, Homotopy.frameVelocity]
  rw [deriv_fun_sum fun b _ => (hd b).smul_const _]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hu : IsUnit (H.matrix t x).det := isUnit_det_transition _ _ x
  refine (deriv_smul_const (hd b) _).trans (congrArg (· • B b x) ?_)
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  rfl

/-- **For constant data the equation is the flow equation of the perturbation.** -/
theorem isFlowLine_constantHomotopy_iff (α β : Form M) (A : ℝ → Form M) :
    (constantHomotopy P π).IsFlowLine α β A ↔ IsFlowLine P π α β A := by
  simp only [Homotopy.IsFlowLine, IsFlowLine, frameVelocity_constantHomotopy, matForm_zero,
    gradient_constantHomotopy, zero_add, vectorField]
  rfl

/-- After the time `1` a solution follows the flow equation of the second choice. -/
theorem deriv_eq_vectorField_of_one_lt {α β : Form M} {A : ℝ → Form M}
    (h : H.IsFlowLine α β A) {t : ℝ} (ht : 1 < t) (a : Fin 3) (x : M) :
    deriv (fun s => A s a x) t = vectorField P' π' (A t) a x := by
  rw [h.2.2.1 t a x, gradient_of_one_lt H ht, H.frame_right t ht.le, vectorField]
  simp only [show H.frameVelocity t = fun _ => 0 from funext (frameVelocity_of_one_lt H ht),
    matForm_zero, zero_add]

/-- Example: the constant path at a critical connection solves the equation of constant data. -/
theorem isFlowLine_constantHomotopy_const {A : Form M} (hA : A ∈ criticalSet P π) :
    (constantHomotopy P π).IsFlowLine A A fun _ => A :=
  (isFlowLine_constantHomotopy_iff A A _).2 ((isFlowLine_const_iff P π A).2 hA)

/-! ### Regularity -/

/-- For constant data the linearised operator is that of the perturbation. -/
theorem linearizedOperator_constantHomotopy (A : ℝ → Form M) (u : PairPath M) :
    (constantHomotopy P π).linearizedOperator A u = linearizedOperator P π A u := by
  funext t
  simp only [Homotopy.linearizedOperator, linearizedOperator, Homotopy.operatorAt, hessian,
    frameVelocity_constantHomotopy, matForm_zero, gradient_constantHomotopy, add_zero,
    Matrix.trace_zero, zero_smul]
  rfl

/-- After the time `1` the linearised operator is that of the second choice, in its own frame. -/
theorem linearizedOperator_of_one_lt {t : ℝ} (ht : 1 < t) (A : ℝ → Form M) (u : PairPath M) :
    H.linearizedOperator A u t = linearizedOperator P' π' A u t := by
  have hv : H.frameVelocity t = fun _ => 0 := funext (frameVelocity_of_one_lt H ht)
  simp only [Homotopy.linearizedOperator, linearizedOperator, Homotopy.operatorAt, hessian, hv,
    H.frame_right t ht.le, gradient_of_one_lt H ht, matForm_zero, add_zero, Matrix.trace_zero,
    zero_smul]
  rfl

/-- **Constant data are regular exactly when every trajectory between critical points is
transversely cut out.** -/
theorem isRegular_constantHomotopy_iff :
    (constantHomotopy P π).IsRegular ↔ HasRegularTrajectories P π (criticalSet P π) := by
  simp only [Homotopy.IsRegular, HasRegularTrajectories, IsRegular,
    isFlowLine_constantHomotopy_iff, linearizedOperator_constantHomotopy]

/-! ### Quasi-isomorphisms of graded complexes -/

section QuasiIso

variable {C C' C'' : Type*} [AddCommGroup C] [AddCommGroup C'] [AddCommGroup C'']
  {D : C →ₗ[ℤ] C} {deg : ZMod 8 → Submodule ℤ C} {D' : C' →ₗ[ℤ] C'}
  {deg' : ZMod 8 → Submodule ℤ C'} {D'' : C'' →ₗ[ℤ] C''} {deg'' : ZMod 8 → Submodule ℤ C''}
  {φ : C →ₗ[ℤ] C'} {ψ : C' →ₗ[ℤ] C''}

/-- The identity is a quasi-isomorphism. -/
theorem isDegreeQuasiIso_id : IsDegreeQuasiIso D deg D deg LinearMap.id := by
  refine ⟨rfl, fun j => ⟨(Submodule.map_id _).le, fun y hy hy0 => ⟨y, hy, hy0, ?_⟩,
    fun x _ _ hx => hx⟩⟩
  simp

/-- Quasi-isomorphisms compose. -/
theorem IsDegreeQuasiIso.comp (hφ : IsDegreeQuasiIso D deg D' deg' φ)
    (hψ : IsDegreeQuasiIso D' deg' D'' deg'' ψ) : IsDegreeQuasiIso D deg D'' deg'' (ψ ∘ₗ φ) := by
  have hc : ∀ x, ψ (D' x) = D'' (ψ x) := LinearMap.congr_fun hψ.1
  have hc' : ∀ x, φ (D x) = D' (φ x) := LinearMap.congr_fun hφ.1
  refine ⟨LinearMap.ext fun x => by simp [hc, hc'], fun j => ⟨?_, fun y hy hy0 => ?_,
    fun x hx hx0 hb => ?_⟩⟩
  · rw [Submodule.map_comp]
    exact (Submodule.map_mono (hφ.2 j).1).trans (hψ.2 j).1
  · obtain ⟨z, hz, hz0, w, hw, hwe⟩ := (hψ.2 j).2.1 y hy hy0
    obtain ⟨x, hx, hx0, v, hv, hve⟩ := (hφ.2 j).2.1 z hz hz0
    refine ⟨x, hx, hx0, ψ v + w, add_mem ((hψ.2 (j + 1)).1 ⟨v, hv, rfl⟩) hw, ?_⟩
    rw [map_add, hwe, ← hc, hve, map_sub, LinearMap.comp_apply]
    abel
  · refine (hφ.2 j).2.2 x hx hx0 ((hψ.2 j).2.2 (φ x) ((hφ.2 j).1 ⟨x, hx, rfl⟩) ?_ hb)
    rw [← hc', hx0, map_zero]

/-- A quasi-isomorphism induces an isomorphism of the homology in every degree. -/
theorem IsDegreeQuasiIso.nonempty_degreeHomology_equiv (hφ : IsDegreeQuasiIso D deg D' deg' φ)
    (j : ZMod 8) : Nonempty (degreeHomology D deg j ≃+ degreeHomology D' deg' j) := by
  have hc : ∀ x, φ (D x) = D' (φ x) := LinearMap.congr_fun hφ.1
  let f : (deg j ⊓ D.ker : Submodule ℤ C).toAddSubgroup →+
      degreeHomology D' deg' j :=
    (QuotientAddGroup.mk' _).comp
      { toFun := fun x => ⟨φ x.1, ⟨(hφ.2 j).1 ⟨x.1, x.2.1, rfl⟩, by
          show D' (φ x.1) = 0
          rw [← hc, show D x.1 = 0 from x.2.2, map_zero]⟩⟩
        map_zero' := Subtype.ext (map_zero φ)
        map_add' := fun x y => Subtype.ext (map_add φ _ _) }
  have hker : f.ker = ((deg (j + 1)).map D).toAddSubgroup.addSubgroupOf _ := by
    ext x
    simp only [f, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup]
    refine (QuotientAddGroup.eq_zero_iff _).trans ⟨fun h => ?_, ?_⟩
    · exact (hφ.2 j).2.2 x.1 x.2.1 x.2.2 h
    · rintro ⟨w, hw, hwe⟩
      exact ⟨φ w, (hφ.2 (j + 1)).1 ⟨w, hw, rfl⟩, by
        show D' (φ w) = φ x.1
        rw [← hc, hwe]⟩
  have hsurj : Function.Surjective f := fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨x, hx, hx0, hb⟩ := (hφ.2 j).2.1 y.1 y.2.1 y.2.2
      refine ⟨⟨x, hx, hx0⟩, (QuotientAddGroup.eq_iff_sub_mem).2 ?_⟩
      exact hb
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)⟩

end QuasiIso

variable {d : OrientationData P π} {d' : OrientationData P' π'}

/-- The identity of the complex is a graded quasi-isomorphism. -/
theorem isGradedQuasiIso_id (d : OrientationData P π) : IsGradedQuasiIso d d LinearMap.id :=
  isDegreeQuasiIso_id

/-- Graded quasi-isomorphisms compose. -/
theorem IsGradedQuasiIso.comp {e'' : OrientedFrame o} {P'' : PerturbationFamily e''}
    {π'' : P''.Element} {d'' : OrientationData P'' π''}
    {φ : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P' π' →₀ ℤ)}
    {ψ : (IrreducibleCriticalClass P' π' →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P'' π'' →₀ ℤ)}
    (hφ : IsGradedQuasiIso d d' φ) (hψ : IsGradedQuasiIso d' d'' ψ) :
    IsGradedQuasiIso d d'' (ψ ∘ₗ φ) :=
  IsDegreeQuasiIso.comp hφ hψ

/-- A chain map that keeps degrees and has inverses up to chain homotopies, which raise the degree
by one, is a graded quasi-isomorphism. -/
theorem isGradedQuasiIso_of_homotopies
    {φ : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P' π' →₀ ℤ)}
    {ψ : (IrreducibleCriticalClass P' π' →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ)}
    {k : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ)}
    {k' : (IrreducibleCriticalClass P' π' →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P' π' →₀ ℤ)}
    (hφ : φ ∘ₗ differential d = differential d' ∘ₗ φ)
    (hψ : ψ ∘ₗ differential d' = differential d ∘ₗ ψ)
    (hφdeg : ∀ j, (degreePart d j).map φ ≤ degreePart d' j)
    (hψdeg : ∀ j, (degreePart d' j).map ψ ≤ degreePart d j)
    (hk : ∀ j, (degreePart d j).map k ≤ degreePart d (j + 1))
    (hk' : ∀ j, (degreePart d' j).map k' ≤ degreePart d' (j + 1))
    (hleft : ψ ∘ₗ φ - LinearMap.id = differential d ∘ₗ k + k ∘ₗ differential d)
    (hright : φ ∘ₗ ψ - LinearMap.id = differential d' ∘ₗ k' + k' ∘ₗ differential d') :
    IsGradedQuasiIso d d' φ :=
  FarTopology.InstantonClosed.isDegreeQuasiIso_of_homotopies hφ hψ hψ hφdeg hψdeg hψdeg hk hk'
    hleft hright

/-- A graded quasi-isomorphism is a chain map, and a generator of degree `j` goes to a combination
of generators of degree `j`. -/
theorem IsGradedQuasiIso.map_generator
    {φ : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P' π' →₀ ℤ)}
    (h : IsGradedQuasiIso d d' φ) {a : IrreducibleCriticalClass P π} {j : ZMod 8}
    (ha : HasDegree a j) :
    φ (differential d (Finsupp.single a 1)) = differential d' (φ (Finsupp.single a 1)) ∧
      φ (Finsupp.single a 1) ∈ degreePart d' j :=
  ⟨LinearMap.congr_fun h.1 _, (h.2 j).1 (Submodule.mem_map_of_mem
    (Finsupp.single_mem_supported ℤ 1 ha))⟩

/-- A graded quasi-isomorphism gives an isomorphism of each graded homology group. -/
theorem IsGradedQuasiIso.nonempty_gradedHomology_equiv
    {φ : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P' π' →₀ ℤ)}
    (h : IsGradedQuasiIso d d' φ) (j : ZMod 8) :
    Nonempty (gradedHomology d j ≃+ gradedHomology d' j) :=
  IsDegreeQuasiIso.nonempty_degreeHomology_equiv h j

/-- A continuation map is zero when there is no solution of index zero. -/
theorem continuationMap_eq_zero (h : ∀ a b, H.indexZeroSolutions d d' a b = ∅) :
    H.continuationMap d d' = 0 := by
  refine Finsupp.lhom_ext fun a n => ?_
  simp [Homotopy.continuationMap, matrixMap, h, signedSum]

end General

/-! ### An acyclic complex -/

/-- The differential of the complex `ℤ → ℤ` in the degrees `1` and `0`. -/
def acyclicDifferential : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  (LinearMap.inr ℤ ℤ ℤ) ∘ₗ LinearMap.fst ℤ ℤ ℤ

/-- Its parts: the first factor in degree `1`, the second in degree `0`. -/
def acyclicPart (j : ZMod 8) : Submodule ℤ (ℤ × ℤ) :=
  if j = 1 then LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
  else if j = 0 then LinearMap.range (LinearMap.inr ℤ ℤ ℤ) else ⊥

/-- The zero map from nothing to the acyclic complex is a quasi-isomorphism: boundaries come from
one degree higher. -/
theorem isDegreeQuasiIso_acyclic :
    IsDegreeQuasiIso (0 : (⊥ : Submodule ℤ ℤ) →ₗ[ℤ] (⊥ : Submodule ℤ ℤ)) (fun _ => ⊤)
      acyclicDifferential acyclicPart 0 := by
  refine ⟨by simp, fun j => ⟨by simp, fun y hy hy0 => ?_, fun x _ _ _ => ?_⟩⟩
  · have h1 : y.1 = 0 := by simpa [acyclicDifferential] using congrArg Prod.snd hy0
    refine ⟨0, trivial, by simp, ?_⟩
    by_cases hj : j = 0
    · subst hj
      refine ⟨(-y.2, 0), ?_, ?_⟩
      · rw [acyclicPart, if_pos (zero_add 1)]
        exact ⟨-y.2, rfl⟩
      · ext <;> simp [acyclicDifferential, h1]
    · have : y = 0 := by
        unfold acyclicPart at hy
        split_ifs at hy
        · obtain ⟨c, rfl⟩ := hy
          simp at h1
          simp [h1]
        · simpa using hy
      simp [this]
  · simp [Subsingleton.elim x 0]

/-- In each degree every cycle of the acyclic complex bounds a chain of one degree higher. -/
theorem mem_map_acyclicDifferential {j : ZMod 8} {y : ℤ × ℤ} (hy : y ∈ acyclicPart j)
    (hd : acyclicDifferential y = 0) : y ∈ (acyclicPart (j + 1)).map acyclicDifferential := by
  have h1 : y.1 = 0 := congrArg Prod.snd hd
  rcases eq_or_ne j 0 with rfl | hj
  · exact ⟨(y.2, 0), by simp [acyclicPart], Prod.ext h1.symm rfl⟩
  · suffices y = 0 by rw [this]; exact Submodule.zero_mem _
    rw [acyclicPart] at hy
    split_ifs at hy
    · obtain ⟨c, rfl⟩ := hy
      exact Prod.ext h1 rfl
    · exact (Submodule.mem_bot ℤ).1 hy

/-- The acyclic complex has no homology in any degree, so its zero endomorphism is a
quasi-isomorphism: in both clauses the boundaries come from one degree higher. -/
theorem isDegreeQuasiIso_zero_endomorphism_acyclic :
    IsDegreeQuasiIso acyclicDifferential acyclicPart acyclicDifferential acyclicPart 0 := by
  refine ⟨by simp, fun j => ⟨by simp, fun y hy hd => ⟨0, Submodule.zero_mem _, map_zero _, ?_⟩,
    fun x hx hd _ => mem_map_acyclicDifferential hx hd⟩⟩
  rw [map_zero, zero_sub]
  exact Submodule.neg_mem _ (mem_map_acyclicDifferential hy hd)

/-- Non-example: the projection of the acyclic complex to its generator of degree `1` keeps the
degrees, and there is no homology for it to change, but it is no chain map. -/
theorem not_isDegreeQuasiIso_projection_acyclic :
    ¬ IsDegreeQuasiIso acyclicDifferential acyclicPart acyclicDifferential acyclicPart
      ((LinearMap.inl ℤ ℤ ℤ) ∘ₗ LinearMap.fst ℤ ℤ ℤ) := fun h => by
  simpa [acyclicDifferential] using congrArg Prod.snd (LinearMap.congr_fun h.1 (1, 0))

/-! ### The torus -/

/-- Non-example: the constant path at the connection `(i, j, 0)`, which is not flat, solves the
equation of no constant data of the family. -/
theorem not_isFlowLine_constantHomotopy_ij :
    ¬ (constantHomotopy constantFamily constantFamily.zero).IsFlowLine
      (fun a _ => ![SingularInstanton.imUnit 0, SingularInstanton.imUnit 1, 0] a)
      (fun a _ => ![SingularInstanton.imUnit 0, SingularInstanton.imUnit 1, 0] a)
      fun _ a _ => ![SingularInstanton.imUnit 0, SingularInstanton.imUnit 1, 0] a :=
  fun h => notMem_criticalSet_constForm_ij
    ((isFlowLine_const_iff constantFamily _ (constForm ![qi, qj, 0])).1
      ((isFlowLine_constantHomotopy_iff _ _ _).1 h))

/-- Example: the constant path at a flat connection that is not trivial solves the equation of
constant data on the torus. -/
theorem isFlowLine_constantHomotopy_torus :
    (constantHomotopy constantFamily constantFamily.zero).IsFlowLine (constForm ![qi, 0, 0])
      (constForm ![qi, 0, 0]) fun _ => constForm ![qi, 0, 0] :=
  isFlowLine_constantHomotopy_const mem_criticalSet_constForm_i

/-- Non-example: constant data on the flat torus are not regular, as the constant trajectory at
the trivial connection is not transversely cut out. -/
theorem not_isRegular_constantHomotopy_torus :
    ¬ (constantHomotopy constantFamily constantFamily.zero).IsRegular := by
  rw [isRegular_constantHomotopy_iff]
  intro h
  refine not_hasRegularTrajectories_torus fun α hα β hβ => ?_
  obtain rfl := mem_singleton_iff.1 hα
  obtain rfl := mem_singleton_iff.1 hβ
  exact h 0 (zero_mem_criticalSet_zero _) 0 (zero_mem_criticalSet_zero _)

/-- Not every solution between two generators has index zero: on the flat torus, suitably
perturbed, constant data have a solution between the representatives of two classes, a trajectory
of index one, which the continuation map does not count. -/
theorem exists_isFlowLine_not_indexZero_torus :
    ∃ (Q : PerturbationSpace torusModel) (π : Q.toPerturbationFamily.Element)
      (d : OrientationData Q.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass Q.toPerturbationFamily π)
      (A : ℝ → Form (Manifold.FlatTorus 3)),
      (constantHomotopy Q.toPerturbationFamily π).IsFlowLine (d.rep a) (d.rep b) A ∧
        A ∉ Prod.fst '' (constantHomotopy Q.toPerturbationFamily π).indexZeroSolutions d d a b := by
  obtain ⟨Q, π, d, a, b, A, hA, hnot⟩ := GaugeAnalysis.ClosedIndex.exists_trajectory_not_indexZero
  exact ⟨Q, π, d, a, b, A, (isFlowLine_constantHomotopy_iff _ _ _).2 hA,
    hnot (constantHomotopy _ π) (fun _ => rfl) fun _ => rfl⟩

/-- For constant data on the torus the linearised operator reads the connection at each time. -/
theorem linearizedOperator_constantHomotopy_torus :
    (constantHomotopy constantFamily constantFamily.zero).linearizedOperator
        (fun _ a _ => ![SingularInstanton.imUnit 0, 0, 0] a) (fun _ => (fun _ => SingularInstanton.imUnit 1, 0)) 0 =
      linearizedOperator constantFamily constantFamily.zero
        (fun _ a _ => ![SingularInstanton.imUnit 0, 0, 0] a) (fun _ => (fun _ => SingularInstanton.imUnit 1, 0)) 0 := by
  rw [linearizedOperator_constantHomotopy]

/-- The constant family of the torus of half the size, whose frame is twice as long. -/
def scaledFamily : PerturbationFamily (scaledTorus 2 two_pos) :=
  have : CompactSpace (Manifold.FlatTorus 3) := constantFamily.compactSpace
  PerturbationFamily.ofConstant (scaledTorus 2 two_pos) (fun _ => loopFreeData 0) 0 (fun _ => 1)
    (fun _ A => by simp [CylinderData.eval, loopFreeData]) (fun _ => one_pos) fun _ => by simp

/-- In the coordinate frame the frame scaled by `c` has the matrix `c`. -/
theorem transition_scaledTorus {c : ℝ} (hc : 0 < c) (x : Manifold.FlatTorus 3) (a b : Fin 3) :
    torusModel.transition (scaledTorus c hc) x a b = if a = b then c else 0 := by
  have h := (torusModel.isFrame.toBasisAt (mem_univ x)).repr_self_apply a b
  rw [IsLocalFrameOn.toBasisAt_coe] at h
  change torusModel.isFrame.coeff b x (c • torusModel.toFun a x) = _
  rw [map_smul, IsLocalFrameOn.coeff_apply_of_mem _ (mem_univ x), h, smul_eq_mul]
  simp

/-- Example: data between two different metrics of the torus, the frame stretched in time. -/
theorem exists_homotopy_scaled :
    Nonempty (Homotopy constantFamily constantFamily.zero scaledFamily scaledFamily.zero) := by
  have hpos : ∀ t, 0 < 1 + Real.smoothTransition t := fun t => by
    linarith [Real.smoothTransition.nonneg t]
  refine ⟨{
    frame := fun t => if t ≤ 0 then torusModel else if 1 ≤ t then scaledTorus 2 two_pos
      else scaledTorus _ (hpos t)
    coeff := fun _ _ => 0
    frame_left := fun t ht => if_pos ht
    frame_right := fun t ht => by rw [if_neg (by linarith), if_pos ht]
    smooth_frame := fun a b => ?_
    smooth_coeff := fun _ => contDiff_const
    coeff_support := fun _ _ => rfl
    coeff_bound := fun k => ⟨0, fun t => by simp [summable_zero]⟩ }⟩
  have h : (fun p : ℝ × Manifold.FlatTorus 3 => torusModel.transition
      (if p.1 ≤ 0 then torusModel else if 1 ≤ p.1 then scaledTorus 2 two_pos
        else scaledTorus _ (hpos p.1)) p.2 a b) =
      fun p => if a = b then 1 + Real.smoothTransition p.1 else 0 := funext fun p => by
    rcases le_or_gt p.1 0 with h0 | h0
    · rw [if_pos h0, transition_self, Matrix.one_apply,
        Real.smoothTransition.zero_of_nonpos h0, add_zero]
    rw [if_neg h0.not_ge]
    rcases le_or_gt 1 p.1 with h1 | h1
    · rw [if_pos h1, transition_scaledTorus, Real.smoothTransition.one_of_one_le h1]
      norm_num
    · rw [if_neg h1.not_ge, transition_scaledTorus]
  rw [h]
  by_cases hab : a = b
  · simp only [if_pos hab]
    exact (contDiff_const.add Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst
  · simp only [if_neg hab]
    exact contMDiff_const

/-! ### A frame that moves -/

/-- Frames sheared in time: the velocity is `Ṫ T⁻¹`, in this order and not transposed. -/
theorem frameVelocity_shear (t : ℝ) (x : Manifold.FlatTorus 3) :
    GaugeAnalysis.ClosedShear.shearHomotopy.frameVelocity t x = (deriv Real.smoothTransition t /
      (1 + Real.smoothTransition t)) •
        !![1, Real.smoothTransition t * (2 + Real.smoothTransition t), 0; 0, 0, 0; 0, 0, 0] :=
  GaugeAnalysis.ClosedShear.frameVelocity_shearHomotopy t x

/-- Where the volume form moves the constants are not killed: for some data on the torus the
linearised operator at the trivial connection sends the constant function `1` to something that is
not zero. -/
theorem exists_operatorAt_ne_zero_shear :
    ∃ (e' : OrientedFrame (Manifold.FlatTorus.orientation 3))
      (H : Homotopy constantFamily constantFamily.zero (loopFreeFamily e')
        (loopFreeFamily e').zero) (t : ℝ) (x : Manifold.FlatTorus 3),
      (H.operatorAt t 0 ((fun _ => 1), 0)).1 x ≠ 0 := by
  obtain ⟨e', H, t, x, -, -, h⟩ := GaugeAnalysis.ClosedShear.exists_moving_homotopy
  exact ⟨e', H, t, x, h⟩

/-- A flat connection stays a solution while only the metric moves, in the components of the
moving frames. -/
theorem isFlowLine_flat_rest {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
    {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
    (H : Homotopy P π P' π') (hH : ∀ t B, H.gradient t B = 0) {A : Form M} (hA : IsConnection A)
    (hF : starCurvature e A = 0) :
    H.IsFlowLine A (matForm (e.transition e') A) fun t => matForm (H.matrix t) A :=
  GaugeAnalysis.isFlowLine_matForm_of_flat H hH hA hF

/-- Non-trivially so: for the sheared frames of the torus a solution starts at a flat connection
and ends at components which, read in the first frame, would not be flat. -/
theorem exists_isFlowLine_flat_to_nonflat :
    ∃ (α β : Form (Manifold.FlatTorus 3)) (A : ℝ → Form (Manifold.FlatTorus 3)),
      GaugeAnalysis.ClosedShear.shearHomotopy.IsFlowLine α β A ∧
        starCurvature torusModel α = 0 ∧ starCurvature torusModel β ≠ 0 :=
  ⟨_, _, _, GaugeAnalysis.ClosedShear.isFlowLine_rest.1, GaugeAnalysis.ClosedShear.starCurvature_waveForm,
    GaugeAnalysis.ClosedShear.isFlowLine_rest.2⟩

/-- Constant fields carried along by the moving frame are in the kernel at the trivial connection:
a function grows with the determinant of the frame's matrix, which is the inverse volume, and a
1-form is moved by that matrix. -/
theorem timeDeriv_eq_operatorAt_constants (p : ℍ[ℝ]) (b : Fin 3 → ℍ[ℝ]) (t : ℝ) :
    timeDeriv (fun s => ((fun x => (GaugeAnalysis.ClosedShear.shearHomotopy.matrix s x).det • p),
        matForm (GaugeAnalysis.ClosedShear.shearHomotopy.matrix s) fun a _ => b a)) t =
      GaugeAnalysis.ClosedShear.shearHomotopy.operatorAt t (0 : Form (Manifold.FlatTorus 3))
        ((fun x => (GaugeAnalysis.ClosedShear.shearHomotopy.matrix t x).det • p),
          matForm (GaugeAnalysis.ClosedShear.shearHomotopy.matrix t) fun a _ => b a) := by
  simp only [GaugeAnalysis.ClosedShear.matrix_shearHomotopy, GaugeAnalysis.ClosedShear.det_shearMatrix]
  have h := GaugeAnalysis.ClosedShear.linearizedOperator_rest p b t
  simp only [Homotopy.linearizedOperator, sub_eq_zero] at h
  simpa only [GaugeAnalysis.ClosedShear.matrix_shearHomotopy] using h

open FarTopology.InstantonClosed GaugeAnalysis.TorusTrajectory in
/-- The gradient is carried between metrics by the cofactors at every time: some data from a
perturbation of the torus to the same in the sheared frame have, at a connection where the gradient
is `c` times the units `i, j, k` before the time `0`, at the step `s` the components `c i`,
`c ((1 + s) j - s² i)` and `c (1 + s) k`. -/
theorem exists_gradient_carried :
    ∃ (P : PerturbationFamily torusModel) (π : P.Element)
      (P' : PerturbationFamily GaugeAnalysis.ClosedShear.shearedFrame) (π' : P'.Element)
      (H : Homotopy P π P' π') (A : Form (Manifold.FlatTorus 3)) (c : ℝ), c ≠ 0 ∧
        IsConnection A ∧
        (∀ t < 0, ∀ a x, H.gradient t A a x = c • SingularInstanton.imUnit a) ∧
        ∀ t x, H.gradient t (matForm (H.matrix t) A) 0 x = c • SingularInstanton.imUnit 0 ∧
          H.gradient t (matForm (H.matrix t) A) 1 x =
            c • ((1 + Real.smoothTransition t) • SingularInstanton.imUnit 1 -
              Real.smoothTransition t ^ 2 • SingularInstanton.imUnit 0) ∧
          H.gradient t (matForm (H.matrix t) A) 2 x =
            c • (1 + Real.smoothTransition t) • SingularInstanton.imUnit 2 := by
  obtain ⟨P, π, hπ⟩ : ∃ (P : PerturbationFamily torusModel) (π : P.Element),
      IsAxisPerturbation P π :=
    have ⟨P₀, π₀, h₀⟩ := exists_isAxisPerturbation
    ⟨_, π₀, h₀⟩
  let H : Homotopy P π (movedFamily GaugeAnalysis.ClosedShear.shearedFrame P)
      (movedElement GaugeAnalysis.ClosedShear.shearedFrame π) :=
    { frame := GaugeAnalysis.ClosedShear.shearHomotopy.frame
      coeff := fun _ _ => 0
      frame_left := GaugeAnalysis.ClosedShear.shearHomotopy.frame_left
      frame_right := GaugeAnalysis.ClosedShear.shearHomotopy.frame_right
      smooth_frame := GaugeAnalysis.ClosedShear.shearHomotopy.smooth_frame
      smooth_coeff := fun _ => contDiff_const
      coeff_support := fun _ _ => rfl
      coeff_bound := fun k => ⟨0, fun t => by simp [summable_zero]⟩ }
  set A : Form (Manifold.FlatTorus 3) := diagForm (1 / 16)
  have hA : IsConnection A := isConnection_diagForm _
  have hgrad : ∀ a x, P.gradient π A a x =
      GaugeAnalysis.TorusTrajectory.slope (1 / 16) • SingularInstanton.imUnit a := fun a x => by
    rw [gradient_eq hπ hA]
    exact traceField_axisHolonomy_const hA a (SingularInstanton.re_imUnit a)
      (SingularInstanton.norm_imUnit a) (by norm_num) (fun _ => rfl) x
  refine ⟨P, π, _, _, H, A, GaugeAnalysis.TorusTrajectory.slope (1 / 16),
    by norm_num [GaugeAnalysis.TorusTrajectory.slope, rate], hA,
    fun t ht a x => by rw [gradient_of_neg H ht, hgrad], fun t x => ?_⟩
  have hback : ∀ u, matForm (fun y => (H.matrix u y)⁻¹) (matForm (H.matrix u) A) = A := fun u => by
    rw [matForm_matForm]
    simp only [Homotopy.matrix, Matrix.nonsing_inv_mul _ (isUnit_det_transition _ _ _), matForm_one]
  have hbase : H.baseGradient t A = P.gradient π A := by
    funext b y
    simp only [Homotopy.baseGradient]
    rw [gradient_movedElement _ π (isConnection_matForm torusModel _ hA),
      matForm_matForm (S := GaugeAnalysis.ClosedShear.shearedFrame.transition torusModel)]
    simp only [transition_mul, transition_self_fun, matForm_one,
      ← cofactorField_symm_eq torusModel GaugeAnalysis.ClosedShear.shearedFrame]
    rw [matForm_matForm]
    simp only [cofactorField_mul, matForm_one, H, zero_smul, tsum_zero, Pi.add_apply,
      Pi.smul_apply, add_zero]
    module
  have hm : H.matrix t x = GaugeAnalysis.ClosedShear.shearMatrix (Real.smoothTransition t) :=
    GaugeAnalysis.ClosedShear.matrix_shearHomotopy t x
  have hu : (H.matrix t x).det ≠ 0 := (isUnit_det_transition _ _ x).ne_zero
  simp only [Homotopy.gradient, hback, hbase]
  simp only [matForm, Fin.sum_univ_three]
  rw [hm] at hu ⊢
  simp only [det_smul_inv_transpose_apply hu, hgrad]
  refine ⟨?_, ?_, ?_⟩ <;> simp [GaugeAnalysis.ClosedShear.shearMatrix] <;> module

/-! ### Irreducible non-degenerate points -/

section NonEmpty

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- The constant line at an irreducible non-degenerate point solves the constant data with the
sign `+1`, whatever orientation the point has, and with no other sign. -/
theorem isSolutionSign_constantHomotopy_iff (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) (hnd : IsNondegenerate P π (d.rep a)) (σ : ℤ) :
    (constantHomotopy P π).IsSolutionSign d d a a (fun _ => d.rep a) σ ↔ σ = 1 :=
  GaugeAnalysis.isSolutionSign_constantData_eq_one_iff (fun _ => rfl) (fun _ => rfl) d a hnd σ

/-- So constant data send a non-degenerate generator to itself, not to its negative. -/
theorem continuationMap_constantHomotopy_single (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) (hnd : IsNondegenerate P π (d.rep a)) :
    (constantHomotopy P π).continuationMap d d (Finsupp.single a 1) = Finsupp.single a 1 :=
  GaugeAnalysis.continuationMap_constantData_single (fun _ => rfl) (fun _ => rfl) d a hnd

end NonEmpty

/-! ### Ends of solutions and their representatives -/

section Ends

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} (H : Homotopy P π P' π') {d : OrientationData P π} {d' : OrientationData P' π'}

/-- A solution starts at a critical point of the first choice and ends at one of the second. -/
theorem mem_criticalSet_of_isFlowLine {α β : Form M} {A : ℝ → Form M} (hα : IsConnection α)
    (hβ : IsConnection β) (h : H.IsFlowLine α β A) :
    α ∈ criticalSet P π ∧ β ∈ criticalSet P' π' :=
  GaugeAnalysis.mem_criticalSet_of_isFlowLine H hα hβ h

/-- So regularity of any data is surjectivity along all solutions between connections. -/
theorem isRegular_iff_forall_isFlowLine :
    H.IsRegular ↔ ∀ α β : Form M, IsConnection α → IsConnection β → ∀ A, H.IsFlowLine α β A →
      ∀ w ∈ sections e, ∃ u ∈ sections e, ∀ t, (H.linearizedOperator A u t).2 = (w t).2 :=
  ⟨fun h α β hα hβ A hA => by
    have hc := mem_criticalSet_of_isFlowLine H hα hβ hA
    exact h α hc.1 β hc.2 A hA, fun h α hα β hβ A hA => h α β hα.1 hβ.1 A hA⟩

/-- Only the classes of the ends matter, with their orientations: other representatives of the
target, with the framings carried along, give the same map. -/
theorem continuationMap_regauged {d'' : OrientationData P' π'}
    {k : IrreducibleCriticalClass P' π' → M → ℍ[ℝ]} (hk : ∀ b, k b ∈ gaugeGroup M)
    (hrep : ∀ b, d''.rep b = gaugeTransform e' (k b) (d'.rep b))
    (hframing : ∀ b, d''.framing b =
      (d'.framing b).transport (gaugeConj (k b)) (gaugeConj (k b)⁻¹)) :
    H.continuationMap d d'' = H.continuationMap d d' := by
  have hmul : ∀ b, ∀ g ∈ gaugeGroup M, gaugeTransform e' g (d''.rep b) =
      gaugeTransform e' (k b * g) (d'.rep b) := fun b g hg => by
    rw [hrep]
    exact (gaugeTransform_mul e' (hk b) hg _).symm
  have hback : ∀ b (g : M → ℍ[ℝ]), k b * ((k b)⁻¹ * g) = g := fun b g => funext fun x =>
    mul_inv_cancel_left₀ (fun h0 => by simpa [h0] using (hk b).2 x) (g x)
  have hiff : ∀ a b A g, (A, k b * g) ∈ H.indexZeroSolutions d d' a b ↔
      (A, g) ∈ H.indexZeroSolutions d d'' a b := fun a b A g => by
    have hg : k b * g ∈ gaugeGroup M ↔ g ∈ gaugeGroup M := ⟨fun h => by
      have h' := mul_mem_gaugeGroup (GaugeAnalysis.Closed.inv_mem_gaugeGroup (hk b)) h
      rwa [show (fun x => (k b)⁻¹ x * (k b * g) x) = g from funext fun x =>
        inv_mul_cancel_left₀ (fun h0 => by simpa [h0] using (hk b).2 x) (g x)] at h',
      fun h => mul_mem_gaugeGroup (hk b) h⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨hg.1 h1, (hmul b g (hg.1 h1)).symm ▸ h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨hg.2 h1, (hmul b g h1) ▸ h2, h3⟩
  refine congrArg matrixMap (funext fun a => funext fun b => ?_)
  have hS : Prod.fst '' H.indexZeroSolutions d d'' a b =
      Prod.fst '' H.indexZeroSolutions d d' a b := Set.ext fun A =>
    ⟨fun ⟨⟨_, g⟩, h, rfl⟩ => ⟨_, (hiff a b _ g).2 h, rfl⟩, fun ⟨⟨_, g⟩, h, rfl⟩ =>
      ⟨_, (hiff a b _ ((k b)⁻¹ * g)).1 ((hback b g).symm ▸ h), rfl⟩⟩
  have hR : H.IsSolutionSign d d'' a b = H.IsSolutionSign d d' a b := by
    funext A σ
    refine propext ⟨fun ⟨g, hg, bA, c, h⟩ => ⟨k b * g, (hiff a b A g).2 hg, bA, c, ?_⟩,
      fun ⟨g, hg, bA, c, h⟩ => ⟨(k b)⁻¹ * g, (hiff a b A _).1 ((hback b g).symm ▸ hg), bA, c, ?_⟩⟩
    · rwa [hframing, GaugeAnalysis.Closed.transport_gaugeConj_comp] at h
    · rwa [hframing, GaugeAnalysis.Closed.transport_gaugeConj_comp, hback]
  rw [hS, hR]

end Ends

/-- Constant data on the Poincaré sphere are regular, and it has irreducible critical points. -/
theorem exists_isRegular_constantHomotopy_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral)),
      (∃ A ∈ criticalSet (loopFreeFamily e) (loopFreeFamily e).zero, IsIrreducible e A) ∧
        (constantHomotopy (loopFreeFamily e) (loopFreeFamily e).zero).IsRegular := by
  obtain ⟨e, he⟩ := FurtherNotions.InstantonFloer.exists_isAdmissible_poincare
  obtain ⟨hadm, A, hA, hirr⟩ := he (loopFreeFamily e).zero
  exact ⟨e, ⟨A, hA, hirr⟩, isRegular_constantHomotopy_iff.2 hadm.2.2⟩

/-- A generator goes to itself also if its two representatives differ: on the Poincaré sphere some
data at rest do so for orientation data on another representative of a class. -/
theorem exists_continuationMap_moved_end_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral))
      (d d' : OrientationData (loopFreeFamily e) (loopFreeFamily e).zero)
      (a : IrreducibleCriticalClass (loopFreeFamily e) (loopFreeFamily e).zero),
      d'.rep a ≠ d.rep a ∧
        (constantHomotopy (loopFreeFamily e) (loopFreeFamily e).zero).continuationMap d d'
          (Finsupp.single a 1) = Finsupp.single a 1 := by
  obtain ⟨-, e, he⟩ := GaugeAnalysis.exists_binaryIcosahedral_example
  obtain ⟨-, hnd, ⟨a⟩⟩ := he (loopFreeFamily e).zero
  obtain ⟨d⟩ := FarTopology.InstantonClosed.Cylinder.nonempty_orientationData_of_nondegenerate
    fun A hA _ => hnd A hA
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  let p : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  have hp : (fun _ => p) ∈ gaugeGroup (Manifold3.SphereQuotient Quaternion.binaryIcosahedral) :=
    ⟨contMDiff_const, fun _ => by
      have h : ‖p‖ * ‖p‖ = 1 := by
        rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        norm_num [p]
      nlinarith [norm_nonneg p]⟩
  obtain ⟨d', hrg⟩ := GaugeAnalysis.Closed.exists_isRegauged d (fun _ _ => p) fun _ => hp
  obtain ⟨x₀⟩ := (inferInstance :
    ConnectedSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)).toNonempty
  refine ⟨e, d, d', a, fun h => ?_, ?_⟩
  · have hfix : gaugeTransform e (fun _ => p) B.1 = B.1 := by
      rw [show B.1 = d.rep a from hB, ← hrg.rep, h]
    rcases B.2.2 _ hp hfix with h1 | h1 <;>
      simpa [p] using congrArg QuaternionAlgebra.imI (congrFun h1 x₀)
  · rw [continuationMap_regauged _ (fun _ => hp) hrg.rep hrg.framing]
    exact continuationMap_constantHomotopy_single d a
      (hnd _ ((show B.1 = d.rep a from hB) ▸ B.2.1))

/-- **A continuation map that is not zero on a non-empty manifold**: on the Poincaré sphere some
generator is its own image. -/
theorem exists_continuationMap_ne_zero_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral))
      (π : (loopFreeFamily e).Element) (d : OrientationData (loopFreeFamily e) π)
      (a : IrreducibleCriticalClass (loopFreeFamily e) π)
      (H : Homotopy (loopFreeFamily e) π (loopFreeFamily e) π),
      H.IsSolutionSign d d a a (fun _ => d.rep a) 1 ∧
        H.continuationMap d d (Finsupp.single a 1) = Finsupp.single a 1 ∧
          H.continuationMap d d ≠ 0 := by
  obtain ⟨e, π, d, a, H, hσ, hval⟩ := GaugeAnalysis.exists_continuationMap_single_binaryIcosahedral
  exact ⟨e, π, d, a, H, (hσ 1).2 rfl, hval, fun h => by simp [h, eq_comm] at hval⟩

/-- Only the class of the end matters: on the Poincaré sphere some class has representatives in
two orientation data which differ by a gauge transformation, and with that transformation the
line at rest at the first is a solution of index zero from the one data to the other. -/
theorem exists_indexZero_gauged_end_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral))
      (d d' : OrientationData (loopFreeFamily e) (loopFreeFamily e).zero)
      (a : IrreducibleCriticalClass (loopFreeFamily e) (loopFreeFamily e).zero)
      (g : Manifold3.SphereQuotient Quaternion.binaryIcosahedral → ℍ[ℝ]),
      d'.rep a ≠ d.rep a ∧ ((fun _ => d.rep a), g) ∈
        (constantHomotopy (loopFreeFamily e) (loopFreeFamily e).zero).indexZeroSolutions d d' a a := by
  obtain ⟨-, e, he⟩ := GaugeAnalysis.exists_binaryIcosahedral_example
  obtain ⟨-, hnd, ⟨a⟩⟩ := he (loopFreeFamily e).zero
  obtain ⟨d⟩ := FarTopology.InstantonClosed.Cylinder.nonempty_orientationData_of_nondegenerate fun A hA _ => hnd A hA
  obtain ⟨d', g, hg, hga, hne⟩ :=
    GaugeAnalysis.exists_orientationData_moved (fun A hA _ => hnd A hA) d a
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hcrit : d.rep a ∈ criticalSet (loopFreeFamily e) (loopFreeFamily e).zero :=
    (show B.1 = d.rep a from hB) ▸ B.2.1
  refine ⟨e, d, d', a, g, hne, hg, hga ▸ isFlowLine_constantHomotopy_const hcrit,
    fun u hu h0 => FarTopology.InstantonClosed.eq_zero_of_linearizedOperator_const
      (P := loopFreeFamily e) (π := (loopFreeFamily e).zero) hcrit.1 hu ?_⟩
  rwa [← linearizedOperator_constantHomotopy]

/-- The count carries signs that depend on both orientations: on the Poincaré sphere some
orientation data differing at one generator send it, under the map of data at rest, to minus
itself. -/
theorem exists_continuationMap_opposite_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral))
      (d d' : OrientationData (loopFreeFamily e) (loopFreeFamily e).zero)
      (a : IrreducibleCriticalClass (loopFreeFamily e) (loopFreeFamily e).zero),
      d.rep a = d'.rep a ∧
        (constantHomotopy (loopFreeFamily e) (loopFreeFamily e).zero).continuationMap d d'
          (Finsupp.single a 1) = Finsupp.single a (-1) := by
  obtain ⟨-, e, he⟩ := GaugeAnalysis.exists_binaryIcosahedral_example
  obtain ⟨-, hnd, ⟨a⟩⟩ := he (loopFreeFamily e).zero
  obtain ⟨d⟩ := FarTopology.InstantonClosed.Cylinder.nonempty_orientationData_of_nondegenerate fun A hA _ => hnd A hA
  obtain ⟨d₁, d₂, i, h₁, h₂, hfr⟩ := GaugeAnalysis.exists_orientationData_opposite d a
  obtain ⟨B, hB, -⟩ := (d₁.representative a).2
  refine ⟨e, d₂, d₁, a, by simp [OrientationData.rep, h₁, h₂], ?_⟩
  rw [(GaugeAnalysis.continuationMap_constantData_single_opposite (fun _ => rfl) (fun _ => rfl)
    (h₂.trans h₁.symm) hfr (hnd _ ((show B.1 = d₁.rep a from hB) ▸ B.2.1))).2]
  exact (Finsupp.single_neg a 1).symm

/-! ### The empty manifold -/

section Empty

variable {π π' : emptyFamily.Element} (H : Homotopy emptyFamily π emptyFamily π')

/-- Non-example: no data on the empty manifold keep the first extra coefficient `1` at all times. -/
theorem not_exists_homotopy_const_coeff_empty :
    ¬ ∃ H : Homotopy emptyFamily emptyFamily.zero emptyFamily emptyFamily.zero,
      H.coeff = fun _ i => if i = 0 then 1 else 0 :=
  not_exists_homotopy_const_coeff _ fun h => absurd (congrFun h 0) (by simp)

/-- Non-example: nor a bump of size one in every weighted coefficient. -/
theorem not_exists_homotopy_infinite_norm_empty :
    ¬ ∃ H : Homotopy emptyFamily emptyFamily.zero emptyFamily emptyFamily.zero,
      H.coeff = fun t i => unitBump t / emptyFamily.weight i :=
  not_exists_homotopy_infinite_norm

/-- Non-example: nor a first extra coefficient that jumps. -/
theorem not_exists_homotopy_jump_empty :
    ¬ ∃ H : Homotopy emptyFamily emptyFamily.zero emptyFamily emptyFamily.zero,
      H.coeff = fun t i => if i = 0 ∧ t ∈ Icc (0 : ℝ) 1 then 1 else 0 :=
  not_exists_homotopy_jump

/-- Example: all data of the empty manifold are regular. -/
theorem isRegular_empty : H.IsRegular :=
  fun _ _ _ _ _ _ w hw => ⟨w, hw, fun _ => form_eq _ _⟩

/-- Borders without unknowns and equations between the one-point spaces of paths are equal. -/
theorem border_eq_of_level_zero (b b' : Border (PairPath EmptyThreeManifold)
    (PairPath EmptyThreeManifold)) (hm : b.m = 0) (hn : b.n = 0) (hm' : b'.m = 0)
    (hn' : b'.n = 0) : b = b' := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨m', n', ψ', Q', N'⟩ := b'
  cases hm; cases hn; cases hm'; cases hn'
  rw [Subsingleton.elim ψ ψ', Subsingleton.elim Q Q', Subsingleton.elim N N']

/-- On the empty manifold every path with a gauge transformation is a solution of index zero. -/
theorem indexZeroSolutions_empty (a : IrreducibleCriticalClass emptyFamily π)
    (b : IrreducibleCriticalClass emptyFamily π') (A : ℝ → Form EmptyThreeManifold)
    (g : EmptyThreeManifold → ℍ[ℝ]) :
    (A, g) ∈ H.indexZeroSolutions (emptyOrientationData π) (emptyOrientationData π') a b :=
  ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
    ⟨fun _ _ => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun _ p => isEmptyElim p.2,
      fun _ _ x => isEmptyElim x, ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ x => isEmptyElim x⟩⟩,
      ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ x => isEmptyElim x⟩⟩⟩,
    fun _ _ _ => pairPath_eq _ _⟩

/-- The border without unknowns and equations. -/
def levelZero : Border (PairPath EmptyThreeManifold) (PairPath EmptyThreeManifold) :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- It is a framing of every operator on the empty manifold. -/
theorem isFraming_levelZero (D : PairPath EmptyThreeManifold → PairPath EmptyThreeManifold) :
    levelZero.IsFraming D (orientationSections emptyModel) (orientationSections emptyModel)
      (evalForms EmptyThreeManifold) :=
  ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
    fun _ _ _ => funext fun i => i.elim0, fun f hf _ =>
      ⟨(f, fun i => i.elim0), ⟨hf, Prod.ext (pairPath_eq _ _) (funext fun i => i.elim0)⟩,
        fun _ _ => Prod.ext (pairPath_eq _ _) (funext fun i => i.elim0)⟩⟩

/-- Moving a border on the empty manifold does not change it. -/
theorem transport_empty (b : Border (PairPath EmptyThreeManifold) (PairPath EmptyThreeManifold))
    (f f' : PairPath EmptyThreeManifold → PairPath EmptyThreeManifold) :
    b.transport f f' = b := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  have h1 : (fun j => f (ψ j)) = ψ := funext fun j => pairPath_eq _ _
  have h2 : (fun u => Q (f' u)) = Q := funext fun u => congrArg Q (pairPath_eq _ _)
  simp only [Border.transport, h1, h2]
  rfl

/-- Nothing is added by the border without unknowns and equations. -/
theorem append_levelZero
    (b : Border (PairPath EmptyThreeManifold) (PairPath EmptyThreeManifold)) :
    b.append levelZero = b := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  refine congrArg (fun z => (⟨m, n, z⟩ :
    Border (PairPath EmptyThreeManifold) (PairPath EmptyThreeManifold))) ?_
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun u => funext fun i => ?_) ?_)
  · exact pairPath_eq _ _
  · exact Fin.append_left (Q u) Fin.elim0 i
  · ext i j
    show Fin.addCases (motive := fun _ => ℝ) (fun i₁ => Fin.addCases (N i₁) 0 j)
      (fun i₂ => Fin.addCases 0 ((0 : Matrix (Fin 0) (Fin 0) ℝ) i₂) j) i = N i j
    have hi : i = Fin.castAdd 0 i := rfl
    have hj : j = Fin.castAdd 0 j := rfl
    rw [hi, Fin.addCases_left, hj, Fin.addCases_left]
    rfl

/-- A complex framing of an operator on the empty manifold is carried to the border without
unknowns with the sign `1`: it gives the complex orientation. -/
theorem transportSign_ofComplex
    (D : ℝ → PairPath EmptyThreeManifold → PairPath EmptyThreeManifold)
    {J JT : PairPath EmptyThreeManifold → PairPath EmptyThreeManifold}
    {c : Border (PairPath EmptyThreeManifold) (PairPath EmptyThreeManifold)}
    {E : PairPath EmptyThreeManifold → PairPath EmptyThreeManifold}
    (hc : c.IsComplexFraming E J JT (orientationSections emptyModel)
        (orientationSections emptyModel)
      (evalForms EmptyThreeManifold)) :
    TransportSign D (orientationSections emptyModel)
        (orientationSections emptyModel) (evalForms EmptyThreeManifold)
      levelZero c 1 := by
  obtain ⟨k, l, ψ, Q, N, rfl, hQ, hfc⟩ := hc
  obtain rfl : E = D 1 := funext fun u => pairPath_eq _ _
  have hu : orientationSections emptyModel =
        ((⊤ : Submodule ℝ (PairPath EmptyThreeManifold)) : Set _) :=
    eq_univ_of_forall fun u =>
      pairPath_eq 0 u ▸ sections_subset_orientationSections zero_mem_sections
  have hfr : ∀ t, levelZero.IsFraming (D t) (orientationSections emptyModel)
      (orientationSections emptyModel)
      (evalForms EmptyThreeManifold) := fun t => isFraming_levelZero (D t)
  rw [hu] at hfr hfc hQ ⊢
  have hlin : ∀ t, IsLinearMap ℝ fun u : (⊤ : Submodule ℝ (PairPath EmptyThreeManifold)) =>
      D t u := fun t => ⟨fun _ _ => pairPath_eq _ _, fun _ _ => pairPath_eq _ _⟩
  have hone : SingularInstanton.relSign (D 1)
      ((⊤ : Submodule ℝ (PairPath EmptyThreeManifold)) : Set _)
      ((⊤ : Submodule ℝ (PairPath EmptyThreeManifold)) : Set _) (evalForms EmptyThreeManifold)
      levelZero (Border.ofComplex JT k l ψ Q N) = 1 := by
    rw [SingularInstanton.relSign_comm (hlin 1)]
    exact SingularInstanton.relSign_ofComplex_of_bijOn (hlin 1) (fun _ _ => Submodule.mem_top)
      (fun _ _ => pairPath_eq _ _)
      ⟨fun _ _ => Submodule.mem_top, fun _ _ _ _ _ => pairPath_eq _ _,
        fun v _ => ⟨0, Submodule.zero_mem _, pairPath_eq _ _⟩⟩ hQ hfc (hfr 1) ⟨rfl, rfl⟩
  refine ⟨fun t _ => SingularInstanton.IsLinearOn.of_isLinearMap (hlin t), 0, ![0, 1],
    fun _ => levelZero, rfl, rfl, Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
    fun _ t _ => hfr t, fun _ f _ y => ⟨continuousOn_pi.2 fun i => i.elim0, fun q _ => ?_⟩, ?_⟩
  · exact continuousOn_const.congr fun t _ => congrArg q (pairPath_eq _ 0)
  · rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      SingularInstanton.relSign_self (hfr 0) (Submodule.zero_mem _) (Submodule.zero_mem _)
        (pairPath_eq _ _), one_mul]
    exact hone

/-- The constant path has the sign `1` and no other. -/
theorem isSolutionSign_empty_iff (a : IrreducibleCriticalClass emptyFamily π)
    (b : IrreducibleCriticalClass emptyFamily π') (A : ℝ → Form EmptyThreeManifold) (σ : ℤ) :
    H.IsSolutionSign (emptyOrientationData π) (emptyOrientationData π') a b A σ ↔ σ = 1 := by
  have key : ∀ (bA c : Border (PairPath EmptyThreeManifold) (PairPath EmptyThreeManifold)),
      bA.m = 0 → bA.n = 0 → ∀ (g : EmptyThreeManifold → ℍ[ℝ]) (T : ℝ),
      (bA.transport (shift T) (shift (-T))).append
          (((emptyOrientationData π).framing a).transport (shift (-T)) (shift T)) = levelZero ∧
        (c.transport (shift (-T)) (shift T)).append
          ((((emptyOrientationData π').framing b).transport (gaugeConj g)
            (gaugeConj g⁻¹)).transport (shift T) (shift (-T))) = c := fun bA c hm hn g T => by
    simp only [transport_empty]
    exact ⟨(append_levelZero bA).trans (border_eq_of_level_zero bA levelZero hm hn rfl rfl),
      append_levelZero c⟩
  constructor
  · rintro ⟨g, -, bA, c, hm, hn, -, hc, T₀, hT⟩
    have h := hT T₀ le_rfl
    rw [(key bA c hm hn g T₀).1, (key bA c hm hn g T₀).2] at h
    exact h.eq_sign (transportSign_ofComplex _ hc)
  · rintro rfl
    have hc : Border.IsComplexFraming
        (Border.ofComplex (fun u t => pairI (u t)) 0 0 Fin.elim0 (fun _ => Fin.elim0) 0)
        (pathOperator (fun t => H.operatorAt t (A t)) fun _ => 1) (fun u t => pairI (u t))
        (fun u t => pairI (u t)) (orientationSections emptyModel) (orientationSections emptyModel)
        (evalForms EmptyThreeManifold) := by
      refine ⟨0, 0, _, _, _, rfl, fun _ _ i => i.elim0, ?_⟩
      rw [border_eq_of_level_zero (Border.ofComplex _ 0 0 _ _ _) levelZero rfl rfl rfl rfl]
      exact isFraming_levelZero _
    refine ⟨fun _ => 1, ?_, levelZero, _, rfl, rfl, isFraming_levelZero _, hc, 0, fun T _ => ?_⟩
    · exact indexZeroSolutions_empty H a b A (fun _ => 1)
    · rw [(key levelZero levelZero rfl rfl (fun _ => 1) T).1,
        (key levelZero (Border.ofComplex (fun u t => pairI (u t)) 0 0 Fin.elim0
          (fun _ => Fin.elim0) 0) rfl rfl (fun _ => 1) T).2]
      exact transportSign_ofComplex _ hc

/-- On the empty manifold every continuation map carries the generator to the generator, with the
sign `1`. -/
theorem continuationMap_empty (a : IrreducibleCriticalClass emptyFamily π) :
    H.continuationMap (emptyOrientationData π) (emptyOrientationData π') (Finsupp.single a 1) =
      Finsupp.single (emptyClass π') 1 := by
  classical
  let : Unique (IrreducibleCriticalClass emptyFamily π') :=
    ⟨⟨emptyClass π'⟩, fun b => (existsUnique_emptyClass π').unique trivial trivial⟩
  have hS : ∀ b, Prod.fst '' H.indexZeroSolutions (emptyOrientationData π)
      (emptyOrientationData π') a b = {fun _ => 0} := fun b =>
    Set.eq_singleton_iff_unique_mem.2
      ⟨⟨(fun _ => 0, fun _ => 1), indexZeroSolutions_empty H a b _ _, rfl⟩,
        fun A _ => funext fun t => form_eq _ _⟩
  have hu : ∀ b, ∃! σ, H.IsSolutionSign (emptyOrientationData π) (emptyOrientationData π') a b
      (fun _ => 0) σ := fun b =>
    ⟨1, (isSolutionSign_empty_iff H a b _ 1).2 rfl,
      fun σ hσ => (isSolutionSign_empty_iff H a b _ σ).1 hσ⟩
  have hn : ∀ b, signedSum (Prod.fst '' H.indexZeroSolutions (emptyOrientationData π)
      (emptyOrientationData π') a b) (H.IsSolutionSign (emptyOrientationData π)
        (emptyOrientationData π') a b) = 1 := fun b => by
    rw [hS, signedSum, finsum_mem_singleton, dif_pos (hu b)]
    exact (isSolutionSign_empty_iff H a b _ _).1 (hu b).choose_spec.1
  simp only [Homotopy.continuationMap, matrixMap, Finsupp.linearCombination_single, one_smul, hn,
    finsum_unique]
  rfl

/-- The constant data give the identity. -/
theorem continuationMap_constantHomotopy_empty :
    (constantHomotopy emptyFamily emptyFamily.zero).continuationMap
      (emptyOrientationData emptyFamily.zero) (emptyOrientationData emptyFamily.zero) =
        LinearMap.id := by
  let π : emptyFamily.Element := emptyFamily.zero
  refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, continuationMap_empty, LinearMap.id_apply]
  rw [(existsUnique_emptyClass π).unique (y₁ := a) (y₂ := emptyClass π) trivial trivial]

/-- Every continuation map of the empty manifold is a graded quasi-isomorphism. -/
theorem isGradedQuasiIso_continuationMap_empty :
    IsGradedQuasiIso (emptyOrientationData π) (emptyOrientationData π')
      (H.continuationMap (emptyOrientationData π) (emptyOrientationData π')) := by
  set φ := H.continuationMap (emptyOrientationData π) (emptyOrientationData π')
  have hφ : ∀ a n, φ (Finsupp.single a n) = Finsupp.single (emptyClass π') n := fun a n => by
    rw [← Finsupp.smul_single_one, map_smul, continuationMap_empty, Finsupp.smul_single_one]
  let : Unique (IrreducibleCriticalClass emptyFamily π) :=
    ⟨⟨emptyClass π⟩, fun b => (existsUnique_emptyClass π).unique trivial trivial⟩
  let : Unique (IrreducibleCriticalClass emptyFamily π') :=
    ⟨⟨emptyClass π'⟩, fun b => (existsUnique_emptyClass π').unique trivial trivial⟩
  have hx : ∀ x, φ x = Finsupp.single (emptyClass π') (x (emptyClass π)) := fun x => by
    conv_lhs => rw [Finsupp.unique_single x]
    exact hφ _ _
  refine ⟨by rw [differential_empty, differential_empty, LinearMap.comp_zero, LinearMap.zero_comp],
    fun j => ⟨?_, fun y hy _ => ?_, fun x _ _ h => ?_⟩⟩
  · rintro _ ⟨x, hxj, rfl⟩
    rcases (mem_degreePart_empty π j x).1 hxj with h | h
    · exact (mem_degreePart_empty π' j _).2 (Or.inl h)
    · rw [h, map_zero]; exact Submodule.zero_mem _
  · refine ⟨Finsupp.single (emptyClass π) (y (emptyClass π')), ?_, by simp [differential_empty],
      ?_⟩
    · rcases (mem_degreePart_empty π' j y).1 hy with h | h
      · exact (mem_degreePart_empty π j _).2 (Or.inl h)
      · simp [h]
    · have hy' : Finsupp.single (emptyClass π') (y (emptyClass π')) = y :=
        (Finsupp.unique_single y).symm
      rw [hφ, hy', sub_self]
      exact Submodule.zero_mem _
  · rw [differential_empty, Submodule.map_zero, Submodule.mem_bot, hx, Finsupp.single_eq_zero] at h
    rw [Finsupp.unique_single x]
    simp [show x default = 0 from h]

/-- Non-example: the zero map of the empty manifold is no quasi-isomorphism, as its homology in
degree zero is not zero. -/
theorem not_isGradedQuasiIso_zero_empty :
    ¬ IsGradedQuasiIso (emptyOrientationData emptyFamily.zero)
      (emptyOrientationData emptyFamily.zero) 0 := fun h => by
  let π : emptyFamily.Element := emptyFamily.zero
  obtain ⟨x, -, -, hx⟩ := (h.2 0).2.1 (Finsupp.single (emptyClass π) 1)
    ((mem_degreePart_empty π 0 _).2 (Or.inl rfl)) (by simp [differential_empty])
  rw [differential_empty, Submodule.map_zero, Submodule.mem_bot] at hx
  simp at hx

end Empty

end

end InstantonFloer.Closed

namespace Supplements.ClosedContinuation

open InstantonFloer.Closed
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The map `φ` is a chain map that keeps degrees, and `ψ` undoes it up to a chain homotopy, which
raises the degree by one. -/
def UndoneBy (d : OrientationData P π) (d' : OrientationData P' π')
    (φ : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P' π' →₀ ℤ))
    (ψ : (IrreducibleCriticalClass P' π' →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ)) : Prop :=
  φ ∘ₗ differential d = differential d' ∘ₗ φ ∧ (∀ j, (degreePart d j).map φ ≤ degreePart d' j) ∧
    ∃ k : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ),
      (∀ j, (degreePart d j).map k ≤ degreePart d (j + 1)) ∧
        ψ ∘ₗ φ - LinearMap.id = differential d ∘ₗ k + k ∘ₗ differential d

/-- Two maps that undo each other up to chain homotopies are graded quasi-isomorphisms. -/
theorem isGradedQuasiIso_of_undoneBy {d : OrientationData P π} {d' : OrientationData P' π'}
    {φ : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P' π' →₀ ℤ)}
    {ψ : (IrreducibleCriticalClass P' π' →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ)}
    (h : UndoneBy d d' φ ψ) (h' : UndoneBy d' d ψ φ) : IsGradedQuasiIso d d' φ := by
  obtain ⟨hφ, hφdeg, k, hk, hleft⟩ := h
  obtain ⟨hψ, hψdeg, k', hk', hright⟩ := h'
  exact isGradedQuasiIso_of_homotopies hφ hψ hφdeg hψdeg hk hk' hleft hright

end Supplements.ClosedContinuation
