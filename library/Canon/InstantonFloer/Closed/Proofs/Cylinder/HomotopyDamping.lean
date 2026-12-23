/-
Dampings of the gauge row of interpolating data.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyOperator
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityOperator

/-!
# Damping the gauge row

A damping `d` subtracts its multiple of the projection to the functions from the term of the moving
equation.  The window damping, `2 r` before the time `-2` and `-2 r` after the time `2`, moves
monotonically and is zero at the times in `[-1, 1]`, so for `0 ≤ r` it grows at most at the rate of
itself times the trace of the velocity of the frames, which is zero outside `[0, 1]`.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.windowDamping r`: the damping.
* `FarTopology.InstantonClosed.Cylinder.dampedTerm H d t hA`: the term with the damping `d`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.deriv_windowDamping_le`: the rate of the window damping.
* `FarTopology.InstantonClosed.Cylinder.hasDerivAt_movingField_damped`: the damped equation.
-/

open Set Module Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- The damping: `2 r` before `-2`, zero on `[-1, 1]` and `-2 r` after `2`. -/
def windowDamping (r t : ℝ) : ℝ :=
  -2 * r * (Real.smoothTransition (t - 1) - Real.smoothTransition (-t - 1))

/-- It is zero on the window. -/
theorem windowDamping_eq_zero (r : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    windowDamping r t = 0 := by
  rw [windowDamping, Real.smoothTransition.zero_of_nonpos (by linarith [ht.2]),
    Real.smoothTransition.zero_of_nonpos (by linarith [ht.1]), sub_zero, mul_zero]

/-- Its early value. -/
theorem windowDamping_of_le (r : ℝ) {t : ℝ} (ht : t ≤ -2) : windowDamping r t = 2 * r := by
  rw [windowDamping, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Its late value. -/
theorem windowDamping_of_ge (r : ℝ) {t : ℝ} (ht : 2 ≤ t) : windowDamping r t = -2 * r := by
  rw [windowDamping, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- It is bounded by `2 |r|`. -/
theorem abs_windowDamping_le (r t : ℝ) : |windowDamping r t| ≤ 2 * |r| := by
  rw [windowDamping, abs_mul, abs_mul, abs_neg, abs_two]
  refine mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [Real.smoothTransition.nonneg (t - 1), Real.smoothTransition.nonneg (-t - 1),
      Real.smoothTransition.le_one (t - 1), Real.smoothTransition.le_one (-t - 1)]

/-- It is smooth. -/
theorem contDiff_windowDamping (r : ℝ) : ContDiff ℝ ∞ (windowDamping r) :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)))

/-- It is bounded smooth. -/
theorem isBddSmooth_windowDamping (r : ℝ) (j : ℕ) : IsBddSmooth j (windowDamping r) := by
  have h1 : IsBddSmooth j Real.smoothTransition :=
    isBddSmooth_of_eventually_const (p := 0) (q := 1) Real.smoothTransition.contDiff
      (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
      (fun t ht => Real.smoothTransition.one_of_one_le ht.le) j
  have h2 : IsBddSmooth j fun t => Real.smoothTransition (-t) :=
    isBddSmooth_of_eventually_const (p := 1) (q := 0)
      (Real.smoothTransition.contDiff.comp contDiff_neg)
      (fun t ht => Real.smoothTransition.one_of_one_le (by linarith))
      (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)) j
  have h := ((h1.comp_sub_const 1).sub (h2.comp_sub_const (-1))).map
    ((-2 * r) • ContinuousLinearMap.id ℝ ℝ)
  convert h using 1
  funext t
  simp only [windowDamping, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring_nf

/-- It has a continuous derivative, which is not positive for `0 ≤ r`. -/
theorem exists_deriv_windowDamping {r : ℝ} (hr : 0 ≤ r) : ∃ d' : ℝ → ℝ, Continuous d' ∧
    ∀ t, HasDerivAt (windowDamping r) (d' t) t ∧ d' t ≤ 0 := by
  refine ⟨deriv (windowDamping r), (contDiff_windowDamping r).continuous_deriv (by simp),
    fun t => ⟨((contDiff_windowDamping r).differentiable (by simp) t).hasDerivAt, ?_⟩⟩
  refine Antitone.deriv_nonpos (fun a b hab => ?_)
  simp only [windowDamping, neg_mul, neg_le_neg_iff]
  gcongr <;> exact Real.smoothTransition.monotone (by linarith)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- The projection to the functions commutes with the change of frame. -/
theorem functionEnd_frameFields (f : OrientedFrame o) (u : PairFields f) :
    functionEnd (frameFields e f u) = frameFields e f (functionEnd u) := by
  refine FrameFields.ext' (funext fun x => ?_)
  show rootDensity e f x • u x - formValue (rootDensity e f x • u x) =
    rootDensity e f x • (u x - formValue (u x))
  rw [map_smul, smul_sub]

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- **The term with the damping.** -/
def dampedTerm (d : ℝ → ℝ) (t : ℝ) {A : Form M} (hA : IsConnection A) : End ℝ (PairFields e) :=
  homotopyTerm H t hA - d t • (functionEnd : End ℝ (PairFields e))

omit [CompactSpace M] in
/-- The frames rest outside the times in `[0, 1]`, so the trace of their velocity is zero there. -/
theorem trace_pathVelocity_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) (x : M) :
    (pathVelocity e H.frame t x).trace = 0 := by
  obtain ⟨t₀, hev⟩ : ∃ t₀, ∀ᶠ s in 𝓝 t, H.frame s = H.frame t₀ := by
    rcases lt_or_ge t 0 with h | h
    · exact ⟨0, (eventually_lt_nhds h).mono fun s hs => by
        rw [H.frame_left s hs.le, H.frame_left 0 le_rfl]⟩
    · exact ⟨1, (eventually_gt_nhds (lt_of_not_ge fun h' => ht ⟨h, h'⟩)).mono fun s hs => by
        rw [H.frame_right s hs.le, H.frame_right 1 le_rfl]⟩
  have h0 : Matrix.of (fun a b => deriv (fun s => e.transition (H.frame s) x a b) t) = 0 :=
    Matrix.ext fun a b => ((hasDerivAt_const t
      (e.transition (H.frame t₀) x a b)).congr_of_eventuallyEq
        (hev.mono fun s hs => by simp only [hs])).deriv
  rw [pathVelocity, h0, Matrix.zero_mul, Matrix.trace_zero]

omit [CompactSpace M] in
/-- **The rate of the window damping.**  For `0 ≤ r` it grows at most at the rate of itself times
the trace of the velocity of the frames. -/
theorem deriv_windowDamping_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (x : M) :
    deriv (windowDamping r) t ≤ windowDamping r t * (pathVelocity e H.frame t x).trace := by
  have h0 : windowDamping r t * (pathVelocity e H.frame t x).trace = 0 := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [windowDamping_eq_zero r ⟨by linarith [ht.1], ht.2⟩, zero_mul]
    · rw [trace_pathVelocity_eq_zero H ht x, mul_zero]
  obtain ⟨d', -, hd'⟩ := exists_deriv_windowDamping hr
  rw [h0, (hd' t).1.deriv]
  exact (hd' t).2

omit [CompactSpace M] in
/-- The damped value of a section is a path of pairs, as the value of the operator is. -/
theorem damped_mem_smoothPaths {A : ℝ → Form M} {u : PairPath M} (hu : u ∈ smoothPaths M)
    (hD : H.linearizedOperator A u ∈ smoothPaths M) {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) :
    (fun t => H.linearizedOperator A u t - (d t • (u t).1, 0)) ∈ smoothPaths M := by
  refine ⟨⟨hD.1.1.sub ((hd.contMDiff.comp contMDiff_fst).smul hu.1.1),
    fun a => ?_⟩, fun t x => ⟨?_, fun a => ?_⟩⟩
  · simpa using hD.1.2 a
  · simp [(hD.2 t x).1, (hu.2 t x).1]
  · simp [(hD.2 t x).2 a]

variable {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))

/-- **The damped equation point by point.** -/
theorem hasDerivAt_movingField_damped {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) {u w : smoothPaths M}
    (hw : ∀ t, H.linearizedOperator A (u : PairPath M) t -
      (d t • ((u : PairPath M) t).1, 0) = (w : PairPath M) t) (t : ℝ) (x : M) :
    HasDerivAt (fun s => movingField H u s x)
      ((movingField H w t + (frameHessian e (H.frame t) (movingField H u t) -
        dampedTerm H d t (hA t) (movingField H u t))) x) t := by
  have hD : H.linearizedOperator A (u : PairPath M) ∈ smoothPaths M := by
    have he : H.linearizedOperator A (u : PairPath M) =
        fun t => (w : PairPath M) t + (d t • ((u : PairPath M) t).1, 0) :=
      funext fun t => by rw [← hw t, sub_add_cancel]
    rw [he]
    refine ⟨⟨w.2.1.1.add ((hd.contMDiff.comp contMDiff_fst).smul u.2.1.1),
      fun a => ?_⟩, fun t x => ⟨?_, fun a => ?_⟩⟩
    · simpa using w.2.1.2 a
    · simp [(w.2.2 t x).1, (u.2.2 t x).1]
    · simp [(w.2.2 t x).2 a]
  set v : smoothPaths M := ⟨_, hD⟩
  refine (hasDerivAt_movingField H hA (w := v) (fun _ => rfl) t x).congr_deriv ?_
  have hv : smoothField (H.frame t) v t = smoothField (H.frame t) w t +
      d t • functionEnd (smoothField (H.frame t) u t) := toPair_injective (by
    rw [map_add, map_smul, toPair_functionEnd, toPair_smoothField, toPair_smoothField,
      toPair_smoothField]
    show H.linearizedOperator A (u : PairPath M) t = _
    rw [← hw t, Prod.smul_mk, smul_zero, sub_add_cancel])
  congr 1
  simp only [movingField, dampedTerm, LinearMap.sub_apply, LinearMap.smul_apply, hv, map_add,
    map_smul, functionEnd_frameFields]
  abel

end FarTopology.InstantonClosed.Cylinder
