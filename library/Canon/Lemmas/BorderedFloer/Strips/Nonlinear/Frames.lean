/-
Fibre coordinates along a map of the strip in a flat chart.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Extension
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Fibres
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PulledEquation
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Directions

/-!
# Fibre coordinates on the strip

On the right edge the lower curves are real in a flat chart, on the left edge the upper curves
imaginary.  The frame `exp (i π (1 - s) / 2)` turns one line into the other, so with an
exponential map `E` along a map `A` of the strip the coordinates `η ↦ E (A x) (frame s * η)` take
real values on both edges to the curves.  They keep the orientation, so a structure pulled back by
them turns `1` upwards again.

## Main definitions

* `BorderedFloer.Strips.frame`: the frame.
* `BorderedFloer.Strips.fibreChart`: the coordinates.

## Main results

* `BorderedFloer.Strips.contDiffOn_fibreChart`, `BorderedFloer.Strips.hasFDerivAt_fibreChart`:
  smoothness and the fibre derivative.
* `BorderedFloer.Strips.pullLead_fibreChart_pos`: the orientation.
* `BorderedFloer.Strips.pullZero_fibreChart_eq_zero`: constant maps solve the pulled equation.
-/

open scoped ContDiff Topology
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.CPT BorderedFloer.CurveBootstrap

noncomputable section

namespace BorderedFloer.Strips

/-- The frame at the abscissa `s`. -/
def frame (s : ℝ) : ℂ := Complex.exp ((((Real.pi / 2) * (1 - s) : ℝ) : ℂ) * Complex.I)

/-- On the right edge the frame is one. -/
theorem frame_one : frame 1 = 1 := by simp [frame]

/-- On the left edge the frame is `i`. -/
theorem frame_zero : frame 0 = Complex.I := by
  simp [frame, Complex.exp_pi_div_two_mul_I]

/-- The frame does not vanish. -/
theorem frame_ne_zero (s : ℝ) : frame s ≠ 0 := Complex.exp_ne_zero _

/-- The frame has length one. -/
theorem norm_frame (s : ℝ) : ‖frame s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The frame is smooth. -/
theorem contDiff_frame : ContDiff ℝ ∞ frame :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul contDiff_const)

/-- The coordinates along `A` given by the exponential map `E` and the frame. -/
def fibreChart (E : ℂ → ℂ → ℂ) (A : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (η : Fin 1 → ℂ) : Fin 1 → ℂ :=
  scalarEquiv.symm (E (A x) (frame x.1 * scalarEquiv η))

/-- The component of the coordinates. -/
theorem scalarEquiv_fibreChart (E : ℂ → ℂ → ℂ) (A : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (η : Fin 1 → ℂ) :
    scalarEquiv (fibreChart E A x η) = E (A x) (frame x.1 * scalarEquiv η) := by
  simp [fibreChart]

/-- A vector with one component has the length of the component. -/
theorem norm_frame_mul (s : ℝ) (η : Fin 1 → ℂ) : ‖frame s * scalarEquiv η‖ = ‖η‖ := by
  rw [norm_mul, norm_frame, one_mul, scalarEquiv_apply]
  exact le_antisymm (norm_le_pi_norm η 0)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by rw [Subsingleton.elim j 0])

/-- Real coordinates give real values on the right edge and imaginary ones on the left. -/
theorem frame_mul_real {η : Fin 1 → ℂ} (hη : η ∈ CR.realSubspace 1) :
    (frame 1 * scalarEquiv η).im = 0 ∧ (frame 0 * scalarEquiv η).re = 0 := by
  simpa [frame_one, frame_zero, scalarEquiv_apply] using hη 0

variable {E : ℂ → ℂ → ℂ} {O : Set (ℂ × ℂ)} {ρ : ℝ} {K : Set ℂ} {A : ℝ × ℝ → ℂ}
  {S : Set (ℝ × ℝ)}

/-- A point of the coordinates is in the domain of the exponential map. -/
theorem fibreChart_mem (hK : K ×ˢ ball (0 : ℂ) ρ ⊆ O) (hA : MapsTo A S K) {x : ℝ × ℝ}
    (hx : x ∈ S) {η : Fin 1 → ℂ} (hη : η ∈ ball 0 ρ) :
    (A x, frame x.1 * scalarEquiv η) ∈ O :=
  hK ⟨hA hx, mem_ball_zero_iff.2 (by rw [norm_frame_mul]; exact mem_ball_zero_iff.1 hη)⟩

/-- The coordinates are smooth. -/
theorem contDiffOn_fibreChart (hE : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => E q.1 q.2) O)
    (hK : K ×ˢ ball (0 : ℂ) ρ ⊆ O) (hA : MapsTo A S K) (hAs : ContDiffOn ℝ ∞ A S) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => fibreChart E A q.1 q.2)
      (S ×ˢ ball 0 ρ) :=
  scalarEquiv.symm.contDiff.comp_contDiffOn (hE.comp
    ((hAs.comp contDiffOn_fst fun _ hq => hq.1).prodMk
      (((contDiff_frame.comp (contDiff_fst.comp contDiff_fst)).mul
        (scalarEquiv.contDiff.comp contDiff_snd)).contDiffOn))
    fun _ hq => fibreChart_mem hK hA hq.1 hq.2)

/-- The fibre derivative of the coordinates. -/
theorem hasFDerivAt_fibreChart {x : ℝ × ℝ} {η : Fin 1 → ℂ}
    (hd : DifferentiableAt ℝ (E (A x)) (frame x.1 * scalarEquiv η)) :
    HasFDerivAt (fibreChart E A x) (scalarEquiv.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (E (A x)) (frame x.1 * scalarEquiv η)).comp
        ((frame x.1 • ContinuousLinearMap.id ℝ ℂ).comp scalarEquiv.toContinuousLinearMap))) η := by
  have h1 : HasFDerivAt (fun η : Fin 1 → ℂ => frame x.1 * scalarEquiv η)
      ((frame x.1 • ContinuousLinearMap.id ℝ ℂ).comp scalarEquiv.toContinuousLinearMap) η :=
    ((frame x.1 • ContinuousLinearMap.id ℝ ℂ).comp scalarEquiv.toContinuousLinearMap).hasFDerivAt
  exact scalarEquiv.symm.hasFDerivAt.comp η (hd.hasFDerivAt.comp η h1)

/-- The fibre derivative is invertible. -/
theorem isInvertible_fderiv_fibreChart {x : ℝ × ℝ} {η : Fin 1 → ℂ}
    (hd : DifferentiableAt ℝ (E (A x)) (frame x.1 * scalarEquiv η))
    (hi : (fderiv ℝ (E (A x)) (frame x.1 * scalarEquiv η)).IsInvertible) :
    (fderiv ℝ (fibreChart E A x) η).IsInvertible := by
  obtain ⟨D, hD⟩ := hi
  refine ⟨(scalarEquiv.trans ((ContinuousLinearEquiv.smulLeft
    (Units.mk0 _ (frame_ne_zero x.1))).trans
    D)).trans scalarEquiv.symm, ?_⟩
  rw [(hasFDerivAt_fibreChart hd).fderiv, ← hD]
  rfl

/-- **Orientation.**  A structure that turns `1` upwards is pulled back by the coordinates to one
that does. -/
theorem pullLead_fibreChart_pos {Q : Type*} {j : TR.LeadCoeff 1 Q} {x : ℝ × ℝ}
    {z : Q × (Fin 1 → ℂ)} (hd : DifferentiableAt ℝ (E (A x)) (frame x.1 * scalarEquiv z.2))
    (hi : (fderiv ℝ (E (A x)) (frame x.1 * scalarEquiv z.2)).IsInvertible)
    (hdet : 0 < planeDet (fderiv ℝ (E (A x)) (frame x.1 * scalarEquiv z.2)))
    (hsq : ∀ w, j x (z.1, fibreChart E A x z.2) (j x (z.1, fibreChart E A x z.2) w) = -w)
    (hpos : 0 < (j x (z.1, fibreChart E A x z.2) (fun _ => 1) 0).im) :
    0 < (pullLead (fibreChart E A) j x z (fun _ => 1) 0).im := by
  have hI := isInvertible_fderiv_fibreChart hd hi
  set D : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fderiv ℝ (fibreChart E A x) z.2
  set M : ℂ →L[ℝ] ℂ := scalarEquiv.toContinuousLinearMap.comp
    (D.comp scalarEquiv.symm.toContinuousLinearMap) with hM
  set L : ℂ →L[ℝ] ℂ := scalarEquiv.toContinuousLinearMap.comp
    ((j x (z.1, fibreChart E A x z.2)).comp scalarEquiv.symm.toContinuousLinearMap) with hL
  have hMdet : 0 < planeDet M := by
    have h : M = (fderiv ℝ (E (A x)) (frame x.1 * scalarEquiv z.2)).comp
        (frame x.1 • ContinuousLinearMap.id ℝ ℂ) := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp [hM, D, (hasFDerivAt_fibreChart hd).fderiv]
    rw [h, planeDet_comp]
    refine mul_pos hdet ?_
    simp only [planeDet, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    have h0 := Complex.normSq_pos.2 (frame_ne_zero x.1)
    rw [Complex.normSq_apply] at h0
    linarith
  have hLsq : ∀ w, L (L w) = -w := fun w => by simp [hL, hsq]
  have h1 : scalarEquiv.symm (1 : ℂ) = fun _ => 1 := funext fun j => rfl
  have hLpos : ∀ w : ℂ, w ≠ 0 → 0 < area w (L w) := fun w hw => by
    have h := (forall_im_pos_iff hLsq).2 (by simpa [hL, h1, scalarEquiv_apply] using hpos) w hw
    simpa [area, Complex.mul_im, sub_eq_add_neg] using h
  set v : ℂ := scalarEquiv (pullLead (fibreChart E A) j x z (fun _ => 1))
  have hv : M v = L (M 1) := by
    simp [hM, hL, v, pullLead, D, h1, hI.self_apply_inverse]
  have hM1 : M 1 ≠ 0 := fun h0 => by
    have h2 := area_planeDet M 1 Complex.I
    rw [h0] at h2
    simp [area] at h2
    exact hMdet.ne' (by linarith [h2])
  have h3 := area_planeDet M 1 v
  rw [hv] at h3
  have h4 : 0 < area 1 v := by
    have := hLpos (M 1) hM1
    rw [h3] at this
    exact pos_of_mul_pos_right this hMdet.le
  simpa [area, v, scalarEquiv_apply] using h4

/-- **Constant maps.**  Where the map is constant and the coordinates fix it, the equation of the
zero section is pulled back to zero. -/
theorem pullZero_fibreChart_eq_zero {Q : Type*} {j : TR.LeadCoeff 1 Q} {T : Set (ℝ × ℝ)}
    {x : ℝ × ℝ} (hx : x ∈ T) {a : ℂ} (hconst : ∀ᶠ y in 𝓝[T] x, A y = a) (ha : E a 0 = a)
    (c : Q) : pullZero T (fibreChart E A) j x (c, 0) = 0 := by
  have h : fderivWithin ℝ (fun y => fibreChart E A y 0) T x = 0 := by
    have hev : (fun y => fibreChart E A y 0) =ᶠ[𝓝[T] x] fun _ => scalarEquiv.symm a :=
      hconst.mono fun y hy => by simp [fibreChart, hy, ha]
    rw [hev.fderivWithin_eq_of_mem hx, fderivWithin_const_apply]
  simp [pullZero, h]

end BorderedFloer.Strips
