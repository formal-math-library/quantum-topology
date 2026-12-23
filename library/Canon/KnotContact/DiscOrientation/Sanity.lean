/-
Tests of regularity and signs of discs on conormal cones.
-/
import Canon.KnotContact.DiscOrientation
import Canon.KnotContact.PuncturedDisc.Sanity
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.Supplements.KnotContact.DiameterFlow
import Canon.Lemmas.Supplements.KnotContact.DiscVelocity
import Canon.Lemmas.Supplements.KnotContact.TrefoilDiscs
import Canon.Lemmas.KnotContact.DiameterStrip
import Canon.Lemmas.KnotContact.LongAxisRegular
import Canon.Lemmas.KnotContact.RegularStructure
import Canon.Lemmas.KnotContact.ReversedOrientation
import Canon.Lemmas.KnotContact.StandardStructure
import Canon.Lemmas.KnotContact.StripObstruction
import Canon.Lemmas.FurtherNotions.KnotContact.UnknotDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialSigns
import Canon.Lemmas.InstantonFloer.RelSignNegRow

/-!
# Tests of regularity and signs

The cylinder over a degenerate chord, a diameter of the round circle, is not regular: the mode
along the circle is an obstruction.  The cylinder over the long axis of the ellipse, a chord
without such a mode, is regular.  The cylinder over any chord, which is not rigid, has no sign:
scaling of the domain is translation in the symplectisation.  The discs with a sign are the regular
rigid ones.  A disc has at most one sign, and reversing the orientation of the positive capping
operator reverses it.

The velocities that orient a disc are those of translation and scaling of the domain and of
translation in the symplectisation, and equations dual to them, in this order, orient it.  Its sign
does not depend on the positive capping operator nor on the equations that are used.

Over a thin unknot, for suitable capping operators, there are four discs without negative punctures
at each chord of degree one, all with the sign `1`, and strips of both signs from each chord of
degree two.  Over a trefoil there is a disc with several negative punctures that has a sign.
-/

noncomputable section

namespace KnotContact.DiscOrientationSanity

open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open Supplements
open StructureModels (standard)
open MeasureTheory Set Filter

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-! ### Translation, scaling and translation in the symplectisation -/

/-- The velocity of translation in the symplectisation along a disc, for the standard
structure. -/
theorem radialField_standard (D : ConeDisc K standard) {z : ℂ}
    (hz : z ∈ puncturedHalf D.puncture) :
    D.radialField z = fun i => -I * ((‖(D.toFun z).2‖⁻¹ * (D.toFun z).2 i : ℝ) : ℂ) := by
  rw [ConeDisc.radialField, frameField, if_pos hz,
    inverse_complexFrame_standard_apply (D.fibre_ne_zero z hz)]
  funext i
  apply Complex.ext <;> simp [div_eq_inv_mul]
  left
  rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 (D.fibre_ne_zero z hz)), mul_one]

/-- On the cylinder over a chord scaling of the domain is translation in the symplectisation
times `length / π`. -/
theorem scalingField_trivialCylinder (hJ : IsCylindrical J) (c : ReebChord K) :
    (PuncturedDiscSanity.trivialCylinder hJ c 0).scalingField =
      (c.length / Real.pi) • (PuncturedDiscSanity.trivialCylinder hJ c 0).radialField := by
  funext z
  set D := PuncturedDiscSanity.trivialCylinder hJ c 0
  by_cases hz : z ∈ puncturedHalf D.puncture
  · have h0 : z ≠ 0 := hz.2 (0 : Fin 1)
    rw [Pi.smul_apply, ConeDisc.scalingField, ConeDisc.radialField, frameField,
      frameField, if_pos hz, if_pos hz]
    rw [show fderivWithin ℝ D.toFun upperHalf z z = _ from fderivWithin_stripMap_eq c hz.1 h0 z,
      inv_mul_cancel₀ h0]
    rw [← map_smul]
    refine congrArg _ ?_
    simp [stripLineDeriv, D, PuncturedDiscSanity.trivialCylinder, stripMap, stripLine, smul_smul,
      mul_comm]
  · simp [ConeDisc.scalingField, ConeDisc.radialField, frameField, hz]

/-- The cylinder over a chord has no sign, for any capping operators. -/
theorem not_hasSign_trivialCylinder (hJ : IsCylindrical J) (c : ReebChord K)
    (cap : ∀ c : ReebChord K, CappingOperator J c) (σ : ℤˣ) :
    ¬ (PuncturedDiscSanity.trivialCylinder hJ c 0).HasSign cap σ := by
  rintro ⟨⟨Q, -, ⟨-, hQ, -⟩, hdet⟩, -⟩
  set D := PuncturedDiscSanity.trivialCylinder hJ c 0
  have e : ∀ i, Q i D.scalingField = c.length / Real.pi * Q i D.radialField := fun i => by
    rw [scalingField_trivialCylinder hJ c]
    exact map_smul_of_mem_discForms (hQ i) _ _
  refine hdet.ne' ?_
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val, e]
  ring

/-! ### The diameter of the round circle -/

/-- The frame of the cone at the two ends of the diameter, in the coordinate along the circle. -/
theorem coneCondition_diameter {x a : ℝ} (hx : x = 1 ∨ x = -1) (ha : 0 < a) (v : Fin 3 → ℝ) :
    coneCondition Knot.unknot standard (!₂[x, 0, 0], !₂[-a, 0, 0]) v 1 =
      ⟨x * v 0, v 0⟩ := by
  have hn : ‖(!₂[-a, 0, 0] : Space)‖ = a := by
    rw [norm_eq_sqrt_real_inner, inner_vec, Real.sqrt_eq_iff_eq_sq (by nlinarith) ha.le]
    ring
  have hx2 : x * x = 1 := by rcases hx with h | h <;> simp [h]
  have hex : ∃ t, Knot.unknot 0 t = !₂[x, 0, 0] := by
    rcases hx with h | h
    · exact ⟨0, by simp [h, Knot.unknot, Knot.unknotCurve]⟩
    · exact ⟨Real.pi, by simp [h, Knot.unknot, Knot.unknotCurve]⟩
  obtain ⟨h1, h2⟩ := circle_parameter_axis hex
  have hne : (!₂[-a, 0, 0] : Space) ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact ha)
  rw [coneCondition, ContinuousLinearMap.comp_apply,
    inverse_complexFrame_standard_apply (x := (!₂[x, 0, 0], !₂[-a, 0, 0])) hne]
  have hm : (!₂[x, 0, 0], !₂[-a, 0, 0]) ∈ conormalCone Knot.unknot :=
    ⟨hne, parameter Knot.unknot !₂[x, 0, 0], Function.invFun_eq hex, by
      rw [h1, inner_vec]; ring⟩
  simp only [coneFrame, if_pos hm, Fin.sum_univ_three, h1, h2, hn, inner_vec]
  apply Complex.ext <;>
    simp [cross, crossProduct, norm_vec_eq_one, hx2]
  · ring
  · field_simp
    linear_combination (v 0) * hx2

/-- The cylinder over a diameter of the round circle is not regular. -/
theorem not_isRegular_diameter (hJ : IsCylindrical standard) :
    ¬ (PuncturedDiscSanity.trivialCylinder hJ circleDiameter 0).IsRegular := by
  classical
  intro hreg
  set D := PuncturedDiscSanity.trivialCylinder hJ circleDiameter 0
  have hpunct : ∀ z : ℂ, z ∈ puncturedHalf D.puncture ↔ 0 ≤ z.im ∧ z ≠ 0 := fun z =>
    ⟨fun h => ⟨h.1, h.2 (0 : Fin 1)⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
  set f : ℂ → Vec := fun z => if z ∈ puncturedHalf D.puncture then
      Pi.single 1 ((lineBump (Real.log ‖z‖) : ℂ) * ((starRingEnd ℂ) z)⁻¹ * I) else 0 with hf
  have hzero : ∀ (w : ℂ), 2 < |w.re| → ∀ᶠ v in 𝓝[endStrip] w, f (Complex.exp v) = 0 := by
    intro w hw
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (continuous_abs.comp Complex.continuous_re)).mem_nhds hw)] with v hv
    simp [hf, Complex.norm_exp, lineBump_eq_zero (le_of_lt hv)]
  have hdecay : ∀ σ : ℝ, |σ| = 1 → IsExpDecaying σ fun w =>
      (starRingEnd ℂ) (Complex.exp w) • f (Complex.exp w) := by
    intro σ hσ n
    refine ⟨1, one_pos, 0, 3, fun w hw hr => ?_⟩
    have h3 : 2 < |w.re| := by
      have := abs_mul σ w.re
      rw [hσ, one_mul] at this
      rw [← this]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    rw [Filter.EventuallyEq.iteratedFDerivWithin_eq (f := fun _ : ℂ => (0 : Vec))
      ((hzero w h3).mono fun v hv => by simp [hv])
      (by simp [(hzero w h3).self_of_nhdsWithin hw]) n]
    simp
  have hft : f ∈ discTargets D.puncture := by
    refine ⟨fun z hz => if_neg hz, ?_, fun i => ?_, hdecay 1 (by simp)⟩
    · refine ContDiffOn.congr (f := fun z : ℂ => (Pi.single 1
        ((lineBump (Real.log ‖z‖) : ℂ) * ((starRingEnd ℂ) z)⁻¹ * I) : Vec)) ?_
        fun z hz => if_pos hz
      intro z hz
      have h0 : z ≠ 0 := hz.2 (0 : Fin 1)
      have hl : ContDiffAt ℝ ∞ (fun v : ℂ => (lineBump (Real.log ‖v‖) : ℂ)) z :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiff_lineBump.contDiffAt.comp z
          ((contDiffAt_norm ℝ h0).log (norm_ne_zero_iff.2 h0)))
      have hc : ContDiffAt ℝ ∞ (fun v : ℂ => ((starRingEnd ℂ) v)⁻¹) z :=
        Complex.conjCLE.contDiff.contDiffAt.inv (by simpa using h0)
      exact ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) 1).contDiff.contDiffAt.comp z
        ((hl.mul hc).mul contDiffAt_const)).contDiffWithinAt
    · have := hdecay (-1) (by simp)
      simpa [D, PuncturedDiscSanity.trivialCylinder] using this
  obtain ⟨ξ, ⟨hξ0, hξs, hξb, hξn, a, hξp⟩, v, heqn⟩ := hreg f hft
  have hX : ∀ z : ℂ, (stripMap circleDiameter 0 z).2 1 = 0 := fun z => by
    simp [stripMap, stripLine, circleDiameter]
  have hΔ : ∀ z : ℂ, z ∈ puncturedHalf D.puncture → ∀ u : ℂ,
      (fderivWithin ℝ D.toFun upperHalf z u).1 1 = 0 ∧
        (fderivWithin ℝ D.toFun upperHalf z u).2 1 = 0 := by
    intro z hz u
    rw [show fderivWithin ℝ D.toFun upperHalf z u = _ from
      fderivWithin_stripMap_eq circleDiameter hz.1 (hz.2 (0 : Fin 1)) u]
    simp [stripLineDeriv, circleDiameter]
  have hvar : ∀ j z, D.endVariation j z 1 = 0 := by
    intro j z
    have h1 : D.radialField z 1 = 0 := by
      by_cases hz : z ∈ puncturedHalf D.puncture
      · rw [radialField_standard D hz]
        simp [show (D.toFun z).2 1 = 0 from hX z]
      · simp [ConeDisc.radialField, frameField, hz]
    have h2 : D.translationField z 1 = 0 := by
      by_cases hz : z ∈ puncturedHalf D.puncture
      · rw [ConeDisc.translationField, frameField, if_pos hz,
          inverse_complexFrame_standard_apply (D.fibre_ne_zero z hz)]
        apply Complex.ext <;> simp [(hΔ z hz 1).1, (hΔ z hz 1).2]
      · simp [ConeDisc.translationField, frameField, hz]
    simp only [ConeDisc.endVariation, Pi.smul_apply]
    split_ifs <;> simp [h1, h2]
  have hB : ∀ z ∈ puncturedHalf D.puncture, ∀ ζ : Vec, D.potential z ζ 1 =
      ((starRingEnd ℂ) z)⁻¹ * (I * ((2 / Real.pi * (ζ 1).im : ℝ) : ℂ)) := fun z hz ζ =>
    linearised_diameter hz.1 (hz.2 (0 : Fin 1)) ζ
  have hend : ∀ j, ∀ z ∈ puncturedHalf D.puncture, D.endImage j z 1 = 0 := by
    intro j z hz
    have hu : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffWithinAt_upper hz.1
    rw [ConeDisc.endImage, dbarOperator, if_pos hz]
    have hd : ∀ u, fderivWithin ℝ (D.endVariation j) upperHalf z u 1 = 0 := by
      intro u
      by_cases hdiff : DifferentiableWithinAt ℝ (D.endVariation j) upperHalf z
      · have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 1).hasFDerivAt
          |>.comp_hasFDerivWithinAt z hdiff.hasFDerivWithinAt).fderivWithin hu
        rw [show (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 1) ∘
          D.endVariation j) = fun _ => (0 : ℂ) from funext (hvar j)] at this
        have e := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) this
        simpa using e.symm
      · rw [fderivWithin_zero_of_not_differentiableWithinAt hdiff]
        rfl
    simp [hd, hB z hz, hvar j z]
  -- the coordinate along the circle on the strip
  set e : ℝ × ℝ → ℂ := fun x => Complex.exp ((x.1 : ℂ) + x.2 * I) with he
  have hee : ∀ x : ℝ × ℝ, 0 ≤ x.2 → x.2 ≤ Real.pi → e x ∈ puncturedHalf D.puncture := by
    intro x h0 hπ
    rw [hpunct]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    simp only [he, Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by simpa using h0)
      (by simpa using hπ))
  set η : ℝ × ℝ → ℂ := fun x => ξ (e x) 1 with hη
  have hed : ∀ x, HasFDerivAt e
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (e x)).restrictScalars ℝ).comp
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ))) x := by
    intro x
    have h1 : HasFDerivAt (fun y : ℝ × ℝ => (y.1 : ℂ) + y.2 * I)
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
      have := (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt (x := x)
      convert this using 1
      funext y
      simp [Algebra.smul_def]
    exact ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp x h1
  set η' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun x =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 1).comp
      (fderiv ℝ ξ (e x))).comp (fderiv ℝ e x) with hη'
  have hpos : ∀ x : ℝ × ℝ, 0 < x.2 → x.2 < Real.pi → 0 < (e x).im := by
    intro x h0 hπ
    simp only [he, Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by simpa using h0)
      (by simpa using hπ))
  have hnhds : ∀ x : ℝ × ℝ, 0 < x.2 → x.2 < Real.pi → upperHalf ∈ 𝓝 (e x) ∧
      puncturedHalf D.puncture ∈ 𝓝 (e x) := by
    intro x h0 hπ
    have ho := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hpos x h0 hπ)
    exact ⟨Filter.mem_of_superset ho fun w (hw : 0 < w.im) => hw.le,
      Filter.mem_of_superset ho fun w (hw : 0 < w.im) =>
        (hpunct w).2 ⟨hw.le, fun e0 => by simp [e0] at hw⟩⟩
  refine not_exists_decaying_solution η η' ?_ ?_ ?_ ?_ ?_ ?_
  · refine ((continuous_apply 1).comp_continuousOn (hξs.continuousOn.comp ?_ fun x hx =>
      hee x hx.1 hx.2))
    exact Continuous.continuousOn (by fun_prop)
  · intro x h0 hπ
    have hξd : DifferentiableAt ℝ ξ (e x) :=
      ((hξs.differentiableOn (by simp)) _ (hee x h0.le hπ.le)).differentiableAt (hnhds x h0 hπ).2
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 1).hasFDerivAt
      (x := ξ (e x))).comp x (hξd.hasFDerivAt.comp x (hed x).differentiableAt.hasFDerivAt)
    simpa [hη, hη', Function.comp_def, ContinuousLinearMap.comp_assoc] using this
  · intro x h0 hπ
    have hz := hee x h0.le hπ.le
    have h1 := congrFun (congrFun heqn (e x)) 1
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hend _ _ hz, smul_zero,
      Finset.sum_const_zero, add_zero] at h1
    rw [dbarOperator, if_pos hz, fderivWithin_of_mem_nhds (hnhds x h0 hπ).1, hf] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hB _ hz, if_pos hz,
      Pi.single_eq_same] at h1
    have hlog : Real.log ‖e x‖ = x.1 := by simp [he, Complex.norm_exp]
    rw [hlog] at h1
    have hz0 : (starRingEnd ℂ) (e x) ≠ 0 := (map_ne_zero _).2 (Complex.exp_ne_zero _)
    have key : ∀ (L : ℂ →L[ℝ] Vec) (u : ℂ),
        L (u * e x) 1 = (e x).re • L u 1 + (e x).im • L (u * I) 1 := by
      intro L u
      have hd' : u * e x = (e x).re • u + (e x).im • (u * I) := by
        apply Complex.ext <;> simp <;> ring
      rw [hd', map_add, L.map_smul, L.map_smul]
      rfl
    have hη1 : η' x (1, 0) = fderiv ℝ ξ (e x) (1 * e x) 1 := by
      simp [hη', (hed x).fderiv, mul_comm]
    have hη2 : η' x (0, 1) = fderiv ℝ ξ (e x) (I * e x) 1 := by
      simp [hη', (hed x).fderiv, mul_comm]
    have hII : fderiv ℝ ξ (e x) (I * I) 1 = -(fderiv ℝ ξ (e x) 1 1) := by
      rw [Complex.I_mul_I, map_neg]
      rfl
    rw [hη1, hη2, key, key, hII, one_mul]
    show _ + I * ((2 / Real.pi * (ξ (e x) 1).im : ℝ) : ℂ) = _
    set A := fderiv ℝ ξ (e x) 1 1
    set B := fderiv ℝ ξ (e x) I 1
    have hc : (starRingEnd ℂ) (e x) = (e x).re - (e x).im * I := by
      apply Complex.ext <;> simp
    have h2 := congrArg (fun w => (starRingEnd ℂ) (e x) * w) h1
    simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul] at h2
    rw [mul_right_comm _ (lineBump x.1 : ℂ), mul_inv_cancel₀ hz0, one_mul, hc] at h2
    simp only [Complex.real_smul]
    linear_combination h2 + ((e x).im * B : ℂ) * Complex.I_mul_I
  · intro s
    have hz := hee (s, 0) le_rfl Real.pi_pos.le
    have es : e (s, 0) = ((Real.exp s : ℝ) : ℂ) := by simp [he]
    obtain ⟨u, hu⟩ := hξb (Real.exp s) fun i => (Real.exp_pos s).ne'
    have hm : D.toFun ((Real.exp s : ℝ) : ℂ) =
        (!₂[1, 0, 0], !₂[-Real.exp (circleDiameter.length / Real.pi * s), 0, 0]) := by
      show stripMap circleDiameter 0 _ = _
      rw [show ((Real.exp s : ℝ) : ℂ) = Complex.exp (s : ℂ) by simp,
        stripMap_exp circleDiameter 0 (by simp) (by simp [Real.pi_pos.le])]
      refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [circleDiameter]
    simp only [hη, es, ← hu, ConeDisc.boundaryFrame, hm,
      coneCondition_diameter (Or.inl rfl) (Real.exp_pos _), one_mul]
  · intro s
    have es : e (s, Real.pi) = ((-Real.exp s : ℝ) : ℂ) := by
      simp [he, Complex.exp_add]
    obtain ⟨u, hu⟩ := hξb (-Real.exp s) fun i => (neg_lt_zero.2 (Real.exp_pos s)).ne
    have hm : D.toFun ((-Real.exp s : ℝ) : ℂ) =
        (!₂[-1, 0, 0], !₂[-Real.exp (circleDiameter.length / Real.pi * s), 0, 0]) := by
      show stripMap circleDiameter 0 _ = _
      rw [show ((-Real.exp s : ℝ) : ℂ) = Complex.exp ((s : ℂ) + Real.pi * I) by
          simp [Complex.exp_add],
        stripMap_exp circleDiameter 0 (by simp [Real.pi_pos.le]) (by simp)]
      refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [circleDiameter, Real.pi_ne_zero]
      norm_num
    simp only [hη, es, ← hu, ConeDisc.boundaryFrame, hm,
      coneCondition_diameter (Or.inr rfl) (Real.exp_pos _)]
    ring
  · intro ε hε
    obtain ⟨δ, hδ, C, R, hC⟩ := hξp 0
    obtain ⟨δ', hδ', C', R', hC'⟩ := hξn (0 : Fin 1) 0
    have hl : ∀ d M : ℝ, 0 < d → ∀ᶠ S in Filter.atTop, M * Real.exp (-d * S) ≤ ε := fun d M hd => by
      have : Filter.Tendsto (fun S : ℝ => M * Real.exp (-d * S)) Filter.atTop (𝓝 (M * 0)) :=
        (Real.tendsto_exp_atBot.comp
          (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hd))).const_mul M
      rw [mul_zero] at this
      exact this.eventually (eventually_le_nhds hε)
    filter_upwards [hl δ C hδ, hl δ' C' hδ', Filter.eventually_ge_atTop R,
      Filter.eventually_ge_atTop R'] with S h1 h2 h3 h4 t ht
    constructor
    · have := hC ((S : ℂ) + t * I) ⟨by simpa using ht.1, by simpa using ht.2⟩ (by simpa using h3)
      rw [norm_iteratedFDerivWithin_zero] at this
      refine le_trans ?_ (le_trans this (by simpa using h1))
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ 1)
      have hr : radialVector standard D.positive 1 = 0 := by
        rw [radialVector, inverse_complexFrame_standard_apply
          (chord_covector_ne_zero D.positive)]
        apply Complex.ext <;> simp [D, PuncturedDiscSanity.trivialCylinder, circleDiameter]
      simp [hη, he, hr]
    · have := hC' (((-S : ℝ) : ℂ) + t * I) ⟨by simpa using ht.1, by simpa using ht.2⟩
        (by simpa using h4)
      rw [norm_iteratedFDerivWithin_zero] at this
      refine le_trans ?_ (le_trans this (by simpa using h2))
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ 1)
      simp [hη, he, D, PuncturedDiscSanity.trivialCylinder]

/-! ### Inserting capping operators -/

/-- The cut-off radius is positive and less than a quarter of every gap between the punctures. -/
theorem cutoffRadius_spec (D : ConeDisc K J) :
    0 < D.cutoffRadius ∧
      ∀ i j, i ≠ j → 4 * D.cutoffRadius < |D.puncture i - D.puncture j| := by
  set S := insert (1 : ℝ) {r | ∃ i j, i ≠ j ∧ r = |D.puncture i - D.puncture j|}
  have hfin : S.Finite := Set.Finite.insert _
    ((Set.finite_range fun q : Fin D.arity × Fin D.arity =>
      |D.puncture q.1 - D.puncture q.2|).subset fun r ⟨i, j, _, e⟩ => ⟨(i, j), e.symm⟩)
  have hne : S.Nonempty := ⟨1, Set.mem_insert _ _⟩
  have hpos : ∀ r ∈ S, 0 < r := by
    rintro r (rfl | ⟨i, j, hij, rfl⟩)
    · exact one_pos
    · exact abs_pos.2 (sub_ne_zero.2 (D.puncture_strictMono.injective.ne hij))
  have h0 : 0 < sInf S := hpos _ (hne.csInf_mem hfin)
  refine ⟨div_pos h0 (by norm_num), fun i j hij => ?_⟩
  have h1 : sInf S ≤ |D.puncture i - D.puncture j| :=
    csInf_le hfin.bddBelow (Or.inr ⟨i, j, hij, rfl⟩)
  show 4 * (sInf S / 5) < _
  linarith

/-- **Solutions may only tend to multiples of the radial vector**: for `flowStructure` too the
cylinder over the diameter is not regular, although the linearised equation can be solved there with
other limits. -/
theorem _root_.Supplements.not_isRegular_of_eq_stripMap (D : ConeDisc Knot.unknot flowStructure)
    (i : Fin D.arity) (hx : ∀ j, D.puncture j = 0) (hD : D.toFun = stripMap circleDiameter 0)
    (hp : D.positive = circleDiameter) : ¬ D.IsRegular :=
  DiameterFlow.not_isRegular i hx hD hp

/-- Not every disc over the round circle is regular. -/
theorem not_forall_isRegular : ¬ ∀ D : ConeDisc Knot.unknot standard, D.IsRegular := fun h =>
  not_isRegular_diameter StructureModels.isCylindrical_standard (h _)

/-- Far out the capped disc has the boundary condition and the potential of the positive capping
operator. -/
theorem capped_far_out (D : ConeDisc K J) (cap : ∀ c : ReebChord K, CappingOperator J c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, (∀ s : ℝ, R ≤ |s| → D.cappedFrame cap ε s = (cap D.positive).frame s) ∧
      ∀ z : ℂ, R ≤ ‖z‖ → D.cappedPotential cap ε z = (cap D.positive).potential z := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => |D.puncture i|).bddAbove
  refine ⟨max ε⁻¹ (M + 2 * ε), fun s hs => ?_, fun z hz => ?_⟩
  · have h1 : ∀ i, Real.smoothTransition (2 - |s - D.puncture i| / ε) = 0 := fun i => by
      refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((le_div_iff₀ hε).2 ?_))
      have := hM ⟨i, rfl⟩
      have := abs_sub_abs_le_abs_sub s (D.puncture i)
      linarith [le_max_right ε⁻¹ (M + 2 * ε)]
    have h2 : Real.smoothTransition (2 * |s| * ε - 1) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      nlinarith [mul_le_mul_of_nonneg_right ((le_max_left ε⁻¹ (M + 2 * ε)).trans hs) hε.le,
        inv_mul_cancel₀ hε.ne']
    refine ContinuousLinearMap.ext fun v => ?_
    simp [ConeDisc.cappedFrame, h1, h2]
  · have h1 : ∀ i, Real.smoothTransition (2 - ‖z - D.puncture i‖ / ε) = 0 := fun i => by
      refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((le_div_iff₀ hε).2 ?_))
      have := hM ⟨i, rfl⟩
      have := norm_sub_norm_le z (D.puncture i : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith [le_max_right ε⁻¹ (M + 2 * ε)]
    have h2 : Real.smoothTransition (2 * ‖z‖ * ε - 1) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      nlinarith [mul_le_mul_of_nonneg_right ((le_max_left ε⁻¹ (M + 2 * ε)).trans hz) hε.le,
        inv_mul_cancel₀ hε.ne']
    refine ContinuousLinearMap.ext fun v => ?_
    simp [ConeDisc.cappedPotential, h1, h2]

/-- At a negative puncture, for a small scale, the boundary condition is that of the capping
operator of the negative chord at its origin. -/
theorem cappedFrame_puncture (D : ConeDisc K J) (cap : ∀ c : ReebChord K, CappingOperator J c)
    (i : Fin D.arity) {ε : ℝ} (hε : 0 < ε) (hgap : ε ≤ D.cutoffRadius)
    (hin : |D.puncture i| * ε ≤ 1 / 2) :
    D.cappedFrame cap ε (D.puncture i) = (cap (D.negative i)).frame 0 := by
  have h0 : Real.smoothTransition (2 * |D.puncture i| * ε - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ConeDisc.cappedFrame, h0, add_apply, smul_apply, sum_apply]
  rw [zero_smul, add_zero, Finset.sum_eq_single i]
  · simp [insertedCoord, Real.smoothTransition.one_of_one_le (one_le_two : (1 : ℝ) ≤ 2)]
  · intro j _ hj
    have := (cutoffRadius_spec D).2 i j hj.symm
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((le_div_iff₀ hε).2 (by linarith)))]
    simp
  · simp

/-- For a rigid disc the glued equations outnumber those of the positive capping operator by the
added unknowns: the two borders have the same index. -/
theorem length_cappedForms (D : ConeDisc K J) (Q : Fin 3 → (ℂ → Vec) → ℝ)
    (P : ∀ c : ReebChord K, Fin (c.degree + 2) → (ℂ → Vec) → ℝ) (ε : ℝ) (h : D.IsRigid) :
    (D.cappedForms Q P ε).length = D.positive.degree + 2 + D.arity * 2 := by
  simp only [ConeDisc.cappedForms, List.length_append, List.length_ofFn, List.length_flatten,
    List.map_ofFn, Function.comp_def, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h]
  omega

/-! ### A regular disc -/

/-- The cylinder over the long axis of the ellipse is a regular disc, with one negative puncture,
for a cylindrical structure. -/
theorem exists_isRegular :
    ∃ D : ConeDisc ellipse flowStructure, IsCylindrical flowStructure ∧ D.arity = 1 ∧
      D.positive = longAxis ∧ (∀ i, D.negative i = longAxis) ∧ D.IsRegular :=
  ⟨PuncturedDiscSanity.trivialCylinder isCylindrical_flowStructure longAxis 0,
    isCylindrical_flowStructure, rfl, rfl, fun _ => rfl,
    LongAxisCapping.isRegular_cylinder (0 : Fin 1) (fun _ => rfl) rfl rfl⟩

/-! ### One sign -/

/-- A disc has at most one sign. -/
theorem hasSign_unique (D : ConeDisc K J) {cap : ∀ c : ReebChord K, CappingOperator J c}
    {σ σ' : ℤˣ} (h : D.HasSign cap σ) (h' : D.HasSign cap σ') : σ = σ' :=
  Supplements.hasSign_unique h h'

/-- **Reversing the orientation of the positive capping operator** reverses the sign of a disc
without that chord among its negative ones. -/
theorem hasSign_reverse [DecidableEq (ReebChord K)] (hK : HasMorseChords K) (D : ConeDisc K J)
    {cap : ∀ c : ReebChord K, CappingOperator J c} {σ : ℤˣ}
    (hne : ∀ j, D.negative j ≠ D.positive) (h : D.HasSign cap σ) :
    D.HasSign (Function.update cap D.positive
      { cap D.positive with orientation := -(cap D.positive).orientation }) (-σ) := by
  have h1 := h.reorient hK (Function.update 1 D.positive (-1))
  have h2 : (fun c => (cap c).reorient ((Function.update 1 D.positive (-1) : ReebChord K → ℤˣ) c)) =
      Function.update cap D.positive
        { cap D.positive with orientation := -(cap D.positive).orientation } := by
    funext c
    by_cases hc : c = D.positive
    · subst hc
      rw [Function.update_self, Function.update_self]
      exact if_neg (by decide)
    · rw [Function.update_of_ne hc, Function.update_of_ne hc]
      exact if_pos rfl
  simpa [h2, hne] using h1

/-- Only a rigid disc has a sign. -/
theorem isRigid_of_hasSign (D : ConeDisc K J) {cap : ∀ c : ReebChord K, CappingOperator J c}
    {σ : ℤˣ} (h : D.HasSign cap σ) : D.IsRigid :=
  Supplements.isRigid_of_hasSign h

/-- A disc whose equation is framed by its symmetries is regular. -/
theorem isRegular_of_isSymmetryFraming {D : ConeDisc K J} {Q : Fin 3 → (ℂ → Vec) → ℝ}
    (h : D.IsSymmetryFraming Q) : D.IsRegular := fun f hf => by
  obtain ⟨⟨ξ, v⟩, ⟨hξ, h1⟩, -⟩ := h.2.1.2.2.2.2 f hf 0
  exact ⟨ξ, hξ, v, congrArg Prod.fst h1⟩

/-- **The discs with a sign** are the regular rigid ones, whatever the capping operators are, if the
chords of the knot are nondegenerate. -/
theorem exists_hasSign_iff (D : ConeDisc K J) (hK : HasNondegenerateChords K)
    (cap : ∀ c : ReebChord K, CappingOperator J c) :
    (∃ σ, D.HasSign cap σ) ↔ D.IsRegular ∧ D.IsRigid := by
  refine ⟨fun ⟨σ, h⟩ => ⟨?_, isRigid_of_hasSign D h⟩, fun h =>
    (D.existsUnique_hasSign hK.hasMorseChords h.1 h.2 cap).exists⟩
  obtain ⟨⟨Q, hQ⟩, -⟩ := h
  exact isRegular_of_isSymmetryFraming hQ

/-- Discs that are the same up to symmetries have the same sign. -/
theorem hasSign_of_isSame (hJ : IsRegularStructure K J)
    {cap : ∀ c : ReebChord K, CappingOperator J c} {D E : ConeDisc K J} (h : D.IsSame E)
    {σ : ℤˣ} (hσ : D.HasSign cap σ) : E.HasSign cap σ :=
  hJ.hasSign_of_isSame (isRigid_of_hasSign D hσ) h hσ

/-- **Other capping operators** multiply the sign of every disc by signs of its chords, which can be
chosen. -/
theorem exists_hasSign_mul (hK : HasMorseChords K) (cap : ∀ c : ReebChord K, CappingOperator J c)
    (t : ReebChord K → ℤˣ) :
    ∃ cap' : ∀ c : ReebChord K, CappingOperator J c, ∀ (D : ConeDisc K J) (σ : ℤˣ),
      D.HasSign cap σ → D.HasSign cap' (σ * t D.positive * ∏ j, t (D.negative j)) :=
  ⟨fun c => (cap c).reorient (t c), fun _ _ h => h.reorient hK t⟩

/-! ### The discs over an unknot -/

/-- **The signs of the discs over a thin unknot**, for some capping operators.  All discs are
regular, and those with a sign are the rigid ones.  At each chord of degree one there are four
different discs without negative punctures, all with the sign `1`.  From each chord of degree two
there are strips with the signs `1` and `-1`. -/
theorem exists_hasSign_unknot :
    ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase) (cap : ∀ c, CappingOperator J c),
      K.IsotopicB Knot.unknot ∧
      (∀ D : ConeDisc K J, D.IsRegular ∧ ((∃ σ, D.HasSign cap σ) ↔ D.IsRigid)) ∧
      (∃ c e : ReebChord K, c.degree = 1 ∧ e.degree = 2) ∧
      (∀ c : ReebChord K, c.degree = 1 → ∃ D : Fin 4 → ConeDisc K J,
        (Pairwise fun i j => ¬ (D i).IsSame (D j)) ∧
        ∀ i, (D i).positive = c ∧ (D i).arity = 0 ∧ ∀ σ, (D i).HasSign cap σ ↔ σ = 1) ∧
      ∀ e : ReebChord K, e.degree = 2 → ∀ δ : ℤˣ, ∃ E : ConeDisc K J,
        E.positive = e ∧ E.arity = 1 ∧ ∀ σ, E.HasSign cap σ ↔ σ = δ := by
  obtain ⟨K, J, E, hK, hJ, h, h1, h2⟩ := UnknotDiscs.exists_signs
  obtain ⟨cap, hcap⟩ := exists_cappingOperator hJ.transverse.1.hasMorseChords E
  simp only [← hcap] at h1 h2
  have key {D : ConeDisc K J} {τ : ℤˣ} (h : D.HasSign cap τ) (σ : ℤˣ) :
      D.HasSign cap σ ↔ σ = τ :=
    ⟨fun h3 => hasSign_unique D h3 h, fun h3 => h3 ▸ h⟩
  refine ⟨K, J, cap, hK, fun D => ⟨hJ.transverse.2 D, ?_⟩, h, fun c hc => ?_, fun e he δ => ?_⟩
  · rw [exists_hasSign_iff D hJ.transverse.1, and_iff_right (hJ.transverse.2 D)]
  · obtain ⟨D, h3, h4⟩ := h1 c hc
    exact ⟨D, h3, fun i => ⟨(h4 i).1, (h4 i).2.1, key (h4 i).2.2⟩⟩
  · obtain ⟨E, h3, h4, h5⟩ := h2 e he δ
    exact ⟨E, h3, h4, key h5⟩

/-! ### A disc with two negative punctures -/

/-- **Over a trefoil** there is a regular disc with at least two negative punctures, and it has a
sign. -/
theorem _root_.Supplements.exists_isRegular_trefoil :
    ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase) (cap : ∀ c, CappingOperator J c)
      (D : ConeDisc K J), K.IsotopicB Knot.rightTrefoil ∧ 2 ≤ D.arity ∧ D.IsRegular ∧
        ∃ σ, D.HasSign cap σ := by
  obtain ⟨K, J, D, hK, hJ, hD, h⟩ := exists_isRigid_trefoil
  obtain ⟨p, hp⟩ := hJ.transverse.1.hasMorseChords.exists_hasMorseLinkChords
  have cap (c : ReebChord K) := (nonempty_cappingOperator D.cylindrical hp c).some
  have hreg := hJ.transverse.2 D
  exact ⟨K, J, cap, D, hK, h, hreg, (exists_hasSign_iff D hJ.transverse.1 cap).2 ⟨hreg, hD⟩⟩

/-! ### What orients a disc -/

/-- **The velocities that orient a disc with a sign** are, in this order, those of translation of
the domain, of scaling of the domain and of translation in the symplectisation, that is scaling of
the covectors.  Those added at a negative puncture are, near it, translation in the symplectisation
and then translation of the domain.  There are such discs, and they are regular. -/
theorem _root_.Supplements.hasSign_velocities :
    (∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase) (cap : ∀ c, CappingOperator J c)
      (D : ConeDisc K J) (σ : ℤˣ), D.HasSign cap σ) ∧
    ∀ {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {cap : ∀ c, CappingOperator J c}
      {D : ConeDisc K J} {σ : ℤˣ}, D.HasSign cap σ → D.IsRegular ∧
      ∀ z ∈ puncturedHalf D.puncture,
        HasDerivAt (fun t : ℝ => D.toFun (z + t))
          (complexFrame J (D.toFun z) (D.translationField z)) 0 ∧
        HasDerivAt (fun t : ℝ => D.toFun (Real.exp t • z))
          (complexFrame J (D.toFun z) (D.scalingField z)) 0 ∧
        HasDerivAt (fun t : ℝ => ((D.toFun z).1, Real.exp t • (D.toFun z).2))
          (complexFrame J (D.toFun z) (D.radialField z)) 0 ∧
        ∀ i, ‖z - D.puncture i‖ ≤ D.cutoffRadius →
          D.endVariation (finProdFinEquiv (i, 0)) z = D.radialField z ∧
          D.endVariation (finProdFinEquiv (i, 1)) z = D.translationField z := by
  obtain ⟨K, J, cap, -, -, ⟨-, e, -, he⟩, -, h⟩ := exists_hasSign_unknot
  obtain ⟨E, -, -, hE⟩ := h e he 1
  refine ⟨⟨K, J, cap, E, 1, (hE 1).2 rfl⟩, fun {K J cap D σ} hD =>
    ⟨hD.1.elim fun _ => isRegular_of_isSymmetryFraming, fun z hz => ⟨?_, ?_, ?_, fun i hi => ?_⟩⟩⟩
  · rw [ConeDisc.translationField, complexFrame_frameField D hz]
    have h1 : HasDerivAt (fun t : ℝ => z + t) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_add z
    simpa using hasDerivAt_comp_path D (by simpa using hz) h1 fun t => by
      simpa [upperHalf] using hz.1
  · rw [ConeDisc.scalingField, complexFrame_frameField D hz]
    have h1 : HasDerivAt (fun t : ℝ => Real.exp t • z) z 0 := by
      simpa using (Real.hasDerivAt_exp 0).smul_const z
    simpa using hasDerivAt_comp_path D (by simpa using hz) h1 fun t =>
      (mul_nonneg (Real.exp_pos t).le hz.1).trans_eq (by rw [Complex.smul_im, smul_eq_mul])
  · rw [ConeDisc.radialField, complexFrame_frameField D hz]
    exact (hasDerivAt_const _ _).prodMk (by simpa using (Real.hasDerivAt_exp 0).smul_const _)
  · have h1 (j : Fin 2) : D.endVariation (finProdFinEquiv (i, j)) z =
        if (j : ℕ) = 0 then D.radialField z else D.translationField z := by
      obtain ⟨h2, h3⟩ := Prod.mk.inj (finProdFinEquiv.symm_apply_apply (i, j))
      rw [ConeDisc.endVariation, h2, h3, Real.smoothTransition.one_of_one_le
        (by linarith [(div_le_one (cutoffRadius_spec D).1).2 hi]), one_smul]
    exact ⟨by simp [h1], by simp [h1]⟩

/-- **The dual equations orient the disc.**  There is a disc over an unknot with the sign `1`, for
some capping operators, whose equation is oriented by equations with the values `(1, 0, 0)` on
translation of the domain, `(0, 1, 0)` on its scaling and `(0, 0, 1)` on translation in the
symplectisation. -/
theorem exists_isSymmetryFraming_dual :
    ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase) (cap : ∀ c, CappingOperator J c)
      (D : ConeDisc K J) (Q : Fin 3 → (ℂ → Vec) → ℝ),
      K.IsotopicB Knot.unknot ∧ D.HasSign cap 1 ∧ D.IsSymmetryFraming Q ∧
        (fun i => Q i D.translationField) = ![1, 0, 0] ∧
        (fun i => Q i D.scalingField) = ![0, 1, 0] ∧
        (fun i => Q i D.radialField) = ![0, 0, 1] := by
  obtain ⟨K, J, cap, hK, -, ⟨-, e, -, he⟩, -, h⟩ := exists_hasSign_unknot
  obtain ⟨D, -, -, hD⟩ := h e he 1
  have hD := (hD 1).2 rfl
  obtain ⟨Q, h0, ⟨h1, h2, h3, h4, h5⟩, h6⟩ := hD.1
  set v := ![D.translationField, D.scalingField, D.radialField]
  set A : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j => Q i (v j)
  have hA : IsUnit A.det := h6.ne'.isUnit
  let R (i : Fin 3) (ξ : ℂ → Vec) : ℝ := A⁻¹.mulVec (fun k => Q k ξ) i
  have hR : Matrix.of (fun i j => R i (v j)) = 1 := Matrix.nonsing_inv_mul _ hA
  have h (i) : R i = ∑ k, A⁻¹ i k • Q k := by ext; simp [R, Matrix.mulVec, dotProduct]
  refine ⟨K, J, cap, D, R, hK, hD, ⟨fun i j => by simp [R, h0, Matrix.mulVec, dotProduct],
    ⟨h1, fun i => Set.mem_of_eq_of_mem (h i)
        (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h2 k)),
      fun u hu w hw => (congrArg A⁻¹.mulVec (h3 u hu w hw)).trans (Matrix.mulVec_add _ _ _),
      fun c u hu => (congrArg A⁻¹.mulVec (h4 c u hu)).trans (Matrix.mulVec_smul _ _ _),
      fun f hf y => (existsUnique_congr fun x => and_congr_right fun _ => ?_).2
        (h5 f hf (A.mulVec y))⟩, ?_⟩, ?_, ?_, ?_⟩
  · refine Prod.mk_inj.trans (.trans (and_congr_right fun _ => ?_) Prod.mk_inj.symm)
    change A⁻¹.mulVec (fun k => Q k x.1) + Matrix.mulVec 0 x.2 = y ↔
      (fun k => Q k x.1) + Matrix.mulVec 0 x.2 = A.mulVec y
    simp only [Matrix.zero_mulVec, add_zero]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
    · rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  · rw [IsPositiveOn, hR, Matrix.det_one]
    exact one_pos
  all_goals
    funext i
    first
    | exact (congrFun₂ hR i 0).trans (by fin_cases i <;> rfl)
    | exact (congrFun₂ hR i 1).trans (by fin_cases i <;> rfl)
    | exact (congrFun₂ hR i 2).trans (by fin_cases i <;> rfl)

/-- **The sign does not depend on the choices**, if the chords are nondegenerate.  There are
positive capping operators; each adds with the capping operator of the same chord to the canonical
orientation times a unique sign `τ`; and the sign of a disc can be read off with any equations and
any positive capping operator. -/
theorem _root_.Supplements.hasSign_iff_of_choices (hK : HasMorseChords K) (D : ConeDisc K J)
    (cap : ∀ c : ReebChord K, CappingOperator J c) {Q : Fin 3 → (ℂ → Vec) → ℝ}
    (hQ : D.IsSymmetryFraming Q) {P : ∀ c : ReebChord K, Fin (c.degree + 2) → (ℂ → Vec) → ℝ}
    (hP : ∀ c, (cap c).IsPositive (P c)) :
    (∃ C, IsPositiveCapping J D.positive C) ∧ ∀ C, IsPositiveCapping J D.positive C →
      ∃! τ : ℤˣ, HasCanonicalSign J D.positive C
        (endOperator (cap D.positive).frame (cap D.positive).potential (P D.positive))
        Fin.elim0 τ ∧
      ∀ σ : ℤˣ, D.HasSign cap σ ↔ ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        HasCanonicalSign J D.positive C
          (endOperator (D.cappedFrame cap ε) (D.cappedPotential cap ε) (D.cappedForms Q P ε).get)
          D.endImage (τ * σ) := by
  refine ⟨exists_isPositiveCapping D.cylindrical hK _, fun C hC => ?_⟩
  obtain ⟨p, hp⟩ := hK.exists_hasMorseLinkChords
  have h1 := isCapping_toEndOperator hp.notMem ((cap D.positive).framed (hP _))
  obtain ⟨κ, hκ⟩ := exists_hasCanonicalSign hp h1 hC
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (h1.isCap hp).exists_realisation
  have hτ : HasCanonicalSign J D.positive C (endOperator (cap D.positive).frame
      (cap D.positive).potential (P D.positive)) Fin.elim0 _ :=
    hκ _ Fin.elim0 1 Even.zero (h1.isCap hp).isFramed.isComparable
      (EndProblem.hasSign_self R (h1.isCap hp).isFramed)
  refine ⟨_, ⟨hτ, fun σ => ⟨fun h => ?_, fun ⟨ε₀, hε₀, h⟩ => ?_⟩⟩, fun t ht => ht.1.unique hτ⟩
  · obtain ⟨t, ht, h2⟩ := h.2.2 Q hQ P hP C hC
    exact ht.unique hτ ▸ h2
  · obtain ⟨ε, hε⟩ := nonempty_Ioo.2 hε₀
    have hD : D.IsRigid := by
      have e := hτ.index_add
      have e' := (h ε hε).index_add
      simp only [EndOperator.index, endOperator, ConeDisc.cappedForms, List.length_append,
        List.length_ofFn, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        at e e'
      unfold ConeDisc.IsRigid
      omega
    obtain ⟨σ', h2, -⟩ := D.existsUnique_hasSign hK (isRegular_of_isSymmetryFraming hQ) hD cap
    obtain ⟨t, ht, ε₁, hε₁, h3⟩ := h2.2.2 Q hQ P hP C hC
    obtain rfl := ht.unique hτ
    obtain ⟨ε, hε⟩ := nonempty_Ioo.2 (lt_min hε₀ hε₁)
    exact mul_left_cancel ((h ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).unique
      (h3 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩)) ▸ h2

end KnotContact.DiscOrientationSanity

end
