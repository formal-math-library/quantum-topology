/-
Coordinates of the structures of a linearised equation on the strip.
-/
import Canon.Lemmas.FloerAnalysis.LP.WeakStrip
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori
import Canon.Lemmas.FloerAnalysis.TR.GaugeFamily
import Canon.Lemmas.FloerAnalysis.TR.StructureGauge
import Canon.Lemmas.FloerAnalysis.Transverse.AdjointValue

/-!
# Complex coordinates on the strip

Let `J` be a family of complex structures on the strip that carries no real vector to a real vector
at the edges. Fields of maps from `J` to `i` that are real on the real vectors at the edges take
weak solutions of `∂y/∂s + J ∂y/∂t + B y = 0` to weak solutions of an equation with `i` in the place
of `J`. Near the edges, the coordinates `Im (J v) + i Im v` determine a vector, with uniform bounds.
Inside, coordinates cut off near the edges do, so no frame is needed.

## Main definitions

* `FloerAnalysis.Transverse.IsComplexCoordinate`: such fields of maps.
* `FloerAnalysis.Transverse.edgeCoordinate`: the maps `Im (J v) + i Im v`.

## Main results

* `FloerAnalysis.Transverse.IsComplexCoordinate.isRealWeakSolution`: the equation of the image.
* `FloerAnalysis.Transverse.exists_edgeInverse`: the inverse of the coordinates near the edges.
-/

open FloerAnalysis.Gauge FloerAnalysis.LP FloerAnalysis.TR HeegaardFloer MeasureTheory Set Topology
open FloerAnalysis.TorusChart (coordIm)
open Complex (I)
open scoped ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Transverse

variable {d : ℕ} {J B Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {y : ℝ × ℝ → Fin d → ℂ}

/-- The derivative of a field of maps from `J` to `i`. -/
private theorem fderivWithin_apply_add (hJ : ContDiffOn ℝ ∞ J strip) (hQ : ContDiffOn ℝ ∞ Q strip)
    (hQJ : ∀ x ∈ strip, ∀ v, Q x (J x v) = I • Q x v) {x : ℝ × ℝ} (hx : x ∈ strip) (u : ℝ × ℝ)
    (v : Fin d → ℂ) : fderivWithin ℝ Q strip x u (J x v) + Q x (fderivWithin ℝ J strip x u v) =
      I • fderivWithin ℝ Q strip x u v := by
  have h1 := (hQ.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have h2 := (hJ.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have h3 := h1.clm_apply (h2.clm_apply (hasFDerivWithinAt_const v x strip))
  have h4 := (h1.clm_apply (hasFDerivWithinAt_const v x strip)).const_smul I
  have h5 := congrArg (fun L : ℝ × ℝ →L[ℝ] (Fin d → ℂ) => L u)
    ((uniqueDiffOn_strip x hx).eq h3 (h4.congr (fun z hz => hQJ z hz v) (hQJ x hx v)))
  simpa [add_comm] using h5

/-- The term of order zero in the equation of the image of a solution under a field of maps. -/
def imageTerm (B Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  fderivWithin ℝ Q strip x (1, 0) + I • fderivWithin ℝ Q strip x (0, 1) - (Q x).comp (B x)

/-- **The image of a weak solution** under a field of maps from `J` to `i`, real on the edges, is a
weak solution with real values on the edges. -/
theorem isRealWeakSolution_apply (hJ : ContDiffOn ℝ ∞ J strip) (hB : ContinuousOn B strip)
    (hQ : ContDiffOn ℝ ∞ Q strip) (hQJ : ∀ x ∈ strip, ∀ v, Q x (J x v) = I • Q x v)
    (hQr : ∀ t : ℝ, ∀ v ∈ realVectors d, Q (0, t) v ∈ realVectors d ∧ Q (1, t) v ∈ realVectors d)
    (hf : MemLp (fun x => Q x (y x)) 2 (volume.restrict strip))
    (hh : MemLp (fun x => imageTerm B Q x (y x)) 2 (volume.restrict strip))
    (h : ∀ w g, IsAdjointTest (fun η q => fderiv ℝ η q (1, 0) + J q (fderiv ℝ η q (0, 1)) +
      B q (η q)) w g → ∫ q in strip, g q (y q) = 0) :
    IsRealWeakSolution (fun x => Q x (y x)) fun x => imageTerm B Q x (y x) := by
  obtain ⟨P, hP, hPQ⟩ : ∃ P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiff ℝ ∞ P ∧
      ∀ x ∈ strip, P x = Q x ∧ fderiv ℝ P x = fderivWithin ℝ Q strip x := exists_extension_strip hQ
  intro ψ hψ hψc e
  have hψd (u : ℝ × ℝ) : Continuous fun x => fderiv ℝ ψ x u :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : IntegrableOn (fun x => ψ x • imageTerm B Q x (y x) + fderiv ℝ ψ x (1, 0) • Q x (y x) +
      I • (fderiv ℝ ψ x (0, 1) • Q x (y x))) strip :=
    ((integrableOn_smul_of_memLp hψ.continuous hψc hh).add (integrableOn_smul_of_memLp (hψd _)
      (hψc.fderiv_apply (𝕜 := ℝ) _) hf)).add ((integrableOn_smul_of_memLp (hψd _)
        (hψc.fderiv_apply (𝕜 := ℝ) _) hf).smul I)
  have key (l : (Fin d → ℂ) →L[ℝ] ℝ) (hl : ∀ t : ℝ, ∀ v ∈ realVectors d,
      ψ (0, t) * l (Q (0, t) v) = 0 ∧ ψ (1, t) * l (Q (1, t) v) = 0) : l e = 0 := by
    have h0 (t : ℝ) : ((0 : ℝ), t) ∈ strip ∧ ((1 : ℝ), t) ∈ strip := by simp [strip]
    have h1 := h _ _ (isAdjointTest_adjointValue (w := fun x => ψ x • l.comp (P x))
      (hJ.of_le (by simp)) hB (hψ.smul (contDiff_const.clm_comp hP)) hψc.smul_right fun t v hv => by
        simpa [(hPQ _ (h0 t).1).1, (hPQ _ (h0 t).2).1] using hl t v hv)
    refine (l.integral_comp_comm hi).symm.trans (neg_eq_zero.1 (Eq.trans ?_ h1))
    rw [← integral_neg]
    refine setIntegral_congr_fun CR.measurableSet_strip fun x hx => ?_
    have h2 (u : ℝ × ℝ) : fderiv ℝ (fun x => ψ x • l.comp (P x)) x u =
        ψ x • l.comp (fderivWithin ℝ Q strip x u) + fderiv ℝ ψ x u • l.comp (Q x) := by
      have h3 := (hψ.differentiable (by simp) x).hasFDerivAt.smul
        ((hasFDerivAt_const l x).clm_comp (hP.differentiable (by simp) x).hasFDerivAt)
      rw [(hPQ x hx).1, (hPQ x hx).2] at h3
      refine (congrArg (fun L : ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ => L u) h3.fderiv).trans ?_
      ext v
      simp
    have h3 := fderivWithin_apply_add hJ hQ hQJ hx (0, 1) (y x)
    simp only [adjointValue, h2, (hPQ x hx).1, imageTerm, add_apply, sub_apply, neg_apply,
      smul_apply, ContinuousLinearMap.comp_apply, hQJ x hx, map_add, map_sub, ← h3, smul_eq_mul,
      smul_comm I, map_smul]
    ring
  have him (k : Fin d) : (e k).im = 0 :=
    key (Complex.imCLM.comp (.proj k)) fun t v hv => by
      simp [(hQr t v hv).1 k, (hQr t v hv).2 k]
  refine ⟨him, fun hs => funext fun k => Complex.ext ?_ (him k)⟩
  have h1 (s t : ℝ) (hs' : s = 0 ∨ s = 1) : ψ (s, t) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => by
      have h2 : 0 < s ∧ s < 1 := (hs h).1
      rcases hs' with rfl | rfl
      exacts [h2.1.false, h2.2.false]
  exact key (Complex.reCLM.comp (.proj k)) fun t v hv => by simp [h1]

/-- A field of maps from the structures `J` to `i` with bounded derivatives, which are real on the
real vectors at the edges. -/
structure IsComplexCoordinate (J Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  bounds : HasUniformDerivBounds ⊤ (fun _ : Unit => Q) strip
  apply_apply (x : ℝ × ℝ) (hx : x ∈ strip) (v : Fin d → ℂ) : Q x (J x v) = I • Q x v
  apply_mem (t : ℝ) (v : Fin d → ℂ) (hv : v ∈ realVectors d) :
    Q (0, t) v ∈ realVectors d ∧ Q (1, t) v ∈ realVectors d

/-- The coordinates `Im (J v) + i Im v`. -/
def edgeCoordinate (J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (imagPart d).comp J + I • imagPart d

theorem edgeCoordinate_apply (J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (v : Fin d → ℂ) (k : Fin d) :
    edgeCoordinate J v k = (J v k).im + I * (v k).im := by
  simp [edgeCoordinate]

theorem isComplexCoordinate_edgeCoordinate
    (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    (hsq : ∀ x ∈ strip, ∀ v, J x (J x v) = -v) :
    IsComplexCoordinate J fun x => edgeCoordinate (J x) where
  bounds := (hJ.clm_comp (ContinuousLinearMap.compL ℝ _ _ _ (imagPart d)) uniqueDiffOn_strip).add
    (.of_const fun _ => le_rfl) uniqueDiffOn_strip
  apply_apply x hx v := by
    ext k
    simp [edgeCoordinate, hsq x hx, mul_add, ← mul_assoc, add_comm]
  apply_mem t v hv := by
    constructor <;> intro k <;> simp [edgeCoordinate_apply, hv k]

/-- Coordinates that are zero at the edges. -/
theorem isComplexCoordinate_cutoff (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    (hsq : ∀ x ∈ strip, ∀ v, J x (J x v) = -v) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (h0 : ρ 0 = 0) (h1 : ρ 1 = 0) (P : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    IsComplexCoordinate J fun x => ρ x.1 • (P - I • P.comp (J x)) where
  bounds := by
    have h2 := hJ.clm_comp (ContinuousLinearMap.compL ℝ (Fin d → ℂ) _ _ ((mulI d).comp P))
      uniqueDiffOn_strip
    have h3 : HasUniformDerivBounds ⊤ (fun (_ : Unit) (_ : ℝ × ℝ) => P) strip :=
      .of_const fun _ => le_rfl
    exact (hasUniformDerivBounds_comp_fst hρ.contDiffOn).bilinear (h3.sub h2 uniqueDiffOn_strip)
      (.lsmul ℝ ℝ) uniqueDiffOn_strip
  apply_apply x hx v := by
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, hsq x hx, map_neg]
    rw [smul_comm I, smul_sub I, smul_smul, Complex.I_mul_I]
    simp [add_comm]
  apply_mem t v hv := by simp [h0, h1, realVectors]

/-- Near the edges these coordinates determine a vector. -/
theorem exists_norm_le_edgeCoordinate (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    {k : ℝ} (hinj : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖coordIm d v‖ + ‖coordIm d (J x v)‖)) :
    ∃ r > 0, ∃ K : ℝ, ∀ x ∈ strip, x.1 * (1 - x.1) ≤ r → ∀ v,
      ‖v‖ ≤ K * ‖edgeCoordinate (J x) v‖ := by
  obtain ⟨M, hM1, hM⟩ := hJ.exists_forall_le 1 le_top
  have hk : 0 < |k| * M + 1 := by positivity
  refine ⟨1 / (4 * (|k| * M + 1)), by positivity, 4 * |k|, fun x hx hxr v => ?_⟩
  -- the nearest point of the edges
  obtain ⟨s, hs, hsx⟩ : ∃ s : ℝ, (s = 0 ∨ s = 1) ∧ |x.1 - s| ≤ 2 * (x.1 * (1 - x.1)) := by
    have h0 : 0 ≤ x.1 ∧ x.1 ≤ 1 := hx.1
    rcases le_total x.1 (1 / 2) with h | h
    · refine ⟨0, .inl rfl, ?_⟩
      rw [sub_zero, abs_of_nonneg h0.1]
      nlinarith
    · refine ⟨1, .inr rfl, ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h0.2)]
      nlinarith
  have hs' : (s, x.2) ∈ strip := ⟨by rcases hs with rfl | rfl <;> simp, trivial⟩
  have h1 : ‖J (s, x.2) - J x‖ ≤ M * |x.1 - s| := by
    have h2 := Convex.norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (f := J) (C := M)
      ((hJ.1 ()).differentiableOn (by simp)) (fun z hz => by
        have h3 := hM 1 le_rfl () z hz
        rwa [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip z hz)] at h3)
      ((convex_Icc 0 1).prod convex_univ) hx hs'
    refine h2.trans_eq (congrArg (M * ·) ?_)
    rw [Prod.norm_def]
    simp [abs_sub_comm s]
  have h2 : ‖coordIm d v‖ ≤ ‖edgeCoordinate (J x) v‖ ∧
      ‖coordIm d (J x v)‖ ≤ ‖edgeCoordinate (J x) v‖ := by
    constructor <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_ <;>
      refine le_trans ?_ (norm_le_pi_norm _ j) <;> rw [edgeCoordinate_apply]
    · simpa using! Complex.abs_im_le_norm (((J x v j).im : ℂ) + I * (v j).im)
    · simpa using! Complex.abs_re_le_norm (((J x v j).im : ℂ) + I * (v j).im)
  have h3 (v : Fin d → ℂ) : ‖coordIm d v‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      (Complex.abs_im_le_norm _).trans (norm_le_pi_norm v j)
  have h4 : ‖coordIm d (J (s, x.2) v)‖ ≤
      ‖edgeCoordinate (J x) v‖ + M * (2 * (x.1 * (1 - x.1))) * ‖v‖ := by
    have h5 : J (s, x.2) v = J x v + (J (s, x.2) - J x) v := by simp
    rw [h5, map_add]
    refine (norm_add_le _ _).trans (add_le_add h2.2 ((h3 _).trans ?_))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (h1.trans (mul_le_mul_of_nonneg_left hsx (zero_le_one.trans hM1))) (norm_nonneg v))
  have h5 : |k| * M * (2 * (x.1 * (1 - x.1))) ≤ 1 / 2 := by
    have h6 := (le_div_iff₀ (by positivity)).1 hxr
    have h7 : 0 ≤ x.1 * (1 - x.1) := mul_nonneg hx.1.1 (sub_nonneg.2 hx.1.2)
    nlinarith
  have h6 : ‖v‖ ≤ |k| * (‖edgeCoordinate (J x) v‖ + (‖edgeCoordinate (J x) v‖ +
      M * (2 * (x.1 * (1 - x.1))) * ‖v‖)) := (hinj _ hs' hs v).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self k) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (add_le_add h2.1 h4) (abs_nonneg k)))
  nlinarith [mul_le_mul_of_nonneg_right h5 (norm_nonneg v)]

/-- **Inverse coordinates**: cut off away from the edges, the inverse of the coordinates there is a
smooth field on the strip, bounded with its derivative. -/
theorem exists_edgeInverse (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    (hsq : ∀ x ∈ strip, ∀ v, J x (J x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖coordIm d v‖ + ‖coordIm d (J x v)‖)) :
    ∃ (ρ : ℝ → ℝ) (E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (C : ℝ), ContDiff ℝ ∞ ρ ∧
      ρ 0 = 0 ∧ ρ 1 = 0 ∧ ContDiffOn ℝ ∞ E strip ∧
      (∀ x ∈ strip, ‖E x‖ ≤ C ∧ ‖fderivWithin ℝ E strip x‖ ≤ C) ∧
      ∀ x ∈ strip, ∀ v, E x (edgeCoordinate (J x) v) = (1 - ρ x.1) • v := by
  obtain ⟨r, hr, K, hK⟩ := exists_norm_le_edgeCoordinate hJ hinj
  have hG := (isComplexCoordinate_edgeCoordinate hJ hsq).bounds
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => edgeCoordinate (J x)
  let ρ (s : ℝ) : ℝ := Real.smoothTransition (2 * (s * (1 - s)) / r - 1)
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hu (x : ℝ × ℝ) (hx : x ∈ strip) (hxr : x.1 * (1 - x.1) ≤ r) : IsUnit (G x) :=
    isUnit_of_injective fun v hv => norm_le_zero_iff.1 ((hK x hx hxr v).trans_eq (by
      rw [show edgeCoordinate (J x) v = 0 from hv, norm_zero, mul_zero]))
  have hρ1 (s : ℝ) (hs : r ≤ s * (1 - s)) : ρ s = 1 := Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hr]
    linarith)
  have hρ01 (s : ℝ) : |1 - ρ s| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Real.smoothTransition.nonneg (2 * (s * (1 - s)) / r - 1),
      Real.smoothTransition.le_one (2 * (s * (1 - s)) / r - 1)]
  let E (x : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (1 - ρ x.1) • Ring.inverse (G x)
  have hnear (x : ℝ × ℝ) (hxr : r < x.1 * (1 - x.1)) : ∀ᶠ z in 𝓝[strip] x, E z = 0 :=
    mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset ((isOpen_lt continuous_const
      (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * (1 - z.1))).mem_nhds hxr) fun z hz =>
        show (1 - ρ z.1) • Ring.inverse (G z) = 0 by
          rw [hρ1 z.1 (le_of_lt hz), sub_self]; exact zero_smul ℝ (Ring.inverse (G z)))
  have hE : ContDiffOn ℝ ∞ E strip := fun x hx => by
    rcases le_or_gt (x.1 * (1 - x.1)) r with h | h
    · obtain ⟨g, hg⟩ := hu x hx h
      have h1 := contDiffAt_ringInverse ℝ g (n := ∞)
      rw [hg] at h1
      exact (contDiff_const.sub (hρ.comp contDiff_fst)).contDiffWithinAt.smul
        (h1.comp_contDiffWithinAt x ((hG.1 ()) x hx))
    · exact contDiffWithinAt_const.congr_of_eventuallyEq (hnear x h)
        ((hnear x h).self_of_nhdsWithin hx)
  have hEG (x : ℝ × ℝ) (hx : x ∈ strip) (v : Fin d → ℂ) : E x (G x v) = (1 - ρ x.1) • v := by
    rcases le_or_gt (x.1 * (1 - x.1)) r with h | h
    · have h1 := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v)
        (Ring.inverse_mul_cancel _ (hu x hx h))
      exact congrArg ((1 - ρ x.1) • ·) h1
    · simp [E, hρ1 x.1 h.le]
  -- the bounds
  obtain ⟨M, hM1, hM⟩ := hG.exists_forall_le 1 le_top
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hρ.continuous_deriv (by simp)).continuousOn
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (by simp))
  have hinv (x : ℝ × ℝ) (hx : x ∈ strip) (hxr : x.1 * (1 - x.1) ≤ r) (w : Fin d → ℂ) :
      ∃ v, G x v = w ∧ ‖v‖ ≤ |K| * ‖w‖ := by
    have h1 : G x (Ring.inverse (G x) w) = w := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
      L w) (Ring.mul_inverse_cancel _ (hu x hx hxr))
    refine ⟨_, h1, (hK x hx hxr _).trans ?_⟩
    rw [show edgeCoordinate (J x) (Ring.inverse (G x) w) = w from h1]
    exact mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg w)
  have hE1 (x : ℝ × ℝ) (hx : x ∈ strip) : ‖E x‖ ≤ |K| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg K) fun w => ?_
    rcases le_or_gt (x.1 * (1 - x.1)) r with h | h
    · obtain ⟨v, rfl, hv⟩ := hinv x hx h w
      rw [hEG x hx, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg v) (hρ01 _)).trans hv
    · rw [(hnear x h).self_of_nhdsWithin hx]
      simpa using mul_nonneg (abs_nonneg K) (norm_nonneg w)
  refine ⟨ρ, E, |K| + (R + |K| * M) * |K|, hρ, ?_, ?_, hE, fun x hx => ⟨(hE1 x hx).trans
    (le_add_of_nonneg_right (by positivity)), ?_⟩, hEG⟩
  · exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  · exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rcases le_or_gt (x.1 * (1 - x.1)) r with h | h
    · obtain ⟨v, rfl, hv⟩ := hinv x hx h w
      have h1 : fderivWithin ℝ E strip x u (G x v) =
          -(deriv ρ x.1 * u.1) • v - E x (fderivWithin ℝ G strip x u v) := by
        have h2 := ((hE.differentiableOn (by simp) x hx).hasFDerivWithinAt).clm_apply
          ((((hG.1 ()).differentiableOn (by simp) x hx).hasFDerivWithinAt).clm_apply
            (hasFDerivWithinAt_const v x strip))
        have h3 : HasFDerivWithinAt (fun z : ℝ × ℝ => (1 - ρ z.1) • v)
            ((-(deriv ρ x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight v) strip x :=
          ((((hρ.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x
            hasFDerivAt_fst).const_sub 1).smul_const v |>.hasFDerivWithinAt
        have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] (Fin d → ℂ) => L u)
          ((uniqueDiffOn_strip x hx).eq h2 (h3.congr (fun z hz => hEG z hz v) (hEG x hx v)))
        refine eq_sub_of_add_eq (Eq.trans ?_ (h4.trans ?_))
        · simp [add_comm]
        · simp
      have h5 : ‖fderivWithin ℝ G strip x‖ ≤ M := by
        have h6 := hM 1 le_rfl () x hx
        rwa [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip x hx)] at h6
      rw [h1]
      calc _ ≤ R * ‖u‖ * ‖v‖ + |K| * (M * ‖u‖ * ‖v‖) := by
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, norm_neg, norm_mul]
              exact mul_le_mul_of_nonneg_right (mul_le_mul (hR _ hx.1) (norm_fst_le u)
                (norm_nonneg _) hR0) (norm_nonneg v)
            · refine (ContinuousLinearMap.le_of_opNorm_le _ (hE1 x hx) _).trans
                (mul_le_mul_of_nonneg_left ?_ (abs_nonneg K))
              exact ContinuousLinearMap.le_of_opNorm_le _
                (ContinuousLinearMap.le_of_opNorm_le _ h5 u) v
        _ = (R + |K| * M) * ‖u‖ * ‖v‖ := by ring
        _ ≤ (R + |K| * M) * ‖u‖ * (|K| * ‖G x v‖) := by gcongr
        _ = 0 * ‖u‖ * ‖G x v‖ + (R + |K| * M) * |K| * ‖u‖ * ‖G x v‖ := by ring
        _ ≤ |K| * ‖u‖ * ‖G x v‖ + (R + |K| * M) * |K| * ‖u‖ * ‖G x v‖ := by gcongr; positivity
        _ = _ := by ring
    · rw [(show E =ᶠ[𝓝[strip] x] fun _ => 0 from hnear x h).fderivWithin_eq
        ((hnear x h).self_of_nhdsWithin hx)]
      simpa using mul_nonneg (by positivity : 0 ≤ (|K| + (R + |K| * M) * |K|) * ‖u‖) (norm_nonneg w)

/-- A bounded field of maps keeps the integrability. -/
theorem memLp_apply {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContinuousOn A strip)
    {C : ℝ} (hC : ∀ x ∈ strip, ‖A x‖ ≤ C) {q : ℝ≥0∞} (hy : MemLp y q (volume.restrict strip)) :
    MemLp (fun x => A x (y x)) q (volume.restrict strip) := by
  refine hy.of_le_mul (c := C) ((ContinuousLinearMap.id ℝ
    ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).aestronglyMeasurable_comp₂
      (hA.aestronglyMeasurable CR.measurableSet_strip) hy.1) ?_
  filter_upwards [CR.ae_mem_strip] with x hx
  exact (A x).le_of_opNorm_le (hC x hx) _

/-- A field of maps with bounded derivatives keeps the integrability. -/
theorem memLp_apply_of_bounds {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : HasUniformDerivBounds ⊤ (fun _ : Unit => A) strip) {q : ℝ≥0∞}
    (hy : MemLp y q (volume.restrict strip)) :
    MemLp (fun x => A x (y x)) q (volume.restrict strip) := by
  obtain ⟨C, hC⟩ := hA.2 0 le_top
  exact memLp_apply (hA.1 ()).continuousOn
    (fun x hx => (norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (f := A)).symm.trans_le (hC () x hx)) hy

/-- The derivative of a field of maps with bounded derivatives along a vector has them. -/
theorem hasUniformDerivBounds_fderivWithin_apply
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : HasUniformDerivBounds ⊤ (fun _ : Unit => A) strip) (u : ℝ × ℝ) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => fun x => fderivWithin ℝ A strip x u) strip :=
  (hA.fderivWithin uniqueDiffOn_strip (by simp)).clm_comp (.apply ℝ _ u) uniqueDiffOn_strip

/-- The image of a weak solution in complex coordinates. -/
theorem IsComplexCoordinate.isRealWeakSolution (hQ : IsComplexCoordinate J Q)
    (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip)
    (hy : MemLp y 2 (volume.restrict strip))
    (h : ∀ w g, IsAdjointTest (fun η q => fderiv ℝ η q (1, 0) + J q (fderiv ℝ η q (0, 1)) +
      B q (η q)) w g → ∫ q in strip, g q (y q) = 0) :
    ∃ g : ℝ × ℝ → Fin d → ℂ, IsRealWeakSolution (fun x => Q x (y x)) g ∧
      ∀ q : ℝ≥0∞, MemLp y q (volume.restrict strip) →
        MemLp (fun x => Q x (y x)) q (volume.restrict strip) ∧
        MemLp g q (volume.restrict strip) := by
  have hd := hasUniformDerivBounds_fderivWithin_apply hQ.bounds
  have h1 := (hd (0, 1)).clm_comp (ContinuousLinearMap.compL ℝ (Fin d → ℂ) _ _ (mulI d))
    uniqueDiffOn_strip
  have h2 := hQ.bounds.bilinear hB (ContinuousLinearMap.compL ℝ (Fin d → ℂ) _ _) uniqueDiffOn_strip
  have hT : HasUniformDerivBounds ⊤ (fun _ : Unit => imageTerm B Q) strip :=
    ((hd (1, 0)).add h1 uniqueDiffOn_strip).sub h2 uniqueDiffOn_strip
  exact ⟨_, isRealWeakSolution_apply (hJ.1 ()) (hB.1 ()).continuousOn (hQ.bounds.1 ())
    hQ.apply_apply hQ.apply_mem (memLp_apply_of_bounds hQ.bounds hy)
    (memLp_apply_of_bounds hT hy) h,
    fun q hq => ⟨memLp_apply_of_bounds hQ.bounds hq, memLp_apply_of_bounds hT hq⟩⟩

end FloerAnalysis.Transverse
