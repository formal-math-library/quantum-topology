/-
Curves with boundary on the conormal of a plane circle lie above or below the plane.
-/
import Canon.Lemmas.BareCurves.BoundaryTurns
import Canon.Lemmas.BareCurves.Brane.Embedding
import Canon.Lemmas.BareCurves.Disc.Frame
import Canon.Lemmas.BareCurves.Disc.Height
import Canon.Lemmas.BareCurves.Path.PhaseSlope
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Curves above and below the plane of a circle

Let a curve in the cotangent bundle of three-space have its boundary on the shifted conormal of a
plane circle.  If the part `(y₀, y₁)` of its covectors has no zeros, then its turns along the
boundary are those of the circle, and the area of the curve is zero.  So the height `y₂` of a
holomorphic curve is not small.

## Main results

* `BareCurves.area_eq_zero_of_forall_ne`
* `BareCurves.lt_abs_of_isHolomorphic_slope`
-/

open Complex KnotContact Manifold Set SkeinCount TopologicalSpace
open FurtherProofs.OoguriVafa
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The equations of the conormal of the circle. -/
theorem eq_of_mem_knotConormal_planeCircle {β : ℝ} {q : Phase}
    (hq : q ∈ knotConormal planeCircle fun _ => β) :
    q.1 0 ^ 2 + q.1 1 ^ 2 = 1 ∧ q.1 2 = 0 ∧ q.1 0 * q.2 1 - q.1 1 * q.2 0 = β := by
  obtain ⟨t, ht, h⟩ := hq
  rw [deriv_planeCircle] at h
  rw [← ht, planeCircle_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_three] at h ⊢
  linarith

/-- **The area is zero** for a curve with boundary on the conormal of the circle if the part of its
covectors in the plane has no zeros. -/
theorem area_eq_zero_of_forall_ne {β : ℝ} (hβ : β ≠ 0)
    {u : BareMap (knotConormal planeCircle fun _ => β)}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun)
    (h0 : ∀ p, (u.toFun p).2 0 ≠ 0 ∨ (u.toFun p).2 1 ≠ 0) : area u phase = 0 := by
  let x (i) : Phase →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (.fst ℝ Space Space)
  let y (i) : Phase →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (.snd ℝ Space Space)
  have hb (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) :
      x 0 (u.toFun p) ^ 2 + x 1 (u.toFun p) ^ 2 = 1 ∧ x 2 (u.toFun p) = 0 ∧
        x 0 (u.toFun p) * y 1 (u.toFun p) - x 1 (u.toFun p) * y 0 (u.toFun p) = β :=
    eq_of_mem_knotConormal_planeCircle (u.mapsTo_boundary hp)
  let X : Phase →L[ℝ] ℂ := equivRealProdCLM.symm.toContinuousLinearMap.comp ((x 0).prod (x 1))
  let Y : Phase →L[ℝ] ℂ := equivRealProdCLM.symm.toContinuousLinearMap.comp ((y 0).prod (y 1))
  let c (q : Phase) : ℂ := (x 0 q * y 0 q + x 1 q * y 1 q : ℝ) + β * I
  have hc (q) : c q ≠ 0 := fun h => hβ (by simpa [c] using congrArg im h)
  -- a function without zeros that is `x` on the boundary
  let W (q : Phase) : ℂ := Y q * (c q)⁻¹
  have hW : ContDiff ℝ ∞ W := Y.contDiff.mul (ContDiff.inv ((ofRealCLM.contDiff.comp
    (((x 0).contDiff.mul (y 0).contDiff).add ((x 1).contDiff.mul (y 1).contDiff))).add
      contDiff_const) hc)
  have hWX (q) (hq : q ∈ (𝓡∂ 2).boundary u.carrier) : W (u.toFun q) = X (u.toFun q) := by
    obtain ⟨h4, -, h5⟩ := hb q hq
    refine (div_eq_mul_inv _ _).symm.trans ((div_eq_iff (hc _)).2 (Complex.ext ?_ ?_))
    · rw [mul_re]
      change y 0 _ = x 0 _ * _ - x 1 _ * _
      simp only [c, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, add_im, mul_im]
      linear_combination -y 0 (u.toFun q) * h4 - x 1 (u.toFun q) * h5
    · rw [mul_im]
      change y 1 _ = x 0 _ * _ + x 1 _ * _
      simp only [c, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, add_im, mul_im]
      linear_combination -y 1 (u.toFun q) * h4 + x 0 (u.toFun q) * h5
  let B : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (.snd ℝ Space Space) (.fst ℝ Space Space)
  have hB (v w : Phase) : B v w = y 0 v * x 0 w + y 1 v * x 1 w + y 2 v * x 2 w := by
    change ⟪v.2, w.1⟫ = _
    simp [PiLp.inner_apply, Fin.sum_univ_three, x, y, mul_comm]
  have hBu (p j) : partialDeriv (B ∘ u.toFun) j p = B (partialDeriv u.toFun j p) := by
    have h1 := partialDeriv_comp_fderiv (f := u.toFun) (p := p) B.differentiableAt
      (hu.mdifferentiableAt (by simp)) j
    rwa [B.fderiv] at h1
  obtain ⟨a, ha, hav, had⟩ := exists_oneForm hu (B.contDiff.contMDiff.comp hu)
  obtain ⟨b, hb', -, hbv, hbd, -⟩ := exists_angularForm (f := fun p => W (u.toFun p))
    (hW.contMDiff.comp hu) fun p => mul_ne_zero (fun h => (h0 p).elim
      (fun h' => h' (congrArg re h)) fun h' => h' (congrArg im h)) (inv_ne_zero (hc _))
  refine (integral_congr_density ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero
    phase).1.pullback hu).continuousInCharts
      (ha.add (hb'.const_smul (-β))).extDeriv.continuousInCharts fun p => ?_).trans
        (integral_extDeriv_eq_zero_of_boundary (ha.add (hb'.const_smul (-β))) fun p hp => ?_)
  · rw [Manifold.extDeriv_add ha (hb'.const_smul (-β)), Manifold.extDeriv_smul]
    refine Eq.trans ?_ (congrArg₂ (· + -β * ·) (had p) (hbd p)).symm
    rw [hBu, hBu, mul_zero, add_zero]
    exact (areaDensity_phase u p).trans (phaseForm_apply _ _)
  · have h2 : a p ![EuclideanSpace.single 1 (1 : ℝ)] = _ := hav p 1
    have h3 : b p ![EuclideanSpace.single 1 (1 : ℝ)] = _ := hbv p 1
    refine (congrArg₂ (· + -β * ·) h2 h3).trans ?_
    have hWd := hW.differentiable (by simp) (u.toFun p)
    have h4 := fderiv_partialDeriv_eq_zero hu (A := fun q => W q - X q)
      (fun q hq => sub_eq_zero.2 (hWX q hq)) hp (hWd.sub X.differentiableAt)
    rw [fderiv_fun_sub hWd X.differentiableAt, X.fderiv] at h4
    have h5 := fderiv_partialDeriv_eq_zero hu (A := fun q => x 0 q ^ 2 + x 1 q ^ 2)
      (fun q hq => (hb q hq).1) hp (by fun_prop)
    have h6 := fderiv_partialDeriv_eq_zero hu (fun q hq => (hb q hq).2.1) hp (x 2).differentiableAt
    rw [(x 2).fderiv] at h6
    rw [(((x 0).hasFDerivAt.pow 2).fun_add ((x 1).hasFDerivAt.pow 2)).fderiv] at h5
    simp only [add_apply, smul_apply, smul_eq_mul] at h5
    rw [partialDeriv_comp_fderiv hWd (hu.mdifferentiableAt (by simp)),
      show fderiv ℝ W _ _ = _ from sub_eq_zero.1 h4, hWX p hp]
    obtain ⟨h7, -, h8⟩ := hb p hp
    change B _ _ + _ = _
    rw [hB, h6, div_im]
    change _ + -β * (x 1 _ * x 0 _ / normSq (X (u.toFun p)) -
      x 0 _ * x 1 _ / normSq (X (u.toFun p))) = 0
    rw [show normSq (X (u.toFun p)) = 1 from (normSq_apply _).trans (by rw [← sq, ← sq]; exact h7)]
    generalize partialDeriv u.toFun 1 p = v at h5 ⊢
    generalize u.toFun p = q at *
    linear_combination (x 0 q * x 1 v - x 1 q * x 0 v) * h8 -
      (y 0 q * x 0 v + y 1 q * x 1 v) * h7 + (x 0 q * y 0 q + x 1 q * y 1 q) / 2 * h5

/-- **The height is not small** on a holomorphic curve with boundary on the conormal of the
circle. -/
theorem lt_abs_of_isHolomorphic_slope {β h κ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hκ : 0 < κ)
    {J : EndoField Phase Phase} (hJ : ∀ q, h ≤ ‖q.2‖ → J q = slopeStructure (κ * ‖q.2‖))
    {u : BareMap (range (circleBrane β))} (hu : u.IsHolomorphic fun _ => J)
    (hu' : ∀ p, 2 * h < ‖(u.toFun p).2‖) (p : u.carrier) : 2 * h < |(u.toFun p).2 2| := by
  have hL (q) (hq : q ∈ (𝓡∂ 2).boundary u.carrier) :
      u.toFun q ∈ knotConormal planeCircle fun _ => β := by
    refine ((isLagrangianEmbedding_phaseBrane (isConormalFrame_planeCircle hβ).1).2.1.subset
      (u.mapsTo_boundary hq)).resolve_left fun h1 => ?_
    have h2 := hu' q
    rw [show (u.toFun q).2 = 0 from h1, norm_zero] at h2
    linarith
  by_contra! hp
  -- a smooth structure that is `J` along the curve
  obtain ⟨G, hG, hG1, hG2, -⟩ := exists_smoothNorm Space hh
  have hG0 (q : Phase) : 0 < κ * G q.2 := mul_pos hκ ((half_pos hh).trans_le (hG2 _))
  let J₀ : EndoField Phase Phase := fun q => slopeStructure (κ * G q.2)
  have hJ₀ : IsAlmostComplexStructure J₀ :=
    (isSmoothFamily_of_contDiff (J := fun q : ℝ × Phase => slopeStructure (κ * G q.2.2))
      (contDiff_slopeStructure (contDiff_const.mul (hG.comp (contDiff_snd.comp contDiff_snd)))
        fun q => (hG0 q.2).ne') (fun q => slopeStructure_slopeStructure (hG0 q.2).ne')
          0).isAlmostComplexStructure
  have hJu (q) : J (u.toFun q) = J₀ (u.toFun q) := by
    have h1 : h ≤ ‖(u.toFun q).2‖ := by linarith [hu' q]
    rw [hJ _ h1, ← hG1 _ h1]
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  let v := part (L' := knotConormal planeCircle fun _ => β) u
    ⟨connectedComponent p, isOpen_connectedComponent⟩ isClosed_connectedComponent
      fun q _ hq => hL q hq
  have hv : v.IsHolomorphic fun _ => J₀ := ⟨(isHolomorphic_part hu).1, fun q =>
    ((isHolomorphic_part hu).2 q).trans
      (congrArg (fun A : Phase →L[ℝ] Phase => A _) (hJu q.1))⟩
  have ht : phase.IsTamed J₀ := ⟨hJ₀, fun q w hw => phaseForm_slopeStructure_pos (hG0 q) hw⟩
  have h1 : 0 < area v phase := integral_pos_of_isHolomorphic hJ₀ ht
    (fun q => phaseForm_slopeStructure (hG0 q).ne') (ε := 0) (by norm_num)
      (fun _ x => isWithin_self ht 0 x _) hv ⟨p, mem_connectedComponent⟩
  refine h1.ne' (area_eq_zero_of_forall_ne hβ.ne' hv.1 fun q => ?_)
  by_contra! h2
  have h3 := hu' q.1
  have h4 : ‖(u.toFun q.1).2‖ = |(u.toFun q.1).2 2| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, show (u.toFun q.1).2 0 = 0 from h2.1,
      show (u.toFun q.1).2 1 = 0 from h2.2]
    simp [Real.sqrt_sq_eq_abs]
  rw [h4, snd_eq_of_slopeStructure hu
    (fun q hq => (eq_of_mem_knotConormal_planeCircle (hL q hq)).2.1)
      (fun q => ⟨_, hG0 (u.toFun q), hJu q⟩) q.2] at h3
  exact h3.not_ge hp

end BareCurves
