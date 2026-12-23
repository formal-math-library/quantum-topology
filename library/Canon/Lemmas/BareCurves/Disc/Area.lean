/-
Lemmas only: the area of curves with boundary on the conormal of a plane circle.
-/
import Canon.Lemmas.BareCurves.BoundaryTurns
import Canon.Lemmas.BareCurves.Brane.Range
import Canon.Lemmas.BareCurves.Disc.Frame
import Canon.Lemmas.EmbeddedContact.Ends.PolynomialWinding
import Canon.Lemmas.EmbeddedContact.Ends.WindingIntegral
import Canon.Lemmas.SkeinCount.Bands.Loops

/-!
# Areas in the cotangent bundle of three-space

## Main results

* `BareCurves.area_phase_eq_sum`: the area is the integral of `y dx` along the boundary.
* `BareCurves.exists_hasWinding_circle`: for the conormal of a circle it is determined by the turns
  of the covectors along the boundary.
* `BareCurves.exists_area_eq_circle`: on the conormal of the circle, shifted by `β`, the areas are
  multiples of `2 π β`.
-/

open Complex EmbeddedContact.Ends KnotContact Manifold Set SkeinCount
open FurtherProofs.OoguriVafa
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The velocity of a curve along a boundary loop. -/
private theorem hasDerivAt_comp_loop {L : Set Phase} {u : BareMap L}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun) {n : ℕ} {γ : Fin n → ℝ → u.carrier}
    (hγ : IsBoundaryLoops γ) (k : Fin n) (t : ℝ) : HasDerivAt (fun t => u.toFun (γ k t))
      (BorderedRiemannSurface.boundarySpeed (γ k) univ t • partialDeriv u.toFun 1 (γ k t)) t := by
  have h1 := (hγ.1 k).1.mdifferentiableAt (x := t) (by simp)
  have h2 := mfderiv_comp t (hu.mdifferentiableAt (x := γ k t) (by simp)) h1
  rw [mfderiv_eq_fderiv] at h2
  have h3 : ContDiff ℝ ∞ fun t => u.toFun (γ k t) :=
    contMDiff_iff_contDiff.1 (hu.comp (hγ.1 k).1)
  refine (h3.differentiable (by simp) t).hasDerivAt.congr_deriv ?_
  rw [← fderiv_apply_one_eq_deriv]
  exact (congrArg (fun T => T (1 : ℝ)) h2).trans ((congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u.toFun
    (γ k t)) (mfderiv_eq_boundarySpeed_smul h1 ((hγ.1 k).2 t).2.1)).trans (map_smul _ _ _))

/-- **The area in the cotangent bundle** is the integral of `y dx` along the boundary. -/
theorem area_phase_eq_sum {L : Set Phase} {u : BareMap L}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun) {n : ℕ} {γ : Fin n → ℝ → u.carrier}
    (hγ : IsBoundaryLoops γ) : area u phase = ∑ k, ∫ t in (0 : ℝ)..1,
      ⟪(u.toFun (γ k t)).2, deriv (fun t => (u.toFun (γ k t)).1) t⟫ := by
  let K : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (.snd ℝ Space Space) (.fst ℝ Space Space)
  have hK (v w : Phase) : K v w = ⟪v.2, w.1⟫ := rfl
  obtain ⟨a, ha, hav, had⟩ := exists_oneForm hu (κ := K ∘ u.toFun) (K.contDiff.contMDiff.comp hu)
  have h1 (j p) : partialDeriv (K ∘ u.toFun) j p = K (partialDeriv u.toFun j p) := by
    have h2 := partialDeriv_comp_fderiv (A := K) (f := u.toFun) (p := p) K.differentiableAt
      (hu.mdifferentiableAt (by simp)) j
    rwa [K.fderiv] at h2
  refine (integral_congr_density (β := Manifold.extDeriv (𝓡∂ 2) a)
    ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero
      phase).1.pullback hu).continuousInCharts ha.extDeriv.continuousInCharts fun p => ?_).trans
    ((integral_extDeriv_eq_sum hγ ha).trans ?_)
  · rw [had, h1, h1, hK, hK]
    refine Eq.trans (congrArg phaseForm (funext fun i => ?_))
      (phaseForm_apply (partialDeriv u.toFun 1 p) (partialDeriv u.toFun 0 p))
    fin_cases i <;> rfl
  · congr! 4 with k - t
    have h2 : a (γ k t) ![EuclideanSpace.single 1 (1 : ℝ)] = _ := (hav (γ k t) 1).trans (hK _ _)
    have h3 := (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_comp_loop hu hγ k t)
    rw [h2]
    refine Eq.trans ?_ (congrArg (inner ℝ (u.toFun (γ k t)).2) h3.deriv.symm)
    exact (real_inner_smul_right _ _ _).symm

/-- The shifted conormal of the circle in coordinates. -/
private theorem mem_knotConormal_planeCircle {β : ℝ} {q : Phase}
    (hq : q ∈ knotConormal planeCircle fun _ => β) :
    q.1 0 ^ 2 + q.1 1 ^ 2 = 1 ∧ q.1 2 = 0 ∧ q.2 1 * q.1 0 - q.2 0 * q.1 1 = β := by
  obtain ⟨t, ht, h⟩ := hq
  have h1 : q.2 = !₂[q.2 0, q.2 1, q.2 2] := by
    ext i
    fin_cases i <;> rfl
  rw [deriv_planeCircle, h1, inner_vec] at h
  rw [← ht, planeCircle_apply]
  refine ⟨by simp, by simp, Eq.trans ?_ h⟩
  simp
  ring

/-- **The plane part of the covectors** of a curve has no zeros on the shifted conormal of the
circle, and its turns along the boundary determine the area. -/
theorem exists_hasWinding_circle {β : ℝ} (hβ : 0 < β) {u : BareMap (range (circleBrane β))}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun)
    (hu' : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, (u.toFun p).2 ≠ 0) {n : ℕ}
    {γ : Fin n → ℝ → u.carrier} (hγ : IsBoundaryLoops γ) : ∃ w : Fin n → ℤ,
      (∀ k, HasWinding (fun t => ⟨(u.toFun (γ k t)).2 0, (u.toFun (γ k t)).2 1⟩) 1 (w k)) ∧
        area u phase = (∑ k, w k : ℤ) * (2 * Real.pi * β) := by
  let q (k : Fin n) (t : ℝ) : Phase := u.toFun (γ k t)
  have hq (k t) : (q k t).1 0 ^ 2 + (q k t).1 1 ^ 2 = 1 ∧ (q k t).1 2 = 0 ∧
      (q k t).2 1 * (q k t).1 0 - (q k t).2 0 * (q k t).1 1 = β :=
    mem_knotConormal_planeCircle (((mem_range_phaseBrane (isConormalFrame_planeCircle hβ).1).1
      (u.mapsTo_boundary ((hγ.1 k).2 t).2.1)).resolve_left (hu' _ ((hγ.1 k).2 t).2.1))
  have hqs (k) : ContDiff ℝ ∞ (q k) := contMDiff_iff_contDiff.1 (hu.comp (hγ.1 k).1)
  let z (k : Fin n) (t : ℝ) : ℂ := ⟨(q k t).1 0, (q k t).1 1⟩
  let f (k : Fin n) (t : ℝ) : ℂ := ⟨(q k t).2 0, (q k t).2 1⟩
  have hz (k) : ContDiff ℝ ∞ (z k) := equivRealProdCLM.symm.contDiff.comp
    (f := fun t => ((q k t).1 0, (q k t).1 1)) (by fun_prop)
  have hf (k) : ContDiff ℝ ∞ (f k) := equivRealProdCLM.symm.contDiff.comp
    (f := fun t => ((q k t).2 0, (q k t).2 1)) (by fun_prop)
  have hz0 (k t) : z k t ≠ 0 := fun h => by
    have h1 : (q k t).1 0 = 0 := congrArg re h
    have h2 : (q k t).1 1 = 0 := congrArg im h
    simpa [h1, h2] using (hq k t).1
  have hp (k) : q k 1 = q k 0 := congrArg u.toFun (by simpa using ((hγ.1 k).2 0).1)
  have hfz (k t) : (f k t / z k t).im = β := by
    rw [← (hq k t).2.2]
    have h1 : normSq (z k t) = 1 := by rw [← (hq k t).1, normSq_mk]; ring
    rw [div_im, h1]
    simp [f, z]
  have hzp (k) : z k 1 = z k 0 := congrArg (fun q : Phase => (⟨q.1 0, q.1 1⟩ : ℂ)) (hp k)
  have hfp (k) : f k 1 = f k 0 := congrArg (fun q : Phase => (⟨q.2 0, q.2 1⟩ : ℂ)) (hp k)
  choose w hw using fun k => exists_hasWinding (hz k).continuous (hz0 k) (hzp k)
  refine ⟨w, fun k => ?_, ?_⟩
  · have h1 (t) : f k t / z k t ∈ slitPlane := .inr ((hfz k t).trans_ne hβ.ne')
    have h2 := (hw k).mul (hasWinding_exp (φ := fun t => log (f k t / z k t)) (T := 1)
      (((hf k).continuous.div (hz k).continuous (hz0 k)).clog h1) (by rw [hzp, hfp]))
    rw [add_zero] at h2
    convert h2 using 2 with t
    rw [exp_log (slitPlane_ne_zero (h1 t)), mul_div_cancel₀ _ (hz0 k t)]
  · rw [area_phase_eq_sum hu hγ, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 (t) : ⟪(q k t).2, deriv (fun t => (q k t).1) t⟫ = β * (deriv (z k) t / z k t).im := by
      obtain ⟨D, hD⟩ : ∃ D, D = deriv (fun t => (q k t).1) t := ⟨_, rfl⟩
      have h2 (i : Fin 3) : HasDerivAt (fun t => (q k t).1 i) (D i) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
          (hD ▸ ((hqs k).fst.differentiable (by simp) t).hasDerivAt)
      have h3 : deriv (z k) t = ⟨D 0, D 1⟩ := (equivRealProdCLM.symm.toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt t ((h2 0).prodMk (h2 1))).deriv
      have h4 : D 2 = 0 := (h2 2).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun t => (hq k t).2.1))
      have h5 := (((h2 0).pow 2).add ((h2 1).pow 2)).unique
        ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (.of_forall fun t => (hq k t).1))
      obtain ⟨h6, -, h7⟩ := hq k t
      have h8 : normSq (z k t) = 1 := by rw [← h6, normSq_mk]; ring
      rw [← hD, h3, div_im, h8, PiLp.inner_apply, Fin.sum_univ_three, h4]
      simp [z] at h5 ⊢
      linear_combination ((q k t).2 0 * (q k t).1 0 + (q k t).2 1 * (q k t).1 1) / 2 * h5 -
        ((q k t).2 0 * D 0 + (q k t).2 1 * D 1) * h6 +
          (D 1 * (q k t).1 0 - D 0 * (q k t).1 1) * h7
    have h2 : ∫ t in (0 : ℝ)..1, ⟪(q k t).2, deriv (fun t => (q k t).1) t⟫ =
        ∫ t in (0 : ℝ)..1, β * (deriv (z k) t / z k t).im := by simp only [h1]
    refine h2.trans ?_
    rw [intervalIntegral.integral_const_mul, (hw k).integral_eq countable_empty
      (g := fun t => (deriv (z k) t / z k t).im) ?_ fun t _ => ⟨deriv (z k) t / z k t, ?_, rfl⟩]
    · ring
    · exact Continuous.intervalIntegrable (continuous_im.comp
        (((hz k).continuous_deriv (by simp)).div (hz k).continuous (hz0 k))) _ _
    · rw [mul_div_cancel₀ _ (hz0 k t)]
      exact ((hz k).differentiable (by simp) t).hasDerivAt

/-- **The areas are multiples of `2 π β`** for curves that do not meet the zero section. -/
theorem exists_area_eq_circle {β : ℝ} (hβ : 0 < β) {u : BareMap (range (circleBrane β))}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun) (hu' : ∀ p, (u.toFun p).2 ≠ 0) :
    ∃ k : ℤ, area u phase = k * (2 * Real.pi * β) := by
  obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
    (BorderedRiemannSurface.orientation u.carrier) fun _ => rfl
  obtain ⟨w, -, hw⟩ := exists_hasWinding_circle hβ hu (fun p _ => hu' p) hγ
  exact ⟨∑ k, w k, hw⟩

end BareCurves
