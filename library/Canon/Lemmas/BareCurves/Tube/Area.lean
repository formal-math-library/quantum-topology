/-
Lemmas only: the area of the curves in the standard tube.
-/
import Canon.Lemmas.BareCurves.BoundaryTurns
import Canon.Lemmas.BareCurves.Tube.Tori
import Canon.Lemmas.SkeinCount.Bands.Loops

/-!
# The area of the curves in the standard tube

## Main results

* `BareCurves.area_eq_sum_add`: for product forms the area is an integral along the boundary.
* `BareCurves.area_eq_sum`: in the tube it is given by the turns along the boundary.
* `BareCurves.mul_area_eq`: the areas for two product forms differ by a factor.
-/

open Complex Manifold Set SkeinCount TopologicalSpace
open FurtherProofs.OoguriVafa
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace BareCurves

/-- **The area of a curve for a product form**: for `z k = xₖ - i yₖ` the form is the derivative of
`c log |z 0| dθ + c' (y₁ dx₁ + y₂ dx₂)`. -/
theorem area_eq_sum_add {U : Opens (Fin 3 → ℂ)} (h0 : ∀ z ∈ U, z 0 ≠ 0) {c c' : ℝ}
    {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) U} (hσ : IsProductForm c c' σ) {L : Set U} {u : BareMap L}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u.toFun) {n : ℕ} {γ : Fin n → ℝ → u.carrier}
    (hγ : IsBoundaryLoops γ) :
    let z (j : Fin 3) (k : Fin n) (t : ℝ) : ℂ := (u.toFun (γ k t)).1 j
    area u σ = c * (∑ k, ∫ t in (0 : ℝ)..1, Real.log ‖z 0 k t‖ * (deriv (z 0 k) t / z 0 k t).im) -
      c' * ∑ k, ∫ t in (0 : ℝ)..1,
        ((z 1 k t).im * (deriv (z 1 k) t).re + (z 2 k t).im * (deriv (z 2 k) t).re) := by
  intro z
  let f (p : u.carrier) : Fin 3 → ℂ := (u.toFun p).1
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ f := contMDiff_subtype_val.comp hu
  have hfu (j p) : partialDeriv f j p = (show Fin 3 → ℂ from
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun p (EuclideanSpace.single j (1 : ℝ))) := by
    have h := (hasMFDerivAt_comp_val (A := id) differentiableAt_id
      (hu.mdifferentiableAt (by simp) (x := p))).mfderiv
    rw [fderiv_id] at h
    exact DFunLike.congr_fun h _
  have hfi (i : Fin 3) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => f p i :=
    (contDiff_apply ℝ ℂ i).contMDiff.comp hf
  have hpi (i : Fin 3) (j p) : partialDeriv (fun p => f p i) j p = partialDeriv f j p i := by
    have h2 := partialDeriv_comp_fderiv (A := fun z : Fin 3 → ℂ => z i) (f := f) (p := p)
      (differentiableAt_apply _ _) (hf.mdifferentiableAt (by simp)) j
    rwa [(hasFDerivAt_apply (𝕜 := ℝ) _ _).fderiv] at h2
  -- the form `y₁ dx₁ + y₂ dx₂`
  let K : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) →L[ℝ] ℝ :=
    -((imCLM.comp (.proj 1)).smulRight (reCLM.comp (.proj 1)) +
      (imCLM.comp (.proj 2)).smulRight (reCLM.comp (.proj 2)))
  have hK (v w : Fin 3 → ℂ) : K v w = -((v 1).im * (w 1).re + (v 2).im * (w 2).re) := rfl
  obtain ⟨a, ha, hav, had⟩ := exists_oneForm hf (K.contDiff.contMDiff.comp hf)
  -- the form `log |z 0| dθ`
  obtain ⟨b, -, hb, hbv, -, hbd⟩ := exists_angularForm (hfi 0) fun p => h0 _ (u.toFun p).2
  have hd (p) : density (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun σ.toFun) p =
      c * density (Manifold.extDeriv (𝓡∂ 2) fun p => Real.log ‖f p 0‖ • b p) p +
        c' * density (Manifold.extDeriv (𝓡∂ 2) a) p := by
    have h1 (j) : partialDeriv (K ∘ f) j p = K (partialDeriv f j p) := by
      have h2 := partialDeriv_comp_fderiv (A := K) (f := f) (p := p) K.differentiableAt
        (hf.mdifferentiableAt (by simp)) j
      rwa [K.fderiv] at h2
    rw [had, h1, h1, hK, hK, hbd, hpi, hpi]
    have h3 := hσ.2.2 (u.toFun p) (partialDeriv f 1 p) (partialDeriv f 0 p)
    refine Eq.trans (congrArg (σ.toFun (u.toFun p)) (funext fun i => ?_)) (h3.trans ?_)
    · fin_cases i
      · exact (hfu 1 p).symm
      · exact (hfu 0 p).symm
    · simp only [mul_im, conj_re, conj_im]
      ring
  have h1 := hb.extDeriv.continuousInCharts
  have h2 := ha.extDeriv.continuousInCharts
  have h3 := integral_add_of_continuousInCharts (𝓡∂ 2)
    (BorderedRiemannSurface.orientation u.carrier)
    (α := fun p => c • Manifold.extDeriv (𝓡∂ 2) (fun p => Real.log ‖f p 0‖ • b p) p)
    (β := fun p => c' • Manifold.extDeriv (𝓡∂ 2) a p)
    (fun x v => (h1 x v).const_smul c) (fun x v => (h2 x v).const_smul c')
    finrank_euclideanSpace_fin.symm
  rw [integral_const_smul, integral_const_smul, integral_extDeriv_eq_sum hγ ha,
    integral_extDeriv_eq_sum hγ hb] at h3
  refine (integral_congr_density (β := fun p =>
    c • Manifold.extDeriv (𝓡∂ 2) (fun p => Real.log ‖f p 0‖ • b p) p +
      c' • Manifold.extDeriv (𝓡∂ 2) a p)
    ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero
      σ).1.pullback hu).continuousInCharts (fun x v => ((h1 x v).const_smul c).add
        ((h2 x v).const_smul c')) hd).trans (h3.trans ?_)
  have hz (i k t) : deriv (z i k) t = BorderedRiemannSurface.boundarySpeed (γ k) univ t *
      partialDeriv f 1 (γ k t) i := (deriv_comp_loop hγ (hfi i) k t).trans (by rw [hpi])
  rw [sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [← intervalIntegral.integral_neg]
  congr! 5 with k - t k - t
  · have h4 : b (γ k t) ![EuclideanSpace.single 1 (1 : ℝ)] = _ := hbv (γ k t) 1
    rw [hz, mul_div_assoc, im_ofReal_mul, ← hpi, ← h4]
    exact mul_left_comm _ _ _
  · have h4 : a (γ k t) ![EuclideanSpace.single 1 (1 : ℝ)] = _ := (hav (γ k t) 1).trans (hK _ _)
    rw [hz, hz, re_ofReal_mul, re_ofReal_mul, h4]
    ring

/-- If a linear function vanishes along a curve, then it vanishes at its velocity. -/
theorem apply_deriv_eq_zero {A : ℂ →L[ℝ] ℝ} {z : ℝ → ℂ} {t : ℝ} (hz : DifferentiableAt ℝ z t)
    (h : ∀ᶠ s in 𝓝 t, A (z s) = 0) : A (deriv z t) = 0 :=
  (A.hasFDerivAt.comp_hasDerivAt t hz.hasDerivAt).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h)

/-- **The area of a curve in the tube** is the integral of `c log |z 0| dθ` along its boundary. -/
theorem area_eq_sum {c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    (hσ : IsProductForm c c' σ) {u : BareMap (range tubeBrane)}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u.toFun) {n : ℕ} {γ : Fin n → ℝ → u.carrier}
    (hγ : IsBoundaryLoops γ) :
    area u σ = c * ∑ k, ∫ t in (0 : ℝ)..1, Real.log ‖(u.toFun (γ k t)).1 0‖ *
      (deriv (fun t => (u.toFun (γ k t)).1 0) t / (u.toFun (γ k t)).1 0).im := by
  have hz (k) (i : Fin 3) : ContDiff ℝ ∞ fun t => (u.toFun (γ k t)).1 i :=
    contMDiff_iff_contDiff.1 ((contDiff_apply ℝ ℂ i).contMDiff.comp
      (contMDiff_subtype_val.comp (hu.comp (hγ.1 k).1)))
  have hb (k t) := mem_range_tubeBrane.1 (u.mapsTo_boundary ((hγ.1 k).2 t).2.1)
  refine (area_eq_sum_add (fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩) hσ hu hγ).trans ?_
  rw [sub_eq_self, Finset.sum_eq_zero fun k _ => ?_, mul_zero]
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans intervalIntegral.integral_zero
  rcases hb k t with ⟨-, h1, h2⟩ | ⟨h0, -⟩
  · simp [h1, h2]
  · have h1 : ∀ᶠ s in 𝓝 t, ((u.toFun (γ k s)).1 1).re = 0 ∧ ((u.toFun (γ k s)).1 2).re = 0 :=
      ((hz k 0).continuous.norm.continuousAt.eventually_const_lt (one_lt_two.trans_eq h0.symm)).mono
        fun s hs => ((hb k s).resolve_left fun h => hs.ne' h.1).2
    have h2 (i : Fin 3) (h : ∀ᶠ s in 𝓝 t, ((u.toFun (γ k s)).1 i).re = 0) :
        (deriv (fun t => (u.toFun (γ k t)).1 i) t).re = 0 :=
      apply_deriv_eq_zero (A := reCLM) ((hz k i).differentiable (by simp) t) h
    simp [h2 1 (h1.mono fun _ => And.left), h2 2 (h1.mono fun _ => And.right)]

/-- The areas for two product forms differ by a factor. -/
theorem mul_area_eq {c c' d d' : ℝ} {σ σ' : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    (hσ : IsProductForm c c' σ) (hσ' : IsProductForm d d' σ') {u : BareMap (range tubeBrane)}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u.toFun) : d * area u σ = c * area u σ' := by
  obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
    (BorderedRiemannSurface.orientation u.carrier) fun _ => rfl
  rw [area_eq_sum hσ hu hγ, area_eq_sum hσ' hu hγ]
  ring

end BareCurves
