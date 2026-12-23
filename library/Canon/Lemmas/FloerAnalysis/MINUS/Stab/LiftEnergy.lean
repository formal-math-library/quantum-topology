/-
The two derivatives of the lift of a sum in the torus, from a lift of the derivative of the strip.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.LiftDeriv
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Pinch

/-!
# The energy of a lifted sum

Where a strip has distinct points the two derivatives of the lift of the sum in the torus of
`π` are the sums of the images under `dπ` of a lift of the two derivatives of the strip.  So
bounds on those images bound the Dirichlet integral and the square integral of `∂F/∂s + i ∂F/∂t`.

## Main results

* `FloerAnalysis.Stab.exists_partials_lift_eq`: the formulas.
* `FloerAnalysis.Stab.lintegral_sq_lift_le`: the integral bounds.
-/

open Set Filter Topology Metric SymmetricProductSpace MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Stab

open HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {π : S → AngleTorus} {v : ℝ × ℝ → SymmetricProductSpace S d} {F : ℝ × ℝ → ℂ}

/-- The derivative of a map to the torus, between the model planes. -/
def torusDeriv (π : S → AngleTorus) (q : S) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π q

/-- **The formulas.**  At an interior time with distinct points some lift of the two derivatives
of the strip gives those of the lift of the sum. -/
theorem exists_partials_lift_eq (hπ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (Icc (0 : ℝ) 1 ×ˢ univ))
    (hF : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (F w) = torusSum π (v w))
    (hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ)) {z : ℝ × ℝ} (hz : z ∈ Pinch.openStrip)
    (hn : (points (v z)).Nodup) :
    ∃ p a b, IsVectorLift (v ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm z) p a b ∧
      Pinch.partialS F z = ∑ k, torusDeriv π (p k) (a k) ∧
      Pinch.partialT F z = ∑ k, torusDeriv π (p k) (b k) := by
  set e := Complex.equivRealProdCLM with he
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  set Ω : Set ℂ := e ⁻¹' Pinch.openStrip with hΩ
  have hΩo : IsOpen Ω := (isOpen_Ioo.prod isOpen_univ).preimage e.continuous
  have hsub : Pinch.openStrip ⊆ T := prod_mono Ioo_subset_Icc_self subset_rfl
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (v ∘ e) Ω :=
    hv.comp e.toContinuousLinearMap.contMDiff.contMDiffOn fun w hw => hsub hw
  obtain ⟨p₀, hp₀⟩ := mk_surjective (v z)
  obtain ⟨W, P, hW, hzW, hWΩ, -, hPs, hP, -, hvl⟩ := exists_smoothLift hΩo hsm
    (z₀ := e.symm z) (by simpa [hΩ] using hz) (p₀ := p₀) (by simpa using hp₀)
    (nodup_points_mk.1 (hp₀ ▸ hn))
  set w₀ := e.symm z with hw₀
  refine ⟨P w₀, _, _, hvl w₀ hzW, ?_⟩
  have hPd : ∀ k, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) w₀ := fun k =>
    ((hPs k).contMDiffAt (hW.mem_nhds hzW)).mdifferentiableAt (by simp)
  have hL : ∀ k, HasFDerivAt (fun w => chartAt ℂ (π (P w₀ k)) (π (P (e.symm w) k)))
      (((torusDeriv π (P w₀ k)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) w₀ : ℂ →L[ℝ] ℂ)).comp
          (e.symm : ℝ × ℝ →L[ℝ] ℂ)) z := fun k => by
    have hπd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π (P w₀ k) :=
      (hπ (P w₀ k)).mdifferentiableAt (by simp)
    have h := HeegaardFloer.StandardDisk.hasFDerivAt_chartAt_comp
      (u := fun y => π (P y k)) (hπd.comp w₀ (hPd k)) (L := (torusDeriv π (P w₀ k)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) w₀ : ℂ →L[ℝ] ℂ))
      (mfderiv_comp w₀ hπd (hPd k)).symm
    exact h.comp z e.symm.hasFDerivAt
  have hPc : ContinuousAt (fun w => P (e.symm w)) z :=
    (continuousAt_pi.2 fun k => (hPd k).continuousAt).comp
      (g := P) (f := fun w => e.symm w) (e.symm.continuous.continuousAt (x := z))
  have hev : ∀ᶠ w in 𝓝 z, SymmetricProductSpace.mk (P (e.symm w)) = v w := by
    filter_upwards [e.symm.continuous.continuousAt.eventually (hW.mem_nhds hzW)] with w hw
    simpa using (hP _ hw).1
  have hTn : T ∈ 𝓝 z := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz) hsub
  have hd := hasFDerivAt_lift (P := fun w => P (e.symm w)) hπ.continuous hTn hF
    (hFc z (hsub hz)) hPc hev hL
  have h1 : e.symm (1, 0) = 1 := by simp [e, Complex.equivRealProdCLM_symm_apply]
  have hI : e.symm (0, 1) = Complex.I := by simp [e, Complex.equivRealProdCLM_symm_apply]
  constructor
  · simp only [Pinch.partialS, hd.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (torusDeriv π (P w₀ k))
      (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) w₀) h1)
  · simp only [Pinch.partialT, hd.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (torusDeriv π (P w₀ k))
      (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) w₀) hI)

/-- **The integral bounds.**  If at the interior times off a null set of times the points are
distinct and, for every lift of the two derivatives, the sums of their images have squares at
most `h`, then a combination of the two derivatives of the lift has square integral at most that
of `h`. -/
theorem lintegral_sq_lift_le (hπ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (Icc (0 : ℝ) 1 ×ˢ univ))
    (hF : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (F w) = torusSum π (v w))
    (hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ)) {E : Set (ℝ × ℝ)} (hE : volume E = 0)
    (hn : ∀ z ∈ Pinch.openStrip, z ∉ E → (points (v z)).Nodup) {Φ : ℂ → ℂ → ℝ}
    {h : ℝ × ℝ → ℝ≥0∞}
    (hb : ∀ z ∈ Pinch.openStrip, z ∉ E → ∀ p a b,
      IsVectorLift (v ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm z) p a b →
      ENNReal.ofReal (Φ (∑ k, torusDeriv π (p k) (a k)) (∑ k, torusDeriv π (p k) (b k))) ≤ h z) :
    ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Φ (Pinch.partialS F z) (Pinch.partialT F z)) ≤
      ∫⁻ z in Pinch.openStrip, h z := by
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
    measure_eq_zero_iff_ae_notMem.1 ((Measure.absolutelyContinuous_of_le
      (Measure.restrict_le_self (μ := (volume : Measure (ℝ × ℝ))) (s := Pinch.openStrip)))
      hE)] with z hz hzE
  obtain ⟨p, a, b, hl, hs, ht⟩ := exists_partials_lift_eq hπ hv hF hFc hz (hn z hz hzE)
  rw [hs, ht]
  exact hb z hz hzE p a b hl

end FloerAnalysis.Stab
