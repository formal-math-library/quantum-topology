/-
Complex linear frames of an open set given by real coordinates.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.CircleStraightening
import Canon.Lemmas.FloerAnalysis.TR.GaugeFamily

/-!
# Frames of open sets

A smooth map `Q` with invertible derivatives from an open subset of `ℂ^d` to a complex manifold
carries smooth fields of real linear maps to complex linear frames of its image, by the values at
the real vectors. These frames are smooth.

## Main result

* `FloerAnalysis.Orientation.extendsLocallyAlong_image`: **the frames are smooth**.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A smooth map in a chart, with its derivative. -/
private theorem contDiffOn_chart_comp {Q : (Fin d → ℂ) → X} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hQ : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Q U) (x : X) :
    IsOpen (U ∩ Q ⁻¹' (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source) ∧
      ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, Fin d → ℂ) x ∘ Q)
        (U ∩ Q ⁻¹' (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source) ∧
      ∀ z ∈ U ∩ Q ⁻¹' (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source,
        fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) x ∘ Q) z = (chartDeriv x (Q z)).comp
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Q z) := by
  have hs : ∀ z ∈ U ∩ Q ⁻¹' (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source,
      Q z ∈ (chartAt (Fin d → ℂ) x).source := fun z hz => by
    rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
    exact hz.2
  refine ⟨hQ.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source _),
    ContMDiffOn.contDiffOn ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) (x := x)).comp
      (hQ.mono inter_subset_left) hs), fun z hz => ?_⟩
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp z (mdifferentiableAt_extChartAt (hs z hz))
    ((hQ.contMDiffAt (hU.mem_nhds hz.1)).mdifferentiableAt (by simp))

/-- Local coordinates given by a smooth map with invertible derivatives. -/
private theorem exists_local_inverse {Q : (Fin d → ℂ) → X} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hQ : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Q U)
    (hi : ∀ z ∈ U, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Q z))
    {z₀ : Fin d → ℂ} (hz₀ : z₀ ∈ U) :
    ∃ (O : Set X) (h : (Fin d → ℂ) → Fin d → ℂ), IsOpen O ∧ Q z₀ ∈ O ∧
      O ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) (Q z₀)).source ∧
      ContDiffOn ℝ ∞ h (extChartAt 𝓘(ℝ, Fin d → ℂ) (Q z₀) '' O) ∧
      ∀ x ∈ O, h (extChartAt 𝓘(ℝ, Fin d → ℂ) (Q z₀) x) ∈ U ∧
        Q (h (extChartAt 𝓘(ℝ, Fin d → ℂ) (Q z₀) x)) = x := by
  obtain ⟨hUo, hF, hd⟩ := contDiffOn_chart_comp hU hQ (Q z₀)
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) (Q z₀)
  have hz₀s : z₀ ∈ U ∩ Q ⁻¹' e.source := ⟨hz₀, mem_extChartAt_source _⟩
  obtain ⟨H, hH₀, hHU, hHF, -, hHs⟩ := TorusChart.exists_localDiffeo hUo hz₀s hF (by
    rw [hd z₀ hz₀s]
    exact ((ContinuousLinearMap.isUnit_iff_bijective.1
      (isUnit_chartDeriv (mem_extChartAt_source _))).1).comp (hi z₀ hz₀))
  refine ⟨e.source ∩ e ⁻¹' H.target, H.symm,
    (continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _) H.open_target,
    ⟨mem_extChartAt_source _, ?_⟩, inter_subset_left, hHs.mono ?_, fun x hx => ?_⟩
  · have := H.map_source hH₀
    rwa [hHF] at this
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · have h1 := hHU (H.map_target hx.2)
    refine ⟨h1.1, e.injOn h1.2 hx.1 ?_⟩
    have := H.right_inv hx.2
    rwa [hHF] at this

/-- **The frames are smooth.** -/
theorem extendsLocallyAlong_image [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Q : (Fin d → ℂ) → X}
    {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hQ : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Q U)
    (hi : ∀ z ∈ U, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Q z))
    {C : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hC : ContDiffOn ℝ ∞ C U)
    {K : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hK : ∀ z ∈ U, ∀ v ∈ realVectors d,
      K (Q z) v = mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Q z (C z v)) :
    IsOpen (Q '' U) ∧ ExtendsLocallyAlong (Q '' U) K := by
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨z₀, hz₀, rfl⟩
    obtain ⟨O, h, hO, hz₀O, -, -, hQh⟩ := exists_local_inverse hU hQ hi hz₀
    exact Filter.mem_of_superset (hO.mem_nhds hz₀O) fun x hx => ⟨_, hQh x hx⟩
  · rintro _ ⟨z₀, hz₀, rfl⟩
    obtain ⟨O, h, hO, hz₀O, hOs, hh, hQh⟩ := exists_local_inverse hU hQ hi hz₀
    obtain ⟨hUo, hF, hd⟩ := contDiffOn_chart_comp hU hQ (Q z₀)
    set e := extChartAt 𝓘(ℝ, Fin d → ℂ) (Q z₀)
    have hm : MapsTo h (e '' O) (U ∩ Q ⁻¹' e.source) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨(hQh x hx).1, ?_⟩
      rw [mem_preimage, (hQh x hx).2]
      exact hOs hx
    have hD : ContDiffOn ℝ ∞ (fun y => (fderiv ℝ (e ∘ Q) (h y)).comp (C (h y))) (e '' O) :=
      ((hF.fderiv_of_isOpen hUo (m := ∞) (by simp)).comp hh hm).clm_comp
        (hC.comp hh fun y hy => (hm hy).1)
    refine ⟨O, hO, hz₀O, hOs, fun y =>
      ((fderiv ℝ (e ∘ Q) (h y)).comp (C (h y))).comp (Gauge.realPart d) +
        (Gauge.mulI d).comp (((fderiv ℝ (e ∘ Q) (h y)).comp (C (h y))).comp (Gauge.imagPart d)),
      (hD.clm_comp contDiffOn_const).add
        (contDiffOn_const.clm_comp (hD.clm_comp contDiffOn_const)), fun x hx => ?_⟩
    have hxU := hQh x hx.2
    have hx0 := hOs hx.2
    set w := h (e x) with hw
    have key : ∀ v ∈ realVectors d, chartDeriv (Q z₀) x (K x v) =
        fderiv ℝ (e ∘ Q) w (C w v) := fun v hv => by
      rw [hd w ⟨hxU.1, by rw [mem_preimage, hxU.2]; exact hx0⟩]
      have h1 := hK w hxU.1 v hv
      rw [hxU.2] at h1 ⊢
      exact congrArg _ h1
    ext v : 1
    have hv : v = Gauge.realPart d v + Complex.I • Gauge.imagPart d v := by
      funext k
      simp [Gauge.imagPart, mul_comm Complex.I, Complex.re_add_im]
    show chartDeriv (Q z₀) x (K x v) = fderiv ℝ (e ∘ Q) w (C w (Gauge.realPart d v)) +
      Complex.I • fderiv ℝ (e ∘ Q) w (C w (Gauge.imagPart d v))
    rw [← key _ (fun k => by simp), ← key _ (fun k => by simp [Gauge.imagPart]),
      ← chartDeriv_smul_I hx0, ← map_smul, ← map_add, ← map_add, ← hv]

end FloerAnalysis.Orientation
