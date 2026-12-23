/-
Gauges on the triangle as changes of frames of the sections of the punctured strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Potential
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.WeightedOperator
import Canon.Lemmas.FloerAnalysis.TRI.GaugeTransfer

/-!
# Gauges on the triangle are bounded changes of frames

A field with limits at the three ends is bounded, and the weight times its derivative too: at the
middle corner the weight over the derivative of the coordinates there has a limit.  So a gauge on
the triangle and its inverse change the frames of the sections of the punctured strip.

## Main results

* `FarFloer.Signs.IsTriangleGauge.isScaledGauge`: a gauge and its inverse.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerDerivative
  IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The weight times a derivative of a field with a limit at the middle corner has a limit
there. -/
theorem exists_endLimit_weight_smul_fderivWithin {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : ℝ × ℝ → F} (hH : ContDiffOn ℝ ∞ H triangleStrip)
    {l : ℝ → F} (hl : EndLimit (H ∘ cornerPoint) l (-1)) {v : ℝ × ℝ}
    (hv : v = (1, 0) ∨ v = (0, 1)) :
    ∃ m, EndLimit ((fun p => triangleWeight p • fderivWithin ℝ H strip p v) ∘ cornerPoint)
      m (-1) := by
  obtain ⟨k, -, hk, -⟩ := exists_endLimit_cornerFactor
  have hre := hk.comp_contDiff Complex.reCLM.contDiff
  have him := hk.comp_contDiff Complex.imCLM.contDiff
  have h1 := hl.fderivWithin_apply (1, 0)
  have h2 := hl.fderivWithin_apply (0, 1)
  have hmul : ∀ {f : ℝ × ℝ → ℝ} {g : ℝ × ℝ → F} {a : ℝ → ℝ} {b : ℝ → F},
      EndLimit f a (-1) → EndLimit g b (-1) →
      EndLimit (fun q => f q • g q) (fun s => a s • b s) (-1) := fun hf hg =>
    (hf.prodMk hg).comp_contDiff (contDiff_fst.smul contDiff_snd)
  have hd : ∀ q ∈ strip, (1 : ℝ) ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 → q.2 < 0 ∧
      DifferentiableWithinAt ℝ H strip (cornerPoint q) := fun q hq hT => by
    have hq0 : q.2 < 0 := by simp at hT; linarith
    obtain ⟨hp, -⟩ := cornerPoint_mem hq hq0
    exact ⟨hq0, (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
      ((hH _ hp).differentiableWithinAt (by simp))⟩
  rcases hv with rfl | rfl
  · refine ⟨_, ((hmul hre h1).add (hmul him h2)).congr (T₀ := 1) fun q hq hT => ?_⟩
    obtain ⟨hq0, hdq⟩ := hd q hq hT
    have hk0 := cornerDerivative_ne_zero (q := q) hq0
    simp only [Function.comp_apply, fderivWithin_comp_cornerPoint hq hq0 hdq,
      Complex.reCLM_apply, Complex.imCLM_apply]
    set c := cornerDerivative q
    set P := fderivWithin ℝ H strip (cornerPoint q) (1, 0)
    set Q := fderivWithin ℝ H strip (cornerPoint q) (0, 1)
    have hn : Complex.normSq c ≠ 0 := fun h => hk0 (Complex.normSq_eq_zero.1 h)
    simp only [Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im]
    match_scalars <;> field_simp <;> simp [Complex.normSq_apply] <;> ring
  · refine ⟨_, (((hmul him h1).comp_contDiff contDiff_neg).add
      (hmul hre h2)).congr (T₀ := 1) fun q hq hT => ?_⟩
    obtain ⟨hq0, hdq⟩ := hd q hq hT
    have hk0 := cornerDerivative_ne_zero (q := q) hq0
    simp only [Function.comp_apply, fderivWithin_comp_cornerPoint hq hq0 hdq,
      Complex.reCLM_apply, Complex.imCLM_apply]
    set c := cornerDerivative q
    set P := fderivWithin ℝ H strip (cornerPoint q) (1, 0)
    set Q := fderivWithin ℝ H strip (cornerPoint q) (0, 1)
    have hn : Complex.normSq c ≠ 0 := fun h => hk0 (Complex.normSq_eq_zero.1 h)
    simp only [Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im]
    match_scalars <;> field_simp <;> simp [Complex.normSq_apply] <;> ring

/-- A field with limits at the three ends that keeps the real vectors on the edges changes the
frames of the sections. -/
theorem isScaledGauge_of_endLimits {H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hH : ContDiffOn ℝ ∞ H triangleStrip) (he : ∀ σ : ℤˣ, ∃ l, EndLimit H l σ)
    (hc : ∃ l, EndLimit (H ∘ cornerPoint) l (-1))
    (hedge : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ realVectors d,
      H p w ∈ realVectors d) :
    Punctured.IsScaledGauge ({0} : Finset ℝ) H := by
  have hb : ∀ {g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      ContinuousOn g triangleStrip → (∀ σ : ℤˣ, ∃ l, EndLimit g l σ) →
      (∃ l, EndLimit (g ∘ cornerPoint) l (-1)) →
      ∃ C, 0 ≤ C ∧ ∀ x ∈ triangleStrip, ‖g x‖ ≤ C := by
    intro g hg hgs ⟨l, hgc⟩
    refine exists_bound_of_ends hg (fun σ => ?_) ?_
    · obtain ⟨m, hm⟩ := hgs σ
      obtain ⟨T, -, -, -, hT, -⟩ := hm.exists_bounds
      exact ⟨T, hT⟩
    · obtain ⟨T, -, -, -, hT, -⟩ := hgc.exists_bounds
      exact ⟨T, hT⟩
  obtain ⟨l, hl⟩ := hc
  have hρ : ContinuousOn triangleWeight triangleStrip := fun p hp =>
    (contDiffAt_triangleWeight hp.2).continuousAt.continuousWithinAt
  have hD : ∀ v : ℝ × ℝ, v = (1, 0) ∨ v = (0, 1) → ∃ C, 0 ≤ C ∧ ∀ x ∈ triangleStrip,
      ‖triangleWeight x • fderivWithin ℝ H strip x v‖ ≤ C := fun v hv => by
    have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ H triangleStrip) triangleStrip :=
      hH.fderivWithin uniqueDiffOn_triangleStrip le_rfl
    refine hb (hρ.smul ?_) (fun σ => ?_) (exists_endLimit_weight_smul_fderivWithin hH hl hv)
    · exact (hd.continuousOn.clm_apply (continuousOn_const (c := v))).congr fun p hp => by
        show fderivWithin ℝ H strip p v = fderivWithin ℝ H triangleStrip p v
        rw [fderivWithin_triangleStrip H hp]
    · obtain ⟨m, hm⟩ := he σ
      exact ⟨_, ((endLimit_triangleWeight σ).1.prodMk (hm.fderivWithin_apply v)).comp_contDiff
        (Φ := fun a : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => a.1 • a.2)
        (contDiff_fst.smul contDiff_snd)⟩
  obtain ⟨C, -, hC⟩ := hb hH.continuousOn he ⟨l, hl⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := hD (1, 0) (Or.inl rfl)
  obtain ⟨C₂, hC₂0, hC₂⟩ := hD (0, 1) (Or.inr rfl)
  obtain ⟨M, hM⟩ := exists_scaleRatio_le
  refine ⟨puncturedStrip_zero.symm ▸ hH, ⟨max C (|M| * (C₁ + C₂)), fun x hx => ?_⟩,
    fun x hx hxe w hw => hedge x (by rw [puncturedStrip_zero] at hx; exact hx) hxe w hw⟩
  have hx' := openStrip_subset_triangleStrip hx
  refine ⟨(hC x hx').trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  have hρ0 := triangleWeight_pos hx'.2
  set L := fderivWithin ℝ H strip x
  have hn : ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun u => by
      conv_lhs => rw [show u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) by
        ext <;> simp, map_add, map_smul, map_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, add_mul, mul_comm ‖L (1, 0)‖, mul_comm ‖L (0, 1)‖]
      exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le u) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_snd_le u) (norm_nonneg _))
  rw [show fderiv ℝ H x = L from (fderivWithin_of_mem_nhds (mem_of_superset
      (isOpen_openStrip.mem_nhds hx) fun q hq => (openStrip_subset_triangleStrip hq).1)).symm,
    show Punctured.scale ({0} : Finset ℝ) x = scaleRatio x * triangleWeight x by
      rw [scaleRatio, div_mul_cancel₀ _ hρ0.ne'], mul_assoc]
  refine mul_le_mul ((hM x hx').trans (le_abs_self M)) ?_
    (mul_nonneg hρ0.le L.opNorm_nonneg) (abs_nonneg M)
  refine (mul_le_mul_of_nonneg_left hn hρ0.le).trans ?_
  have h₁ := hC₁ x hx'
  have h₂ := hC₂ x hx'
  rw [norm_smul, Real.norm_of_nonneg hρ0.le] at h₁ h₂
  rw [mul_add]
  exact add_le_add h₁ h₂

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **A gauge and its inverse** change the frames of the sections of the punctured strip. -/
theorem IsTriangleGauge.isScaledGauge (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) :
    Punctured.IsScaledGauge ({0} : Finset ℝ) G ∧
      Punctured.IsScaledGauge ({0} : Finset ℝ) fun p => Ring.inverse (G p) := by
  obtain ⟨he, l, hlu, hl⟩ := hG.exists_endLimit hr hK
  exact ⟨isScaledGauge_of_endLimits hG.contDiffOn (fun σ => let ⟨m, _, hm⟩ := he σ; ⟨m, hm⟩)
      ⟨l, hl⟩ fun p hp hpe w hw => (hG.mem_realVectors hr hp hpe hw).1,
    isScaledGauge_of_endLimits (contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp)
      (fun σ => let ⟨m, hmu, hm⟩ := he σ; ⟨_, hm.inverse hmu⟩) ⟨_, hl.inverse hlu⟩
      fun p hp hpe w hw => (hG.mem_realVectors hr hp hpe hw).2⟩

end FarFloer.Signs
