/-
Curves in the model around the standard tube can be counted.
-/
import Canon.Lemmas.BareCurves.Tube.FibreEquation
import Canon.Lemmas.BareCurves.Tube.ModelArea
import Canon.Lemmas.BareCurves.Tube.ModelBrane
import Canon.Lemmas.BareCurves.Tube.Volume
import Canon.Lemmas.BareCurves.Value.Local

/-!
# The path of structures of the model

## Main results

* `BareCurves.exists_isRealVolumeForm_model`: the three Lagrangians have Maslov class zero.
* `BareCurves.isAdmissiblePath_model`: the curves in the model can be counted along its path of
  almost complex structures.
-/

open Manifold SkeinCount
open Homfly hiding thickening
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- Coordinates that are linear over the complex numbers for the product structure of slope `l`. -/
private def frame (l : ℝ) (z : ℂ) : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
  .pi ![z⁻¹ • .proj 0, (slopeCoordinate l).comp (.proj 1), (slopeCoordinate l).comp (.proj 2)]

private theorem frame_apply (l : ℝ) (z : ℂ) (v : Fin 3 → ℂ) :
    frame l z v = ![z⁻¹ * v 0, slopeCoordinate l (v 1), slopeCoordinate l (v 2)] := by
  refine funext fun j => ?_
  fin_cases j <;> rfl

private theorem frame_modelStructure (t : ℝ) (z : modelSpace) (v : Fin 3 → ℂ) :
    frame (modelSlope t ‖z.1 0‖) (z.1 0) (modelStructure t z v) =
      Complex.I • frame (modelSlope t ‖z.1 0‖) (z.1 0) v := by
  have h := productStructure_apply 1 (modelSlope t) z v
  refine (congrArg (frame (modelSlope t ‖z.1 0‖) (z.1 0)) h).trans ?_
  rw [frame_apply, frame_apply]
  refine funext fun j => ?_
  fin_cases j
  · have h1 (w : ℂ) : stretch 1 w = Complex.I * w := by
      apply Complex.ext <;> simp [stretch_apply]
    exact (inv_mul_cancel_left₀ z.2 _).trans (h1 _)
  · exact slopeCoordinate_stretch (modelSlope_pos t _).ne' _
  · exact slopeCoordinate_stretch (modelSlope_pos t _).ne' _

private theorem contDiff_modelSlope_comp {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => modelSlope (τ q.1) q.2 := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_const.sub (contDiff_const.mul (((h.comp (hτ.comp contDiff_fst)).mul
    (h.comp (by fun_prop))).mul (h.comp (by fun_prop))))

/-- **The three Lagrangians have Maslov class zero.** -/
theorem exists_isRealVolumeForm_model (t : ℝ) :
    ∃ Ω, IsRealVolumeForm (modelStructure t) modelBrane Ω := by
  let ρ (z : modelSpace) : ℝ := modelSlope t ‖z.1 0‖
  let c (z : modelSpace) : ℝ := ((z.1 1).re * (z.1 1).im + (z.1 2).re * (z.1 2).im) / 4
  have hρ (z) : ρ z ≠ 0 := (modelSlope_pos t _).ne'
  have hc {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : V → ℝ} {q : V}
      (hf : ContDiffAt ℝ ∞ f q) (hg : ContDiffAt ℝ ∞ g q) :
      ContDiffAt ℝ ∞ (fun q => (⟨f q, g q⟩ : ℂ)) q :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp q (hf.prodMk hg)
  refine exists_isRealVolumeForm_of_im_eq_zero (A := fun z : modelSpace => frame (ρ z) (z.1 0))
    (g := fun z => ⟨c z, ρ z⟩) (fun a z ha => ?_) (frame_modelStructure t) (fun z w => ?_)
    (fun z => ?_) (fun z h => hρ z (congrArg Complex.im h)) fun m v => ?_
  · refine ContMDiffAt.comp (g := fun q : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
        frame (modelSlope t ‖q.1 0‖) (q.1 0) q.2) (f := fun z : modelSpace => (z.1, a z)) z
      (ContDiffAt.contMDiffAt (contDiffAt_pi.2 fun j => ?_))
        ((contMDiff_subtype_val z).prodMk_space (contMDiffAt_of_tangentBundle ha))
    have h1 : ContDiffAt ℝ ∞ (fun q : (Fin 3 → ℂ) × (Fin 3 → ℂ) => q.1 0) (z.1, a z) := by fun_prop
    have h2 (j) : ContDiffAt ℝ ∞ (fun q : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
        slopeCoordinate (modelSlope t ‖q.1 0‖) (q.2 j)) (z.1, a z) := by
      simp only [slopeCoordinate_apply]
      exact hc (Complex.reCLM.contDiff.contDiffAt.comp _ (by fun_prop))
        ((((contDiff_modelSlope t).contDiffAt.comp _ (h1.norm ℝ z.2)).inv (hρ z)).mul
          (Complex.imCLM.contDiff.contDiffAt.comp _ (by fun_prop)))
    fin_cases j
    exacts [(h1.inv z.2).mul ((contDiff_apply ℝ ℂ (0 : Fin 3)).comp contDiff_snd).contDiffAt, h2 1,
      h2 2]
  · refine ⟨![z.1 0 * w 0, ⟨(w 1).re, ρ z * (w 1).im⟩, ⟨(w 2).re, ρ z * (w 2).im⟩], ?_⟩
    rw [frame_apply]
    refine funext fun j => ?_
    fin_cases j
    · exact inv_mul_cancel_left₀ z.2 _
    · simp [slopeCoordinate_apply, hρ]
    · simp [slopeCoordinate_apply, hρ]
  · have h1 (k) : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℂ => (z k).re) z.1 :=
      Complex.reCLM.contDiff.contDiffAt.comp z.1 (contDiff_apply ℝ ℂ k).contDiffAt
    have h2 (k) : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℂ => (z k).im) z.1 :=
      Complex.imCLM.contDiff.contDiffAt.comp z.1 (contDiff_apply ℝ ℂ k).contDiffAt
    exact (hc ((((h1 1).mul (h2 1)).add ((h1 2).mul (h2 2))).div_const 4)
      ((contDiff_modelSlope t).contDiffAt.comp _ ((contDiff_apply ℝ ℂ (0 : Fin 3)).contDiffAt.norm ℝ
        z.2))).contMDiffAt.comp z (contMDiff_subtype_val z)
  · let z := modelBrane m
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℂ := threefoldDeriv modelBrane m
    show ((⟨c z, ρ z⟩ : ℂ) * complexDet fun k => frame (ρ z) (z.1 0) (D (v k))).im = 0
    rcases forall_mfderiv_modelBrane m with ⟨h, h1, h2⟩ | ⟨h, h1⟩
    · have h3 (k) : ∃ a : ℝ, (z.1 0)⁻¹ * D (v k) 0 = a * Complex.I := by
        have h4 : (conj (z.1 0) * D (v k) 0).re = 0 := h1 (v k)
        have h5 : ((z.1 0)⁻¹ * D (v k) 0).re = 0 := by
          rw [Complex.inv_def, mul_right_comm, Complex.re_mul_ofReal, h4, zero_mul]
        refine ⟨((z.1 0)⁻¹ * D (v k) 0).im, ?_⟩
        apply Complex.ext <;> simp [h5]
      choose a ha using h3
      have h4 : c z = 0 := h
      rw [complexDet_apply, h4]
      simp only [frame_apply, slopeCoordinate_apply, Matrix.cons_val, ha]
      rcases h2 with h2 | h2
      · have h5 (k) : (D (v k) 1).im = 0 ∧ (D (v k) 2).im = 0 := h2 (v k)
        simp [h5]
      · have h5 (k) : (D (v k) 1).re = 0 ∧ (D (v k) 2).re = 0 := h2 (v k)
        simp [h5]
    · have h2 (k) : ∃ a : ℝ, (z.1 0)⁻¹ * D (v k) 0 = a := by
        have h3 : (D (v k) 0).im = 0 := (h1 (v k)).1
        have h4 : (z.1 0).im = 0 := h
        refine ⟨((z.1 0)⁻¹ * D (v k) 0).re, ?_⟩
        apply Complex.ext <;> simp [h3, h4]
      choose a ha using h2
      have h2 (k) : ∃ b b' : ℝ,
          D (v k) 1 = ⟨-(b * (z.1 2).re), b' * (z.1 1).re - b * c z * (z.1 2).re⟩ ∧
            D (v k) 2 = ⟨b * (z.1 1).re, b' * (z.1 2).re + b * c z * (z.1 1).re⟩ := (h1 (v k)).2
      choose b b' h3 h4 using h2
      rw [complexDet_apply]
      simp only [frame_apply, slopeCoordinate_apply, Matrix.cons_val, ha, h3, h4]
      simp
      have h5 := hρ z
      field_simp
      ring

/-- **The curves in the model can be counted** along its path of almost complex structures. -/
theorem isAdmissiblePath_model {c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace}
    (hσ : IsProductForm c c' σ) {closes}
    (hcl : IsSpinTest (o := thickeningOrientation modelRegion) closes) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) :
    IsAdmissiblePath closes σ (fun t => modelStructure (τ t)) modelBrane :=
  have hJ : ∀ t, IsSmoothFamily (fun t => modelStructure (τ t)) t :=
    isSmoothFamily_productStructure (fun _ hz => hz) contDiff_const (fun _ => one_pos)
      (ρ := fun t => modelSlope (τ t)) (contDiff_modelSlope_comp hτ) fun t => modelSlope_pos (τ t)
  { isSpinTest := hcl
    isSmoothFamily := hJ
    isTamed t := isTamed_productStructure (fun _ hz => hz) one_pos (modelSlope_pos (τ t)) hσ
      ((hJ t).elim fun _ h => h.2.1 t (mem_of_mem_nhds h.1))
    isLagrangianEmbedding := (isLagrangianEmbedding_modelBrane hσ).2
    isClosed_range := (isLagrangianEmbedding_modelBrane hσ).1
    exists_isLocalDiffeomorph := ⟨_, isLocalDiffeomorph_subtype_val (SkeinCount.thickening _)⟩
    exists_isRealVolumeForm t := exists_isRealVolumeForm_model (τ t)
    exists_isSmoothEmbedding := ⟨_, _, _, inferInstance, _, .of_opens modelSpace⟩ }

end BareCurves

end
