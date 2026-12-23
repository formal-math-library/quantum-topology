/-
Representatives in the plane with a frame that multiplies by a complex function.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.Model.ScalarOperator
import Canon.Lemmas.FloerAnalysis.Orientation.Model.EndDecay
import Canon.Lemmas.HeegaardFloer.BigonModuli

/-!
# Representatives in the plane

## Main definitions

* `FloerAnalysis.Orientation.planeRep u F a`: the map `u`, the frame `F` and the potential `i a`.

## Main results

* `FloerAnalysis.Orientation.isLinearization_planeRep`: it linearises the equation when
  `∂F/∂s + i ∂F/∂t = i a F`.
* `FloerAnalysis.Orientation.hasEnd_planeRep`: its ends.
-/

open Set Filter HeegaardFloer HeegaardFloer.PlaneModel
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

/-- Multiplication by a complex number, linearly in it. -/
def scalarL : ℂ →L[ℝ] (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  ContinuousLinearMap.lsmul ℝ ℂ

/-- Multiplication by a complex number. -/
def scalarMul (z : ℂ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := scalarL z

@[simp]
theorem scalarMul_apply (z : ℂ) (w : Fin 1 → ℂ) : scalarMul z w = z • w := rfl

theorem scalarMul_comp (z w : ℂ) : (scalarMul z).comp (scalarMul w) = scalarMul (z * w) :=
  ContinuousLinearMap.ext fun v => smul_smul z w v

theorem scalarMul_one : scalarMul 1 = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v => one_smul ℂ v

theorem scalarMul_inverse {z : ℂ} (hz : z ≠ 0) :
    (scalarMul z).comp (scalarMul z⁻¹) = ContinuousLinearMap.id ℝ _ ∧
      (scalarMul z⁻¹).comp (scalarMul z) = ContinuousLinearMap.id ℝ _ := by
  constructor <;> simp [scalarMul_comp, hz, scalarMul_one]

/-- The map `u` into the plane with the frame `F` and the potential `i a`. -/
def planeRep (u : ℝ × ℝ → ℂ) (F : ℝ × ℝ → ℂ) (a : ℝ → ℝ) : StripRep 1 (Fin 1 → ℂ) :=
  (fun p => single (u p), fun p => scalarMul (F p), fun p => scalarMul (F p)⁻¹,
    fun p => scalarMul (Complex.I * a p.2))

variable {u F : ℝ × ℝ → ℂ} {a : ℝ → ℝ}

@[simp]
theorem planeRep_map (p : ℝ × ℝ) : (planeRep u F a).map p = single (u p) := rfl

@[simp]
theorem planeRep_frame (p : ℝ × ℝ) : (planeRep u F a).frame p = scalarMul (F p) := rfl

@[simp]
theorem planeRep_coframe (p : ℝ × ℝ) : (planeRep u F a).coframe p = scalarMul (F p)⁻¹ := rfl

theorem planeRep_potential (p : ℝ × ℝ) :
    (planeRep u F a).potential p = scalarMul (Complex.I * a p.2) := rfl

theorem frameInChart_eq_line (r : StripRep 1 (Fin 1 → ℂ)) (z : Fin 1 → ℂ) :
    r.frameInChart z = r.frame := funext fun p => by
  simp [StripRep.frameInChart, chartAt_self_eq]
  exact ContinuousLinearMap.id_comp _

theorem isScalarRep_planeRep (hF : ∀ p ∈ HeegaardFloer.strip, F p ≠ 0) :
    IsScalarRep (planeRep u F a) standardStructure a := by
  refine ⟨fun p hp w => ?_, fun p _ w => rfl⟩
  show (F p)⁻¹ • (Complex.I • (F p • w)) = Complex.I • w
  rw [smul_comm (F p)⁻¹, smul_smul (F p)⁻¹, inv_mul_cancel₀ (hF p hp), one_smul]

/-- The representative linearises the equation. -/
theorem isLinearization_planeRep (hF : ∀ p ∈ HeegaardFloer.strip, F p ≠ 0)
    (hFd : ∀ p ∈ HeegaardFloer.strip, DifferentiableAt ℝ F p)
    (hode : ∀ p ∈ HeegaardFloer.strip,
      fderiv ℝ F p (1, 0) + Complex.I * fderiv ℝ F p (0, 1) = Complex.I * a p.2 * F p) :
    (planeRep u F a).IsLinearization standardStructure := by
  intro ξ hξ p hp
  have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hn : HeegaardFloer.strip ∈ 𝓝 p :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hξd : DifferentiableAt ℝ ξ p :=
    ((hξ.1.2.1.differentiableOn (by simp)) p hps).differentiableAt hn
  have hz : fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
      (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))
      ((planeRep u F a).map p) (p.1, z))
        (extChartAt 𝓘(ℝ, Fin 1 → ℂ) ((planeRep u F a).map p) ((planeRep u F a).map p)) = 0 := by
    rw [show (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
        (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))
        ((planeRep u F a).map p) (p.1, z)) =
      fun _ => ((Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ :
        (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) from funext fun z => ContinuousLinearMap.ext fun v => by
      simp [pathInChart, chartAt_self_eq, standardStructure]
      rfl]
    exact fderiv_const_apply _
  simp only [frameInChart_eq_line, StripRep.operator, if_pos hps, hz, zero_apply, add_zero,
    fderivWithin_of_mem_nhds hn, planeRep_frame, planeRep_coframe, planeRep_potential,
    scalarMul_apply]
  have hprod : fderiv ℝ (fun q => F q • ξ q) p =
      F p • fderiv ℝ ξ p + (fderiv ℝ F p).smulRight (ξ p) :=
    ((hFd p hps).hasFDerivAt.smul hξd.hasFDerivAt).fderiv
  rw [hprod]
  funext k
  show F p * (fderiv ℝ ξ p (1, 0) k + (F p)⁻¹ * (Complex.I * (F p * fderiv ℝ ξ p (0, 1) k)) +
      Complex.I * a p.2 * ξ p k) =
    F p * fderiv ℝ ξ p (1, 0) k + fderiv ℝ F p (1, 0) * ξ p k +
      Complex.I * (F p * fderiv ℝ ξ p (0, 1) k + fderiv ℝ F p (0, 1) * ξ p k)
  have := hode p hps
  linear_combination (Complex.I * F p * fderiv ℝ ξ p (0, 1) k) * mul_inv_cancel₀ (hF p hps) -
    (ξ p k) * this

/-- An end, from formulas in `s` and a decaying exponential. -/
theorem hasEnd_planeRep {σ : ℤˣ} {c : ℝ} (hc : 0 < c) {x : ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hKU : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ U) {Gu GF Ga : ℝ × ℝ → ℂ}
    (hGu : ContDiffOn ℝ ∞ Gu U) (hGF : ContDiffOn ℝ ∞ GF U) (hGa : ContDiffOn ℝ ∞ Ga U)
    (hu : ∀ p ∈ HeegaardFloer.strip, u p = Gu (expCoords (((σ : ℤ) : ℝ) * c) p))
    (hFe : ∀ p ∈ HeegaardFloer.strip, F p = GF (expCoords (((σ : ℤ) : ℝ) * c) p))
    (hae : ∀ p ∈ HeegaardFloer.strip,
      Complex.I * a p.2 = Ga (expCoords (((σ : ℤ) : ℝ) * c) p))
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, Gu (s, 0) = x) {L : ℝ → ℂ} (hL : ∀ s ∈ Icc (0 : ℝ) 1, L s ≠ 0)
    (hLs : ∀ s, DifferentiableAt ℝ L s) (hLe : ∀ s ∈ Icc (0 : ℝ) 1, GF (s, 0) = L s)
    (hLa : ∀ s ∈ Icc (0 : ℝ) 1, Ga (s, 0) * L s = deriv L s) :
    (planeRep u F a).HasEnd (single x) σ := by
  have hS : ∀ {G : ℝ × ℝ → ℂ}, ContDiffOn ℝ ∞ G U → ContDiffOn ℝ ∞ (fun q => scalarMul (G q)) U :=
    fun h => scalarL.contDiff.comp_contDiffOn h
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      derivWithin (fun s => scalarMul (L s)) (Icc 0 1) s = scalarMul (deriv L s) := fun s hs =>
    (scalarL.hasFDerivAt.comp_hasDerivAt s (hLs s).hasDerivAt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)
  refine ⟨fun s => scalarMul (L s), fun s => scalarMul (L s)⁻¹,
    fun s hs => scalarMul_inverse (hL s hs),
    scalarL.contDiff.comp_contDiffOn
      ((hGF.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs =>
        hKU ⟨hs, left_mem_Icc.2 zero_le_one⟩).congr fun s hs => (hLe s hs).symm),
    ⟨0, fun p _ _ => by simp [chartAt_self_eq]⟩, ?_, ?_, ?_⟩
  · refine convergesAtEnd_of_eq_comp hc hU hKU (single.contDiff.comp_contDiffOn hGu)
      (fun p hp => ?_)
      fun s hs => ?_
    · simp [chartAt_self_eq, hu p hp]
    · simp [chartAt_self_eq, hx s hs]
  · rw [frameInChart_eq_line]
    exact convergesAtEnd_of_eq_comp hc hU hKU (hS hGF) (fun p hp => by simp [hFe p hp])
      fun s hs => by simp [hLe s hs]
  · refine convergesAtEnd_of_eq_comp hc hU hKU (hS hGa) (fun p hp => ?_) fun s hs => ?_
    · rw [planeRep_potential, hae p hp]
    · rw [hd s hs, scalarMul_comp, ← hLa s hs, mul_comm, mul_inv_cancel_right₀ (hL s hs)]

/-- The representative is smoothly over the class of a disk with the map `u`. -/
theorem isSmoothlyOver_planeRep {Tα Tβ : Set (Fin 1 → ℂ)} {x y : Fin 1 → ℂ}
    {φ : WhitneyClass Tα Tβ x y} (D : C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ))
    (hD : IsWhitneyDisk Tα Tβ x y D) (hφ : Quot.mk _ ⟨D, hD⟩ = φ)
    (hDu : ∀ p ∈ HeegaardFloer.strip, diskExtension D (stripPoint p) = single (u p))
    (hu : ContDiffOn ℝ ∞ u HeegaardFloer.strip) (hFs : ContDiffOn ℝ ∞ F HeegaardFloer.strip)
    (ha : ContDiff ℝ ∞ a) (hF : ∀ p ∈ HeegaardFloer.strip, F p ≠ 0)
    (hedge : ∀ t : ℝ,
      scalarMul (F (1, t)) '' realVectors 1 = tangentVectors Tα (single (u (1, t))) ∧
        scalarMul (F (0, t)) '' realVectors 1 = tangentVectors Tβ (single (u (0, t))))
    (hx : (planeRep u F a).HasEnd x (-1)) (hy : (planeRep u F a).HasEnd y 1)
    (hlim : ∀ σ : ℤˣ, ∃ L : ℝ → ℂ, ContDiff ℝ ∞ L ∧
      ConvergesAtEnd (fun p => scalarMul (F p)) (fun s => scalarMul (L s)) σ) :
    (planeRep u F a).IsSmoothlyOver φ := by
  refine ⟨⟨⟨D, hD, hφ, fun p hp => (hDu p hp).symm⟩, fun p hp => scalarMul_inverse (hF p hp), ?_,
    ?_, hedge, hx, hy⟩, fun z σ _ => ?_⟩
  · refine fun b hb => ?_
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_iff_contDiffWithinAt.2 ?_, ?_⟩
    · exact ((single.contDiff.comp_contDiffOn hu).comp contDiff_fst.contDiffOn
        fun q hq => hq.1) b hb
    · simp only [trivializationAt_model_space_apply]
      refine contMDiffWithinAt_iff_contDiffWithinAt.2 ?_
      exact (((scalarL.contDiff.comp_contDiffOn hFs).comp contDiff_fst.contDiffOn
        fun q hq => hq.1).clm_apply contDiff_snd.contDiffOn) b hb
  · exact scalarL.contDiff.comp_contDiffOn
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (ha.comp contDiff_snd))).contDiffOn)
  · obtain ⟨L, hL, hconv⟩ := hlim σ
    exact ⟨fun s => scalarMul (L s), (scalarL.contDiff.comp hL).contDiffOn, by
      rw [frameInChart_eq_line]; exact hconv⟩

end FloerAnalysis.Orientation
