/-
The constant disk at the crossing of the two axes of the plane has an invertible operator.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Coefficients
import Canon.Lemmas.FloerAnalysis.Orientation.Model.PlaneRep

/-!
# The crossing of two lines

## Main definitions

* `FloerAnalysis.Orientation.crossingClass`: the class of the constant disk at the origin, between
  the real and the imaginary axis.
* `FloerAnalysis.Orientation.crossingRep`: its representative, with the frame `e^{iπ (s - 1) / 2}`.

## Main results

* `FloerAnalysis.Orientation.isFraming_crossingRep`: its operator is invertible.
-/

open Set Filter HeegaardFloer HeegaardFloer.PlaneModel SingularInstanton
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis.Orientation

/-- The imaginary axis in the plane. -/
def imaginaryAxis : Set (Fin 1 → ℂ) := {w | (w 0).re = 0}

/-- The real axis in the plane. -/
def realAxis : Set (Fin 1 → ℂ) := {w | (w 0).im = 0}

/-- The velocities of the curves in a line through the origin are the vectors of the line. -/
theorem tangentVectors_line (L : (Fin 1 → ℂ) →L[ℝ] ℝ) {q : Fin 1 → ℂ} (hq : L q = 0) :
    tangentVectors {w | L w = 0} q = {w | L w = 0} := by
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro v ⟨c, hc, hsub, -, rfl⟩
    have hd : DifferentiableAt ℝ c 0 :=
      ((contMDiff_iff_contDiff.1 hc).differentiable (by simp)).differentiableAt
    have h := L.hasFDerivAt.comp (0 : ℝ) hd.hasFDerivAt
    rw [show (⇑L ∘ c) = fun _ => (0 : ℝ) from funext fun τ => hsub (mem_range_self τ)] at h
    show L ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) c 0 : ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ)) = 0
    rw [mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun (h.unique (hasFDerivAt_const (0 : ℝ) (0 : ℝ))) (1 : ℝ) :)
  · refine ⟨fun τ : ℝ => q + τ • v,
      contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.smul contDiff_const)), ?_,
      by simp, ?_⟩
    · rintro _ ⟨τ, rfl⟩
      simp [hq, mem_ofPred.1 hv]
    · show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) (fun τ : ℝ => q + τ • v) 0 :
        ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ) = v
      rw [mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun (((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add q).fderiv
        (1 : ℝ)).trans (by simp)

theorem isWhitneyDisk_crossing :
    IsWhitneyDisk realAxis imaginaryAxis (0 : Fin 1 → ℂ) 0 (ContinuousMap.const _ 0) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => Complex.zero_im, fun _ _ _ => Complex.zero_re⟩

/-- The class of the constant disk at the origin. -/
def crossingClass : WhitneyClass realAxis imaginaryAxis (0 : Fin 1 → ℂ) 0 :=
  Quot.mk _ ⟨_, isWhitneyDisk_crossing⟩

/-- The frame `e^{iπ (s - 1) / 2}`. -/
def crossingFrame (p : ℝ × ℝ) : ℂ := Complex.exp (Complex.I * (π / 2) * (p.1 - 1))

theorem contDiff_crossingFrame : ContDiff ℝ ∞ crossingFrame :=
  (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).sub contDiff_const)).cexp

theorem hasFDerivAt_crossingFrame (p : ℝ × ℝ) :
    HasFDerivAt crossingFrame ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (crossingFrame p * (Complex.I * (π / 2)))) p := by
  have h : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (π / 2) * (s - 1)))
      (crossingFrame p * (Complex.I * (π / 2))) p.1 := by
    refine ((((hasDerivAt_id p.1).ofReal_comp).sub_const (1 : ℂ)).const_mul
      (Complex.I * (π / 2))).cexp.congr_deriv ?_
    simp [crossingFrame]
  exact h.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt |>.congr_fderiv
    (by ext <;> simp)

theorem crossingFrame_one (t : ℝ) : crossingFrame (1, t) = 1 := by simp [crossingFrame]

theorem crossingFrame_zero (t : ℝ) : crossingFrame (0, t) = -Complex.I := by
  rw [crossingFrame, show Complex.I * (π / 2) * (((0 : ℝ) : ℂ) - 1) =
    ((-(π / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  simp

/-- The representative of the constant disk at the crossing. -/
def crossingRep : StripRep 1 (Fin 1 → ℂ) :=
  planeRep (fun _ => 0) crossingFrame crossingCoefficient.toFun

theorem crossingRep_static (p : ℝ × ℝ) (t : ℝ) :
    crossingRep.map p = crossingRep.map (p.1, t) ∧
      crossingRep.frame p = crossingRep.frame (p.1, t) ∧
      crossingRep.coframe p = crossingRep.coframe (p.1, t) ∧
      crossingRep.potential p = crossingRep.potential (p.1, t) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem hasEnd_crossingRep (σ : ℤˣ) : crossingRep.HasEnd (0 : Fin 1 → ℂ) σ := by
  have h := hasEnd_planeRep (u := fun _ => 0) (F := crossingFrame)
    (a := crossingCoefficient.toFun) (σ := σ) (c := 1) one_pos (x := 0) isOpen_univ
    (subset_univ _) (Gu := fun _ => 0) (GF := crossingFrame)
    (Ga := fun _ => Complex.I * (π / 2 : ℝ)) contDiffOn_const contDiff_crossingFrame.contDiffOn
    contDiffOn_const (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (L := fun s => crossingFrame (s, 0)) (fun _ _ => Complex.exp_ne_zero _)
    (fun s => (contDiff_crossingFrame.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) s) (fun _ _ => rfl) fun s _ => by
      have hd : HasDerivAt (fun s : ℝ => crossingFrame (s, 0))
          (crossingFrame (s, 0) * (Complex.I * (π / 2))) s := by
        have := (hasFDerivAt_crossingFrame (s, 0)).comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
        simpa [Function.comp_def] using this
      rw [hd.deriv]
      push_cast
      ring
  simpa [map_zero, crossingRep] using h

theorem isSmoothlyOver_crossingRep : crossingRep.IsSmoothlyOver crossingClass := by
  refine isSmoothlyOver_planeRep _ isWhitneyDisk_crossing rfl
    (fun p _ => by unfold diskExtension; split <;> simp) contDiffOn_const
    contDiff_crossingFrame.contDiffOn contDiff_const (fun _ _ => Complex.exp_ne_zero _)
    (fun t => ?_) (hasEnd_crossingRep _) (hasEnd_crossingRep _) fun σ =>
    ⟨fun s => crossingFrame (s, 0),
      contDiff_crossingFrame.comp (contDiff_id.prodMk contDiff_const),
      fun n => ⟨1, one_pos, 0, 0, fun p _ _ => by simp [crossingFrame]⟩⟩
  have e1 : tangentVectors realAxis (single (0 : ℂ)) = realAxis :=
    tangentVectors_line (Complex.imCLM.comp coord) (by simp)
  have e2 : tangentVectors imaginaryAxis (single (0 : ℂ)) = imaginaryAxis :=
    tangentVectors_line (Complex.reCLM.comp coord) (by simp)
  rw [crossingFrame_one, crossingFrame_zero, e1, e2]
  refine ⟨?_, ?_⟩
  · ext w
    simp only [mem_image, realAxis, mem_ofPred, realVectors, scalarMul_apply, one_smul]
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ hv 0, fun h => ⟨w, fun k => Subsingleton.elim k 0 ▸ h, rfl⟩⟩
  · ext w
    simp only [mem_image, imaginaryAxis, mem_ofPred, realVectors, scalarMul_apply]
    refine ⟨fun ⟨v, hv, e⟩ => e ▸ by simp [hv 0], fun h => ⟨Complex.I • w, fun k => ?_, ?_⟩⟩
    · simp [Subsingleton.elim k 0, h]
    · rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem isLinearization_crossingRep : crossingRep.IsLinearization standardStructure :=
  isLinearization_planeRep (fun _ _ => Complex.exp_ne_zero _)
    (fun p _ => (hasFDerivAt_crossingFrame p).differentiableAt) fun p _ => by
      rw [(hasFDerivAt_crossingFrame p).fderiv]
      simp [crossingCoefficient]
      ring

theorem operator_zero (r : StripRep 1 (Fin 1 → ℂ)) :
    r.operator standardStructure 0 = 0 :=
  (isLinearMap_operator r standardStructure).map_zero

/-- The operator is invertible: it is framed by the empty border. -/
theorem isFraming_crossingRep :
    (noBorder 1).IsFraming (crossingRep.operator standardStructure) (stripSections 1)
      (stripTargets 1) (stripForms 1) := by
  have h : IsScalarRep crossingRep standardStructure crossingCoefficient.toFun :=
    isScalarRep_planeRep fun _ _ => Complex.exp_ne_zero _
  have hlin := isLinearMap_operator crossingRep
    (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
    fun _ _ _ => funext fun i => i.elim0, fun f hf y => ?_⟩
  obtain ⟨ξ, hξ, hξf⟩ := h.surjOn crossingCoefficient hf
  refine ⟨(ξ, Fin.elim0), ⟨hξ, Prod.ext ?_ (funext fun i => i.elim0)⟩, ?_⟩
  · show crossingRep.operator standardStructure ξ + ∑ j : Fin 0, _ = f
    simp [hξf]
  · rintro ⟨η, q⟩ ⟨hη, hηe⟩
    have hηf : crossingRep.operator standardStructure η = f := by
      have : crossingRep.operator standardStructure η + ∑ j : Fin 0, _ = f := congrArg Prod.fst hηe
      simpa using this
    have hd : η - ξ ∈ stripSections 1 := (sectionSubmodule 1).sub_mem hη hξ
    have h0 : crossingRep.operator standardStructure (η - ξ) = 0 := by
      have := hlin.map_sub ⟨η, hη⟩ ⟨ξ, hξ⟩
      exact this.trans (sub_eq_zero.2 (hηf.trans hξf.symm))
    obtain ⟨c, hc, ⟨C, hC⟩, he⟩ := h.exists_kernel crossingCoefficient hd h0
    have hc0 := crossingCoefficient_eq_zero hc hC
    refine Prod.ext (sub_eq_zero.1 (he.trans (funext fun p => funext fun k => ?_)))
      (funext fun i => i.elim0)
    simp [toSection, hc0]

end FloerAnalysis.Orientation
