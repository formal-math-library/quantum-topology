/-
The constant strip at a crossing of the torus has an invertible operator.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.TransverseCrossing

/-!
# The constant strip at a crossing of a meridian and a longitude

For the constant family at the complex structure the constant strip at such a crossing has a
representative that does not depend on the time, with an invertible linearised operator.  So its
orientation is forced.

## Main results

* `FarFloer.ContactIndependence.exists_static_stripRep_point`: the representative.
-/

open scoped Manifold ContDiff Real Topology

open Complex Set Metric HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.TorusShear
  FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.TorusCrossing

noncomputable section

namespace FarFloer.ContactIndependence

/-- The constant strip at a crossing of a meridian and a longitude has a representative that does
not depend on the time and has an invertible operator for the complex structure. -/
theorem exists_static_stripRep_point (c : ℂ)
    (hW : IsWhitneyDisk (torus (TorusModel.meridian (Circle.exp c.im)))
      (torus (TorusModel.longitude (Circle.exp c.re)))
      (point c) (point c) (ContinuousMap.const (closedBall (0 : ℂ) 1) (point c))) :
    ∃ r : StripRep 1 SymTorus, r.IsOver (Quot.mk _ ⟨_, hW⟩) ∧ (∀ p, r.map p = (point c)) ∧
      IsFamilyLinearization r (fun s _ => complexStructurePath SymTorus s) ∧
      (∀ p : ℝ × ℝ, ∀ t : ℝ, r.map p = r.map (p.1, t) ∧ r.frame p = r.frame (p.1, t) ∧
        r.coframe p = r.coframe (p.1, t) ∧ r.potential p = r.potential (p.1, t)) ∧
      (noBorder 1).IsFraming (familyOperator r fun s _ => complexStructurePath SymTorus s)
        (stripSections 1) (stripTargets 1) (stripForms 1) := by
  obtain ⟨L, hL, a, ha, hLa⟩ := exists_hasMFDerivAt_entry (c := c)
  have hinj : Function.Injective L := fun v v' h => by
    rw [hLa, hLa] at h
    exact funext fun k => Subsingleton.elim k 0 ▸ mul_left_cancel₀ ha h
  set F := frameFactor a⁻¹ with hFdef
  have hF : ∀ p, F p ≠ 0 := fun p => mul_ne_zero (inv_ne_zero ha) (Complex.exp_ne_zero _)
  have hFc : ContDiff ℝ ∞ F := contDiff_const.mul contDiff_crossingFrame
  have hFd : ∀ p, HasFDerivAt F (a⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (crossingFrame p * (Complex.I * (π / 2)))) p := fun p =>
    (hasFDerivAt_crossingFrame p).const_mul a⁻¹
  set q : StripRep 1 (Fin 1 → ℂ) := planeRep (fun _ => 0) F crossingCoefficient.toFun
  have hend : ∀ σ : ℤˣ, q.HasEnd (single (0 : ℂ)) σ := fun σ =>
    hasEnd_planeRep (u := fun _ => 0) (F := F) (a := crossingCoefficient.toFun) (σ := σ) (c := 1)
      one_pos (x := 0) isOpen_univ (subset_univ _) (Gu := fun _ => 0) (GF := F)
      (Ga := fun _ => Complex.I * (π / 2 : ℝ)) contDiffOn_const hFc.contDiffOn contDiffOn_const
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (L := fun s => F (s, 0)) (fun _ _ => hF _)
      (fun s => (hFc.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s)
      (fun _ _ => rfl) fun s _ => by
        have hd : HasDerivAt (fun s : ℝ => F (s, 0)) (F (s, 0) * (Complex.I * (π / 2))) s := by
          have := (hFd (s, 0)).comp_hasDerivAt s
            ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
          simpa [Function.comp_def, hFdef, frameFactor, mul_assoc] using this
        rw [hd.deriv]
        push_cast
        ring
  set r : StripRep 1 SymTorus := ((fun _ => (point c)), q.2)
  have hchart : ∀ p, r.frameInChart (point c) p = q.frame p := fun p => by
    show (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (point c)) (point c) :
      (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)).comp (q.frame p) = _
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun (mfderiv_extChartAt_self (point c)) _
  have hinv : ∀ p, (r.frame p).comp (r.coframe p) = ContinuousLinearMap.id ℝ _ ∧
      (r.coframe p).comp (r.frame p) = ContinuousLinearMap.id ℝ _ :=
    fun p => scalarMul_inverse (hF p)
  have hop : familyOperator r (fun s _ => complexStructurePath SymTorus s) =
      q.operator standardStructure := rfl
  refine ⟨r, ⟨⟨_, hW, rfl, fun p _ => ?_⟩, fun p _ => hinv p, ?_, ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩,
    fun p => rfl, ?_, ?_, ?_⟩
  · unfold diskExtension
    split <;> rfl
  · intro b hb
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_const, ?_⟩
    refine ContMDiffWithinAt.congr_of_eventuallyEq_of_mem
      (f := fun c : (ℝ × ℝ) × (Fin 1 → ℂ) => scalarMul (F c.1) c.2) ?_ ?_ hb
    · exact contMDiffWithinAt_iff_contDiffWithinAt.2
        (((scalarL.contDiff.comp_contDiffOn (hFc.contDiffOn (s := HeegaardFloer.strip))).comp
          contDiff_fst.contDiffOn fun q hq => hq.1).clm_apply contDiff_snd.contDiffOn b hb)
    · refine Filter.Eventually.of_forall fun b' => ?_
      have hcoord : ∀ w : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) (point c),
          (trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) (point c) ⟨(point c), w⟩).2 =
            mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (point c))
              (point c) w := fun w => by
        rw [← (trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ))
            (point c)).continuousLinearMapAt_apply_of_mem (R := ℝ)
            (FiberBundle.mem_baseSet_trivializationAt' (point c)),
          TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ (point c))]
        rfl
      exact (hcoord _).trans (DFunLike.congr_fun (mfderiv_extChartAt_self (point c)) _)
  · exact scalarL.contDiff.comp_contDiffOn ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.comp contDiff_snd))).contDiffOn)
  · show scalarMul (F (1, t)) '' realVectors 1 =
      tangentVectors (torus (TorusModel.meridian (Circle.exp c.im))) (point c)
    rw [tangentVectors_meridian hL hinj]
    ext v
    simp only [mem_image, realVectors, mem_ofPred, scalarMul_apply, hLa, hFdef, frameFactor,
      crossingFrame_one, mul_one]
    refine ⟨?_, fun h => ⟨a • v, fun k => ?_, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      simp [mul_inv_cancel_left₀ ha, hw 0]
    · simpa [Subsingleton.elim k 0] using h
    · rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  · show scalarMul (F (0, t)) '' realVectors 1 =
      tangentVectors (torus (TorusModel.longitude (Circle.exp c.re))) (point c)
    rw [tangentVectors_longitude hL hinj]
    ext v
    simp only [mem_image, realVectors, mem_ofPred, scalarMul_apply, hLa, hFdef, frameFactor,
      crossingFrame_zero]
    refine ⟨?_, fun h => ⟨(Complex.I * a) • v, fun k => ?_, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      simp [← mul_assoc, mul_inv_cancel₀ ha, hw 0]
    · simpa [Subsingleton.elim k 0, mul_assoc] using h
    · rw [smul_smul, show a⁻¹ * -Complex.I * (Complex.I * a) = 1 from by
        rw [show a⁻¹ * -Complex.I * (Complex.I * a) = -(Complex.I * Complex.I) * (a⁻¹ * a) by ring,
          Complex.I_mul_I, inv_mul_cancel₀ ha]
        ring, one_smul]
  iterate 2
    obtain ⟨l, l', h1, h2, -, -, h5, h6⟩ := hend _
    refine ⟨l, l', h1, h2, ⟨0, fun p _ _ => mem_extChartAt_source (point c)⟩, fun n =>
      ⟨1, one_pos, 0, 0, fun p _ _ => ?_⟩, ?_, h6⟩
    · simp [r, StripRep.map]
    · rw [funext hchart]
      rw [frameInChart_eq_line] at h5
      exact h5
  · intro ξ hξ p hp
    have h := isLinearization_planeRep (u := fun _ => 0) (F := F) (a := crossingCoefficient.toFun)
      (fun p _ => hF p) (fun p _ => (hFd p).differentiableAt) (fun p _ => by
        rw [(hFd p).fderiv]
        simp [hFdef, frameFactor, crossingCoefficient]
        ring) ξ hξ p hp
    have hz : fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
        (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))
        (q.map p) (p.1, z)) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (q.map p) (q.map p)) = 0 := by
      rw [show (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
          (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))
          (q.map p) (p.1, z)) =
        fun _ => ((Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ :
          (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) from funext fun z => ContinuousLinearMap.ext fun v => by
        simp [pathInChart, chartAt_self_eq, standardStructure]
        rfl]
      exact fderiv_const_apply _
    rw [hz, frameInChart_eq_line] at h
    show r.frame p (familyOperator r _ ξ p) =
      fderiv ℝ (fun p' => r.frameInChart (point c) p' (ξ p')) p (1, 0) + _ + _
    rw [funext hchart, hop]
    have hx : fderiv ℝ
        (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ) (fun s => complexStructurePath SymTorus s)
        (point c) (p.1, z)) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (point c) (point c)) = 0 :=
      fderiv_pathInChart_complexStructurePath (point c) p.1
    refine h.trans ?_
    show _ = _ + _ + (fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
      (fun s => complexStructurePath SymTorus s) (point c) (p.1, z))
      (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (point c) (point c))) (r.frame p (ξ p))
      (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (point c) (r.map p')) p (0, 1))
    rw [hx, show r.map p = (point c) from rfl, funext hchart]
    simp only [zero_apply]
    rfl
  · exact fun p t => ⟨rfl, rfl, rfl, rfl⟩
  · rw [hop]
    have h : IsScalarRep q standardStructure crossingCoefficient.toFun :=
      isScalarRep_planeRep fun p _ => hF p
    have hlin := isLinearMap_operator q
      (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))
    refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
      fun _ _ _ => funext fun i => i.elim0, fun f hf y => ?_⟩
    obtain ⟨ξ, hξ, hξf⟩ := h.surjOn crossingCoefficient hf
    refine ⟨(ξ, Fin.elim0), ⟨hξ, Prod.ext ?_ (funext fun i => i.elim0)⟩, ?_⟩
    · show q.operator standardStructure ξ + ∑ j : Fin 0, _ = f
      simp [hξf]
    · rintro ⟨η, w⟩ ⟨hη, hηe⟩
      have hηf : q.operator standardStructure η = f := by
        have : q.operator standardStructure η + ∑ j : Fin 0, _ = f := congrArg Prod.fst hηe
        simpa using this
      have hd : η - ξ ∈ stripSections 1 := (sectionSubmodule 1).sub_mem hη hξ
      have h0 : q.operator standardStructure (η - ξ) = 0 :=
        (hlin.map_sub ⟨η, hη⟩ ⟨ξ, hξ⟩).trans (sub_eq_zero.2 (hηf.trans hξf.symm))
      obtain ⟨c', hc', ⟨C, hC⟩, he⟩ := h.exists_kernel crossingCoefficient hd h0
      have hc0 := crossingCoefficient_eq_zero hc' hC
      refine Prod.ext (sub_eq_zero.1 (he.trans (funext fun p => funext fun k => ?_)))
        (funext fun i => i.elim0)
      simp [toSection, hc0]

end FarFloer.ContactIndependence

end
