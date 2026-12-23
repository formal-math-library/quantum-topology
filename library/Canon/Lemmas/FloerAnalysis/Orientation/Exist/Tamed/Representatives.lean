/-
Operators of representatives for tamed paths are realised by Fredholm operators.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Operator
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# Tamed paths along representatives

A path of almost complex structures is tamed for two subsets when at every point one form tames
all its members, the tangent vectors of each subset being isotropic for it.  Read in a gauge along
a representative it is a tamed field, whose limits at the ends are tamed; so the operator of every
representative for it is realised between `W^{1,p}` and `L^p` by a Fredholm operator.

## Main definitions and results

* `FloerAnalysis.Orientation.IsTamedPath`: tamed paths.
* `FloerAnalysis.Orientation.IsTamedPath.scaled`: scaling keeps them tamed.
* `FloerAnalysis.Orientation.IsTamedPath.isTamedField`: the field in a gauge.
* `FloerAnalysis.Orientation.isFredholm_of_gauge`: fields that are tamed in a gauge.
* `FloerAnalysis.Orientation.IsTamedPath.realises`: the realisation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- At every point one form tames all the members of the path, and the tangent vectors of the
two subsets are isotropic for it. -/
def IsTamedPath (Tα Tβ : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
    ∀ x : X, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, IsTamingForm β ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, v ≠ 0 → 0 < β v (GLUB.flatPath J s x v)) ∧
      (x ∈ Tα → ∀ v ∈ tangentVectors Tα x, ∀ w ∈ tangentVectors Tα x, β v w = 0) ∧
      (x ∈ Tβ → ∀ v ∈ tangentVectors Tβ x, ∀ w ∈ tangentVectors Tβ x, β v w = 0)

variable {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {r : StripRep d X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The form at a point tames every member there. -/
theorem IsTamedPath.exists_form (hJ : IsTamedPath Tα Tβ J) (z : X) :
    ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy β (GLUB.flatPath J s z)) ∧
      (z ∈ Tα → ∀ v ∈ tangentVectors Tα z, ∀ w ∈ tangentVectors Tα z, β v w = 0) ∧
      (z ∈ Tβ → ∀ v ∈ tangentVectors Tβ z, ∀ w ∈ tangentVectors Tβ z, β v w = 0) := by
  obtain ⟨β, hβ, hpos, hα, hβ'⟩ := hJ.2 z
  exact ⟨β, fun s hs => ⟨hβ, ContinuousLinearMap.ext fun v => hJ.1.1 s hs z v, hpos s hs⟩, hα, hβ'⟩

/-- The coefficients at the centre of a chart are the path. -/
theorem coefficients_self (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (z : X) (s : ℝ) :
    coefficients J z (s, extChartAt 𝓘(ℝ, Fin d → ℂ) z z) = GLUB.flatPath J s z := by
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z with he
  have hl : e.symm (e z) = z := e.left_inv (mem_extChartAt_source z)
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓘(ℝ, Fin d → ℂ)) (mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) z)
  rw [show range (𝓘(ℝ, Fin d → ℂ) : (Fin d → ℂ) → (Fin d → ℂ)) = univ by simp,
    mfderivWithin_univ] at hinv
  set D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e z with hD
  set D' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e.symm (e z) with hD'
  have hD1 : D = 1 := mfderiv_extChartAt_self
  have hD'1 : D' = 1 := by
    have h2 : D' * D = 1 := hinv
    rwa [hD1, mul_one] at h2
  have hc : coefficients J z (s, e z) = D * GLUB.flatPath J s z * D' := by
    rw [hD, hD']
    simp only [coefficients]
    rw [hl]
    rfl
  rw [hc, hD1, hD'1, one_mul, mul_one]

/-- The path read in a gauge along a representative. -/
def pathInGauge (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (G p) * lead r J p * G p

/-- A frame of a representative is invertible. -/
theorem isUnit_frame (hr : r.IsOver φ) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    IsUnit (r.frame p) :=
  ⟨⟨r.frame p, r.coframe p, (hr.2.1 p hp).1, (hr.2.1 p hp).2⟩, rfl⟩

/-- The frame followed by the gauge carries the path in the gauge to the path. -/
theorem pathInGauge_eq (hr : r.IsOver φ) (hG : IsGauge F r x y k G) {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) :
    pathInGauge r J G p =
      Ring.inverse (r.frame p * G p) * GLUB.flatPath J p.1 (r.map p) * (r.frame p * G p) := by
  have hf := isUnit_frame hr hp
  have hM : IsUnit (r.frame p * G p) := hf.mul (hG.isUnit hp)
  have h : r.frame p * G p * pathInGauge r J G p =
      GLUB.flatPath J p.1 (r.map p) * (r.frame p * G p) := by
    rw [pathInGauge, ← mul_assoc, ← mul_assoc, mul_assoc (r.frame p) (G p),
      Ring.mul_inverse_cancel _ (hG.isUnit hp), mul_one,
      show lead r J p = r.coframe p * (GLUB.flatPath J p.1 (r.map p) * r.frame p) from rfl,
      ← mul_assoc, show r.frame p * r.coframe p = 1 from (hr.2.1 p hp).1, one_mul, mul_assoc]
  rw [mul_assoc (Ring.inverse _), ← h, ← mul_assoc, Ring.inverse_mul_cancel _ hM, one_mul]

/-- The limit of the path read in a gauge at an end. -/
def endLead (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (z : X)
    (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ) (s : ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (B * TR.endRotation θ s) * GLUB.flatPath J s z * (B * TR.endRotation θ s)

/-- At an end where the gauge tends to a rotated frame the path read in it tends to its limit. -/
theorem endLimit_pathInGauge (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hG : IsGauge F r x y k G) {z : X} {σ : ℤˣ} (he : r.HasEnd z σ)
    {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsUnit B) {θ : Fin d → ℝ}
    (hlim : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
      (fun s => B.comp (TR.endRotation θ s)) σ) :
    EndLimit (pathInGauge r J G) (endLead J z B θ) σ := by
  obtain ⟨R, l, hR, -, hmap, -, -⟩ := exists_rep_end hr he
  set H : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => B * TR.endRotation θ s
  have hN : EndLimit (fun p => r.frameInChart z p * G p) H σ :=
    endLimit_of_convergesAtEnd (R := R) (fun p hp => ((contDiffWithinAt_frameInChart hr hp.1
      (hR p hp.1 hp.2.le)).1.clm_comp (hG.contDiffOn p hp.1)).mono inter_subset_left)
      (contDiffOn_const.clm_comp (contDiffOn_rotation θ)) hlim
  have hc : EndLimit (fun p => coefficients J z (p.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)))
      (fun s => GLUB.flatPath J s z) σ :=
    (hmap.comp (Φ := coefficients J z) (V := univ ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)
      (isOpen_univ.prod (isOpen_extChartAt_target z))
      ((contDiffOn_coefficients hJ.2 z).mono fun a ha => ⟨ha.1.1, ha.2.2⟩)
      fun s _ => ⟨mem_univ _, mem_extChartAt_target z⟩).congr_limit
      fun s _ => (coefficients_self J z s).symm
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (H s) := fun s _ => hB.mul (isUnit_endRotation θ s)
  refine (((hN.inverse hu).mul hc).mul hN).congr (T₀ := R) fun p hp hT => ?_
  have hfu := frameInChart_inverse (hr.2.1 p hp) (hR p hp hT)
  show Ring.inverse (G p) * lead r J p * G p = Ring.inverse (r.frameInChart z p * G p) * _ *
    (r.frameInChart z p * G p)
  rw [lead_eq_chart hr hp (hR p hp hT), Ring.inverse_mul (Or.inl hfu)]
  simp only [mul_assoc]

/-- **Read in a gauge a tamed path is a tamed field.** -/
theorem IsTamedPath.isTamedField (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ)
    (hG : IsGauge F r x y k G) :
    IsTamedField (F.angle x) (shiftEnd k (F.angle y)) (pathInGauge r J G)
      (endLead J x ((F.frameβ x).restrictScalars ℝ) (F.angle x))
      (endLead J y ((F.frameβ y).restrictScalars ℝ) (shiftEnd k (F.angle y))) := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have hux : IsUnit ((F.frameβ x).restrictScalars ℝ) :=
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β x hxI.2)
  have huy : IsUnit ((F.frameβ y).restrictScalars ℝ) :=
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β y hyI.2)
  have hend : ∀ (z : X) (θ : Fin d → ℝ), z ∈ Tα ∩ Tβ →
      TR.endRotation θ 1 = TR.endRotation (F.angle z) 1 →
      IsTamedEnd θ (endLead J z ((F.frameβ z).restrictScalars ℝ) θ) := by
    intro z θ hz hθ
    obtain ⟨β, hβ, hα, hβ'⟩ := hJ.exists_form z
    set B := (F.frameβ z).restrictScalars ℝ with hBdef
    have hu : IsUnit B := ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β z hz.2)
    refine ⟨β.bilinearComp B B, fun s hs => ?_, fun v w hv hw => ?_, fun v w hv hw => ?_⟩
    · have h := (hβ s hs).conj hu fun v => map_smul (F.frameβ z) Complex.I v
      have e : ∀ a : ℝ, TR.endRotation θ a * TR.endRotation θ (-a) = 1 := fun a =>
        ContinuousLinearMap.ext fun v => by
          simpa using TR.endRotation_neg_apply θ (-a) v
      have h' : TR.endRotation θ s * endLead J z B θ s * TR.endRotation θ (-s) =
          Ring.inverse B * GLUB.flatPath J s z * B := by
        rw [endLead, Ring.inverse_mul (Or.inl hu), inverse_endRotation]
        calc _ = TR.endRotation θ s * TR.endRotation θ (-s) *
              (Ring.inverse B * GLUB.flatPath J s z * B) *
                (TR.endRotation θ s * TR.endRotation θ (-s)) := by noncomm_ring
          _ = _ := by rw [e, one_mul, mul_one]
      rw [h']
      exact h
    · simp only [ContinuousLinearMap.bilinearComp_apply]
      refine hβ' hz.2 _ ?_ _ ?_ <;> rw [← F.image_β z hz.2]
      exacts [mem_image_of_mem _ hv, mem_image_of_mem _ hw]
    · simp only [ContinuousLinearMap.bilinearComp_apply]
      rw [hθ, show B (TR.endRotation (F.angle z) 1 v) = F.frameα z v from (F.rotation z hz v).symm,
        show B (TR.endRotation (F.angle z) 1 w) = F.frameα z w from (F.rotation z hz w).symm]
      refine hα hz.1 _ ?_ _ ?_ <;> rw [← F.image_α z hz.1]
      exacts [mem_image_of_mem _ hv, mem_image_of_mem _ hw]
  refine ⟨((contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp).clm_comp
      (((hasUniformDerivBounds_coefficients hr hJ.1).1.1 ()).of_le le_rfl)).clm_comp hG.contDiffOn,
    endLimit_pathInGauge hJ.1 hr hG hr.2.2.2.2.2.1 hux hG.left,
    endLimit_pathInGauge hJ.1 hr hG hr.2.2.2.2.2.2 huy hG.right, fun p hp => ?_,
    hend x _ hxI rfl, hend y _ hyI (endRotation_shiftEnd_one k _)⟩
  obtain ⟨β, hβ, hα, hβ'⟩ := hJ.exists_form (r.map p)
  set M := r.frame p * G p with hM
  refine ⟨β.bilinearComp M M, ?_, fun he => ?_⟩
  · rw [pathInGauge_eq hr hG hp]
    exact (hβ p.1 hp.1).conj ((isUnit_frame hr hp).mul (hG.isUnit hp))
      fun v => hG.map_smul_I p hp v
  · obtain ⟨s, t⟩ := p
    intro v w hv hw
    simp only [ContinuousLinearMap.bilinearComp_apply, hM]
    rcases he with e | e <;> simp only at e <;> subst e
    · show β (r.frame (0, t) (G (0, t) v)) (r.frame (0, t) (G (0, t) w)) = 0
      rw [hG.edge_zero, hG.edge_zero]
      refine hβ' (map_edge_mem hr t).2 _ ?_ _ ?_ <;> rw [← F.image_β _ (map_edge_mem hr t).2]
      exacts [mem_image_of_mem _ hv, mem_image_of_mem _ hw]
    · show β (r.frame (1, t) (G (1, t) v)) (r.frame (1, t) (G (1, t) w)) = 0
      rw [hG.edge_one, hG.edge_one]
      refine hα (map_edge_mem hr t).1 _ ?_ _ ?_ <;> rw [← F.image_α _ (map_edge_mem hr t).1]
      exacts [mem_image_of_mem _ hv, mem_image_of_mem _ hw]

section Complex

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **Scaling keeps a path tamed.** -/
theorem IsTamedPath.scaled (hJ : IsTamedPath Tα Tβ J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsTamedPath Tα Tβ (Scaling.scaledPath (fun _ _ => t) J) := by
  refine ⟨Scaling.isAlmostComplexPath_scaledPath hJ.1 contMDiffOn_const fun s hs z => ?_,
    fun z => ?_⟩
  · obtain ⟨β, hβ, -⟩ := hJ.exists_form z
    exact (hβ s hs).isUnit ht
  · obtain ⟨β, hβ, hα, hβ'⟩ := hJ.exists_form z
    exact ⟨β, (hβ 0 (left_mem_Icc.2 zero_le_one)).form,
      fun s hs v hv => ((hβ s hs).scale ht).pos v hv, hα, hβ'⟩

/-- **The operator of a leading coefficient along a representative is Fredholm** when in a gauge
it is a tamed field. -/
theorem isFredholm_of_gauge {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hr : r.IsOver φ) (hG : IsGauge F r x y k G)
    {L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {Km Kp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : HasUniformDerivBounds ⊤ (fun _ : Unit => L) HeegaardFloer.strip)
    (hP : HasUniformDerivBounds ⊤ (fun _ : Unit => r.potential) HeegaardFloer.strip)
    (hfield : IsTamedField (F.angle x) (shiftEnd k (F.angle y))
      (fun q => Ring.inverse (G q) * L q * G q) Km Kp) :
    (TR.linOperator L r.potential : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p stripVolume).IsFredholm := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  obtain ⟨hGb, hG'b⟩ := IsGauge.hasBoundedDeriv hr hG
  obtain ⟨CA, -, hCA⟩ := hA.exists_norm_le
  obtain ⟨CP, -, hCP⟩ := hP.exists_norm_le
  have hbound : ∀ {H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      HasBoundedDeriv H HeegaardFloer.strip → ∃ C, ∀ q ∈ HeegaardFloer.strip,
        ‖H q‖ ≤ C ∧ ‖fderivWithin ℝ H HeegaardFloer.strip q‖ ≤ C := fun {H} hH => by
    obtain ⟨C₀, h₀⟩ := hH.2 0
    obtain ⟨C₁, h₁⟩ := hH.2 1
    refine ⟨max C₀ C₁, fun q hq => ⟨?_, ?_⟩⟩
    · have := h₀ q hq
      rw [norm_iteratedFDerivWithin_zero] at this
      exact this.trans (le_max_left _ _)
    · have := h₁ q hq
      rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip q hq)] at this
      exact this.trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbound hGb
  obtain ⟨C', hC'⟩ := hbound hG'b
  obtain ⟨CL, -, hCL⟩ := (hasBoundedDeriv_of_endLimits hfield.contDiffOn hfield.right
    hfield.left).uniform.exists_norm_le
  have hedge : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ (t : ℝ) v,
      G (j, t) v ∈ CR.realSubspace d ↔ v ∈ CR.realSubspace d := fun j hj t v => by
    have hq : (j, t) ∈ HeegaardFloer.strip := ⟨by rcases hj with rfl | rfl <;> simp, mem_univ _⟩
    refine ⟨fun h => ?_, fun h => (IsGauge.mem_realVectors hr hG hq hj h).1⟩
    have := (IsGauge.mem_realVectors hr hG hq hj h).2
    rwa [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hG.isUnit hq)] at this
  obtain ⟨e, e', S, hSc, ⟨CS, hCS⟩, hSeq, hconj⟩ := TR.exists_structureGaugeEquiv (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (F₀' := fun _ => CR.realSubspace d) (F₁' := fun _ => CR.realSubspace d)
    (J := L) (J' := fun q => Ring.inverse (G q) * L q * G q) (A := r.potential) hGb.1 hG'b.1
    (fun q hq v => ⟨DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hG.isUnit hq)) v,
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hq)) v⟩)
    (fun q hq v => DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hq))
      (L q (G q v))) (C := max C C')
    (fun q hq => ⟨(hC q hq).1.trans (le_max_left _ _), (hC q hq).2.trans (le_max_left _ _)⟩)
    (fun q hq => ⟨(hC' q hq).1.trans (le_max_right _ _), (hC' q hq).2.trans (le_max_right _ _)⟩)
    (hedge 0 (.inl rfl)) (hedge 1 (.inr rfl)) (hA.1 ()).continuousOn
    hfield.contDiffOn.continuousOn (hP.1 ()).continuousOn
    ⟨max CA (max CL CP), fun q hq => ⟨(hCA () q hq).trans (le_max_left _ _),
      (hCL () q hq).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hCP () q hq).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  set S₀ := gaugePotential r G
  have hS₀ : IsPotential (F.angle x) (shiftEnd k (F.angle y)) S₀ := IsGauge.isPotential hr hG
  obtain ⟨C₀, hC₀⟩ := hS₀.exists_bound
  have hL := hfield.isFredholm hp hp' (F.isGeneric x hxI)
    (isGeneric_shiftEnd k (F.isGeneric y hyI)) hS₀
  have hdt : ∀ ε > 0, ∃ R, ∀ q ∈ HeegaardFloer.strip, R ≤ |q.2| → ‖S q - S₀ q‖ ≤ ε := by
    intro ε hε
    have hz : ∀ (σ : ℤˣ) {z : X} {θ : Fin d → ℝ} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        r.HasEnd z σ → IsUnit B → ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
          (fun s => B.comp (TR.endRotation θ s)) σ →
        ∀ {K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        EndLimit (fun q => Ring.inverse (G q) * L q * G q) K σ →
        EndLimit (fun q => S q - S₀ q) (fun _ => 0) σ := by
      intro σ z θ B he hB hlim K hK
      obtain ⟨l, hlu, hj, -, hG', -⟩ := IsGauge.exists_endLimit hr hG he
        (H := fun s => B * TR.endRotation θ s)
        (contDiffOn_const.clm_comp (contDiffOn_rotation θ)) hlim
      have hd : EndLimit (fun q => fderivWithin ℝ G HeegaardFloer.strip q (0, 1)) (fun _ => 0) σ :=
        (hG'.fderivWithin_apply (0, 1)).congr_limit fun s _ => by simp only; module
      have hinv := hG'.inverse fun s hs => (hlu s hs).ringInverse.mul
        (hB.mul (isUnit_endRotation θ s))
      have hlead := ((hG'.mul hK).mul hinv).congr (g := L) (T₀ := 0) fun q hq _ => by
          show L q = G q * (Ring.inverse (G q) * L q * G q) * Ring.inverse (G q)
          rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ (hG.isUnit hq),
            one_mul, mul_assoc, Ring.mul_inverse_cancel _ (hG.isUnit hq), mul_one]
      have hneg := hj.comp_contDiff (Φ := fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => (-1 : ℝ) • A)
        (contDiff_id.const_smul (-1 : ℝ))
      have h1 := hinv.mul ((hlead.add hneg).mul hd)
      refine (h1.congr (T₀ := 0) fun q hq _ => ?_).congr_limit fun s _ => by simp
      rw [hSeq q, show S₀ q = Ring.inverse (G q) *
        (fderivWithin ℝ G HeegaardFloer.strip q (1, 0) +
          frameStructure r q * fderivWithin ℝ G HeegaardFloer.strip q (0, 1) +
          r.potential q * G q) from rfl]
      show Ring.inverse (G q) * (fderivWithin ℝ G HeegaardFloer.strip q (1, 0) +
          L q * fderivWithin ℝ G HeegaardFloer.strip q (0, 1) + r.potential q * G q) -
        Ring.inverse (G q) * _ = Ring.inverse (G q) * _
      rw [← mul_sub, show (-1 : ℝ) • frameStructure r q = -frameStructure r q from
        ContinuousLinearMap.ext fun v => neg_one_smul ℝ _, add_mul, neg_mul]
      congr 1
      abel
    obtain ⟨R₁, h₁⟩ := (hz 1 hr.2.2.2.2.2.2 (ContinuousLinearMap.isUnit_iff_bijective.2
      (F.bijective_β y hyI.2)) hG.right hfield.right).exists_norm_sub_le hε
    obtain ⟨R₂, h₂⟩ := (hz (-1) hr.2.2.2.2.2.1 (ContinuousLinearMap.isUnit_iff_bijective.2
      (F.bijective_β x hxI.2)) hG.left hfield.left).exists_norm_sub_le hε
    refine ⟨max R₁ R₂, fun q hq hqR => ?_⟩
    rcases le_total 0 q.2 with h | h
    · rw [abs_of_nonneg h] at hqR
      simpa using h₁ q hq (by simpa using (le_max_left _ _).trans hqR)
    · rw [abs_of_nonpos h] at hqR
      simpa using h₂ q hq (by simpa using (le_max_right _ _).trans hqR)
  obtain ⟨hS, -⟩ := isFredholm_linOperator_of_decay hp hp' hfield.contDiffOn.continuousOn
    hS₀.contDiffOn.continuousOn hSc ⟨max CL (max C₀ CS), fun q hq =>
      ⟨(hCL () q hq).trans (le_max_left _ _),
        (hC₀ q hq).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hCS q hq).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩ hdt hL
  rw [show (TR.linOperator L r.potential : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p stripVolume) = e'.toContinuousLinearMap.comp
        ((TR.linOperator (fun q => Ring.inverse (G q) * L q * G q) S).comp
          e.symm.toContinuousLinearMap) from
    ContinuousLinearMap.ext fun η => by simpa using hconj (e.symm η)]
  exact (isFredholm_equiv_comp hS e.symm e').1

/-- **The operator of a representative for a tamed path is Fredholm.** -/
theorem IsTamedPath.isFredholm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hF : F.ExtendsLocally) (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) :
    (TR.linOperator (lead r J) r.potential : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p stripVolume).IsFredholm := by
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨hA, hP⟩ := hasUniformDerivBounds_coefficients hr hJ.1
  exact isFredholm_of_gauge hp hp' hr hG hA hP (hJ.isTamedField hr hG)

/-- The edges move the real vectors uniformly off the real ones when in a gauge the leading
coefficient is a tamed field. -/
theorem exists_edge_bound_of_gauge (hr : r.IsOver φ) (hG : IsGauge F r x y k G)
    {L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {Km Kp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hfield : IsTamedField (F.angle x) (shiftEnd k (F.angle y))
      (fun q => Ring.inverse (G q) * L q * G q) Km Kp) :
    ∃ k' : ℝ, ∀ q ∈ HeegaardFloer.strip, q.1 = 0 ∨ q.1 = 1 → ∀ v,
      ‖v‖ ≤ k' * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (L q v)‖) := by
  obtain ⟨c, hc⟩ := hfield.exists_edge_bound
  obtain ⟨hGb, hG'b⟩ := IsGauge.hasBoundedDeriv hr hG
  obtain ⟨C, hC⟩ := hGb.2 0
  obtain ⟨C', hC'⟩ := hG'b.2 0
  refine ⟨|C| * (|c| * |C'|), fun q hq he v => ?_⟩
  have hGq : ‖G q‖ ≤ |C| := by
    have := hC q hq
    rw [norm_iteratedFDerivWithin_zero] at this
    exact this.trans (le_abs_self _)
  have hG'q : ‖Ring.inverse (G q)‖ ≤ |C'| := by
    have := hC' q hq
    rw [norm_iteratedFDerivWithin_zero] at this
    exact this.trans (le_abs_self _)
  have him : ∀ w, ‖TorusChart.coordIm d (Ring.inverse (G q) w)‖ ≤
      |C'| * ‖TorusChart.coordIm d w‖ := fun w =>
    (norm_coordIm_le_of_real (fun u hu => (IsGauge.mem_realVectors hr hG hq he hu).2) w).trans
      (mul_le_mul_of_nonneg_right hG'q (norm_nonneg _))
  have hlead : (fun q => Ring.inverse (G q) * L q * G q) q (Ring.inverse (G q) v) =
      Ring.inverse (G q) (L q v) :=
    congrArg (fun w => Ring.inverse (G q) (L q w))
      (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hq)) v)
  calc ‖v‖ = ‖G q (Ring.inverse (G q) v)‖ :=
        congrArg norm (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hq)) v).symm
    _ ≤ |C| * ‖Ring.inverse (G q) v‖ :=
        ((G q).le_opNorm _).trans (mul_le_mul_of_nonneg_right hGq (norm_nonneg _))
    _ ≤ |C| * (|c| * (|C'| * ‖TorusChart.coordIm d v‖ +
          |C'| * ‖TorusChart.coordIm d (L q v)‖)) :=
        mul_le_mul_of_nonneg_left ((hc q hq he _).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (add_le_add (him v) (hlead ▸ him _)) (abs_nonneg c))))
          (abs_nonneg C)
    _ = _ := by ring

/-- The edges of a representative move the real vectors uniformly off the real ones. -/
theorem IsTamedPath.exists_edge_bound_lead (hF : F.ExtendsLocally) (hJ : IsTamedPath Tα Tβ J)
    (hr : r.IsOver φ) :
    ∃ k' : ℝ, ∀ q ∈ HeegaardFloer.strip, q.1 = 0 ∨ q.1 = 1 → ∀ v,
      ‖v‖ ≤ k' * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (lead r J q v)‖) := by
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  exact exists_edge_bound_of_gauge hr hG (hJ.isTamedField hr hG)

/-- **The operator of a representative for a tamed path is realised.** -/
theorem IsTamedPath.realises {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hF : F.ExtendsLocally) (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) :
    (stripRealisation (d := d) hp hp').Realises (r.operator J)
      (TR.linOperator (lead r J) r.potential) := by
  obtain ⟨hA, hB⟩ := hasUniformDerivBounds_coefficients hr hJ.1
  obtain ⟨c, hc⟩ := hJ.exists_edge_bound_lead hF hr
  rw [operator_eq_fieldOperator]
  exact realises_fieldOperator hp hp' hA hB (fun q hq v => lead_lead hr hJ.1 hq v) hc
    (hJ.isFredholm hp hp' hF hr)

end Complex

end FloerAnalysis.Orientation
