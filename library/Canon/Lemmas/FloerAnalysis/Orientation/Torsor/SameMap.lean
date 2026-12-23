/-
Two representatives along one map.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Conjugation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Two representatives along one map

Of two representatives along one map the first, written in the frame of the second, has a
potential with the limits of that of the second, and is joined to it linearly in the potential.

## Main definitions

* `FloerAnalysis.Orientation.IsReframed`: one representative is another in a new frame.

## Main results

* `FloerAnalysis.Orientation.exists_endLimit_lead`: the structure in the frame has limits.
* `FloerAnalysis.Orientation.exists_family_of_map_eq`: up to the frame, two representatives along
  one map are deformed into each other.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- At an end the structure read in the frame has a limit. -/
theorem exists_endLimit_lead {Tα Tβ : Set X} {x y z : X} {φ : WhitneyClass Tα Tβ x y}
    {r : StripRep d X} {σ : ℤˣ} (hr : r.IsOver φ) (he : r.HasEnd z σ)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    ∃ a, EndLimit (lead r J) a σ := by
  obtain ⟨R, l, hR, hl, hm, hf, -⟩ := exists_rep_end hr he
  have hC := (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2 z
  have hlim := hm.comp (Φ := fun a => coefficients J z a)
    (V := univ ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)
    (isOpen_univ.prod (isOpen_extChartAt_target z))
    (hC.mono fun a ha => ⟨ha.1.1, ha.2.2⟩) fun s _ => ⟨mem_univ _, mem_extChartAt_target z⟩
  exact ⟨_, (((hf.inverse hl).mul hlim).mul hf).congr (T₀ := R) fun p hp hpR =>
    lead_eq_chart hr hp (hR p hp hpR)⟩

variable {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X}

/-- The potential of `r` written in the frame of `r'`. -/
def changedPotential (r r' : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (frameChange r r' 0 p * r.potential p -
    (fderivWithin ℝ (frameChange r r' 0) HeegaardFloer.strip p (1, 0) +
      lead r' J p * fderivWithin ℝ (frameChange r r' 0) HeegaardFloer.strip p (0, 1))) *
    frameChange r' r 0 p

/-- The changed potential has the limit of that of the second representative. -/
theorem endLimit_changedPotential (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hmap : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map p) {z : X} {σ : ℤˣ} (he : r.HasEnd z σ)
    (he' : r'.HasEnd z σ) :
    ∃ l' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l' s)) ∧
      EndLimit (r'.frameInChart z) l' σ ∧
      EndLimit r'.potential (fun s => Ring.inverse (l' s) * derivWithin l' (Icc 0 1) s) σ ∧
      EndLimit (changedPotential r r' J)
        (fun s => Ring.inverse (l' s) * derivWithin l' (Icc 0 1) s) σ := by
  obtain ⟨R, l, hR, hl, -, hf, hp⟩ := exists_rep_end hr he
  obtain ⟨R', l', hR', hl', -, hf', hp'⟩ := exists_rep_end hr' he'
  obtain ⟨a, ha⟩ := exists_endLimit_lead hr' he' hJ
  refine ⟨l', hl', hf', hp', ?_⟩
  set X' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => Ring.inverse (l' s) * l s with hX
  have hchart : ∀ {u v : StripRep d X}, v.IsOver φ →
      (∀ q ∈ HeegaardFloer.strip, v.map q = u.map q) → ∀ q ∈ HeegaardFloer.strip,
      v.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
        frameChange u v 0 q = Ring.inverse (v.frameInChart z q) * u.frameInChart z q :=
    fun {u v} hv huv q hq hq' => by
      have h := frameChange_eq_chart (r := u) (c := 0) hv hq (by simpa using huv q hq) hq'
      simpa using h
  have hF : EndLimit (frameChange r r' 0) X' σ :=
    ((hf'.inverse hl').mul hf).congr (T₀ := R') fun q hq hqR =>
      hchart hr' hmap q hq (hR' q hq hqR)
  have hF' : EndLimit (frameChange r' r 0) (fun s => Ring.inverse (l s) * l' s) σ :=
    ((hf.inverse hl).mul hf').congr (T₀ := R) fun q hq hqR =>
      hchart hr (fun q hq => (hmap q hq).symm) q hq (hR q hq hqR)
  have htime : EndLimit (fun q => fderivWithin ℝ (frameChange r r' 0) HeegaardFloer.strip q (0, 1))
      (fun _ => 0) σ :=
    (hF.fderivWithin_apply (0, 1)).congr_limit fun s _ => by
      show (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = (0 : ℝ) • _
      exact (zero_smul ℝ (derivWithin X' (Icc 0 1) s)).symm
  refine ((((hF.mul hp).prodMk ((hF.fderivWithin_apply (1, 0)).add
    (ha.mul htime))).comp_contDiff
      (contDiff_fst.sub contDiff_snd)).mul hF').congr_limit fun s hs => ?_
  have hu := uniqueDiffOn_Icc zero_lt_one s hs
  have hld := (hf'.contDiffOn_limit.differentiableOn (by simp)) s hs
  have hXd := (hF.contDiffOn_limit.differentiableOn (by simp)) s hs
  have hprod : ∀ t ∈ Icc (0 : ℝ) 1, l' t * X' t = l t := fun t ht => by
    rw [hX, ← mul_assoc, Ring.mul_inverse_cancel _ (hl' t ht), one_mul]
  have hd : derivWithin l' (Icc 0 1) s * X' s + l' s * derivWithin X' (Icc 0 1) s =
      derivWithin l (Icc 0 1) s := by
    rw [← (hld.hasDerivWithinAt.mul hXd.hasDerivWithinAt).derivWithin hu]
    exact derivWithin_congr hprod (hprod s hs)
  have hX' : derivWithin X' (Icc 0 1) s = Ring.inverse (l' s) *
      (derivWithin l (Icc 0 1) s - derivWithin l' (Icc 0 1) s * X' s) := by
    rw [← hd, add_sub_cancel_left, ← mul_assoc, Ring.inverse_mul_cancel _ (hl' s hs), one_mul]
  have hXX : X' s * (Ring.inverse (l s) * l' s) = 1 := by
    rw [hX, mul_assoc, ← mul_assoc (l s), Ring.mul_inverse_cancel _ (hl s hs), one_mul,
      Ring.inverse_mul_cancel _ (hl' s hs)]
  dsimp only
  simp only [one_smul, mul_zero, add_zero]
  rw [hX',
    show X' s * (Ring.inverse (l s) * derivWithin l (Icc 0 1) s) =
      Ring.inverse (l' s) * derivWithin l (Icc 0 1) s by
    rw [hX, mul_assoc, ← mul_assoc (l s), Ring.mul_inverse_cancel _ (hl s hs), one_mul],
    ← mul_sub, sub_sub_cancel, mul_assoc (Ring.inverse (l' s)),
    mul_assoc (derivWithin l' (Icc 0 1) s), hXX, mul_one]

/-- The frame of `r'` with the potential of `r`. -/
def changedRep (r r' : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : StripRep d X :=
  (r'.map, r'.frame, r'.coframe, changedPotential r r' J)

/-- The representative `q` is `r` in another frame: they have one map, and the change of frame
carries the operator and the framings of `r` to those of `q`. -/
def IsReframed (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r q : StripRep d X) : Prop :=
  (∀ p ∈ HeegaardFloer.strip, q.map p = r.map p) ∧
    (∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
      q.operator J (r.reframe q 0 ξ) p = r.reframe q 0 (r.operator J ξ) p) ∧
    ∀ b : StripBorder d,
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
        (b.transport (r.reframe q 0) (q.reframe r (-0))).IsFraming (q.operator J) (stripSections d)
          (stripTargets d) (stripForms d)

/-- **Deformations along one map.**  Of two representatives along one map the first, in another
frame, is deformed into the second. -/
theorem exists_family_of_map_eq (hA : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ) (hmap : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map p) :
    ∃ R : ℝ → StripRep d X, R 1 = r' ∧ (∀ τ, (R τ).IsOver φ) ∧
      StripRep.IsContinuousFamily R x y ∧ IsReframed J r (R 0) := by
  have hmap' : ∀ p ∈ HeegaardFloer.strip, r.map p = r'.map p := fun p hp => (hmap p hp).symm
  set G := frameChange r r' 0
  set H := frameChange r' r 0
  have hGb : HasBoundedDeriv G HeegaardFloer.strip := hasBoundedDeriv_frameChange
    (isSmoothlyOver_of_isOver hr) (isSmoothlyOver_of_isOver hr') fun p hp => by
      simpa using hmap p hp
  have hHb : HasBoundedDeriv H HeegaardFloer.strip := hasBoundedDeriv_frameChange
    (isSmoothlyOver_of_isOver hr') (isSmoothlyOver_of_isOver hr) fun p hp => by
      simpa using hmap' p hp
  set P := changedPotential r r' J
  have hP : ContDiffOn ℝ ∞ P HeegaardFloer.strip := by
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ G HeegaardFloer.strip p v)
        HeegaardFloer.strip := fun v =>
      ((hGb.1.fderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) le_rfl)
        ).clm_apply contDiffOn_const
    exact (((hGb.1.clm_comp hr.2.2.2.1).sub ((hd (1, 0)).add
      (((hasUniformDerivBounds_coefficients hr' hA).1.1 ()).clm_comp (hd (0, 1))))).clm_comp hHb.1)
  have hend : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → r'.HasEnd z σ → ∀ τ : ℝ,
      (show StripRep d X from (r'.map, r'.frame, r'.coframe,
        fun p => (1 - τ) • P p + τ • r'.potential p)).HasEnd z σ := by
    intro z σ he he' τ
    obtain ⟨R', l, hR', -, hm', -, -⟩ := exists_rep_end hr' he'
    obtain ⟨l', hl', hf', hp', hPl⟩ := endLimit_changedPotential hr hr' hA hmap he he'
    refine hasEnd_of_endLimits (R := R') hR' hl' hm' hf'
      (((hPl.prodMk hp').comp_contDiff ((contDiff_fst.const_smul (1 - τ)).add
        (contDiff_snd.const_smul τ))).congr_limit fun s _ => ?_)
    dsimp only
    rw [← add_smul, sub_add_cancel, one_smul]
  have hunif : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → r'.HasEnd z σ → StripRep.HasUniformEnd
      (fun τ => (show StripRep d X from (r'.map, r'.frame, r'.coframe,
        fun p => (1 - τ) • P p + τ • r'.potential p))) z σ := by
    intro z σ he he'
    obtain ⟨R', l, hR', -, hm', -, -⟩ := exists_rep_end hr' he'
    obtain ⟨l', -, hf', hp', hPl⟩ := endLimit_changedPotential hr hr' hA hmap he he'
    refine hasUniformEnd_of_near (a := extChartAt 𝓘(ℝ, Fin d → ℂ) z z) (l := l')
      (m := fun s => Ring.inverse (l' s) * derivWithin l' (Icc 0 1) s) fun η hη => ?_
    obtain ⟨T₁, hT₁⟩ := hm'.exists_norm_sub_le hη
    obtain ⟨T₂, hT₂⟩ := hf'.exists_norm_sub_le hη
    obtain ⟨T₃, hT₃⟩ := hp'.exists_norm_sub_le hη
    obtain ⟨T₄, hT₄⟩ := hPl.exists_norm_sub_le hη
    refine ⟨max (max R' T₁) (max T₂ (max T₃ T₄)), fun τ hτ p hp hpR => ?_⟩
    simp only [max_le_iff] at hpR
    refine ⟨hR' p hp hpR.1.1, hT₁ p hp hpR.1.2, hT₂ p hp hpR.2.1, ?_⟩
    show ‖(1 - τ) • P p + τ • r'.potential p - _‖ ≤ η
    have := convex_closedBall (Ring.inverse (l' p.1) * derivWithin l' (Icc 0 1) p.1) η
      (show P p ∈ Metric.closedBall _ η by
        rw [mem_closedBall_iff_norm]; exact hT₄ p hp hpR.2.2.2)
      (show r'.potential p ∈ Metric.closedBall _ η by
        rw [mem_closedBall_iff_norm]; exact hT₃ p hp hpR.2.2.1)
      (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
    rwa [mem_closedBall_iff_norm] at this
  set fam : ℝ → StripRep d X := fun τ =>
    (r'.map, r'.frame, r'.coframe, fun p => (1 - τ) • P p + τ • r'.potential p)
  have hfam : ∀ τ, (fam τ).IsOver φ := fun τ =>
    ⟨hr'.1, hr'.2.1, hr'.2.2.1, (hP.const_smul _).add (hr'.2.2.2.1.const_smul _), hr'.2.2.2.2.1,
      hend hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1 τ, hend hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2 τ⟩
  have hc : StripRep.IsContinuousFamily fam (x : X) y :=
    ⟨hr'.2.2.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2,
      ((continuousOn_const.sub continuousOn_fst).smul (hP.continuousOn.comp
        continuous_snd.continuousOn fun _ ha => ha.2)).add (continuousOn_fst.smul
          (hr'.2.2.2.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2)),
      hunif hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1, hunif hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2⟩
  have h0 : fam 0 = changedRep r r' J := by
    refine congrArg (fun S => (r'.map, r'.frame, r'.coframe, S)) (funext fun p => ?_)
    show (1 - (0 : ℝ)) • P p + (0 : ℝ) • r'.potential p = P p
    module
  have h1 : fam 1 = r' := by
    refine congrArg (fun S => (r'.map, r'.frame, r'.coframe, S)) (funext fun p => ?_)
    show (1 - (1 : ℝ)) • P p + (1 : ℝ) • r'.potential p = r'.potential p
    module
  refine ⟨fam, h1, hfam, hc, ?_⟩
  rw [h0]
  have hop : ∀ ξ ∈ stripSections d, (changedRep r r' J).operator J (fieldMul G ξ) =
      fieldMul G (r.operator J ξ) := fun ξ hξ => by
    rw [operator_eq_fieldOperator, operator_eq_fieldOperator]
    refine fieldOperator_fieldMul hGb.1 hξ.1.2.1
      (fun p hp v => lead_frameChange (J := J) hr' hr hmap hp v) fun p hp v => ?_
    show _ + _ + changedPotential r r' J p (G p v) = _
    simp only [changedPotential, sub_apply, add_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    rw [frameChange_frameChange hr' hr hp v]
    show fderivWithin ℝ G HeegaardFloer.strip p (1, 0) v +
      lead r' J p (fderivWithin ℝ G HeegaardFloer.strip p (0, 1) v) + _ = _
    abel
  have hreal : ∀ p ∈ HeegaardFloer.strip, p.1 = 0 ∨ p.1 = 1 → ∀ v, v ∈ realVectors d →
      H p v ∈ realVectors d ∧ G p v ∈ realVectors d := fun p hp he v hv =>
    ⟨frameChange_mem_realVectors hr hr' hmap' hp he hv,
      frameChange_mem_realVectors hr' hr hmap hp he hv⟩
  let C := fieldChange hHb hGb (fun p hp v => ⟨frameChange_frameChange hr hr' hp v,
    frameChange_frameChange hr' hr hp v⟩) hreal
  obtain ⟨hA₀, hB₀⟩ := hasUniformDerivBounds_coefficients hr hA
  have hint : C.Intertwines (r.operator J) ((changedRep r r' J).operator J) :=
    ⟨isLinearMap_operator r J, fun u hu => by
      rw [operator_eq_fieldOperator]
      exact fieldOperator_mem_targets hA₀ hB₀ ⟨u, hu⟩,
    fun u hu => by
      show _ = fieldMul G (r.operator J (C.back u))
      refine Eq.trans ?_ (hop _ (C.bijOn_back.mapsTo hu))
      refine congrArg _ (funext fun p => ?_)
      by_cases hp : p ∈ HeegaardFloer.strip
      · exact (frameChange_frameChange hr hr' hp (u p)).symm
      · show u p = G p (H p (u p))
        rw [hu.1.1 p hp, map_zero, map_zero]⟩
  have hout : ∀ ξ : ℝ × ℝ → Fin d → ℂ,
      r.reframe (changedRep r r' J) 0 ξ = fieldMul G ξ ∧
        (changedRep r r' J).reframe r (-0) ξ = fieldMul H ξ := fun ξ => by
    constructor <;> funext p <;>
      simp [StripRep.reframe, G, H, frameChange, changedRep, StripRep.coframe, StripRep.frame]
  refine ⟨fun p hp => hmap p hp, fun ξ hξ p _ => by rw [(hout ξ).1, hop ξ hξ, (hout _).1],
    fun b hb => ?_⟩
  rw [funext fun ξ => (hout ξ).1, funext fun ξ => (hout ξ).2]
  exact C.isFraming hint hb

end FloerAnalysis.Orientation
