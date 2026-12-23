/-
Potentials that a change of frame moved in time carries to those of a second representative.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Path
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.TimeFamily
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation

/-!
# Potentials under changes of frame

A change of frame along a map moved in time carries the structures read in one frame to those
read in the other, for every path at once, and carries the operator of a joining to that of the
moved joining along a second representative when the potential is the conjugate one.  That
conjugate depends on the joining through the derivative in time of the change only, which tends to
zero at the ends.  So when the change carries one operator to the other for a joining `K`, the
potentials moved along the scaled joinings form a continuous family of representatives that the
change carries to the second representative at every scaling.  A path is a constant joining.

## Main definitions

* `FloerAnalysis.Orientation.reframeChange`: the change of sections.
* `FloerAnalysis.Orientation.movedLead`: the moved and scaled joining read in a frame.
* `FloerAnalysis.Orientation.scaledRep`: the representatives along the scaled joinings.

## Main results

* `FloerAnalysis.Orientation.operator_reframe_eq`: the conjugate operator.
* `FloerAnalysis.Orientation.potential_eq_of_intertwines`: intertwining fixes the potential.
* `FloerAnalysis.Orientation.isOver_scaledRep`,
  `FloerAnalysis.Orientation.isContinuousFamily_scaledRep`: the family.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- A field with bounded derivatives times one that tends to zero tends to zero. -/
theorem endLimit_mul_zero {f g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ}
    (hf : HasBoundedDeriv f HeegaardFloer.strip) (hg : EndLimit g (fun _ => 0) σ) :
    EndLimit (fun p => f p * g p) (fun _ => 0) σ := by
  obtain ⟨T, δ, C, -, -, hC, hδ, hb, hd⟩ := hg.exists_bounds_ge 0
  obtain ⟨Cf, hCf⟩ := hf.2 0
  have hfe := uniformBounds_of_hasBoundedDerivs (Transverse.hasBoundedDerivs_end hf.uniform σ T)
  refine ⟨contDiffOn_const, T, δ, |Cf| * C, hδ, hasBoundedDerivs_of_uniformBounds
    (((hasBoundedDeriv_of_uniform hfe).bilinear
      (ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) (Fin d → ℂ))
      (hasBoundedDeriv_of_uniform (uniformBounds_of_hasBoundedDerivs hb))
      (uniqueDiffOn_halfStrip T)).uniform), fun p hp => ?_⟩
  rw [sub_zero, mul_assoc]
  refine (norm_mul_le _ _).trans
    (mul_le_mul ?_ (by simpa using hd p hp) (norm_nonneg _) (abs_nonneg _))
  have := hCf (Transverse.endMap σ p)
    (Transverse.endMap_mem_strip σ (Transverse.halfStrip_subset_strip T hp))
  rw [norm_iteratedFDerivWithin_zero] at this
  exact this.trans (le_abs_self _)

/-- Fields of decaying sections are determined by their products with them. -/
theorem eqOn_of_apply_sections {B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ContinuousOn B HeegaardFloer.strip) (hB' : ContinuousOn B' HeegaardFloer.strip)
    (h : ∀ u ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip, B p (u p) = B' p (u p)) :
    EqOn B B' HeegaardFloer.strip := by
  refine Set.EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (fun q hq => ?_) hB hB'
    (fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩)
    (by rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]; rfl)
  ext w : 1
  obtain ⟨u, hu, hev, -⟩ := exists_bumpSection hq univ_mem w
  have := h u hu q ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  rwa [hev.self_of_nhds] at this

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r q : StripRep d X} {c : ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}

/-- A tamed joining moved in time is one. -/
theorem IsTamedJoining.shift (h : IsTamedJoining Tα Tβ K T) (c : ℝ) :
    IsTamedJoining Tα Tβ (fun t => K (t - c)) (T + |c|) := by
  have h1 := le_abs_self c
  have h2 := neg_abs_le c
  refine ⟨fun t => h.tamed _, fun t ht => ?_, fun t ht => ?_, fun z =>
    (h.contDiffOn z).comp
      (f := fun a : ℝ × (ℝ × (Fin d → ℂ)) => (a.1 - c, a.2))
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
      fun a ha => ⟨mem_univ _, ha.2⟩⟩
  · rw [h.eq_bot (t - c) (by linarith), h.eq_bot (-(T + |c|) - c) (by linarith)]
  · rw [h.eq_top (t - c) (by linarith), h.eq_top (T + |c| - c) (by linarith)]

/-- The two changes of frame are inverse to each other. -/
theorem frameChange_mul_frameChange {φ' : WhitneyClass Tα Tβ x y} (hr : r.IsOver φ)
    (hq : q.IsOver φ') {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    frameChange r q c p * frameChange q r (-c) (p.1, p.2 - c) = 1 ∧
      frameChange q r (-c) (p.1, p.2 - c) * frameChange r q c p = 1 := by
  obtain ⟨a1, a2⟩ := hq.2.1 p hp
  obtain ⟨b1, b2⟩ := hr.2.1 (p.1, p.2 - c) ⟨hp.1, mem_univ _⟩
  have e : (p.1, p.2 - c - -c) = p := Prod.ext rfl (by ring)
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun v => ?_⟩
  · show q.coframe p (r.frame (p.1, p.2 - c) (r.coframe (p.1, p.2 - c)
      (q.frame (p.1, p.2 - c - -c) v))) = v
    rw [show r.frame (p.1, p.2 - c) (r.coframe (p.1, p.2 - c) _) = _ from DFunLike.congr_fun b1 _,
      ContinuousLinearMap.id_apply, e]
    exact DFunLike.congr_fun a2 v
  · show r.coframe (p.1, p.2 - c) (q.frame (p.1, p.2 - c - -c) (q.coframe p
      (r.frame (p.1, p.2 - c) v))) = v
    rw [e, show q.frame p (q.coframe p _) = _ from DFunLike.congr_fun a1 _,
      ContinuousLinearMap.id_apply]
    exact DFunLike.congr_fun b2 v

/-- The change of frame as a change of sections. -/
def reframeChange (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c)) :
    SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) :=
  have hrs := isSmoothlyOver_of_isOver hr
  have hqs := isSmoothlyOver_of_isOver hq
  have hm' : ∀ p ∈ HeegaardFloer.strip, r.map p = q.map (p.1, p.2 - -c) := fun p hp => by
    rw [hm _ (shift_mem_strip hp _)]
    exact congrArg r.map (Prod.ext rfl (by ring))
  have hback : ∀ ξ ∈ stripTargets d, r.reframe q c (q.reframe r (-c) ξ) = ξ := fun ξ hξ => by
    have := reframe_reframe (r := q) (r' := r) (c := -c) hq hr hξ.1
    rwa [neg_neg] at this
  { out := (fieldMul (frameChange r q c)).comp (shiftMap c)
    back := (fieldMul (frameChange q r (-c))).comp (shiftMap (-c))
    bijOn_out := ⟨fun f hf => reframe_mem_stripTargets hrs hqs hm hf, fun f hf g hg e => by
        have e' : r.reframe q c f = r.reframe q c g := e
        rw [← reframe_reframe (c := c) hr hq hf.1, e', reframe_reframe hr hq hg.1],
      fun f hf => ⟨q.reframe r (-c) f, reframe_mem_stripTargets hqs hrs hm' hf, hback f hf⟩⟩
    bijOn_back := ⟨fun f hf => reframe_mem_stripSections hqs hrs hm' hf, fun f hf g hg e => by
        have e' : q.reframe r (-c) f = q.reframe r (-c) g := e
        rw [← hback f hf.1, e', hback g hg.1],
      fun f hf => ⟨r.reframe q c f, reframe_mem_stripSections hrs hqs hm hf,
        reframe_reframe hr hq hf.1.1⟩⟩
    form_mem := by
      rintro _ ⟨p, ℓ, hp, rfl⟩
      exact ⟨(p.1, p.2 - -c), ℓ.comp (frameChange q r (-c) p), shift_mem_strip hp _, rfl⟩
    exists_form := by
      rintro _ ⟨p, ℓ, hp, rfl⟩
      refine ⟨_, ⟨(p.1, p.2 - c), ℓ.comp (frameChange r q c p), shift_mem_strip hp _, rfl⟩,
        fun u hu => ?_⟩
      exact congrArg ℓ (congrFun (hback u hu.1) p).symm }

/-- The structure read in the second frame is carried from that in the first. -/
theorem lead_mul_frameChange {φ' : WhitneyClass Tα Tβ x y} (hr : r.IsOver φ) (hq : q.IsOver φ')
    {p : ℝ × ℝ} (hm : q.map p = r.map (p.1, p.2 - c)) (hp : p ∈ HeegaardFloer.strip) :
    lead q J p * frameChange r q c p = frameChange r q c p * lead r J (p.1, p.2 - c) := by
  obtain ⟨a1, -⟩ := hq.2.1 p hp
  obtain ⟨b1, -⟩ := hr.2.1 (p.1, p.2 - c) ⟨hp.1, mem_univ _⟩
  ext v : 1
  show q.coframe p (GLUB.flatPath J p.1 (q.map p) (q.frame p (q.coframe p
      (r.frame (p.1, p.2 - c) v)))) =
    q.coframe p (r.frame (p.1, p.2 - c) (r.coframe (p.1, p.2 - c)
      (GLUB.flatPath J p.1 (r.map (p.1, p.2 - c)) (r.frame (p.1, p.2 - c) v))))
  rw [show q.frame p (q.coframe p _) = _ from DFunLike.congr_fun a1 _,
    show r.frame (p.1, p.2 - c) (r.coframe (p.1, p.2 - c) _) = _ from DFunLike.congr_fun b1 _,
    hm]
  rfl

/-- **The conjugate operator.** -/
theorem operator_reframe_eq (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ∀ p ∈ HeegaardFloer.strip,
      fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (1, 0) +
          familyLead q (fun t => K (t - c)) p *
            fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (0, 1) +
          q.potential p * frameChange r q c p = frameChange r q c p * B (p.1, p.2 - c))
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ HeegaardFloer.strip) :
    fieldOperator (familyLead q fun t => K (t - c)) q.potential (r.reframe q c ξ) =
      r.reframe q c (fieldOperator (familyLead r K) B ξ) := by
  have hs : ContDiffOn ℝ ∞ (stripShift c ξ) HeegaardFloer.strip :=
    hξ.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      fun p hp => shift_mem_strip hp c
  show fieldOperator (familyLead q fun t => K (t - c)) q.potential
      (fieldMul (frameChange r q c) (stripShift c ξ)) =
    fieldMul (frameChange r q c) (stripShift c (fieldOperator (familyLead r K) B ξ))
  rw [← fieldOperator_stripShift]
  exact fieldOperator_fieldMul (contDiffOn_frameChange hr hq hm) hs
    (fun p hp v => DFunLike.congr_fun (lead_mul_frameChange hr hq (hm p hp) hp) v)
    fun p hp v => DFunLike.congr_fun (hB p hp) v

/-- **Intertwining fixes the potential.** -/
theorem potential_eq_of_intertwines (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hK : IsTamedJoining Tα Tβ K T)
    (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
      fieldOperator (familyLead q fun t => K (t - c)) q.potential (r.reframe q c ξ) p =
        r.reframe q c (fieldOperator (familyLead r K) r.potential ξ) p)
    {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (1, 0) +
        familyLead q (fun t => K (t - c)) p *
          fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (0, 1) +
        q.potential p * frameChange r q c p =
      frameChange r q c p * r.potential (p.1, p.2 - c) := by
  set W := frameChange r q c
  set V := frameChange q r (-c)
  set N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun w =>
    fderivWithin ℝ W HeegaardFloer.strip w (1, 0) +
      familyLead q (fun t => K (t - c)) w * fderivWithin ℝ W HeegaardFloer.strip w (0, 1) +
      q.potential w * W w
  set B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun w => V w * N (w.1, w.2 + c)
  have hB : ∀ w ∈ HeegaardFloer.strip, N w = W w * B (w.1, w.2 - c) := fun w hw => by
    simp only [B, sub_add_cancel]
    rw [← mul_assoc, (frameChange_mul_frameChange hr hq hw).1, one_mul]
  have hWs := contDiffOn_frameChange hr hq hm
  have hVs : ContDiffOn ℝ ∞ V HeegaardFloer.strip := contDiffOn_frameChange hq hr fun w hw => by
    rw [hm _ (shift_mem_strip hw _)]
    exact congrArg r.map (Prod.ext rfl (by ring))
  have hA := ((hK.shift c).hasBoundedDeriv_lead hq).uniform
  have hd := hWs.continuousOn_fderivWithin uniqueDiffOn_strip (by simp)
  have hBc : ContinuousOn B HeegaardFloer.strip :=
    hVs.continuousOn.clm_comp ((((hd.clm_apply continuousOn_const).add
      ((hA.1 ()).continuousOn.clm_comp (hd.clm_apply continuousOn_const))).add
      (hq.2.2.2.1.continuousOn.clm_comp hWs.continuousOn)).comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        fun w hw => ⟨hw.1, mem_univ _⟩)
  have hcan : EqOn B r.potential HeegaardFloer.strip := by
    refine eqOn_of_apply_sections hBc hr.2.2.2.1.continuousOn fun u hu w hw => ?_
    have hw' : (w.1, w.2 + c) ∈ HeegaardFloer.strip := ⟨hw.1, mem_univ _⟩
    have e1 := congrFun (operator_reframe_eq (B := B) hr hq hm hB hu.1.2.1) (w.1, w.2 + c)
    rw [hop u hu _ hw'] at e1
    have e2 : W (w.1, w.2 + c) (fieldOperator (familyLead r K) r.potential u w) =
        W (w.1, w.2 + c) (fieldOperator (familyLead r K) B u w) := by
      change W (w.1, w.2 + c) (fieldOperator (familyLead r K) r.potential u (w.1, w.2 + c - c)) =
        W (w.1, w.2 + c) (fieldOperator (familyLead r K) B u (w.1, w.2 + c - c)) at e1
      simpa using e1
    have e3 := congrArg (V w) e2
    have hVW : ∀ v, V w (W (w.1, w.2 + c) v) = v := fun v => by
      have := DFunLike.congr_fun (frameChange_mul_frameChange (c := c) hr hq hw').2 v
      simpa using this
    rw [hVW, hVW, fieldOperator_apply _ _ u hw, fieldOperator_apply _ _ u hw] at e3
    exact (add_left_cancel e3).symm
  show N p = _
  rw [hB p hp, hcan (shift_mem_strip hp c)]

/-- The joining moved by `c` and scaled by `t`, read in a frame. -/
abbrev movedLead (q : StripRep d X) (c : ℝ) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (t : ℝ) : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  familyLead q fun s => Scaling.scaledPath (fun _ _ => t) (K (s - c))

/-- The representative with the potential moved along the joining scaled by `t`. -/
def scaledRep (r q : StripRep d X) (c : ℝ) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (t : ℝ) :
    StripRep d X :=
  (r.map, r.frame, r.coframe, fun p => r.potential p + frameChange q r (-c) p *
    ((movedLead q c K t (p.1, p.2 - -c) -
        movedLead q c K 1 (p.1, p.2 - -c)) *
      fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip (p.1, p.2 - -c) (0, 1)))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At the parameter one it is the representative. -/
theorem scaledRep_one (r q : StripRep d X) (c : ℝ) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    scaledRep r q c K 1 = r := by
  obtain ⟨u, f, g, B⟩ := r
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun p => ?_)))
  simp [scaledRep, StripRep.potential]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hK : IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ)
  (hq : q.IsOver φ) (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
include hK hr hq hm

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hK in
/-- The derivative in time of the change of frame tends to zero at the ends. -/
theorem endLimit_fderivWithin_frameChange {z : X} {σ : ℤˣ} (her : r.HasEnd z σ)
    (heq : q.HasEnd z σ) :
    EndLimit (fun p => fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (0, 1))
      (fun _ => 0) σ := by
  obtain ⟨R, l, hR, -, -, hf, -⟩ := exists_rep_end hr her
  obtain ⟨R', l', hR', hl', -, hf', -⟩ := exists_rep_end hq heq
  have hfc : EndLimit (fun p => r.frameInChart z (p.1, p.2 - c)) l σ := by
    refine endLimit_of_convergesAtEnd (R := R + |c|) (fun p hp => ?_) hf.contDiffOn_limit
      (convergesAtEnd_translate hf.convergesAtEnd c)
    have hsrc : r.map (p.1, p.2 - c) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
      refine hR _ (shift_mem_strip hp.1 c) (show R ≤ ((σ : ℤ) : ℝ) * (p.2 - c) from ?_)
      have h1 : R + |c| < ((σ : ℤ) : ℝ) * p.2 := hp.2
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp at h1 ⊢ <;> linarith [le_abs_self c, neg_abs_le c]
    exact ((contDiffWithinAt_frameInChart hr (shift_mem_strip hp.1 c) hsrc).1.comp
      (f := fun w : ℝ × ℝ => (w.1, w.2 - c)) p
      (contDiffWithinAt_fst.prodMk (contDiffWithinAt_snd.sub contDiffWithinAt_const))
      fun w hw => shift_mem_strip hw c).mono inter_subset_left
  have hW : EndLimit (frameChange r q c) (fun s => Ring.inverse (l' s) * l s) σ :=
    ((hf'.inverse hl').mul hfc).congr (T₀ := R') fun p hp hpR =>
      frameChange_eq_chart hq hp (hm p hp) (hR' p hp hpR)
  exact (hW.fderivWithin_apply (0, 1)).congr_limit fun s _ => by
    show (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = (0 : ℝ) • _
    exact (zero_smul ℝ (derivWithin (fun s => Ring.inverse (l' s) * l s) (Icc 0 1) s)).symm

/-- The moved correction of the potential tends to zero at the ends. -/
theorem endLimit_correction {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : X} {σ : ℤˣ}
    (her : r.HasEnd z σ) (heq : q.HasEnd z σ) :
    EndLimit (fun p => frameChange q r (-c) p *
      ((movedLead q c K t (p.1, p.2 - -c) -
          movedLead q c K 1 (p.1, p.2 - -c)) *
        fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip (p.1, p.2 - -c) (0, 1)))
      (fun _ => 0) σ := by
  have hrs := isSmoothlyOver_of_isOver hr
  have hqs := isSmoothlyOver_of_isOver hq
  have hA := fun (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) =>
    (((hK.shift c).scaled hu).hasBoundedDeriv_lead hq).uniform
  have hD := hasBoundedDeriv_of_uniform
    ((hA t ht).sub (hA 1 (right_mem_Icc.2 zero_le_one)) uniqueDiffOn_strip)
  have hin := endLimit_mul_zero hD (endLimit_fderivWithin_frameChange hr hq hm her heq)
  have hWd := (contDiffOn_frameChange hr hq hm).fderivWithin uniqueDiffOn_strip (m := ∞) le_rfl
  have hsm : ContDiffOn ℝ ∞ (fun p => (movedLead q c K t p -
      movedLead q c K 1 p) *
        fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (0, 1)) HeegaardFloer.strip :=
    hD.1.clm_comp (hWd.clm_apply contDiffOn_const)
  refine endLimit_mul_zero (hasBoundedDeriv_frameChange hqs hrs fun w hw => by
    rw [hm _ (shift_mem_strip hw _)]
    exact congrArg r.map (Prod.ext rfl (by ring))) ?_
  exact endLimit_of_convergesAtEnd (R := 0)
    ((hsm.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      fun w hw => shift_mem_strip hw (-c)).mono inter_subset_left) contDiffOn_const
    (convergesAtEnd_translate hin.convergesAtEnd (-c))

/-- The representatives along the scaled paths lie over the class. -/
theorem isOver_scaledRep {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (scaledRep r q c K t).IsOver φ := by
  obtain ⟨h1, h2, h3, h4, h5, hx, hy⟩ := id hr
  have hA := fun (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) =>
    ((((hK.shift c).scaled hu).hasBoundedDeriv_lead hq).uniform.1 ())
  have hsh : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2 - -c) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have hWd := (contDiffOn_frameChange hr hq hm).fderivWithin uniqueDiffOn_strip (m := ∞) le_rfl
  have hend : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → q.HasEnd z σ →
      (scaledRep r q c K t).HasEnd z σ := by
    intro z σ her heq
    obtain ⟨R, l, hR, hl, hmap, hf, hpot⟩ := exists_rep_end hr her
    refine hasEnd_of_endLimits (R := R) hR hl hmap hf ?_
    exact (hpot.add (endLimit_correction hK hr hq hm ht her heq)).congr_limit fun s _ => by simp
  refine ⟨h1, h2, h3, h4.add ?_, h5, hend hx hq.2.2.2.2.2.1, hend hy hq.2.2.2.2.2.2⟩
  refine (contDiffOn_frameChange hq hr fun w hw => ?_).clm_comp
    ((((hA t ht).of_le le_rfl).sub ((hA 1 (right_mem_Icc.2 zero_le_one)).of_le le_rfl)).comp
      hsh.contDiffOn (fun w hw => shift_mem_strip hw (-c)) |>.clm_comp
        ((hWd.clm_apply contDiffOn_const).comp hsh.contDiffOn fun w hw => shift_mem_strip hw (-c)))
  rw [hm _ (shift_mem_strip hw _)]
  exact congrArg r.map (Prod.ext rfl (by ring))

/-- The representatives along the scaled paths form a continuous family. -/
theorem isContinuousFamily_scaledRep :
    StripRep.IsContinuousFamily (scaledRep r q c K) x y := by
  obtain ⟨hc1, -, hux, huy⟩ := isContinuousFamily_const hr
  have hqc := isContinuousFamily_const hq
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsup : IsSupContinuous (movedLead q c K) (Icc (0 : ℝ) 1) :=
    (hK.shift c).isSupContinuous_scaled (r := fun _ => q) (c := fun τ => τ) (g := fun τ => τ)
      isCompact_Icc continuousOn_id (mapsTo_id _) continuousOn_id (mapsTo_id _) (fun _ _ => hq) hqc
  have hlead : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => movedLead q c K a.1 a.2)
      (Icc 0 1 ×ˢ HeegaardFloer.strip) := by
    intro a ha
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 := ((((hK.shift c).scaled ha.1).hasBoundedDeriv_lead hq).1.continuousOn a.2 ha.2)
    rw [nhdsWithin_prod_eq]
    filter_upwards [((hsup a.1 ha.1 (ε / 2) (half_pos hε)).and self_mem_nhdsWithin).prod_mk
      (((Metric.tendsto_nhds.1 h1) (ε / 2) (half_pos hε)).and self_mem_nhdsWithin)] with w hw
    calc dist (movedLead q c K w.1 w.2) (movedLead q c K a.1 a.2)
        ≤ dist (movedLead q c K w.1 w.2) (movedLead q c K a.1 w.2) +
          dist (movedLead q c K a.1 w.2) (movedLead q c K a.1 a.2) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt
          (by rw [dist_eq_norm]; exact hw.1.1 _ hw.2.2) hw.2.1
      _ = ε := add_halves ε
  have hbd : ∀ u ∈ Icc (0 : ℝ) 1, ∃ C, ∀ p ∈ HeegaardFloer.strip,
      ‖movedLead q c K u p‖ ≤ C := fun u hu => by
    obtain ⟨C, -, hC⟩ := (((hK.shift c).scaled hu).hasBoundedDeriv_lead hq).uniform.exists_norm_le
    exact ⟨C, fun p hp => hC () p hp⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      ‖movedLead q c K u p‖ ≤ M := by
    refine isCompact_Icc.induction_on (p := fun S => ∃ M, ∀ u ∈ S, ∀ p ∈ HeegaardFloer.strip,
        ‖movedLead q c K u p‖ ≤ M) ⟨0, fun u hu => hu.elim⟩
      (fun S S' h ⟨M, hM⟩ => ⟨M, fun u hu => hM u (h hu)⟩)
      (fun S S' ⟨M, hM⟩ ⟨M', hM'⟩ => ⟨max M M', fun u hu p hp => hu.elim
        (fun h => (hM u h p hp).trans (le_max_left _ _))
        fun h => (hM' u h p hp).trans (le_max_right _ _)⟩) fun u hu => ?_
    obtain ⟨C, hC⟩ := hbd u hu
    exact ⟨_, hsup u hu 1 one_pos, C + 1, fun w hw p hp =>
      (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hC p hp) (hw p hp))⟩
  have hWd := (contDiffOn_frameChange hr hq hm).continuousOn_fderivWithin uniqueDiffOn_strip
    (by simp)
  have hV := contDiffOn_frameChange hq hr (c := -c) fun w hw => by
    rw [hm _ (shift_mem_strip hw _)]
    exact congrArg r.map (Prod.ext rfl (by ring))
  obtain ⟨CV, hCV⟩ := (hasBoundedDeriv_frameChange (isSmoothlyOver_of_isOver hq)
    (isSmoothlyOver_of_isOver hr) (c := -c) fun w hw => by
      rw [hm _ (shift_mem_strip hw _)]
      exact congrArg r.map (Prod.ext rfl (by ring))).2 0
  have hend : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → q.HasEnd z σ →
      StripRep.HasUniformEnd (fun _ => r) z σ →
        StripRep.HasUniformEnd (scaledRep r q c K) z σ := by
    intro z σ her heq hu ε hε
    obtain ⟨R, hR⟩ := hu (ε / 2) (half_pos hε)
    set κ := (|CV| + 1) * (2 * |M| + 1)
    have hκ : 0 < κ := by positivity
    obtain ⟨T, hT⟩ := (endLimit_fderivWithin_frameChange hr hq hm her heq).exists_norm_sub_le
      (show 0 < ε / (4 * κ) by positivity)
    have hsmall : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
        max R (T + |c|) ≤ ((σ : ℤ) : ℝ) * p.2 →
          ‖(scaledRep r q c K τ).potential p - r.potential p‖ ≤ ε / 4 := by
      intro τ hτ p hp hpR
      have hp' : (p.1, p.2 - -c) ∈ HeegaardFloer.strip := shift_mem_strip hp _
      have hd : ‖fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip (p.1, p.2 - -c) (0, 1)‖ ≤
          ε / (4 * κ) := by
        have h1 : T + |c| ≤ ((σ : ℤ) : ℝ) * p.2 := (le_max_right _ _).trans hpR
        have := hT _ hp' (by
          rcases Int.units_eq_one_or σ with rfl | rfl <;>
            simp at h1 ⊢ <;> linarith [le_abs_self c, neg_abs_le c])
        simpa using this
      have hv : ‖frameChange q r (-c) p‖ ≤ |CV| + 1 := by
        have := hCV p hp
        rw [norm_iteratedFDerivWithin_zero] at this
        linarith [le_abs_self CV]
      rw [show (scaledRep r q c K τ).potential p - r.potential p = frameChange q r (-c) p *
          ((movedLead q c K τ (p.1, p.2 - -c) -
              movedLead q c K 1 (p.1, p.2 - -c)) *
            fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip (p.1, p.2 - -c) (0, 1))
        from add_sub_cancel_left _ _]
      calc _ ≤ (|CV| + 1) * ((2 * |M| + 1) * (ε / (4 * κ))) := by
            refine (norm_mul_le _ _).trans (mul_le_mul hv ((norm_mul_le _ _).trans
              (mul_le_mul ?_ hd (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))
            refine (norm_sub_le _ _).trans ?_
            linarith [hM τ hτ _ hp', hM 1 hone _ hp', le_abs_self M]
        _ = ε / 4 := by simp only [κ]; field_simp
    refine ⟨max R (T + |c|), fun τ hτ s hs t t' ht ht' => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := hR τ hτ s hs t t' ((le_max_left _ _).trans ht)
      ((le_max_left _ _).trans ht')
    refine ⟨a1, a2.trans (by linarith), a3.trans (by linarith), ?_⟩
    have b1 := hsmall τ hτ (s, t) ⟨hs, mem_univ _⟩ ht
    have b2 := hsmall τ hτ (s, t') ⟨hs, mem_univ _⟩ ht'
    rw [← dist_eq_norm] at a4 b1 b2 ⊢
    have e1 := dist_triangle4 ((scaledRep r q c K τ).potential (s, t)) (r.potential (s, t))
      (r.potential (s, t')) ((scaledRep r q c K τ).potential (s, t'))
    rw [dist_comm (r.potential (s, t')) _] at e1
    linarith
  refine ⟨hc1, ?_, hend hr.2.2.2.2.2.1 hq.2.2.2.2.2.1 hux, hend hr.2.2.2.2.2.2 hq.2.2.2.2.2.2 huy⟩
  have hmv : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip,
      ((a.1, (a.2.1, a.2.2 - -c)) : ℝ × (ℝ × ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip :=
    fun a ha => ⟨ha.1, shift_mem_strip ha.2 (-c)⟩
  refine (hr.2.2.2.1.continuousOn.comp continuousOn_snd fun a ha => ha.2).add
    ((hV.continuousOn.comp continuousOn_snd fun a ha => ha.2).clm_comp
      (((hlead.comp (by fun_prop) hmv).sub ?_).clm_comp ?_))
  · exact ((((hK.shift c).scaled hone).hasBoundedDeriv_lead hq).uniform.1 ()).continuousOn.comp
      (f := fun a : ℝ × (ℝ × ℝ) => (a.2.1, a.2.2 - -c)) (by fun_prop)
      fun a ha => shift_mem_strip ha.2 (-c)
  · exact (hWd.clm_apply continuousOn_const).comp
      (f := fun a : ℝ × (ℝ × ℝ) => (a.2.1, a.2.2 - -c)) (by fun_prop)
      fun a ha => shift_mem_strip ha.2 (-c)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Along every scaled joining the change carries the operator of the moved representative to
that of the second one. -/
theorem potential_scaledRep (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
      fieldOperator (familyLead q fun t => K (t - c)) q.potential (r.reframe q c ξ) p =
        r.reframe q c (fieldOperator (familyLead r K) r.potential ξ) p)
    (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (1, 0) +
        movedLead q c K t p *
          fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (0, 1) +
        q.potential p * frameChange r q c p =
      frameChange r q c p * (scaledRep r q c K t).potential (p.1, p.2 - c) := by
  have h := potential_eq_of_intertwines hr hq hm hK hop hp
  have e1 : movedLead q c K 1 p = familyLead q (fun t => K (t - c)) p :=
    (hK.shift c).familyLead_scaled_one q hp
  have e2 : ((p.1, p.2 - c - -c) : ℝ × ℝ) = p := Prod.ext rfl (by ring)
  show _ = frameChange r q c p * (r.potential (p.1, p.2 - c) + _)
  rw [mul_add, ← mul_assoc (frameChange r q c p), (frameChange_mul_frameChange hr hq hp).1,
    one_mul, e2, ← h, e1, sub_mul]
  abel

end FloerAnalysis.Orientation
