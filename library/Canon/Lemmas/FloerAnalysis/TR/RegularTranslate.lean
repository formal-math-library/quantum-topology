/-
Translates of regular discs are regular.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.StripJetSpace
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace

/-!
# Regularity of translates

A chart family along a disc, moved in time, is a chart family along the translated disc; its
coefficients are the moved coefficients, so the equation in it is the conjugate of the equation in
the first by the translations of sections and of `L^p` maps, which are isomorphisms.  So a disc is
regular exactly when its translate is.

## Main results

* `FloerAnalysis.TR.isRegularZero_translation`: moved coefficients have the moved regular zeros.
* `FloerAnalysis.TR.isRegularDisc_translate_iff`: regularity does not depend on the time.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translations of the time, on the sections of the strip, are isomorphisms. -/
def sectionTranslation (c : ℝ) : StripSections d p ≃L[ℝ] StripSections d p :=
  ContinuousLinearEquiv.equivOfInverse
    (((GLUA.translation GLUA.isTimeInvariant_strip c).comp (Submodule.subtypeL _)).codRestrict _
      fun ξ => GLUA.translation_mem_stripBoundarySpace ξ.2 c)
    (((GLUA.translation GLUA.isTimeInvariant_strip (-c)).comp (Submodule.subtypeL _)).codRestrict _
      fun ξ => GLUA.translation_mem_stripBoundarySpace ξ.2 (-c))
    (fun ξ => Subtype.ext ((GLUA.translation_translation (-c) c ξ.1).trans (by
      rw [neg_add_cancel, GLUA.translation_zero])))
    (fun ξ => Subtype.ext ((GLUA.translation_translation c (-c) ξ.1).trans (by
      rw [add_neg_cancel, GLUA.translation_zero])))

/-- The representative of a translated section. -/
theorem rep_sectionTranslation (c : ℝ) (ξ : StripSections d p) :
    CR.rep (sectionTranslation c ξ) = fun q => CR.rep ξ (GLUA.timeShift c q) := by
  funext q
  by_cases hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  · refine CR.rep_eqOn _ ((CR.continuousOn_rep ξ).comp (by fun_prop)
      fun x hx => GLUA.timeShift_mem_strip_iff.2 hx) ?_ hq
    filter_upwards [GLUA.coeFn_translation (hμ := GLUA.isTimeInvariant_strip) c (CR.jet ξ),
      (GLUA.isTimeInvariant_strip c).quasiMeasurePreserving.ae_eq (CR.rep_ae_eq ξ)] with x h h'
    exact (congrArg Prod.fst h).trans h'
  · rw [CR.rep_of_notMem _ hq,
      CR.rep_of_notMem _ fun h => hq (GLUA.timeShift_mem_strip_iff.1 h)]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a a' : LeadCoeff d P}
  {b b' : ZeroCoeff d P} {c : ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Moved coefficients give the moved map into `L^p`. -/
theorem stripMap_translation (ha : ∀ x, a' x = a (GLUA.timeShift c x))
    (hb : ∀ x, b' x = b (GLUA.timeShift c x)) (z : P × StripSections d p) :
    stripMap a' b' (z.1, sectionTranslation c z.2) =
      GLUA.translation GLUA.isTimeInvariant_strip c (stripMap a b z) := by
  have hinv := GLUA.isTimeInvariant_strip c
  set f : ℝ × ℝ → Fin d → ℂ := fun x => jetExpr a b x (z.1, CR.jet z.2 x) with hf
  set f' : ℝ × ℝ → Fin d → ℂ := fun x =>
    jetExpr a' b' x (z.1, CR.jet (sectionTranslation c z.2) x) with hf'
  have he : f' =ᵐ[volume.restrict strip] fun x => f (GLUA.timeShift c x) := by
    filter_upwards [GLUA.coeFn_translation (hμ := GLUA.isTimeInvariant_strip) c (CR.jet z.2)]
      with x hx
    have hx' : CR.jet (sectionTranslation c z.2) x = CR.jet z.2 (GLUA.timeShift c x) := hx
    simp only [hf, hf', jetExpr, ha, hb, hx']
  by_cases h : MemLp f p (volume.restrict strip)
  · have h' : MemLp f' p (volume.restrict strip) := (h.comp_measurePreserving hinv).ae_eq he.symm
    rw [stripMap, dif_pos h', stripMap, dif_pos h]
    ext1
    filter_upwards [h'.coeFn_toLp, he,
      GLUA.coeFn_translation (hμ := GLUA.isTimeInvariant_strip) c (h.toLp _),
      hinv.quasiMeasurePreserving.ae_eq h.coeFn_toLp] with x h1 h2 h3 h4
    exact h1.trans (h2.trans (h3.trans h4).symm)
  · have h' : ¬ MemLp f' p (volume.restrict strip) := fun h' => h <| by
      have hback := (h'.ae_eq he).comp_measurePreserving (GLUA.isTimeInvariant_strip (-c))
      exact hback.ae_eq (Filter.Eventually.of_forall fun q => by simp [GLUA.timeShift])
    rw [stripMap, dif_neg h', stripMap, dif_neg h]
    exact (map_zero _).symm

/-- **Moved coefficients have the moved regular zeros.** -/
theorem isRegularZero_translation (ha : ∀ x, a' x = a (GLUA.timeShift c x))
    (hb : ∀ x, b' x = b (GLUA.timeShift c x)) {z : P × StripSections d p}
    (h : IsRegularZero a b z) : IsRegularZero a' b' (z.1, sectionTranslation c z.2) := by
  set E := (ContinuousLinearEquiv.refl ℝ P).prodCongr (sectionTranslation (d := d) (p := p) c)
    with hE
  set T : Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ≃L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    ContinuousLinearEquiv.equivOfInverse
    (GLUA.translation GLUA.isTimeInvariant_strip c)
    (GLUA.translation GLUA.isTimeInvariant_strip (-c))
    (fun f => (GLUA.translation_translation (-c) c f).trans (by
      rw [neg_add_cancel, GLUA.translation_zero]))
    (fun f => (GLUA.translation_translation c (-c) f).trans (by
      rw [add_neg_cancel, GLUA.translation_zero])) with hT
  have hmap : stripMap a' b' ∘ E = T ∘ stripMap a b := funext fun w =>
    stripMap_translation ha hb w
  refine ⟨?_, fun y => ?_⟩
  · exact (stripMap_translation ha hb z).trans ((congrArg _ h.1).trans (map_zero _))
  · have hd : (fderiv ℝ (stripMap a' b') (E z)).comp
        (E : P × StripSections d p →L[ℝ] P × StripSections d p) =
        (T : Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) →L[ℝ]
          Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))).comp
            (fderiv ℝ (stripMap a b) z) := by
      refine (E.comp_right_fderiv (f := stripMap a' b') (x := z)).symm.trans ?_
      rw [hmap]
      exact T.comp_fderiv
    obtain ⟨η, hη⟩ := h.2 (T.symm y)
    refine ⟨sectionTranslation c η, ?_⟩
    have h1 := DFunLike.congr_fun hd (ContinuousLinearMap.inr ℝ P (StripSections d p) η)
    refine Eq.trans ?_ (h1.trans ((congrArg T hη).trans (T.apply_symm_apply y)))
    refine congrArg (fderiv ℝ (stripMap a' b') (E z)) ?_
    simp [hE]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- A family moved in time has the derivatives of the family at the moved point. -/
theorem flatDeriv_translate (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (σ : ℝ)
    (q : (ℝ × ℝ) × (Fin d → ℂ)) (w : (ℝ × ℝ) × (Fin d → ℂ)) :
    (GLUB.flatDeriv (fun z => Φ (z.1 + (0, σ), z.2)) q w : Fin d → ℂ) =
      GLUB.flatDeriv Φ (q.1 + (0, σ), q.2) w := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (q.1 + (0, σ), q.2)
  · exact GLUB.mfderiv_congr_translate hd (Filter.EventuallyEq.refl _ _) w
  · have hd' : ¬ MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (fun z : (ℝ × ℝ) × (Fin d → ℂ) => Φ (z.1 + (0, σ), z.2)) q := fun h => hd <| by
      have hg : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × (Fin d → ℂ) => (z.1 - (0, σ), z.2))
          (q.1 + (0, σ), q.2) := by fun_prop
      have h' := MDifferentiableAt.comp (q.1 + (0, σ), q.2)
        (by simpa using h) hg.mdifferentiableAt
      simpa [Function.comp_def] using h'
    simp only [GLUB.flatDeriv, mfderiv_zero_of_not_mdifferentiableAt hd,
      mfderiv_zero_of_not_mdifferentiableAt hd']
    rfl

/-- A chart family moved in time is one. -/
theorem IsDiscChart.translate (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (σ : ℝ) :
    IsDiscChart Tα Tβ x y (fun z => Φ (z.1 + (0, σ), z.2)) (fun z => Ψ (z.1 + (0, σ), z.2))
      {z | (z.1 + (0, σ), z.2) ∈ V} {z | (z.1 + (0, σ), z.2) ∈ W} ρ (R + |σ|) := by
  have hσ := neg_abs_le σ
  have hσ' := le_abs_self σ
  have key : ∀ (s t : ℝ), ((s, t) : ℝ × ℝ) + (0, σ) = (s, t + σ) := fun s t => by simp
  refine ⟨h.radius_pos, add_nonneg h.time_nonneg (abs_nonneg σ),
    h.isOpen_source.preimage (by fun_prop), h.isOpen_target.preimage (by fun_prop),
    fun z hz => h.subset_source ⟨⟨by simpa using hz.1.1, mem_univ _⟩, hz.2⟩,
    ?_, fun z hz => ?_, ?_, fun z hz => ?_, fun z hz => ?_, fun z t hz h1 h2 => ?_,
    fun z t hz h1 h2 => ?_, fun z hz h1 => ?_, fun z hz h1 => ?_, fun t w hw => ?_,
    fun t w hw => ?_⟩
  · exact h.contMDiffOn.comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun z hz => hz
  · have hf : GLUB.fibreDeriv (fun z : (ℝ × ℝ) × (Fin d → ℂ) => Φ (z.1 + (0, σ), z.2)) z =
        GLUB.fibreDeriv Φ (z.1 + (0, σ), z.2) :=
      ContinuousLinearMap.ext fun w => flatDeriv_translate Φ σ z (0, w)
    rw [hf]
    exact h.isInvertible _ hz
  · exact h.contMDiffOn_inverse.comp (((show ContDiff ℝ ∞ fun q : ℝ × ℝ => q + (0, σ) by
      fun_prop).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun z hz => hz
  · exact h.left_inv _ hz
  · exact h.right_inv _ hz
  · obtain ⟨⟨s, r⟩, w⟩ := z
    simp only [mem_ofPred_eq, key] at hz h1 ⊢
    exact h.static_pos _ (t + σ) hz (by show R < r + σ; linarith) (by linarith)
  · obtain ⟨⟨s, r⟩, w⟩ := z
    simp only [mem_ofPred_eq, key] at hz h1 ⊢
    exact h.static_neg _ (t + σ) hz (by show r + σ < -R; linarith) (by linarith)
  · obtain ⟨s, r⟩ := z
    simp only [mem_ofPred_eq, key] at hz h1 ⊢
    exact h.zero_pos _ hz (by show R < r + σ; linarith)
  · obtain ⟨s, r⟩ := z
    simp only [mem_ofPred_eq, key] at hz h1 ⊢
    exact h.zero_neg _ hz (by show r + σ < -R; linarith)
  · simp only [key]
    exact h.edge_zero (t + σ) w hw
  · simp only [key]
    exact h.edge_one (t + σ) w hw

/-- **A translate of a regular disc is regular.** -/
theorem IsRegularDisc.translate {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {u : C(closedBall (0 : ℂ) 1, X)} (h : IsRegularDisc p J Tα Tβ x y u) (σ : ℝ) :
    IsRegularDisc p J Tα Tβ x y (FloerAnalysis.translate σ u) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, ⟨⟨r, hr, hbd⟩, hval⟩, hreg⟩ := h
  refine ⟨_, _, _, _, ρ, _, hc.translate σ, sectionTranslation σ ξ,
    ⟨⟨r, hr, fun q => by rw [rep_sectionTranslation]; exact hbd _⟩, fun q hq => ?_⟩, ?_⟩
  · rw [NICE.stripForm_translate σ u hq,
      hval (q.1, q.2 + σ) ⟨hq.1, mem_univ _⟩, rep_sectionTranslation]
    simp [GLUA.timeShift, Prod.add_def]
  · set Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X := fun z => Φ (z.1 + (0, σ), z.2) with hΦ'
    have hfib : ∀ z, GLUB.fibreDeriv Φ' z = GLUB.fibreDeriv Φ (z.1 + (0, σ), z.2) := fun z =>
      ContinuousLinearMap.ext fun w => flatDeriv_translate Φ σ z (0, w)
    have hbase : ∀ z, GLUB.baseDeriv Φ' z = GLUB.baseDeriv Φ (z.1 + (0, σ), z.2) := fun z =>
      ContinuousLinearMap.ext fun w => flatDeriv_translate Φ σ z (w, 0)
    have hshift : ∀ q : ℝ × ℝ, q + (0, σ) = GLUA.timeShift σ q := fun q => by
      ext <;> simp
    have ha : ∀ q, chartLead Φ' (fun _ : EuclideanSpace ℝ (Fin 0) => J) q =
        chartLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) (GLUA.timeShift σ q) := fun q =>
      funext fun w => by
        simp only [chartLead, GLUB.chartA, hfib]
        simp [hΦ', hshift]
    have hb : ∀ q, chartZero Φ' (fun _ : EuclideanSpace ℝ (Fin 0) => J) q =
        chartZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) (GLUA.timeShift σ q) := fun q =>
      funext fun w => by
        simp only [chartZero, GLUB.chartB, hfib, hbase]
        simp [hΦ', hshift]
    have hz := isRegularZero_translation (z := ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) ha hb hreg
    exact hz

/-- **Regularity does not depend on the time.** -/
theorem isRegularDisc_translate_iff {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {u : C(closedBall (0 : ℂ) 1, X)} (σ : ℝ) :
    IsRegularDisc p J Tα Tβ x y (FloerAnalysis.translate σ u) ↔
      IsRegularDisc p J Tα Tβ x y u := by
  refine ⟨fun h => ?_, fun h => h.translate σ⟩
  have h' := h.translate (-σ)
  rwa [translate_eq_comp_diskShift, translate_eq_comp_diskShift, ContinuousMap.comp_assoc,
    ← diskShift_add, add_neg_cancel, diskShift_zero, ContinuousMap.comp_id] at h'

end FloerAnalysis.TR

end
