/-
The velocity of a disc in a chart family and the sign of the disc read there.
-/
import Canon.Lemmas.FloerApplications.Signs.DiskSignChart
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceEquation
import Canon.Lemmas.FloerAnalysis.GLUB.OrbitChart
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate

/-!
# Velocity and sign in a chart

At a small section of a disc in a chart family the velocity of translation spans, with the
evaluations that frame, the kernel of the linearised equation: an evaluation that frames does not
vanish on it, the value of a form at a point moves along the translates by the value on the
velocity, and a border of one evaluation positive on the velocity has the sign of the orbit.

## Main results

* `FarFloer.Signs.exists_velocity_kernel`: the velocity as an element of the kernel.
* `FarFloer.Signs.velocity_ne_zero_of_isFraming`: a framing evaluation does not vanish on it.
* `FarFloer.Signs.hasDerivAt_coordinate_translate`: the change of a coordinate.
* `FarFloer.Signs.hasDiskSign_of_isFraming`: the sign of the orbit.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : X} {ξ : StripSections d p}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The equation of a path in time at a constant family is the equation of the path. -/
theorem equation_const (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) = Persistence.equation Φ J :=
  rfl

/-- **The velocity as an element of the kernel** at a small section of a disc. -/
theorem exists_velocity_kernel (hp : 2 < p) (hp' : p ≠ ⊤) {S : ℝ}
    (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hw : IsWhitneyDisk Tα Tβ x y u) (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u) {r : ℝ}
    (hr : 2 * r < ρ) (hsmall : ∀ q, ‖CR.rep ξ q‖ ≤ r) :
    ∃ k : StripSections d p,
      fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ k = 0 ∧
      EqOn (CR.rep k) (GLUB.chartVelocity Ψ (stripForm u)) (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  have hstrip : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ HeegaardFloer.strip :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J := (hL.tamed 0).1
  have hin : ∀ q ∈ HeegaardFloer.strip, (q, stripForm u q) ∈ W ∧
      Ψ (q, stripForm u q) = CR.rep ξ q := fun q hq => hξ.eq_inverse hc hq
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hsmall 0)
  obtain ⟨C, hCr, hCa, hCb, -⟩ := Persistence.exists_chartCoefficients (p := p) hc hJ
    (show 0 < (2 * r + ρ) / 2 by linarith) (by linarith)
  obtain ⟨Kj, hW⟩ : ∃ Kj, GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj :=
    GLUA.exists_isJetSpace_stripBoundarySpace hp hp' (CR.realSubspace d) (CR.realSubspace d)
  have hnear : ∀ q ∈ HeegaardFloer.strip, (q, stripForm u q) ∈ W ∧
      ‖Ψ (q, stripForm u q)‖ ≤ C.radius / 2 := fun q hq => by
    refine ⟨(hin q hq).1, ?_⟩
    rw [(hin q hq).2, hCr]
    linarith [hsmall q]
  obtain ⟨sol, k, h, hjet, -, -, -, -, hk, hkv⟩ := GLUB.exists_zero_and_kernel_of_disc hc hJ hw
    hhol hsm hends hW C (by rw [hCr]; linarith) (fun q _ v _ => hCa q v) (fun q _ v _ => hCb q v)
    hnear
  obtain rfl : sol = ξ := Orientation.eq_of_rep_eqOn fun q hq =>
    (GLUB.rep_eqOn_chart hc (fun a ha => (hnear a ha).1) sol
      (hjet.mono fun a ha => congrArg Prod.fst ha) q hq).1.trans (hin q hq).2
  obtain ⟨hin', -, hd, -⟩ := Persistence.equation_facts hW.jets hW.coeFn_jets hCa hCb
    (ξ := sol) (m := (ρ - 2 * r) / 4) (by linarith) (by
      filter_upwards [hW.coeFn_jets sol, CR.rep_ae_eq sol] with q hq hq'
      refine (add_le_add (le_of_eq (congrArg norm (hq.1.trans hq'))) le_rfl).trans ?_
      rw [hCr]
      linarith [hsmall q])
  have hk' : fderiv ℝ (Persistence.equation (p := p) Φ J) sol k = 0 := by rw [hd.fderiv]; exact hk
  have hkv' : CR.rep k =ᵐ[volume.restrict HeegaardFloer.strip]
      GLUB.chartVelocity Ψ (stripForm u) := by
    filter_upwards [hkv, hW.coeFn_jets k, CR.rep_ae_eq k] with q h₁ h₂ h₃
    exact h₃.symm.trans (h₂.1.symm.trans h₁)
  refine ⟨k, by rw [equation_const]; exact hk',
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hstrip hkv')
    (isOpen_Ioo.prod isOpen_univ) ((CR.continuousOn_rep k).mono hstrip) ?_⟩
  exact GLUB.continuousOn_chartVelocity hc.isOpen_target hc.contMDiffOn_inverse
    (StripDisc.contMDiffOn_stripForm hhol.1)
    fun q hq => (hin q ⟨Ioo_subset_Icc_self hq, mem_univ _⟩).1

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Fact (1 ≤ p)] in
/-- **The change of a coordinate.**  At the time `τ` the value of a form at a point moves by its
value on the velocity of the translate there. -/
theorem hasDerivAt_coordinate_translate [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) {τ : ℝ}
    (hW : ∀ q ∈ HeegaardFloer.strip, (q, stripForm (translate τ u) q) ∈ W) :
    HasDerivAt (fun h => coordinate Ψ p₀ ℓ h u)
      (ℓ (GLUB.chartVelocity Ψ (stripForm (translate τ u)) p₀)) τ := by
  have hfs := TR.contMDiffOn_stripForm_of_smooth hsm
  have hshift : ∀ q ∈ HeegaardFloer.strip, stripForm (translate τ u) q =
      stripForm u (q.1, q.2 + τ) := fun q hq => NICE.stripForm_translate τ u hq
  have hfs' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm (translate τ u))
      HeegaardFloer.strip :=
    (hfs.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff.contMDiffOn
      fun q hq => ⟨hq.1, mem_univ _⟩).congr hshift
  have h0 := (GLUB.contDiffOn_chartVelocity hc hfs' hW).2 p₀ hp₀
  have h1 : HasDerivAt (fun h : ℝ => Ψ (p₀, stripForm (translate τ u) (p₀.1, p₀.2 + (h - τ))))
      (GLUB.chartVelocity Ψ (stripForm (translate τ u)) p₀) τ := by
    have := HasDerivAt.scomp (g₁ := fun s : ℝ => Ψ (p₀, stripForm (translate τ u) (p₀.1, p₀.2 + s)))
      τ (by simpa using h0.1) ((hasDerivAt_id τ).sub_const τ)
    simpa [Function.comp_def] using this
  refine (ℓ.hasFDerivAt.comp_hasDerivAt τ h1).congr_of_eventuallyEq
    (Eventually.of_forall fun h => ?_)
  have hq : (p₀.1, p₀.2 + (h - τ)) ∈ HeegaardFloer.strip := ⟨hp₀.1, mem_univ _⟩
  simp only [coordinate, Function.comp_apply, NICE.stripForm_translate h u hp₀, hshift _ hq]
  ring_nf

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}

/-- **A framing evaluation does not vanish on the velocity** of a disc that is not constant. -/
theorem velocity_ne_zero_of_isFraming [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
    {S : ℝ}
    (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hw : IsWhitneyDisk Tα Tβ x y u) (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hne : ∃ z, u z ≠ x)
    (hξ : IsSectionOf Φ ρ ξ u) {r : ℝ} (hr : 2 * r < ρ) (hsmall : ∀ q, ‖CR.rep ξ q‖ ≤ r)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : (evalBorder p₀ ℓ).IsFraming
      ((memberRep Φ (fun _ => J) (CR.rep ξ)).operator J) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ℓ (GLUB.chartVelocity Ψ (stripForm u) p₀) ≠ 0 := by
  intro h0
  obtain ⟨k, hk, hkrep⟩ := exists_velocity_kernel hp hp' hL hc hw hhol hsm hends hξ hr hsmall
  have hf := isDecayingSection_rep hc hsm hends hξ
  obtain ⟨hks, hDk⟩ := kernel_mem_stripSections hp hp' hF hL hc hw hf hξ.2 hk
  rw [Orientation.fieldOperator_familyLead_const] at hDk
  have hlin : IsLinearMap ℝ fun w : Orientation.sectionSubmodule d =>
      (memberRep Φ (fun _ => J) (CR.rep ξ)).operator J w := by
    have h := (hL.toIsTamedJoining.realises hp hp' hF (hL.isOver hc hf hw hξ.2)).isLinearMap
    rwa [Orientation.fieldOperator_familyLead_const] at h
  have hz : CR.rep k = 0 := eq_zero_of_Q_eq_zero (U0 := Orientation.sectionSubmodule d)
    (T0 := Orientation.targetSubmodule d) hlin hb rfl hks hDk (funext fun i => by
      show ℓ (CR.rep k p₀) = 0
      rw [hkrep hp₀, h0])
  obtain ⟨q, hq, hvq⟩ := GLUA.exists_chartVelocity_ne_zero_of_disc hc hw hne
    (StripDisc.contMDiffOn_stripForm hhol.1)
    fun q hq => (hξ.eq_inverse hc ⟨Ioo_subset_Icc_self hq, mem_univ _⟩).1
  exact hvq (by rw [← hkrep ⟨hq, mem_univ _⟩, hz]; rfl)

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b}

/-- **The sign of the orbit in the chart**: that of a framing evaluation positive on the
velocity. -/
theorem hasDiskSign_of_isFraming (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally) {S : ℝ}
    (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hJm : J ∈ 𝒥)
    (hc : IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (a : X) b) {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ) (huO : u ∈ O)
    (hξ : IsSectionOf Φ ρ ξ u) {r : ℝ} (hr : 2 * r < ρ) (hsmall : ∀ q, ‖CR.rep ξ q‖ ≤ r)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : (evalBorder p₀ ℓ).IsFraming
      ((memberRep Φ (fun _ => J) (CR.rep ξ)).operator J) (stripSections d) (stripTargets d)
      (stripForms d)) (hpos : 0 < ℓ (GLUB.chartVelocity Ψ (stripForm u) p₀)) :
    o.HasDiskSign J φ O
      (o.sign φ J (memberRep Φ (fun _ => J) (CR.rep ξ)) (evalBorder p₀ ℓ)) := by
  obtain ⟨hJc, hwu, hφ, hhol⟩ := id hu
  have hfW := fun q hq => hξ.eq_inverse hc (q := q) hq
  have hfs := TR.contMDiffOn_stripForm_of_smooth hsm
  have hf := isDecayingSection_rep hc hsm hends hξ
  obtain ⟨k, hk, hkrep⟩ := exists_velocity_kernel hp hp' hL hc hwu hhol hsm hends hξ hr hsmall
  obtain ⟨hks, hDk⟩ := kernel_mem_stripSections hp hp' hF hL hc hwu hf hξ.2 hk
  rw [Orientation.fieldOperator_familyLead_const] at hDk
  have hr : (memberRep Φ (fun _ => J) (CR.rep ξ)).IsOver φ := hφ ▸ hL.isOver hc hf hwu hξ.2
  have hlin : (memberRep Φ (fun _ => J) (CR.rep ξ)).IsLinearization J := by
    refine Transverse.isLinearization_chartRep hc hJc hf.contDiffOn (fun q hq => hf.norm_lt hq)
      fun q hq => ?_
    have hqs : q ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
    have hU : HeegaardFloer.strip ∈ 𝓝 q :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hev : CR.rep ξ =ᶠ[𝓝 q] fun q' => Ψ (q', stripForm u q') :=
      mem_of_superset hU fun q' hq' => (hfW q' hq').2.symm
    rw [hev.fderiv_eq, hev.eq_of_nhds]
    exact GLUB.chart_equation_of_flat_equation hc (hfs.contMDiffAt hU) (hfW q hqs).1
      (GLUB.flat_equation_of_isHolomorphicDisk hJc.1 hhol hq.1)
  exact ⟨hJm, hO, u, huO, _, _, Orientation.isSmoothlyOver_of_isOver hr, fun q hq => by
      rw [map_memberRep, Transverse.diskExtension_stripPoint, hξ.2 q hq], hlin, rfl, rfl, hb,
      ⟨CR.rep k, hks, ⟨fun q hq => by
        rw [hkrep hq]
        exact frame_chartVelocity hc hξ.2 (fun q hq => hfW q hq) hfs hq, hDk⟩,
      fun _ => by
        show 0 < ℓ (CR.rep k p₀)
        rw [hkrep hp₀]
        exact hpos⟩, rfl⟩

end FarFloer.Signs

end
