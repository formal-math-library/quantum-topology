/-
Nearby paths and sections in a chart: framings, signs and growing coordinates.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.ChartVelocity
import Canon.Lemmas.FloerApplications.Signs.Transport.NearbySigns
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceDisc
import Mathlib.Analysis.Calculus.Darboux

/-!
# Nearness in a chart

In a chart family the linearised equations of nearby paths at nearby sections are near in norm.
So a border that frames at one section frames at all of these with one sign.  An evaluation that
frames at all small translates of a disc, and whose coordinate grows along them from beginning to
end, is positive on the velocity of the disc, by Darboux's theorem.

## Main results

* `FarFloer.Signs.linearisation_eq_repLinOperator`: the linearisation.
* `FarFloer.Signs.exists_eventually_near`: nearness of the operators at nearby sections.
* `FarFloer.Signs.exists_eventually_chartSign_eq`: one sign near a section.
* `FarFloer.Signs.exists_growth_time`: a time along which a coordinate grows.
* `FarFloer.Signs.velocity_pos_of_growth`: positivity on the velocity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Orientation (IsTamedPath two_lt_four four_ne_top StripW StripE)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A map with a constant translate has constant coordinates. -/
theorem coordinate_eq_of_translate_eq {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ HeegaardFloer.strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    {w : C(closedBall (0 : ℂ) 1, X)} {σ : ℝ} {x : X} (h : ∀ z, translate σ w z = x) (τ : ℝ) :
    coordinate Ψ p₀ ℓ τ w = ℓ (Ψ (p₀, x)) := by
  have hq : (p₀.1, p₀.2 + τ - σ) ∈ HeegaardFloer.strip := ⟨hp₀.1, mem_univ _⟩
  have e : stripForm (translate σ w) (p₀.1, p₀.2 + τ - σ) = x := by
    simp only [stripForm, diskExtension]
    split_ifs <;> exact h _
  rw [NICE.stripForm_translate σ w hq, sub_add_cancel] at e
  simp only [coordinate, NICE.stripForm_translate τ w hp₀, e]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A coordinate is continuous at a map with its value in the chart. -/
theorem tendsto_coordinate [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {x y : X}
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ι : Type*} {l : Filter ι}
    {w : ι → C(closedBall (0 : ℂ) 1, X)} {u : C(closedBall (0 : ℂ) 1, X)}
    (hw : Tendsto w l (𝓝 u)) {p₀ : ℝ × ℝ} (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) {σ : ℝ}
    (hW : (p₀, stripForm (translate σ u) p₀) ∈ W) :
    Tendsto (fun i => coordinate Ψ p₀ ℓ σ (w i)) l (𝓝 (coordinate Ψ p₀ ℓ σ u)) := by
  have hev : Continuous fun v : C(closedBall (0 : ℂ) 1, X) => stripForm (translate σ v) p₀ := by
    have h1 : Continuous fun v : C(closedBall (0 : ℂ) 1, X) => translate σ v :=
      ContinuousMap.continuous_precomp _
    simp only [stripForm, diskExtension]
    split_ifs with hmem
    · exact (ContinuousEvalConst.continuous_eval_const _).comp h1
    · exact (ContinuousEvalConst.continuous_eval_const _).comp h1
  exact (ℓ.continuous.continuousAt.comp
    ((hc.contMDiffOn_inverse.continuousOn.continuousAt (hc.isOpen_target.mem_nhds hW)).comp
      (f := fun v : C(closedBall (0 : ℂ) 1, X) => (p₀, stripForm (translate σ v) p₀))
      (continuousAt_const.prodMk hev.continuousAt))).tendsto.comp hw

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- **A time along which a coordinate grows**, from a positive value on the velocity. -/
theorem exists_growth_time {x y : X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections d p}
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hξ : IsSectionOf Φ ρ ξ u) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hpos : 0 < ℓ (GLUB.chartVelocity Ψ (stripForm u) p₀))
    {a : ℝ} (ha : 0 < a) :
    ∃ h, 0 < h ∧ h ≤ a ∧ (p₀, stripForm (translate h u) p₀) ∈ W ∧
      coordinate Ψ p₀ ℓ 0 u < coordinate Ψ p₀ ℓ h u := by
  have hder := hasDerivAt_coordinate_translate (τ := 0) hc hsm hp₀ ℓ
    fun q hq => by rw [translate_zero_eq]; exact (hξ.eq_inverse hc hq).1
  rw [translate_zero_eq] at hder
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hder).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ fun _ h => ne_of_gt h)
  have hWev : ∀ᶠ h in 𝓝 (0 : ℝ), (p₀, stripForm (translate h u) p₀) ∈ W := by
    have hcont : ContinuousAt (fun h : ℝ => (p₀, stripForm u (p₀.1, p₀.2 + h))) 0 :=
      continuousAt_const.prodMk
        ((TR.contMDiffOn_stripForm_of_smooth hsm).continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.add continuous_id))
        fun h => ⟨hp₀.1, mem_univ _⟩).continuousAt
    filter_upwards [hcont.preimage_mem_nhds (hc.isOpen_target.mem_nhds
      (by simpa using (hξ.eq_inverse hc hp₀).1))] with h hh'
    rw [NICE.stripForm_translate h u hp₀]
    exact hh'
  obtain ⟨h, ⟨⟨hs, hW'⟩, hle⟩, hh⟩ := ((((hslope.eventually (eventually_gt_nhds hpos)).and
    (hWev.filter_mono nhdsWithin_le_nhds)).and (Ioc_mem_nhdsGT ha)).and
      self_mem_nhdsWithin).exists
  refine ⟨h, hh, hle.2, hW', ?_⟩
  rw [slope_def_field, sub_zero] at hs
  have := (div_pos_iff_of_pos_right hh).1 hs
  linarith

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **Positive on the velocity.**  An evaluation that frames at the sections of all translates by
the times of an interval, along which its coordinate grows from beginning to end, is positive on
the velocity at the beginning. -/
theorem velocity_pos_of_growth [T2Space X] {x y : X} {φ : WhitneyClass Tα Tβ x y}
    (hF : F.ExtendsLocally) (hJs : IsStraightJoining Tα Tβ (fun _ => J) 0)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hdiscs : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x y)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {r h : ℝ}
    (hr : 2 * r < ρ) (hh : 0 < h) (hgrow : coordinate Ψ p₀ ℓ 0 u < coordinate Ψ p₀ ℓ h u)
    (hsec : ∀ σ ∈ Icc (0 : ℝ) h, ∃ ζ : StripSections d 4, IsSectionOf Φ ρ ζ (translate σ u) ∧
      (∀ q, ‖CR.rep ζ q‖ ≤ r) ∧ (IsDecayingSection ρ (CR.rep ζ) →
        (evalBorder p₀ ℓ).IsFraming ((memberRep Φ (fun _ => J) (CR.rep ζ)).operator J)
          (stripSections d) (stripTargets d) (stripForms d))) :
    0 < ℓ (GLUB.chartVelocity Ψ (stripForm u) p₀) := by
  have hp₀s : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp₀.1, mem_univ _⟩
  have hne : ∀ σ, ∃ z, translate σ u z ≠ x := fun σ => by
    by_contra! hall
    exact hgrow.ne ((coordinate_eq_of_translate_eq hp₀s hall 0).trans
      (coordinate_eq_of_translate_eq hp₀s hall h).symm)
  set g : ℝ → ℝ := fun σ => ℓ (GLUB.chartVelocity Ψ (stripForm (translate σ u)) p₀) with hg
  have hd : ∀ σ ∈ Icc (0 : ℝ) h,
      HasDerivAt (fun s => coordinate Ψ p₀ ℓ s u) (g σ) σ ∧ g σ ≠ 0 := fun σ hσ => by
    obtain ⟨ζ, hζs, hζr, hζb⟩ := hsec σ hσ
    have hmem := translate_mem_moduliSpace hu σ
    obtain ⟨-, hwσ, -, hholσ⟩ := id hmem
    obtain ⟨hsmσ, henσ⟩ := hdiscs _ hmem
    exact ⟨hasDerivAt_coordinate_translate hc (hdiscs _ hu).1 hp₀s ℓ
        fun q hq => (hζs.eq_inverse hc hq).1,
      velocity_ne_zero_of_isFraming two_lt_four four_ne_top hF hJs hc hwσ hholσ hsmσ henσ (hne σ)
        hζs hr hζr hp₀ (hζb (isDecayingSection_rep hc hsmσ henσ hζs))⟩
  obtain ⟨c, hc', hslope⟩ := exists_hasDerivAt_eq_slope
    (fun s => coordinate Ψ p₀ ℓ s u) g hh
    (fun σ hσ => (hd σ hσ).1.continuousAt.continuousWithinAt)
    fun σ hσ => (hd σ (Ioo_subset_Icc_self hσ)).1
  have hgc : 0 < g c := by
    rw [hslope, sub_zero]
    exact div_pos (sub_pos.2 hgrow) hh
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc (0 : ℝ) h)
    (fun σ hσ => (hd σ hσ).1.hasDerivWithinAt) (fun σ hσ => (hd σ hσ).2) with hall | hall
  · exact absurd (hall c (Ioo_subset_Icc_self hc')) hgc.not_gt
  · have := hall 0 (left_mem_Icc.2 hh.le)
    simpa [hg, translate_zero_eq] using this

variable {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {ξ₀ : StripSections d 4}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The linearisation of a path at the section of a disc is the operator of its representative. -/
theorem linearisation_eq_repLinOperator (hJs : IsStraightJoining Tα Tβ (fun _ => J) 0)
    (hc : IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R) (hu : IsWhitneyDisk Tα Tβ (x : X) y u)
    (hξ₀ : IsSectionOf Φ ρ ξ₀ u) (hf₀ : IsDecayingSection ρ (CR.rep ξ₀)) :
    TR.linearisation Φ J ξ₀ = repLinOperator (memberRep Φ (fun _ => J) (CR.rep ξ₀)) J := by
  have hJc : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J := (hJs.tamed 0).1
  obtain ⟨δ, hδ, hev⟩ := Persistence.exists_deriv_close (ι := Unit) (l := pure ())
    (J := fun _ => J) two_lt_four four_ne_top hc (fun _ => hJc) hJc tendsto_const_nhds hξ₀.1
    zero_lt_one
  obtain ⟨T, hT, -⟩ := eventually_pure.1 hev 0 (by simpa using hδ.le)
  rw [add_zero] at hT
  refine (TR.linearisation_eq_fderiv Φ J ξ₀ hT.differentiableAt).trans ?_
  refine Eq.trans ?_ (hJs.fderiv_eq two_lt_four four_ne_top hc hu hf₀ hξ₀.2)
  rw [equation_const]
  rfl

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Sections near a section with small values have small values. -/
theorem exists_small_closedBall (ξ : StripSections d 4) {r r' : ℝ} (hrr' : r < r')
    (hsmall : ∀ q, ‖CR.rep ξ q‖ ≤ r) :
    ∃ δ > 0, ∀ ζ ∈ closedBall ξ δ, ∀ q, ‖CR.rep ζ q‖ ≤ r' := by
  let B := TR.repBounded (d := d) (p := (4 : ℝ≥0∞)) (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) two_lt_four four_ne_top
  refine ⟨(r' - r) / (‖B‖ + 1), div_pos (sub_pos.2 hrr') (by positivity), fun ζ hζ q => ?_⟩
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hsmall q)
  by_cases hq : q ∈ HeegaardFloer.strip
  · have h₁ : ‖CR.rep ζ q - CR.rep ξ q‖ ≤ ‖B ζ - B ξ‖ :=
      BoundedContinuousFunction.norm_coe_le_norm (B ζ - B ξ) ⟨q, hq⟩
    have h₂ : ‖B ζ - B ξ‖ ≤ r' - r := by
      rw [← map_sub]
      refine ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hζ)
        (norm_nonneg B))).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg B]
    linarith [norm_le_norm_add_norm_sub' (CR.rep ζ q) (CR.rep ξ q), hsmall q]
  · rw [CR.rep_of_notMem ζ hq, norm_zero]
    linarith

variable {P : Type*} [TopologicalSpace P] {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {τ₀ : P}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **Nearness.**  The operators of nearby paths at nearby sections are near the operator at the
section. -/
theorem exists_eventually_near (hJ : Continuous J)
    (hJs : ∀ τ, IsStraightJoining Tα Tβ (fun _ => J τ) 0)
    (hc : IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R) (hu : IsWhitneyDisk Tα Tβ (x : X) y u)
    (hξ₀ : IsSectionOf Φ ρ ξ₀ u) (hf₀ : IsDecayingSection ρ (CR.rep ξ₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ ζ ∈ closedBall ξ₀ δ, IsDecayingSection ρ (CR.rep ζ) →
      ‖repLinOperator (memberRep Φ (fun _ => J τ) (CR.rep ζ)) (J τ) -
        repLinOperator (memberRep Φ (fun _ => J τ₀) (CR.rep ξ₀)) (J τ₀)‖ < ε := by
  obtain ⟨δ, hδ, hclose⟩ := Persistence.exists_deriv_close two_lt_four four_ne_top hc
    (fun τ => ((hJs τ).tamed 0).1) ((hJs τ₀).tamed 0).1 (hJ.tendsto τ₀) hξ₀.1 (half_pos hε)
  rw [linearisation_eq_repLinOperator (hJs τ₀) hc hu hξ₀ hf₀] at hclose
  refine ⟨δ, hδ, hclose.mono fun τ hτ ζ hζ hζd => ?_⟩
  obtain ⟨T, hT, hTn⟩ := hτ (ζ - ξ₀) (mem_closedBall_iff_norm.1 hζ)
  rw [add_sub_cancel] at hT
  obtain ⟨w, hw, hwf⟩ := GLUB.exists_whitneyDisk_of_isBallSection hc x.2 y.2 hζd.isBallSection
  have e : repLinOperator (memberRep Φ (fun _ => J τ) (CR.rep ζ)) (J τ) = T := by
    refine ((hJs τ).fderiv_eq two_lt_four four_ne_top hc hw hζd hwf).symm.trans ?_
    rw [equation_const]
    exact hT.fderiv
  rw [e]
  exact hTn.trans_lt (half_lt_self hε)

/-- **One sign near a section.** -/
theorem exists_eventually_chartSign_eq [CompactSpace P]
    (o : CoherentOrientation {J | IsTamedPath Tα Tβ J} Tα Tβ) (hF : F.ExtendsLocally)
    (hJ : Continuous J) (hJs : ∀ τ, IsStraightJoining Tα Tβ (fun _ => J τ) 0)
    (hc : IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R) (hu : IsWhitneyDisk Tα Tβ (x : X) y u)
    (hφ : (Quot.mk _ ⟨u, hu⟩ : WhitneyClass Tα Tβ (x : X) y) = φ)
    (hξ₀ : IsSectionOf Φ ρ ξ₀ u) (hf₀ : IsDecayingSection ρ (CR.rep ξ₀)) {b : StripBorder d}
    (hb : b.IsFraming ((memberRep Φ (fun _ => J τ₀) (CR.rep ξ₀)).operator (J τ₀))
      (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ δ > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ ζ ∈ closedBall ξ₀ δ, IsDecayingSection ρ (CR.rep ζ) →
      b.IsFraming ((memberRep Φ (fun _ => J τ) (CR.rep ζ)).operator (J τ)) (stripSections d)
        (stripTargets d) (stripForms d) ∧
      o.sign φ (J τ) (memberRep Φ (fun _ => J τ) (CR.rep ζ)) b =
        o.sign φ (J τ₀) (memberRep Φ (fun _ => J τ₀) (CR.rep ξ₀)) b := by
  have hJt : ∀ τ, IsTamedPath Tα Tβ (J τ) := fun τ => (hJs τ).tamed 0
  have hI : Orientation.complexPath d X ∈ {J | IsTamedPath Tα Tβ J} := (hJt τ₀).complex
  set r₀ : StripRep d X := memberRep Φ (fun _ => J τ₀) (CR.rep ξ₀)
  have hover : ∀ τ g, IsDecayingSection ρ g → (memberRep Φ (fun _ => J τ) g).IsOver φ :=
    fun τ g hg => hφ ▸ (hJs τ).isOver_of_ball hc x.2 y.2 hg hf₀.isBallSection hu hξ₀.2
  have hr₀ : r₀.IsOver φ := hover τ₀ _ hf₀
  have hR₀ := (hJt τ₀).realises two_lt_four four_ne_top hF hr₀
  have hF₀ := (hJt τ₀).isFredholm (p := (4 : ℝ≥0∞)) two_lt_four four_ne_top hF hr₀
  obtain ⟨ε₁, hε₁, hpot⟩ := exists_sign_eq_of_potentials o hF hR₀ hF₀ hb
  obtain ⟨ε₂, hε₂, hframe⟩ := (Metric.eventually_nhds_iff (α := StripW d →L[ℝ] StripE d)).1
    (eventually_isFraming_of_realises hR₀ hF₀ hb)
  obtain ⟨δ, hδ, hnear⟩ := exists_eventually_near (τ₀ := τ₀) hJ hJs hc hu hξ₀ hf₀
    (lt_min hε₁ hε₂)
  have hA := eventually_sign_eq_of_continuousOn o hF isCompact_univ hJ.continuousOn
    (fun τ _ => hJt τ) (mem_univ τ₀) hr₀ hb
  rw [nhdsWithin_univ] at hA
  have hL : ∀ᶠ τ in 𝓝 τ₀, ‖repLinOperator r₀ (J τ) - repLinOperator r₀ (J τ₀)‖ < ε₁ := by
    have h := Orientation.continuousOn_linOperator_family (p := (4 : ℝ≥0∞)) (P := P) (K := univ)
      (g := fun _ => (0 : ℝ)) (r := fun _ => r₀) (J := J) continuousOn_const
      (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hr₀)
      (Orientation.isContinuousFamily_const hr₀)
      (fun z => Orientation.continuousOn_coefficients_of_continuousOn hJ.continuousOn
        (fun τ _ => (hJt τ).1) z) isCompact_univ fun τ _ => (hJt τ).1
    have h' := (Metric.tendsto_nhds (α := StripW d →L[ℝ] StripE d)).1
      (h τ₀ (mem_univ τ₀)) ε₁ hε₁
    rw [nhdsWithin_univ] at h'
    exact h'.mono fun τ hτ => (dist_eq_norm (E := StripW d →L[ℝ] StripE d) _ _).symm.trans_lt hτ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hnear, hA, hL] with τ hτ hτA hτL ζ hζ hζd
  have hfr : ∀ ζ ∈ closedBall ξ₀ δ, IsDecayingSection ρ (CR.rep ζ) →
      b.IsFraming ((memberRep Φ (fun _ => J τ) (CR.rep ζ)).operator (J τ)) (stripSections d)
        (stripTargets d) (stripForms d) := fun ζ hζ hζd =>
    hframe (y := repLinOperator (memberRep Φ (fun _ => J τ) (CR.rep ζ)) (J τ))
      ((dist_eq_norm (E := StripW d →L[ℝ] StripE d) _ _).trans_lt
        ((hτ ζ hζ hζd).trans_le (min_le_right _ _)))
      ((hJt τ).isFredholm two_lt_four four_ne_top hF (hover τ _ hζd)) _
      ((hJt τ).realises two_lt_four four_ne_top hF (hover τ _ hζd))
  refine ⟨hfr ζ hζ hζd, ?_⟩
  obtain ⟨-, hb', e₂⟩ := hpot (J τ) (hJt τ) r₀ (memberRep Φ (fun _ => J τ) (CR.rep ξ₀)) hr₀
    (hover τ _ hf₀) (by unfold r₀ memberRep StripRep.map; rfl)
    (by unfold r₀ memberRep StripRep.frame; rfl) (by unfold r₀ memberRep StripRep.coframe; rfl) hτL
    ((hτ ξ₀ (mem_closedBall_self hδ.le) hf₀).trans_le (min_le_left _ _))
  have key := familySign_segment (o := o) (ψ := φ) (b := b) hI hF (hJs τ) hc hf₀ hζd (hover τ)
    fun s hs => by
      rw [Orientation.fieldOperator_familyLead_const]
      have hrep : CR.rep ((1 - s) • ξ₀ + s • ζ) =
          fun q => (1 - s) • CR.rep ξ₀ q + s • CR.rep ζ q := by
        funext q
        simp
      have h := hfr _ ((convex_closedBall ξ₀ δ) (mem_closedBall_self hδ.le) hζ
        (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)) (hrep ▸ hf₀.segment hζd hs)
      rwa [hrep] at h
  rw [Orientation.familySign_const hI hF (hJt τ) (hJt τ) (fun c hc => (hJt τ).scaled hc)
      (hover τ _ hζd) (hfr ζ hζ hζd),
    Orientation.familySign_const hI hF (hJt τ) (hJt τ) (fun c hc => (hJt τ).scaled hc)
      (hover τ _ hf₀) hb'] at key
  rw [key, e₂]
  exact hτA.2

end FarFloer.Signs

end
