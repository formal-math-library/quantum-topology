/-
Persistence of the signs of rigid discs at nearby tamed paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.ChartNearness

/-!
# Persistence of signs

A rigid disc with an exact chart and the discs of nearby paths that tend to it have the same
sign: near its section the operators of the nearby paths are near, so the evaluation that frames
at the disc frames at the nearby discs and at their small translates with one sign, and, as its
coordinate grows along each of these discs, it is positive on their velocities.

## Main result

* `FarFloer.Signs.eventually_diskSign_eq`: the signs of nearby rigid discs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Orientation (IsTamedPath two_lt_four four_ne_top StripW StripE)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {F : Orientation.FramedTori (d := d) Tα Tβ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R r : ℝ} {u : C(closedBall (0 : ℂ) 1, X)} {ξ₀ : StripSections d 4}

/-- **Persistence of signs.**  Let `J` be a family of tamed paths and `u` a disc of the path at
`τ₀` that is not constant, is the small section `ξ₀` of an exact chart and has surjective
linearised equation with a line as kernel.  Discs of the paths at `τ` that tend to `u` have
eventually the sign of `u`. -/
theorem eventually_diskSign_eq (o : CoherentOrientation {J | IsTamedPath Tα Tβ J} Tα Tβ)
    (hF : F.ExtendsLocally) {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : Continuous J)
    (hJs : ∀ τ, IsStraightJoining Tα Tβ (fun _ => J τ) 0)
    (hdiscs : ∀ τ, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J τ) Tα Tβ (x : X) y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w (x : X) y)
    {τ₀ : P} (hc : IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J τ₀) Tα Tβ (x : X) y φ) (hne : ∃ z, u z ≠ (x : X))
    (hξ₀ : IsSectionOf Φ ρ ξ₀ u) (hr : 2 * r < ρ) (hsmall : ∀ q, ‖CR.rep ξ₀ q‖ ≤ r)
    (hsurj : Function.Surjective (fderiv ℝ (equation Φ fun _ => J τ₀) ξ₀))
    (hker : Module.finrank ℝ (fderiv ℝ (equation Φ fun _ => J τ₀) ξ₀).ker = 1)
    {v : P → C(closedBall (0 : ℂ) 1, X)} (hv : Tendsto v (𝓝 τ₀) (𝓝 u))
    (hvd : ∀ᶠ τ in 𝓝 τ₀, v τ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J τ) Tα Tβ (x : X) y φ) :
    ∀ᶠ τ in 𝓝 τ₀,
      ∀ O₀ ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J τ₀) Tα Tβ (x : X) y φ, u ∈ O₀ →
      ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J τ) Tα Tβ (x : X) y φ, v τ ∈ O →
        o.diskSign (J τ) φ O = o.diskSign (J τ₀) φ O₀ := by
  have hJt : ∀ τ, IsTamedPath Tα Tβ (J τ) := fun τ => (hJs τ).tamed 0
  obtain ⟨hsm₀, hen₀⟩ := hdiscs τ₀ u hu
  obtain ⟨-, hwu, hφu, hhol₀⟩ := id hu
  have hf₀ := isDecayingSection_rep hc hsm₀ hen₀ hξ₀
  -- an evaluation that frames and is positive on the velocity
  obtain ⟨k, hk, hkrep⟩ := exists_velocity_kernel two_lt_four four_ne_top (hJs τ₀) hc hwu hhol₀
    hsm₀ hen₀ hξ₀ hr hsmall
  obtain ⟨p₀, hp₀, hv₀⟩ := GLUA.exists_chartVelocity_ne_zero_of_disc hc hwu hne
    (StripDisc.contMDiffOn_stripForm hhol₀.1)
    fun q hq => (hξ₀.eq_inverse hc ⟨Ioo_subset_Icc_self hq, mem_univ _⟩).1
  have hp₀o : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hp₀, mem_univ _⟩
  have hp₀s : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp₀, mem_univ _⟩
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (GLUB.chartVelocity Ψ (stripForm u) p₀)
    (norm_ne_zero_iff.2 hv₀)
  have hpos : 0 < ℓ (GLUB.chartVelocity Ψ (stripForm u) p₀) := by
    rw [hℓ]
    simpa using norm_pos_iff.2 hv₀
  have hposk : 0 < ℓ (CR.rep k p₀) := by rwa [hkrep hp₀o]
  have hspan : ∀ w, fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J τ₀) ξ₀ w = 0 →
      ∃ c : ℝ, c • k = w := by
    have : Module.Free ℝ (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J τ₀) ξ₀).ker :=
      Module.Free.of_divisionRing ℝ _
    have hk0 : k ≠ 0 := fun h0 => hposk.ne' (by simp [h0])
    exact fun w hw => ((finrank_eq_one_iff_of_nonzero' ⟨k, hk⟩
      fun h0 => hk0 (congrArg Subtype.val h0)).1 hker ⟨w, hw⟩).imp
        fun _ h => congrArg Subtype.val h
  have hb₀ : (evalBorder p₀ ℓ).IsFraming ((memberRep Φ (fun _ => J τ₀) (CR.rep ξ₀)).operator
      (J τ₀)) (stripSections d) (stripTargets d) (stripForms d) := by
    have h := (hJs τ₀).isFraming_memberRep_eval two_lt_four four_ne_top hF hc hwu hf₀ hξ₀.2 hp₀s
      (bijective_prod_of_ne_zero
        (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J τ₀) ξ₀).toLinearMap
        (Orientation.evalForm two_lt_four four_ne_top (⟨p₀, hp₀s⟩ : HeegaardFloer.strip)
          ℓ).toLinearMap hsurj hk hspan hposk.ne')
    rwa [Orientation.fieldOperator_familyLead_const] at h
  -- one sign near the section
  obtain ⟨δ₁, hδ₁, hsign⟩ := exists_eventually_chartSign_eq o hF hJ hJs hc hwu hφu hξ₀ hf₀ hb₀
  obtain ⟨r', hrr', hr'⟩ : ∃ r', r < r' ∧ 2 * r' < ρ :=
    ⟨(2 * r + ρ) / 4, by linarith, by linarith⟩
  obtain ⟨δ₂, hδ₂, hsmall'⟩ := exists_small_closedBall ξ₀ hrr' hsmall
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hball₁ := closedBall_subset_closedBall (x := ξ₀) (min_le_left δ₁ δ₂)
  have hball₂ := closedBall_subset_closedBall (x := ξ₀) (min_le_right δ₁ δ₂)
  -- the sections of the nearby discs and of their translates
  have hlin : TR.linearisation Φ (J τ₀) ξ₀ = fderiv ℝ (equation Φ fun _ => J τ₀) ξ₀ :=
    (linearisation_eq_repLinOperator (hJs τ₀) hc hwu hξ₀ hf₀).trans
      ((hJs τ₀).fderiv_eq two_lt_four four_ne_top hc hwu hf₀ hξ₀.2).symm
  have hfin : FiniteDimensional ℝ (TR.linearisation Φ (J τ₀) ξ₀).ker := by
    rw [hlin]
    exact Module.finite_of_finrank_eq_succ hker
  have hrange : IsClosed (Set.range (TR.linearisation Φ (J τ₀) ξ₀)) := by
    rw [hlin, hsurj.range_eq]
    exact isClosed_univ
  have hJc : ∀ τ, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J τ) := fun τ => (hJt τ).1
  obtain ⟨η, hη, hηev⟩ := Persistence.exists_tendsto_sections two_lt_four four_ne_top hc hJc
    (hJc τ₀) (hJ.tendsto τ₀) hwu hξ₀ hhol₀ hrange hv
    (hvd.mono fun τ hτ => ⟨hτ.2.choose, hτ.2.choose_spec.2, hdiscs τ _ hτ⟩)
  obtain ⟨a, ha, hsec⟩ := Persistence.exists_translate_sections two_lt_four four_ne_top hc hJc
    (hJc τ₀) (hJ.tendsto τ₀) hu hξ₀ hrange hv hvd (Eventually.of_forall hdiscs) hδ
  -- a time along which the coordinate grows
  obtain ⟨h, hh, hha, hWh, hgrow⟩ := exists_growth_time hc hsm₀ hξ₀ hp₀s hpos ha
  have hW0 : (p₀, stripForm (translate 0 u) p₀) ∈ W := by
    rw [translate_zero_eq]
    exact (hξ₀.eq_inverse hc hp₀s).1
  filter_upwards [hηev, hη.eventually (closedBall_mem_nhds ξ₀ hδ), hsign, hvd, hsec,
    (tendsto_coordinate hc hv ℓ hW0).eventually_lt (tendsto_coordinate hc hv ℓ hWh) hgrow]
    with τ hτη hτball hτsign hτu hτsec hτgrow O₀ hO₀ huO₀ O hO hvO
  obtain ⟨hsm, hen⟩ := hdiscs τ _ hτu
  have hfη := isDecayingSection_rep hc hsm hen hτη.1
  obtain ⟨hbη, hsignη⟩ := hτsign _ (hball₁ hτball) hfη
  have hposτ : 0 < ℓ (GLUB.chartVelocity Ψ (stripForm (v τ)) p₀) :=
    velocity_pos_of_growth hF (hJs τ) hc (hdiscs τ) hτu hp₀o hr' hh hτgrow fun σ hσ => by
      obtain ⟨ζ, hζb, hζs, -⟩ := hτsec σ ⟨by linarith [hσ.1], hσ.2.trans hha⟩
      exact ⟨ζ, hζs, hsmall' ζ (hball₂ hζb), fun hd => (hτsign ζ (hball₁ hζb) hd).1⟩
  rw [FloerAnalysis.Orientation.diskSign_eq o (hasDiskSign_of_isFraming two_lt_four four_ne_top
      hF (hJs τ) (hJt τ) hc hτu hsm hen hO hvO hτη.1 hr' (hsmall' _ (hball₂ hτball)) hp₀o hbη
      hposτ),
    FloerAnalysis.Orientation.diskSign_eq o (hasDiskSign_of_isFraming two_lt_four four_ne_top
      hF (hJs τ₀) (hJt τ₀) hc hu hsm₀ hen₀ hO₀ huO₀ hξ₀ hr hsmall hp₀o hb₀ hpos), hsignη]

end FarFloer.Signs

end
