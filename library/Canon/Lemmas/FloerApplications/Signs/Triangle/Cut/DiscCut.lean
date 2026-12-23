/-
A disc cut off late, with the orientation of the disc.
-/
import Canon.Lemmas.FloerApplications.Signs.MemberCoordinates
import Canon.Lemmas.FloerApplications.Signs.SplicedSign
import Canon.Lemmas.FloerAnalysis.TRI.DiscPiece

/-!
# The disc cut off late

The section of a disc at which an evaluation completes the linearised equation, cut off late, is
close to it in the sections without punctures and gives that evaluation the same orientation.
Read at the nearest point of a longer part of the strip its representative stands still, and the
orientation is then the one of the constant path.

## Main results

* `FarFloer.Signs.sign_stillRep_memberRep`: sections that vanish late give static representatives.
* `FarFloer.Signs.eventually_cut_disc`: late cuts keep the orientation.
* `FarFloer.Signs.exists_cut_disc`: the same on the strip without punctures.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (fieldOperator)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- A straight joining constant in time stands still from the time zero on. -/
theorem isStraightJoining_const_zero (hL : IsStraightJoining Tα Tβ (fun _ => J) S) :
    IsStraightJoining Tα Tβ (fun _ => J) 0 :=
  ⟨⟨hL.tamed, fun _ _ => rfl, fun _ _ => rfl, hL.contDiffOn⟩, hL.straightα, hL.straightβ⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b}

/-- **The static representative of a section that vanishes late.**  It is equal on the strip to the
representative of the section, lies over its class, and the constant path orients a border that
sees only the strip as the section does. -/
theorem sign_stillRep_memberRep (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hJm : J ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥)
    (hc : TR.IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R) {f : ℝ × ℝ → Fin d → ℂ} {R₀ R' : ℝ}
    (hf : ∀ q ∈ HeegaardFloer.strip, R₀ ≤ |q.2| → f q = 0)
    (hr : (memberRep Φ (fun _ => J) f).IsOver φ) (h₀ : R₀ < R') (hR : R + 1 ≤ R')
    {g : StripBorder d} (hm : g.m = 0)
    (hQ : ∀ η η' : ℝ × ℝ → Fin d → ℂ, EqOn η η' HeegaardFloer.strip → g.Q η = g.Q η')
    (hg : g.IsFraming ((memberRep Φ (fun _ => J) f).operator J) (stripSections d) (stripTargets d)
      (stripForms d)) :
    (stillRep (memberRep Φ (fun _ => J) f) R').IsOver φ ∧
      (stillRep (memberRep Φ (fun _ => J) f) R').IsStaticBeyond R' ∧
      (∀ q ∈ HeegaardFloer.strip,
        AgreeAt (stillRep (memberRep Φ (fun _ => J) f) R') (memberRep Φ (fun _ => J) f) q q) ∧
      g.IsFraming ((stillRep (memberRep Φ (fun _ => J) f) R').operator J) (stripSections d)
        (stripTargets d) (stripForms d) ∧
      o.sign φ J (stillRep (memberRep Φ (fun _ => J) f) R') g =
        Orientation.familySign o φ (memberRep Φ (fun _ => J) f) (fun _ => J) g := by
  have hL0 := isStraightJoining_const_zero hL
  have hR0 : 0 < R' := by linarith [hc.time_nonneg]
  have hag : ∀ q ∈ HeegaardFloer.strip,
      AgreeAt (stillRep (memberRep Φ (fun _ => J) f) R') (memberRep Φ (fun _ => J) f) q q :=
    fun q hq => agreeAt_stillRep
      (fun q hq hqR => agreeAt_memberRep_clamp hL0 hc hf h₀ hR hR0.le hq hqR) hq
  have hover := isOver_congr_strip hr hag
  have hop : (stillRep (memberRep Φ (fun _ => J) f) R').operator J =
      (memberRep Φ (fun _ => J) f).operator J := by
    rw [← Orientation.fieldOperator_familyLead_const, ← Orientation.fieldOperator_familyLead_const]
    exact fieldOperator_congr_strip hag
  refine ⟨hover, isStaticBeyond_stillRep hR0, hag, hop.symm ▸ hg, ?_⟩
  rw [← Orientation.familySign_const hI hF (hL.tamed 0) hJm hs hover (hop.symm ▸ hg)]
  exact familySign_congr_strip hI hF hL.toIsTamedJoining hr hag hm hQ
    (by rwa [Orientation.fieldOperator_familyLead_const])

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
  (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hL : IsStraightJoining Tα Tβ (fun _ => J) S)
  (hc : TR.IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R) {ξ : TR.StripSections d p}
  (hf : IsDecayingSection ρ (CR.rep ξ))
  (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ (a : X) b u})
  (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u.1 q = Φ (q, CR.rep ξ q)) (hφ : Quot.mk _ u = φ)
  (hp₀ : p₀ ∈ HeegaardFloer.strip)
  (hb : Function.Bijective fun v : TR.StripSections d p =>
    (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ v, ℓ (CR.rep v p₀)))
include hI hF hp hp' hL hc hf hu hφ hp₀ hb

/-- **Late cuts of a disc** keep the framing by the evaluation and its orientation. -/
theorem eventually_cut_disc {Kj : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj) :
    ∀ᶠ N in atTop,
      IsDecayingSection ρ (CR.rep (hW.cut (isCutoff_middleCutoff N) ξ)) ∧
      (memberRep Φ (fun _ => J) (CR.rep (hW.cut (isCutoff_middleCutoff N) ξ))).IsOver φ ∧
      (evalBorder p₀ ℓ).IsFraming
        ((memberRep Φ (fun _ => J) (CR.rep (hW.cut (isCutoff_middleCutoff N) ξ))).operator J)
        (stripSections d) (stripTargets d) (stripForms d) ∧
      Orientation.familySign o φ
          (memberRep Φ (fun _ => J) (CR.rep (hW.cut (isCutoff_middleCutoff N) ξ))) (fun _ => J)
          (evalBorder p₀ ℓ) =
        Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J)
          (evalBorder p₀ ℓ) := by
  obtain ⟨r, hr, hle⟩ := hf.small
  have hsmall : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r := by
    refine ⟨max r 0, max_lt hr hc.radius_pos, fun q => ?_⟩
    by_cases hq : q ∈ HeegaardFloer.strip
    · exact (hle q hq).trans (le_max_left _ _)
    · rw [CR.rep_of_notMem ξ hq, norm_zero]
      exact le_max_right _ _
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_bijective hp hp' hL hc hsmall hp₀ hb)
  filter_upwards [(tendsto_middleCutoff hW hp' ξ).eventually_mem (ball_mem_nhds ξ hε)] with N hN
  have hd := isDecayingSection_cut (hW := hW) hf N
  have hover : ∀ g, IsDecayingSection ρ g → (memberRep Φ (fun _ => J) g).IsOver φ := fun g hg =>
    hφ ▸ hL.isOver_of_ball hc a.2 b.2 hg hf.isBallSection u.2 hu
  have hfr : ∀ ζ ∈ ball ξ ε, IsDecayingSection ρ (CR.rep ζ) → (evalBorder p₀ ℓ).IsFraming
      (fieldOperator (Orientation.familyLead (memberRep Φ (fun _ => J) (CR.rep ζ)) fun _ => J)
        (memberRep Φ (fun _ => J) (CR.rep ζ)).potential)
      (stripSections d) (stripTargets d) (stripForms d) := fun ζ hζ hdec => by
    obtain ⟨v, hv, hvu⟩ :=
      GLUB.exists_whitneyDisk_of_isBallSection hc a.2 b.2 hdec.isBallSection
    exact hL.isFraming_memberRep_eval hp hp' hF hc hv hdec hvu hp₀ (hball ζ hζ)
  have hN' := hfr _ hN hd
  rw [Orientation.fieldOperator_familyLead_const] at hN'
  refine ⟨hd, hover _ hd, hN', familySign_segment hI hF hL hc hf hd hover fun s hs => ?_⟩
  set ζ := hW.cut (isCutoff_middleCutoff N) ξ
  have hrep : CR.rep ((1 - s) • ξ + s • ζ) = fun q => (1 - s) • CR.rep ξ q + s • CR.rep ζ q := by
    funext q
    simp
  rw [← hrep]
  exact hfr _ (convex_ball ξ ε (mem_ball_self hε) hN (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s))
    (hrep ▸ hf.segment hd hs)

/-- **The disc cut off late on the strip without punctures.**  Beyond every time from some one on
it vanishes, it is as close as wished to the disc, and the evaluation has the same orientation at
it, which `sign_stillRep_memberRep` reads at a representative that stands still.  It is the disc
times the cut-off. -/
theorem exists_cut_disc {C : Finset ℝ} {hC : IsSpaced C} (hC₀ : C = ∅)
    {η : Punctured.PuncturedSections d hC p}
    (hη : EqOn (Punctured.rep η) (CR.rep ξ) HeegaardFloer.strip) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ (η₂ : Punctured.PuncturedSections d hC p) (f : ℝ × ℝ → Fin d → ℂ),
      EqOn (Punctured.rep η₂) f HeegaardFloer.strip ∧ IsDecayingSection ρ f ∧
      (∀ q ∈ HeegaardFloer.strip, N + 1 ≤ |q.2| → f q = 0) ∧
      (∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ ‖CR.rep ξ q‖) ∧ ‖η₂ - η‖ ≤ δ ∧
      (memberRep Φ (fun _ => J) f).IsOver φ ∧
      (evalBorder p₀ ℓ).IsFraming ((memberRep Φ (fun _ => J) f).operator J) (stripSections d)
        (stripTargets d) (stripForms d) ∧
      Orientation.familySign o φ (memberRep Φ (fun _ => J) f) (fun _ => J) (evalBorder p₀ ℓ) =
        Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J)
          (evalBorder p₀ ℓ) ∧
      EqOn f (fun q => middleCutoff N q.2 • CR.rep ξ q) HeegaardFloer.strip := by
  subst hC₀
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  let e : Punctured.PuncturedSections d hC p ≃L[ℝ] TR.StripSections d p := Punctured.stripEquiv
  have hrep : ∀ (ζ : TR.StripSections d p), ∀ q ∈ HeegaardFloer.strip,
      Punctured.rep (e.symm ζ) q = CR.rep ζ q := fun ζ q hq => by
    refine (Punctured.rep_eq_rep_stripEquiv (e.symm ζ) hq).trans ?_
    exact congrArg (fun v => CR.rep v q) (e.apply_symm_apply ζ)
  have he : e η = ξ := Orientation.eq_of_rep_eqOn fun q hq =>
    (Punctured.rep_eq_rep_stripEquiv η hq).symm.trans (hη hq)
  have hlim : Tendsto (fun N => e.symm (hW.cut (isCutoff_middleCutoff N) ξ)) atTop (𝓝 η) := by
    have h := (e.symm.continuous.tendsto ξ).comp (tendsto_middleCutoff hW hp' ξ)
    rwa [show e.symm ξ = η from he ▸ e.symm_apply_apply η] at h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hlim.eventually_mem (closedBall_mem_nhds η hδ)).and
    (eventually_cut_disc (o := o) hI hF hp hp' hL hc hf u hu hφ hp₀ hb hW))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hclose, hd, hover, hfr, hsign⟩ := hN₀ N hN
  refine ⟨_, _, hrep _, hd, fun q hq h => ?_, fun q hq => ?_, mem_closedBall_iff_norm.1 hclose,
    hover, hfr, hsign, fun q hq => rep_cut hW _ _ hq⟩
  · rw [rep_cut hW _ _ hq, middleCutoff_eq_zero h, zero_smul]
  · rw [rep_cut hW _ _ hq, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((isCutoff_middleCutoff N).abs_le_one _)

end FarFloer.Signs
