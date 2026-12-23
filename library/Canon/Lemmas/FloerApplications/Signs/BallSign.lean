/-
Framings and orientations in a controlled ball.
-/
import Canon.Lemmas.FloerApplications.Signs.CutSection
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedBall
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedRep

/-!
# Orientations in a controlled ball

In a controlled ball of the equation of a joining in a chart family the completed derivative is
bijective, so the border of the functional frames at every decaying section, and all these
sections orient it alike.

## Main results

* `FarFloer.Signs.bijective_fderiv_equation_of_mem_ball`: the completed derivative.
* `FarFloer.Signs.isFraming_eval_of_mem_ball`, `FarFloer.Signs.isFraming_noBorder_of_mem_ball`:
  framings.
* `FarFloer.Signs.familySign_eq_of_mem_ball`: one orientation in the ball.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (fieldOperator noBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r δ m M S : ℝ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}
  {ℓc : TR.StripSections d p →L[ℝ] G} {ξ₀ ζ ζ₀ ζ₁ : TR.StripSections d p}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At an inner point of a controlled ball the completed derivative of the equation is
bijective. -/
theorem bijective_fderiv_equation_of_mem_ball (hco : IsFamilyCoefficients c Φ L r)
    (hb : GLUA.IsControlledBall hW.jets c ℓc ξ₀ δ m M) (hζ : ζ ∈ ball ξ₀ δ) :
    Function.Bijective fun w : TR.StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ L) ζ w, ℓc w) := by
  let E : TR.StripSections d p →
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := equation Φ L
  have h : HasFDerivAt E (c.deriv hW.jets (hb.inBall ζ (ball_subset_closedBall hζ))) ζ := by
    refine (hb.hasFDerivAt ζ (ball_subset_closedBall hζ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hζ] with η hη
    exact (hco.op_eq_equation (hb.inBall η (ball_subset_closedBall hη))).symm
  show Function.Bijective fun w => (fderiv ℝ E ζ w, ℓc w)
  rw [h.fderiv]
  exact hb.bijective ζ (ball_subset_closedBall hζ)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {a a' : ↥(Tα ∩ Tβ)}

/-- **The evaluation frames in the ball**, where the functional is the evaluation. -/
theorem isFraming_eval_of_mem_ball (hF : F.ExtendsLocally) (hL : IsStraightJoining Tα Tβ L S)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hc : TR.IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    (hco : IsFamilyCoefficients c Φ L r) (hb : GLUA.IsControlledBall hW.jets c ℓc ξ₀ δ m M)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {e : G → ℝ}
    (he : Function.Bijective e) (heℓ : ∀ w, e (ℓc w) = ℓ (CR.rep w p₀)) (hζ : ζ ∈ ball ξ₀ δ)
    (hf : IsDecayingSection ρ (CR.rep ζ)) :
    (evalBorder p₀ ℓ).IsFraming
      (fieldOperator (Orientation.familyLead (memberRep Φ L (CR.rep ζ)) L)
        (memberRep Φ L (CR.rep ζ)).potential) (stripSections d) (stripTargets d)
          (stripForms d) := by
  obtain ⟨u, hu, huf⟩ := GLUB.exists_whitneyDisk_of_isBallSection hc a.2 a'.2 hf.isBallSection
  refine hL.isFraming_memberRep_eval hp hp' hF hc hu hf huf hp₀ ?_
  have key := (Function.bijective_id.prodMap he).comp
    (bijective_fderiv_equation_of_mem_ball hco hb hζ)
  convert key using 2 with w
  exact Prod.ext rfl (heℓ w).symm

/-- **The empty border frames in the ball**, where there is no functional. -/
theorem isFraming_noBorder_of_mem_ball [Subsingleton G] (hF : F.ExtendsLocally)
    (hL : IsStraightJoining Tα Tβ L S) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : TR.IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hco : IsFamilyCoefficients c Φ L r)
    (hb : GLUA.IsControlledBall hW.jets c ℓc ξ₀ δ m M) (hζ : ζ ∈ ball ξ₀ δ)
    (hf : IsDecayingSection ρ (CR.rep ζ)) :
    (noBorder d).IsFraming
      (fieldOperator (Orientation.familyLead (memberRep Φ L (CR.rep ζ)) L)
        (memberRep Φ L (CR.rep ζ)).potential) (stripSections d) (stripTargets d)
          (stripForms d) := by
  obtain ⟨u, hu, huf⟩ := GLUB.exists_whitneyDisk_of_isBallSection hc a.2 a'.2 hf.isBallSection
  refine hL.isFraming_memberRep_noBorder hp hp' hF hc hu hf huf ?_
  have h := bijective_fderiv_equation_of_mem_ball hco hb hζ
  exact ⟨fun v v' hv => h.1 (Prod.ext hv (Subsingleton.elim _ _)), fun z =>
    (h.2 (z, 0)).imp fun _ hw => congrArg Prod.fst hw⟩

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {b : StripBorder d}

/-- **One orientation in the ball.** -/
theorem familySign_eq_of_mem_ball (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hL : IsStraightJoining Tα Tβ L S) (hc : TR.IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    (hover : ∀ g, IsDecayingSection ρ g → (memberRep Φ L g).IsOver φ)
    (hfr : ∀ ζ ∈ ball ξ₀ δ, IsDecayingSection ρ (CR.rep ζ) → b.IsFraming
      (fieldOperator (Orientation.familyLead (memberRep Φ L (CR.rep ζ)) L)
        (memberRep Φ L (CR.rep ζ)).potential) (stripSections d) (stripTargets d) (stripForms d))
    (h₀ : ζ₀ ∈ ball ξ₀ δ) (h₁ : ζ₁ ∈ ball ξ₀ δ) (hf₀ : IsDecayingSection ρ (CR.rep ζ₀))
    (hf₁ : IsDecayingSection ρ (CR.rep ζ₁)) :
    Orientation.familySign o φ (memberRep Φ L (CR.rep ζ₁)) L b =
      Orientation.familySign o φ (memberRep Φ L (CR.rep ζ₀)) L b := by
  refine familySign_segment hI hF hL hc hf₀ hf₁ hover fun s hs => ?_
  have hrep : CR.rep ((1 - s) • ζ₀ + s • ζ₁) =
      fun q => (1 - s) • CR.rep ζ₀ q + s • CR.rep ζ₁ q := by
    funext q
    simp
  have h := hfr _ (convex_ball ξ₀ δ h₀ h₁ (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s))
    (hrep ▸ hf₀.segment hf₁ hs)
  rwa [hrep] at h

end FarFloer.Signs
