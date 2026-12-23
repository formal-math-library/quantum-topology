/-
A positive coordinate on the members in a controlled ball.
-/
import Canon.Lemmas.FloerApplications.Signs.BallSign
import Canon.Lemmas.FloerApplications.Signs.MemberCoordinates

/-!
# A coordinate on a controlled ball

Let the functional of a controlled ball of the equation of a joining be the value of a form at a
point of the strip, and let the border of that form have one sign at all decaying sections of the
ball.  Then on the members with a section in the ball that sign times the value is a positive
coordinate.

## Main definitions

* `FarFloer.Signs.ballMembers`: the members with a section in a ball.

## Main results

* `FarFloer.Signs.mem_positiveCoordinates_of_ball`: the coordinate.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Orientation (fieldOperator evalForm)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- The members that, seen at the time `τ`, have a section in the ball of radius `δ` around
`ξ₀`. -/
def ballMembers (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {x y : X}
    (φ : WhitneyClass Tα Tβ x y) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (ρ τ : ℝ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ξ₀ : StripSections d p) (δ : ℝ) : Set (discs K Tα Tβ x y φ) :=
  {w | ∃ η ∈ ball ξ₀ δ, IsSectionOf Φ ρ η (translate τ w.1)}

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T τ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r δ m M : ℝ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}
  {ℓc : StripSections d p →L[ℝ] G} {ξ₀ : StripSections d p}
  {q₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {e : G → ℝ} {σ : ℤ}

/-- **The coordinate of a controlled ball.** -/
theorem mem_positiveCoordinates_of_ball (hI : Orientation.complexPath d X ∈ 𝒥)
    (hF : F.ExtendsLocally) (hK : IsStraightJoining Tα Tβ K T) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsmooth : ∀ τ : ℝ, ∀ v ∈ discs (fun t => K (t + τ)) Tα Tβ (a : X) a' φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) v (a : X) a')
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    (hco : IsFamilyCoefficients c Φ (fun t => K (t + τ)) r)
    (hb : GLUA.IsControlledBall hW.jets c ℓc ξ₀ δ m M) (hq₀ : q₀ ∈ HeegaardFloer.strip)
    (he : Function.Bijective e) (heℓ : ∀ w, e (ℓc w) = ℓ (CR.rep w q₀))
    (hσ : σ = 1 ∨ σ = -1)
    (hsign : ∀ ζ ∈ ball ξ₀ δ, IsDecayingSection ρ (CR.rep ζ) →
      Orientation.familySign o φ (memberRep Φ (fun t => K (t + τ)) (CR.rep ζ))
        (fun t => K (t + τ)) (evalBorder q₀ ℓ) = σ) :
    (ballMembers K φ Φ ρ τ ξ₀ δ, fun w : discs K Tα Tβ (a : X) a' φ =>
      coordinate Ψ q₀ ((σ : ℝ) • ℓ) τ w.1) ∈ positiveCoordinates o p K φ := by
  have hKτ := hK.moved τ
  have hj := isPathJoining_of_isStraightJoining hKτ
  have hσ0 : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hbij : ∀ η ∈ ball ξ₀ δ, Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) η v, ((σ : ℝ) • ℓ) (CR.rep v q₀)) :=
    fun η hη => by
      have key := (Function.bijective_id.prodMap
        ((mulLeft_bijective₀ (σ : ℝ) hσ0).comp he)).comp
          (bijective_fderiv_equation_of_mem_ball hco hb hη)
      convert key using 2 with v
      exact Prod.ext rfl (by simp [heℓ])
  refine ⟨isOpen_iff_mem_nhds.2 ?_, fun w hw => ?_, fun u hu u' hu' he' => ?_, fun w hw => ?_⟩
  · rintro w ⟨η, hη, hsec⟩
    obtain ⟨g, -, -, -, -, -, hnear⟩ :=
      exists_section_inverse hp hp' hF hK τ hc (hsmooth τ) w hsec hq₀ (hbij η hη)
    filter_upwards [hnear _ (isOpen_ball.mem_nhds hη)] with w' hw' using ⟨_, hw'⟩
  · obtain ⟨η, -, hsec⟩ := hw
    exact (continuousAt_coordinate hc hsec hq₀ _).continuousWithinAt
  · obtain ⟨η, hη, hsec⟩ := hu
    obtain ⟨η', hη', hsec'⟩ := hu'
    have hop : ∀ {u : discs K Tα Tβ (a : X) a' φ} {η}, η ∈ ball ξ₀ δ →
        IsSectionOf Φ ρ η (translate τ u.1) → c.op hW.jets η = 0 := fun {u η} hη hs => by
      rw [hco.op_eq_equation (hb.inBall η (ball_subset_closedBall hη))]
      exact equation_eq_zero_of_isSectionOf hj hc (moveMember hK τ u).2 hs
    have hℓ : ℓ (CR.rep η q₀) = ℓ (CR.rep η' q₀) := by
      have := (coordinate_eq hc hsec hq₀ _).symm.trans (he'.trans (coordinate_eq hc hsec' hq₀ _))
      simpa [hσ0] using this
    obtain rfl : η = η' := hb.eq_of_op_eq (ball_subset_closedBall hη)
      (ball_subset_closedBall hη') ((hop hη hsec).trans (hop hη' hsec').symm)
      (he.1 (by rw [heℓ, heℓ, hℓ]))
    exact eq_of_isSectionOf hK hsec hsec'
  obtain ⟨η, hη, hsec⟩ := hw
  obtain ⟨hsm, hen⟩ := hsmooth τ _ (moveMember hK τ w).2
  have hf := isDecayingSection_rep hc hsm hen hsec
  refine ⟨τ, Φ, Ψ, V, W, ρ, R, η, q₀, (σ : ℝ) • ℓ, hc, hsec, hq₀, hbij η hη, ?_, .rfl⟩
  have hs := hsign η hη hf
  rcases hσ with rfl | rfl
  · simpa using hs
  · have hw := isWhitneyDisk_moveMember (τ := τ) hK w
    obtain ⟨hW', hφ, -⟩ := (moveMember hK τ w).2.2
    have hr : (memberRep Φ (fun t => K (t + τ)) (CR.rep η)).IsOver φ :=
      hφ ▸ hKτ.isOver hc hf hW' hsec.2
    have hb₀ := bijective_fderiv_equation_of_mem_ball hco hb hη
    have hb₁ : Function.Bijective fun v : StripSections d p =>
        (fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) η v, ℓ (CR.rep v q₀)) := by
      convert (Function.bijective_id.prodMap he).comp hb₀ using 2 with v
      exact Prod.ext rfl (heℓ v).symm
    have hneg : ((-1 : ℤ) : ℝ) • ℓ = -ℓ := by
      ext v; simp
    have hb₂ := hbij η hη
    rw [hneg] at hb₂ ⊢
    obtain ⟨κ, hκ⟩ := hb₁.2 (0, 1)
    obtain ⟨hκs, hDκ⟩ :=
      kernel_mem_stripSections hp hp' hF hKτ hc hw hf hsec.2 (Prod.ext_iff.1 hκ).1
    rw [familySign_evalBorder_neg hI hF hKτ.toIsTamedJoining hr
      (hKτ.isFraming_memberRep_eval hp hp' hF hc hw hf hsec.2 hq₀ hb₁) hκs hDκ rfl
      (hKτ.isFraming_memberRep_eval hp hp' hF hc hw hf hsec.2 hq₀ hb₂)
      ((Prod.ext_iff.1 hκ).2.trans_ne one_ne_zero), hs, neg_neg]

end FarFloer.Signs
