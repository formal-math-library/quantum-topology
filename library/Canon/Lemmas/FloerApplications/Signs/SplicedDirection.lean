/-
The direction of a curve of solutions near two spliced pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.CurveDirection
import Canon.Lemmas.FloerApplications.Signs.EndCoordinate
import Canon.Lemmas.FloerApplications.Signs.EndMembership

/-!
# The direction near two spliced pieces

A curve of members of a joining that along short intervals stays near the splices of two pieces
runs in the positive direction times the sign of the ball around them, according as a form at a
point of the glued chart grows or falls along such intervals.

## Main results

* `FarFloer.Signs.isFamilyCoefficients_glue`: the coefficients of the glued joining.
* `FarFloer.Signs.forall_isDirectedAt_of_splices`: the direction.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Orientation (glueJoining)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {L₁ L₂ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S S₁ S₂ : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' r T : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Fact (1 ≤ p)] in
/-- The spliced coefficients are those of the glued joining. -/
theorem isFamilyCoefficients_glue {x y z : X}
    {c₁ c₂ : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
      (Fin d → ℂ)}
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hT : R < T) (hr : r < ρ)
    (hc₁ : IsFamilyCoefficients c₁ Φ₁ L₁ r) (hc₂ : IsFamilyCoefficients c₂ Φ₂ L₂ r) :
    IsFamilyCoefficients (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip c₁ c₂ T)
      (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) r := by
  simpa using isFamilyCoefficients_splice (K := glueJoining L₁ L₂ T) (τ := 0) h hT hr hc₁ hc₂
    (fun t ht => by simp [glueJoining, ht]) fun t ht => by simp [glueJoining, not_le.2 ht]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' a'' : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (a : X) a''}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {P₁ P₂ : GLUA.Piece hW}

/-- **The direction near two spliced pieces.** -/
theorem forall_isDirectedAt_of_splices (hI : Orientation.complexPath d X ∈ 𝒥)
    (hF : F.ExtendsLocally) (hK : IsStraightJoining Tα Tβ K S) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsmooth : ∀ τ : ℝ, ∀ v ∈ discs (fun t => K (t + τ)) Tα Tβ (a : X) a'' χ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) v (a : X) a'')
    (hC : GLUB.IsOrientingFamily (positiveCoordinates o p K χ))
    (hL₁ : IsStraightJoining Tα Tβ L₁ S₁) (hL₂ : IsStraightJoining Tα Tβ L₂ S₂)
    (hLL : L₁ S₁ = L₂ (-S₂)) {τ : ℝ → ℝ}
    (hτ : ∀ᶠ T in atTop, (fun t => K (t + τ T)) = glueJoining L₁ L₂ T)
    (h : GLUB.IsJoinedChart Tα Tβ (a : X) a' a'' Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hc₁ : IsFamilyCoefficients P₁.coeff Φ₁ L₁ r) (hc₂ : IsFamilyCoefficients P₂.coeff Φ₂ L₂ r)
    (hJ : GLUA.IsJoined P₁ P₂ R')
    (hf₁ : IsDecayingSection ρ (CR.rep P₁.sol)) (hf₂ : IsDecayingSection ρ (CR.rep P₂.sol))
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
    (hu₁ : ∀ q ∈ HeegaardFloer.strip, stripForm u₁ q = Φ₁ (q, CR.rep P₁.sol q))
    (hu₂ : ∀ q ∈ HeegaardFloer.strip, stripForm u₂ q = Φ₂ (q, CR.rep P₂.sol q))
    {q₀ : ℝ → ℝ × ℝ} (hq₀ : ∀ T, q₀ T ∈ HeegaardFloer.strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    {e : (Fin P₁.rank → ℝ) × (Fin P₂.rank → ℝ) → ℝ} (he : Function.Bijective e)
    (heℓ : ∀ T w, e (GLUA.splicedFunctional P₁ P₂ T w) = ℓ (CR.rep w (q₀ T))) {C : ℝ}
    (hfun : ∀ (T m' : ℝ) (w : StripSections d p),
      (∀ q ∈ HeegaardFloer.strip, ‖CR.rep w q‖ ≤ m') →
        ‖GLUA.splicedFunctional P₁ P₂ T w‖ ≤ C * m')
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hball : ∃ δ > 0, ∃ m > 0, ∃ M, ∀ᶠ T in atTop,
      GLUA.IsControlledBall hW.jets
        (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
        (GLUA.splicedFunctional P₁ P₂ T) (GLUA.splicedSection P₁ P₂ T) δ m M ∧
      ∀ ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ, IsDecayingSection ρ (CR.rep ζ) →
        Orientation.familySign o χ
          (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) (CR.rep ζ))
          (glueJoining L₁ L₂ T) (evalBorder (q₀ T) ℓ) = σ)
    {γ : ℝ → discs K Tα Tβ (a : X) a'' χ} {l₀ : ℝ} (hc : ContinuousOn γ (Ioi l₀))
    (hi : InjOn γ (Ioi l₀)) {σ' : ℤ} (hσ' : σ' = 1 ∨ σ' = -1)
    (hγ : ∀ ε > 0, ∀ᶠ T in atTop, ∃ l₁ > l₀, ∃ l₂ > l₁,
      (∀ l ∈ Icc l₁ l₂, ∀ s t, dist (GLUB.stripCurve id (translate (τ T) (γ l).1) s t)
        (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ ε) ∧
      (σ' : ℝ) * coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (q₀ T) ℓ (τ T) (γ l₁).1 <
        σ' * coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (q₀ T) ℓ (τ T) (γ l₂).1)
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (positiveCoordinates o p K χ) γ (σ' * σ) l := by
  obtain ⟨δ, hδ, m, hm, M, hb⟩ := hball
  obtain ⟨ε, hε, hmem⟩ := exists_section_near_splicedSection hp' hL₁ hL₂ hLL h hr hc₁ hc₂ hJ hf₁
    hf₂ hu₁ hu₂ hδ hm (hb.mono fun _ hT => hT.1) hfun
  obtain ⟨T, ⟨⟨⟨hTb, hsign⟩, hTmem⟩, hTR, hTK⟩, l₁, hl₁, l₂, hl₂, hnear, hlt⟩ :=
    (((hb.and hmem).and ((eventually_gt_atTop R).and hτ)).and (hγ ε hε)).exists
  have hco := isFamilyCoefficients_glue h hTR hr hc₁ hc₂
  rw [← hTK] at hco hsign
  have hcC := mem_positiveCoordinates_of_ball (o := o) hI hF hK hp hp' hsmooth
    (h.isDiscChart_glue hTR) hco hTb (hq₀ T) he (heℓ T) hσ hsign
  refine forall_isDirectedAt_of_increase hC hc hi ?_ hcC hl₁ hl₂ (fun u hu => ?_) ?_ hl
  · rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> simp
  · have hv : translate (τ T) (γ u).1 ∈ discs (glueJoining L₁ L₂ T) Tα Tβ (a : X) a'' χ :=
      hTK ▸ (moveMember hK (τ T) (γ u)).2
    obtain ⟨hsm, hen⟩ := hsmooth _ _ (moveMember hK (τ T) (γ u)).2
    exact hTmem _ hv hsm hen (hnear u hu)
  have hmul : ∀ w : C(closedBall (0 : ℂ) 1, X),
      ((σ' * σ : ℤ) : ℝ) * coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (q₀ T) ((σ : ℝ) • ℓ) (τ T) w =
        σ' * coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (q₀ T) ℓ (τ T) w := fun w => by
    simp only [coordinate, smul_apply, smul_eq_mul]
    rcases hσ with rfl | rfl <;> push_cast <;> ring
  simp only [hmul]
  exact hlt

end FarFloer.Signs
