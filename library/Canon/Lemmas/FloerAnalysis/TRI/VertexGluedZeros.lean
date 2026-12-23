/-
The zeros of the glued equation of a triangle and a disc from generic gluing.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueDefect
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedQuasilinear
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# The zeros of the glued equation

The gluing of two pieces gives, for glued coefficients, exactly one increment with small values
and zero normalisations.  When the glued coefficients are those of a family over the triangle in
the glued chart family, the increment solves the equation of that family, so the triangle and the
disc have glued zeros.

## Main result

* `FloerAnalysis.Punctured.hasGluedZeros_of_coefficients`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Jets Coefficients)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)} {r : ℝ}

/-- **Glued zeros of a family.**  If the gluing of the pieces has, for glued coefficients, one
small normalised zero, and for long necks glued coefficients near the moved ones are those of the
family in the glued chart family, then the family has glued zeros. -/
theorem hasGluedZeros_of_coefficients (hp : 2 < p) (hp' : p ≠ ⊤)
    (hrad : ∀ k, (P k).coeff.radius = r) {R₀ B : ℝ}
    (hzero : ∃ m > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ Jt : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
        (PuncturedSections d (hN.isSpaced hC) p), IsStoredJets Jt →
      ∀ c, IsGluedCoefficients P c R₀ B δ →
      ∃ η, ‖η‖ ≤ ε ∧ (c.op Jt (gluedSection P hN + η) = 0 ∧
          (∀ k, gluedFunctional P hN k η = 0) ∧
          ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖Jt.val η x‖ ≤ m) ∧
        ∀ ζ, c.op Jt (gluedSection P hN + ζ) = 0 → (∀ k, gluedFunctional P hN k ζ = 0) →
          (∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖Jt.val ζ x‖ ≤ m) → ζ = η)
    (hcoef : ∀ δ > 0, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B δ ∧
        (∀ q w, c.a q w =
          triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w)) ∧
        ∀ q w, c.b q w = scaledZero (gluePunctures C T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w))
    (hC₁ : C false = {0}) (hC₂ : C true = ∅) :
    HasGluedZeros P Φ₁ Φ₂ J := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  obtain ⟨m, hm, hz⟩ := hzero
  set m' := min m (r / 2)
  have hm' : 0 < m' := lt_min hm (half_pos hr0)
  obtain ⟨K, hK, hKb⟩ := exists_norm_rep_le (d := d) (hC := isSpaced_zero) hp hp'
  have hKb' : ∀ {C' : Finset ℝ} {h : IsSpaced C'}, C' = {0} →
      ∀ (ξ : PuncturedSections d h p) q, ‖rep ξ q‖ ≤ K * ‖ξ‖ := by
    rintro C' h rfl
    exact hKb
  refine ⟨m', hm', fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hev⟩ := hz (min ε (m' / (K + 1))) (lt_min hε (by positivity))
  filter_upwards [hev, hcoef δ hδ] with T hT hc hN
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun ξ => by
    filter_upwards [hJt ξ, rep_ae_eq ξ] with x hx he
    exact ⟨hx.1.trans he.symm, hx.2⟩
  obtain ⟨c, hcg, ha, hb⟩ := hc hN
  obtain ⟨η, hη, ⟨hop, hl, -⟩, huniq⟩ := hT hN Jt hst c hcg
  have hrad' : c.radius = r := (hcg.radius_eq false).trans (hrad false)
  -- small increments stay in the ball of the coefficients
  have hball : ∀ ζ : PuncturedSections d (hN.isSpaced hC) p, (∀ q, ‖rep ζ q‖ ≤ m') →
      c.InBall Jt (gluedSection P hN + ζ) := fun ζ hζ => by
    filter_upwards [hJt (gluedSection P hN + ζ), hJt (gluedSection P hN),
      ae_norm_val_gluedSection_le P hN hrad hst] with x h₁ h₂ h₃
    rw [mem_closedBall_zero_iff, h₁.1, hrad', map_add, Pi.add_apply, ← h₂.1]
    exact (norm_add_le _ _).trans (by linarith [(hζ x).trans (min_le_right m (r / 2))])
  have hηm : ∀ q, ‖rep η q‖ ≤ m' := fun q => by
    refine (hKb' (by simp [gluePunctures, hC₁, hC₂]) η q).trans
      ((mul_le_mul_of_nonneg_left (hη.trans (min_le_right _ _)) hK).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨η, hη.trans (min_le_left _ _),
    (op_eq_puncturedMap hJt ha hb (hball η hηm)).symm.trans hop, hl, fun ζ hζ hζl hζm => ?_⟩
  refine huniq ζ ((op_eq_puncturedMap hJt ha hb (hball ζ hζm)).trans hζ) hζl ?_
  filter_upwards [hJt ζ] with x hx
  rw [hx.1]
  exact (hζm x).trans (min_le_left _ _)

end FloerAnalysis.Punctured
