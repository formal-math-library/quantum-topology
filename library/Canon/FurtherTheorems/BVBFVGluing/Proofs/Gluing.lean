/-
The gluing axiom for BF-like theories: the proof.
-/
import Canon.FieldTheory.BVBFV.Proofs.AdaptedTriangulation
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.ConsequentExistence
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Mechanics.Pairing
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.StateGluing
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Torsion
import Canon.FurtherTheorems.BVBFVGluing.Statements

/-!
# The gluing axiom for BF-like theories: proof

The pairing of the states of the pieces is a sum over graphs on the glued manifold, with the
propagators and representatives of the pieces joined along the seam.  The integral over the fibres
of the projection of the residual fields contracts the redshirts, which gives the forms of the
consequent gauge fixing.

## Main results

* `FurtherTheorems.BVBFVGluing.ConsequentGaugeFixing.exists_isState`: the state of a consequent gauge
  fixing exists.
* `FurtherTheorems.BVBFVGluing.isGluedFeynmanState_of_pieces_proved`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace FurtherTheorems.BVBFVGluing

open BVBFV QuantisationTheory.BVBFV FieldTheoryResults.BVBFV

/-- **The state of a consequent gauge fixing exists**, since the torsion does. -/
theorem ConsequentGaugeFixing.exists_isState {n : ℕ} {P₁ P₂ P : PolarisedManifold n}
    {G : BoundaryGluing P₁ P₂ P} {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂}
    (k : ConsequentGaugeFixing G g₁ g₂) {g : GaugeFixing P} (c : ResidualBases g) {ι : Type}
    [Fintype ι] [DecidableEq ι] (V : Interaction n P.M ι) : ∃ ψ, k.IsState c V ψ := by
  obtain ⟨κ, r, h, t, hr, ht, rfl⟩ := exists_isTorsionFactor_ofBases
    (fun _ b => exists_isRelativeTorsion_of_bases b) c (Fintype.card ι)
  exact ⟨_, _, _, ⟨r, h, t, hr, ht, rfl⟩, rfl⟩

/-- **The gluing axiom for BF-like theories.**

Route: for `d ≥ 2` this is the sketch in the source.  The integral over the fields on the seam joins
the propagators and representatives of the pieces, up to an exponential in the residual fields
(`isCompositeSeamPairing_joined`).  The integral over the redshirts turns them into those of the
consequent gauge fixing (`exists_isFibreIntegral_consequentState`).  The torsions are glued as in
the abelian theory (`torsionFactor_mul_of_factor`).  For quantum mechanics the source has the
states, an exponential times a star exponential of the Hamiltonian, and no word on their gluing.
Here the Gaussian integral at `t₂` gives the star product of the two star exponentials
(`coeff_phaseFactor_mul_starProduct`). -/
theorem isGluedFeynmanState_of_pieces_proved :
    (∀ {n : ℕ} (_ : 1 ≤ n) {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {ι : Type}
      [Fintype ι] [DecidableEq ι] (V : Interaction n P.M ι) (_ : V.SatisfiesCME)
      (_ : V.IsUnimodular),
      ∃ (f₁ : C^∞⟮𝓡∂ (n + 1), P₁.M; 𝓡∂ (n + 1), P.M⟯)
        (f₂ : C^∞⟮𝓡∂ (n + 1), P₂.M; 𝓡∂ (n + 1), P.M⟯),
        ⇑f₁ = G.fold ∘ Sum.inl ∧ ⇑f₂ = G.fold ∘ Sum.inr ∧
        ∀ {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {g : GaugeFixing P}
          (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂) (c : ResidualBases g),
          let Functionals := fun {Q : PolarisedManifold n} {h : GaugeFixing Q}
              (b : ResidualBases h) =>
            List (compositeSpace n Q.N ι b.gaugeData.Res b.gaugeData.aPart b.gaugeData.deg).Point →
              PowerSeries (LaurentPolynomial ℂ)
          Nonempty (ConsequentGaugeFixing G g₁ g₂) ∧
            ∀ (k : ConsequentGaugeFixing G g₁ g₂) (ψ₁ : Functionals c₁) (ψ₂ : Functionals c₂),
              IsNormalisedFeynmanState (pullbackInteraction V f₁) c₁ c₁ ψ₁ →
              IsNormalisedFeynmanState (pullbackInteraction V f₂) c₂ c₂ ψ₂ →
                (∃ ψ : Functionals c, k.IsState c V ψ) ∧
                ∀ ψ : Functionals c, k.IsState c V ψ →
                  IsGluedFeynmanState G c₁ c₂ c ψ₁ ψ₂ ψ) ∧
    ∀ {κ : Type} [Fintype κ] (H : MvPolynomial (κ ⊕ κ) ℂ) {t₁ t₂ t₃ : ℝ}, t₁ < t₂ → t₂ < t₃ →
      IsMechanicsPairing (mechanicsState H t₁ t₂) (mechanicsState H t₂ t₃)
        (mechanicsState H t₁ t₃) := by
  refine ⟨fun hn _ _ _ G _ _ _ V _ hV => ⟨⟨_, G.contMDiff_fold_inl⟩, ⟨_, G.contMDiff_fold_inr⟩, rfl,
    rfl, fun c₁ c₂ c => ⟨nonempty_consequentGaugeFixing G c₁ c₂, fun k ψ₁ ψ₂ hψ₁ hψ₂ =>
      ⟨k.exists_isState c V, fun ψ => k.isGluedFeynmanState hn hV rfl rfl hψ₁ hψ₂⟩⟩⟩,
    fun H _ _ _ h₁ h₂ => isMechanicsPairing_mechanicsState H h₁.le h₂.le⟩

end FurtherTheorems.BVBFVGluing
