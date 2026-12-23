/-
Gluing as one integral over the residual fields after the pairing along the seam.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Both
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.ConstantTerm
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Pushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Slot
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.SlotRight
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.States
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.StateExpansion
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Division
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Stages

/-!
# The residual fields of both pieces are integrated out in one step

After the states of two pieces on given residual fields are paired along the seam, their residual
fields can be integrated out together: the acyclic ones of each piece, and then the redshirt fields,
are one BV pushforward.  So gluing is the pairing followed by a single integral.

## Main results

* `FieldTheoryResults.BVBFV.isSeriesPushforward_pairMatrix`: the acyclic residual fields of both pieces.
* `FieldTheoryResults.BVBFV.isGluedState_iff`: **gluing is one integral after the pairing.**
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV ResidualSpace

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {gf : GaugeFixing M}
  {c : ResidualBases gf} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V₂ : BFLikeTheory n M₂.M (1 : ι → ℤ)} {V₁ : BFLikeTheory n M₁.M (1 : ι → ℤ)}
  {W₂ W₂' : ResidualSpace M₂} {W₁ W₁' : ResidualSpace M₁}
  {Ψ₂ : List (W₂.fields ι).Point → StateRing} {Ψ₁ : List (W₁.fields ι).Point → StateRing}
  {Φ₂ : List (W₂'.fields ι).Point → StateRing} {Φ₁ : List (W₁'.fields ι).Point → StateRing}
  {R₂ : Bool → W₂'.Res → W₂.Res → ℝ} {R₁ : Bool → W₁'.Res → W₁.Res → ℝ}
  {F : List (compositeSpace n M.N ι (W₂.Res ⊕ W₁.Res) M.aPart (Sum.elim W₂.deg W₁.deg)).Point →
    StateRing}
  {F₁ : List (compositeSpace n M.N ι (W₂'.Res ⊕ W₁'.Res) M.aPart
    (Sum.elim W₂'.deg W₁'.deg)).Point → StateRing}

/-- The constant term of the pairing of two states is not zero. -/
theorem coeff_zero_nil_ne_zero_of_seamPairing (h₂ : W₂.IsState V₂ Ψ₂) (h₁ : W₁.IsState V₁ Ψ₁)
    (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F) : PowerSeries.coeff 0 (F []) ≠ 0 :=
  hF.coeff_zero_nil_ne_zero (hasLetterBound_of_isState h₂) (coeff_zero_nil_ne_zero_of_isState h₂)
    (coeff_zero_nil_ne_zero_of_isState h₁)

/-- **The residual fields of both pieces are integrated out together** after the states are paired
along the seam: this gives the pairing of their pushforwards. -/
theorem isSeriesPushforward_pairMatrix {K₂ : Bool → Submodule ℝ (W₂.Res → ℝ)}
    {K₁ : Bool → Submodule ℝ (W₁.Res → ℝ)} (hn : n ≠ 0) (h₂ : W₂.IsState V₂ Ψ₂)
    (h₁ : W₁.IsState V₁ Ψ₁) (p₂ : W₂.IsPushforward W₂' R₂ (componentSubspace ι K₂) Ψ₂ Φ₂)
    (p₁ : W₁.IsPushforward W₁' R₁ (componentSubspace ι K₁) Ψ₁ Φ₁)
    (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F) (hF₁ : IsSeriesSeamPairing G Φ₂ Φ₁ F₁) :
    IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg) (Sum.elim W₂'.deg W₁'.deg)
      (pairMatrix ι R₂ R₁) ((componentSubspace ι K₂).map (extendVector (.refl _)) ⊔
        (componentSubspace ι K₁).map (extendVector (.sumComm _ _))) F F₁ := by
  obtain ⟨F₂, hF₂⟩ := exists_isSeriesSeamPairing_of_expandsInFields G
    (expandsInFields_pushforward h₂ p₂) (expandsInFields_state h₁)
  have h := IsSeriesPushforward.trans
    (M := Matrix.of (extendMatrix (.refl _) (.refl _) (componentMatrix ι R₂)))
    (M' := Matrix.of (extendMatrix (.sumComm _ _) (.sumComm _ _) (componentMatrix ι R₁)))
    (hasExponent_of_isSeriesSeamPairing hn h₂ h₁ hF)
    (coeff_zero_nil_ne_zero_of_seamPairing h₂ h₁ hF)
    (h₂.isSeriesPushforward_seamPairing p₂ (hasLetterBound_of_isState h₁) hF hF₂)
    (h₁.isSeriesPushforward_seamPairing_right p₁ (exists_contraction_of_isPushforward h₂ p₂).2 hF₂
      hF₁)
  rw [extendMatrix_mul_extendMatrix, map_extendVector_vecMulLinear] at h
  exact h

/-- **Gluing is one integral over residual fields after the pairing.**  If the boundary has positive
dimension, `φ` is the glued state exactly when the states `Ψ₂` and `Ψ₁` on the given residual fields
are paired along the seam, and one BV pushforward of their pairing then integrates out all residual
fields but those of the glued manifold: the acyclic fields of both pieces over `K₂` and `K₁`, on
which the free actions can be integrated, and the redshirt fields. -/
theorem isGluedState_iff (hn : n ≠ 0) {φ : List ((ofBases c).fields ι).Point → LaurentSeries ℂ} :
    IsGluedState G c V₂ V₁ W₂ W₁ φ ↔
      ∃ (gf₂ : GaugeFixing M₂) (gf₁ : GaugeFixing M₁) (c₂ : ResidualBases gf₂)
        (c₁ : ResidualBases gf₁) (R₂ : Bool → (ofBases c₂).Res → W₂.Res → ℝ)
        (R₁ : Bool → (ofBases c₁).Res → W₁.Res → ℝ) (K₂ : _) (K₁ : _) (E : _) (Ψ₂ : _) (Ψ₁ : _)
        (F : _) (Φ : _),
        (∃ E₂, W₂.IsPushforward (ofBases c₂) R₂ (componentSubspace ι K₂)
          (exponential _ (W₂.freeAction_nil ι)) E₂) ∧
        (∃ E₁, W₁.IsPushforward (ofBases c₁) R₁ (componentSubspace ι K₁)
          (exponential _ (W₁.freeAction_nil ι)) E₁) ∧
        IsReducedEmbedding G E ∧
        W₂.IsState V₂ Ψ₂ ∧ W₁.IsState V₁ Ψ₁ ∧ IsSeriesSeamPairing G Ψ₂ Ψ₁ F ∧
        IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg) (ofBases c).deg
          (Matrix.of (componentMatrix ι (reductionMatrix c₂ c₁ c E)) *
            Matrix.of (pairMatrix ι R₂ R₁))
          ((componentSubspace ι K₂).map (extendVector (.refl _)) ⊔
            (componentSubspace ι K₁).map (extendVector (.sumComm _ _)) ⊔
            (Supplements.redshirtFields n (Sum.elim (ofBases c₂).deg (ofBases c₁).deg)
              (componentMatrix ι (reductionMatrix c₂ c₁ c E))).map
                (Matrix.of (pairMatrix ι R₂ R₁)).vecMulLinear)
          F Φ ∧
        IsValueAtOne Φ φ := by
  constructor
  · rintro ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, Ψ₂, Ψ₁, Φ₂, Φ₁, Φ, h₂, p₂, h₁, p₁,
      ⟨E, F₁, hE, hF₁, h⟩, hφ⟩
    obtain ⟨F, hF⟩ := exists_isSeriesSeamPairing_state G h₂ h₁
    have hX := hasExponent_of_isSeriesSeamPairing hn h₂ h₁ hF
    exact ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, E, Ψ₂, Ψ₁, F, Φ,
      (exists_isPushforward_iff h₂).1 ⟨_, p₂⟩, (exists_isPushforward_iff h₁).1 ⟨_, p₁⟩, hE, h₂, h₁,
      hF, IsSeriesPushforward.trans (M := Matrix.of _) (M' := Matrix.of _) hX
        (coeff_zero_nil_ne_zero_of_seamPairing h₂ h₁ hF)
        (isSeriesPushforward_pairMatrix hn h₂ h₁ p₂ p₁ hF hF₁) h, hφ⟩
  · rintro ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, E, Ψ₂, Ψ₁, F, Φ, e₂, e₁, hE, h₂, h₁, hF, h, hφ⟩
    obtain ⟨Φ₂, p₂⟩ := (exists_isPushforward_iff h₂).2 e₂
    obtain ⟨Φ₁, p₁⟩ := (exists_isPushforward_iff h₁).2 e₁
    obtain ⟨F₁, hF₁⟩ := exists_isSeriesSeamPairing_of_expandsInFields G
      (expandsInFields_pushforward h₂ p₂) (expandsInFields_pushforward h₁ p₁)
    have hX := hasExponent_of_isSeriesSeamPairing hn h₂ h₁ hF
    exact ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, Ψ₂, Ψ₁, Φ₂, Φ₁, Φ, h₂, p₂, h₁, p₁,
      ⟨E, F₁, hE, hF₁, IsSeriesPushforward.of_composite (A' := Matrix.of _) hX
        (coeff_zero_nil_ne_zero_of_seamPairing h₂ h₁ hF)
        (isSeriesPushforward_pairMatrix hn h₂ h₁ p₂ p₁ hF hF₁) h⟩, hφ⟩

end FieldTheoryResults.BVBFV
