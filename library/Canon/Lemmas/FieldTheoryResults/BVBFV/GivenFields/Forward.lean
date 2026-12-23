/-
The pairing of states on given residual fields is pushed forward to that of their pushforwards.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Slot
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.SlotRight
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.StateExpansion

/-!
# States on given residual fields are paired first

The states of two pieces on given residual fields are pushed forward to smaller ones and then paired
along the seam.  They may also be paired first, and the residual fields of both pieces be integrated
out afterwards.

## Main results

* `FieldTheoryResults.BVBFV.exists_isSeriesPushforward_pairing`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι : Type} [Fintype ι]
  [DecidableEq ι] {V₂ : BFLikeTheory n M₂.M (1 : ι → ℤ)} {V₁ : BFLikeTheory n M₁.M (1 : ι → ℤ)}
  {W₂ W₂' : ResidualSpace M₂} {Ψ₂ : List (W₂.fields ι).Point → StateRing}
  {Φ₂ : List (W₂'.fields ι).Point → StateRing} {R₂ : Bool → W₂'.Res → W₂.Res → ℝ}
  {K₂ : Bool → Submodule ℝ (W₂.Res → ℝ)} {W₁ W₁' : ResidualSpace M₁}
  {Ψ₁ : List (W₁.fields ι).Point → StateRing} {Φ₁ : List (W₁'.fields ι).Point → StateRing}
  {R₁ : Bool → W₁'.Res → W₁.Res → ℝ} {K₁ : Bool → Submodule ℝ (W₁.Res → ℝ)}
  {F' : List (compositeSpace n M.N ι (W₂'.Res ⊕ W₁'.Res) M.aPart
    (Sum.elim W₂'.deg W₁'.deg)).Point → StateRing}

/-- **States on given residual fields may be paired first**: the pairing of their pushforwards is
the pushforward of their pairing, over the residual fields of the one piece and then over those of
the other. -/
theorem exists_isSeriesPushforward_pairing (hΨ₂ : W₂.IsState V₂ Ψ₂)
    (h₂ : W₂.IsPushforward W₂' R₂ (componentSubspace ι K₂) Ψ₂ Φ₂) (hΨ₁ : W₁.IsState V₁ Ψ₁)
    (h₁ : W₁.IsPushforward W₁' R₁ (componentSubspace ι K₁) Ψ₁ Φ₁)
    (hF' : IsSeriesSeamPairing G Φ₂ Φ₁ F') :
    ∃ F F₂, IsSeriesSeamPairing G Ψ₂ Ψ₁ F ∧
      IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg) (Sum.elim W₂'.deg W₁.deg)
        (extendMatrix (.refl _) (.refl _) (componentMatrix ι R₂))
        ((componentSubspace ι K₂).map (extendVector (.refl _))) F F₂ ∧
      IsSeriesPushforward n M.aPart (Sum.elim W₂'.deg W₁.deg) (Sum.elim W₂'.deg W₁'.deg)
        (extendMatrix (.sumComm _ _) (.sumComm _ _) (componentMatrix ι R₁))
        ((componentSubspace ι K₁).map (extendVector (.sumComm _ _))) F₂ F' := by
  obtain ⟨F, hF⟩ := exists_isSeriesSeamPairing_state G hΨ₂ hΨ₁
  obtain ⟨F₂, hF₂⟩ := exists_isSeriesSeamPairing_of_expandsInFields G
    (expandsInFields_pushforward hΨ₂ h₂) (expandsInFields_state hΨ₁)
  exact ⟨F, F₂, hF, hΨ₂.isSeriesPushforward_seamPairing h₂ (hasLetterBound_of_isState hΨ₁) hF hF₂,
    hΨ₁.isSeriesPushforward_seamPairing_right h₁ (exists_contraction_of_isPushforward hΨ₂ h₂).2 hF₂
      hF'⟩

end FieldTheoryResults.BVBFV
