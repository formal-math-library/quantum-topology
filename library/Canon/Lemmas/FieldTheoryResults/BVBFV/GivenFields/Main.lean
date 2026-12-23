/-
The glued state by pairing the states on the given residual fields.
-/
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.Unique
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.ConstantTerm
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Forward
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.PartPushforward
import Canon.FieldTheoryResults.BVBFV.GluedSeries

/-!
# Gluing states on the given residual fields

The states of two pieces on any residual fields are paired along the seam first, and residual fields
are integrated out afterwards: the acyclic ones of both pieces and the redshirt fields.

## Main results

* `FieldTheoryResults.BVBFV.isGluedState_iff_pairing`: this gives the glued state.
-/

open scoped Manifold ContDiff
open QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV ResidualSpace

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι : Type}
  [Fintype ι] [DecidableEq ι] {V₂ : BFLikeTheory n M₂.M (1 : ι → ℤ)}
  {V₁ : BFLikeTheory n M₁.M (1 : ι → ℤ)}

section Pieces

variable {W₂ W₂' : ResidualSpace M₂} {W₁ W₁' : ResidualSpace M₁}

/-- **Residual fields of the first piece can be integrated out before the pairing** if they can be
integrated out afterwards. -/
theorem exists_isPushforward_of_seamPairing_left {R : Bool → W₂'.Res → W₂.Res → ℝ}
    {K : Bool → Submodule ℝ (W₂.Res → ℝ)} {Ψ₂ : List (W₂.fields ι).Point → StateRing}
    (hΨ₂ : W₂.IsState V₂ Ψ₂) {Ψ₁ : List (W₁.fields ι).Point → StateRing} {B : ℕ}
    (hΨ₁ : ExpandsInFields W₁ Ψ₁) (hb : HasLetterBound (W := W₁) B Ψ₁)
    (h0 : PowerSeries.coeff 0 (Ψ₁ []) ≠ 0)
    {F : List (compositeSpace n M.N ι (W₂.Res ⊕ W₁.Res) M.aPart (Sum.elim W₂.deg W₁.deg)).Point →
      StateRing} (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F) (hR : IsResidualReduction W₂ W₂' R)
    {F' : List (compositeSpace n M.N ι (W₂'.Res ⊕ W₁.Res) M.aPart (Sum.elim W₂'.deg W₁.deg)).Point →
      StateRing} (h : IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg)
      (Sum.elim W₂'.deg W₁.deg) (extendMatrix (.refl _) (.refl _) (componentMatrix ι R))
      ((componentSubspace ι K).map (extendVector (.refl _))) F F') :
    ∃ Φ₂, W₂.IsPushforward W₂' R (componentSubspace ι K) Ψ₂ Φ₂ ∧
      IsSeriesSeamPairing G Φ₂ Ψ₁ F' := by
  have hcoeff : ∀ a : List (W₂.fields ι).Point, (∀ x ∈ a, IsOffSeam G.seam₁ x) →
      PowerSeries.coeff 0 (F (a.map (leftOuter G))) =
        PowerSeries.coeff 0 (Ψ₁ []) * PowerSeries.coeff 0 (Ψ₂ a) := fun a ha => by
    have := ((isSeriesSeamPairing_iff_outer.1 hF).2 a [] ha (by simp)).coeff_zero_of_right
      fun k hk i p β => by
        rw [List.append_nil]
        exact hb.coeff_zero_sideVariables hk i β
    rwa [List.map_nil, List.append_nil, mul_comm] at this
  obtain ⟨Φ₂, hΦ₂⟩ := exists_isPushforward_of_extendMatrix (κ := .refl _) (κ' := .refl _) hΨ₂ hR
    (fun _ => rfl) h0 (hcoeff [] (by simp)) (fun y z t u => hcoeff [⟨Sum.inl y, t⟩, ⟨Sum.inl z, u⟩]
      (by simp [IsOffSeam])) h
  obtain ⟨F₂, hF₂⟩ := exists_isSeriesSeamPairing_of_expandsInFields G
    (expandsInFields_pushforward hΨ₂ hΦ₂) hΨ₁
  refine ⟨Φ₂, hΦ₂, ?_⟩
  rwa [Supplements.SeriesPushforward.eq_of_isSeriesPushforward ?_ h
    (hΨ₂.isSeriesPushforward_seamPairing hΦ₂ hb hF hF₂)]
  rw [show PowerSeries.coeff 0 (F []) = _ from hcoeff [] (by simp)]
  exact mul_ne_zero h0 hΨ₂.coeff_zero_pair.1

/-- **Residual fields of the second piece can be integrated out before the pairing** if they can be
integrated out afterwards. -/
theorem exists_isPushforward_of_seamPairing_right {R : Bool → W₁'.Res → W₁.Res → ℝ}
    {K : Bool → Submodule ℝ (W₁.Res → ℝ)} {Ψ₁ : List (W₁.fields ι).Point → StateRing}
    (hΨ₁ : W₁.IsState V₁ Ψ₁) {Ψ₂ : List (W₂'.fields ι).Point → StateRing} {B : ℕ}
    (hΨ₂ : ExpandsInFields W₂ Ψ₂) (hb : HasLetterBound (W := W₂') B Ψ₂)
    (h0 : PowerSeries.coeff 0 (Ψ₂ []) ≠ 0)
    {F : List (compositeSpace n M.N ι (W₂'.Res ⊕ W₁.Res) M.aPart (Sum.elim W₂'.deg W₁.deg)).Point →
      StateRing} (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F) (hR : IsResidualReduction W₁ W₁' R)
    {F' : List (compositeSpace n M.N ι (W₂'.Res ⊕ W₁'.Res) M.aPart
      (Sum.elim W₂'.deg W₁'.deg)).Point → StateRing}
    (h : IsSeriesPushforward n M.aPart (Sum.elim W₂'.deg W₁.deg)
      (Sum.elim W₂'.deg W₁'.deg) (extendMatrix (.sumComm _ _) (.sumComm _ _) (componentMatrix ι R))
      ((componentSubspace ι K).map (extendVector (.sumComm _ _))) F F') :
    ∃ Φ₁, W₁.IsPushforward W₁' R (componentSubspace ι K) Ψ₁ Φ₁ ∧
      IsSeriesSeamPairing G Ψ₂ Φ₁ F' := by
  have hcoeff : ∀ a : List (W₁.fields ι).Point, (∀ x ∈ a, IsOffSeam G.seam₂ x) →
      PowerSeries.coeff 0 (F (a.map (rightOuter G))) =
        PowerSeries.coeff 0 (Ψ₂ []) * PowerSeries.coeff 0 (Ψ₁ a) := fun a ha =>
    ((isSeriesSeamPairing_iff_outer.1 hF).2 [] a (by simp) ha).coeff_zero_of_left
      fun k hk i p β => by
        rw [List.append_nil]
        exact hb.coeff_zero_sideVariables hk i β
  obtain ⟨Φ₁, hΦ₁⟩ := exists_isPushforward_of_extendMatrix (κ := .sumComm _ _) (κ' := .sumComm _ _)
    hΨ₁ hR (fun _ => rfl) h0 (hcoeff [] (by simp)) (fun y z t u =>
      hcoeff [⟨Sum.inl y, t⟩, ⟨Sum.inl z, u⟩] (by simp [IsOffSeam])) h
  obtain ⟨F₁, hF₁⟩ := exists_isSeriesSeamPairing_of_expandsInFields G hΨ₂
    (expandsInFields_pushforward hΨ₁ hΦ₁)
  refine ⟨Φ₁, hΦ₁, ?_⟩
  rwa [Supplements.SeriesPushforward.eq_of_isSeriesPushforward ?_ h
    (hΨ₁.isSeriesPushforward_seamPairing_right hΦ₁ hb hF hF₁)]
  rw [show PowerSeries.coeff 0 (F []) = _ from hcoeff [] (by simp)]
  exact mul_ne_zero h0 hΨ₁.coeff_zero_pair.1

end Pieces

variable {gf : GaugeFixing M} {c : ResidualBases gf} {W₂ : ResidualSpace M₂} {W₁ : ResidualSpace M₁}

/-- **The glued state on the given residual fields.**  The functional `φ` is the glued state exactly
when the states `Ψ₂` and `Ψ₁` on the given residual fields `W₂` and `W₁` are paired along the seam,
and `φ` is the BV pushforward of their pairing `F`, with the vertex variable set to one: the acyclic
residual fields of both pieces and the redshirt fields are integrated out after the pairing. -/
theorem isGluedState_iff_pairing {φ : List ((ofBases c).fields ι).Point → LaurentSeries ℂ} :
    IsGluedState G c V₂ V₁ W₂ W₁ φ ↔
      ∃ (gf₂ : GaugeFixing M₂) (gf₁ : GaugeFixing M₁) (c₂ : ResidualBases gf₂)
        (c₁ : ResidualBases gf₁) (R₂ : Bool → (ofBases c₂).Res → W₂.Res → ℝ)
        (R₁ : Bool → (ofBases c₁).Res → W₁.Res → ℝ) (K₂ : _) (K₁ : _) (E : _) (Ψ₂ : _) (Ψ₁ : _)
        (F : _) (F₂ : _) (F₁ : _) (Φ : _),
        W₂.IsState V₂ Ψ₂ ∧ W₁.IsState V₁ Ψ₁ ∧ IsSeriesSeamPairing G Ψ₂ Ψ₁ F ∧
        IsResidualReduction W₂ (ofBases c₂) R₂ ∧ IsResidualReduction W₁ (ofBases c₁) R₁ ∧
        IsReducedEmbedding G E ∧
        IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg) (Sum.elim (ofBases c₂).deg W₁.deg)
          (extendMatrix (.refl _) (.refl _) (componentMatrix ι R₂))
          ((componentSubspace ι K₂).map (extendVector (.refl _))) F F₂ ∧
        IsSeriesPushforward n M.aPart (Sum.elim (ofBases c₂).deg W₁.deg)
          (Sum.elim (ofBases c₂).deg (ofBases c₁).deg)
          (extendMatrix (.sumComm _ _) (.sumComm _ _) (componentMatrix ι R₁))
          ((componentSubspace ι K₁).map (extendVector (.sumComm _ _))) F₂ F₁ ∧
        (let deg := Sum.elim (ofBases c₂).deg (ofBases c₁).deg
        let R := componentMatrix ι (reductionMatrix c₂ c₁ c E)
        IsSeriesPushforward n M.aPart deg (ofBases c).deg R (Supplements.redshirtFields n deg R)
          F₁ Φ) ∧
        IsValueAtOne Φ φ := by
  constructor
  · rintro ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, Ψ₂, Ψ₁, Φ₂, Φ₁, Φ, hΨ₂, hΦ₂, hΨ₁, hΦ₁,
      ⟨E, F₁, hE, hF₁, hΦ⟩, hφ⟩
    obtain ⟨F, F₂, hF, h₂, h₁⟩ := exists_isSeriesPushforward_pairing hΨ₂ hΦ₂ hΨ₁ hΦ₁ hF₁
    exact ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, E, Ψ₂, Ψ₁, F, F₂, F₁, Φ, hΨ₂, hΨ₁, hF, hΦ₂.1, hΦ₁.1,
      hE, h₂, h₁, hΦ, hφ⟩
  · rintro ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, E, Ψ₂, Ψ₁, F, F₂, F₁, Φ, hΨ₂, hΨ₁, hF, hR₂, hR₁, hE,
      h₂, h₁, hΦ, hφ⟩
    obtain ⟨Φ₂, hΦ₂, hF₂⟩ := exists_isPushforward_of_seamPairing_left hΨ₂
      (expandsInFields_state hΨ₁) (hasLetterBound_of_isState hΨ₁)
      (coeff_zero_nil_ne_zero_of_isState hΨ₁) hF hR₂ h₂
    obtain ⟨Φ₁, hΦ₁, hF₁⟩ := exists_isPushforward_of_seamPairing_right hΨ₁
      (expandsInFields_pushforward hΨ₂ hΦ₂) (exists_contraction_of_isPushforward hΨ₂ hΦ₂).2
      (coeff_zero_nil_ne_zero_of_isPushforward hΨ₂ hΦ₂) hF₂ hR₁ h₁
    exact ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, Ψ₂, Ψ₁, Φ₂, Φ₁, Φ, hΨ₂, hΦ₂, hΨ₁, hΦ₁,
      ⟨E, F₁, hE, hF₁, hΦ⟩, hφ⟩

end FieldTheoryResults.BVBFV
