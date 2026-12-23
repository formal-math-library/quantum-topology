/-
The second triangle identity reflected with the colours exchanged.
-/
import Canon.Lemmas.ConformalNet.Dual.TriangleEquivalent
import Canon.Lemmas.ConformalNet.Dual.TriangleMirrored

/-!
# The second triangle identity mirrored

The mirror that exchanges the colours carries the triangle identity on the second defect of an
adjunction to that on the first defect of the adjunction of the exchanged defects. The first
identity is carried along isomorphisms of the defects and unitary equivalences as the second is.

## Main results

* `ConformalNet.BicolouredNet.satisfiesTriangle_mirrored`: this triangle identity.
* `ConformalNet.BicolouredNet.satisfiesTriangle_congr`: transport along isomorphisms.
* `ConformalNet.BicolouredNet.SatisfiesTriangle.of_intertwined`: transport along unitary
equivalences.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BicolouredNet

variable {A B : Net} {F : BicolouredNet A B} {G : BicolouredNet B A} {FG : BicolouredNet A A}
    {GF : BicolouredNet B B}
  {φ : Fusion F G FG} {ψ : Fusion G F GF} {η η' : Sector (identity B) GF}
  {ε ε' : Sector FG (identity A)}

/-- **The triangle identity on `G`, mirrored**, is the first one of the exchanged defects. -/
theorem satisfiesTriangle_mirrored (h : SatisfiesTriangle' φ ψ η ε)
    {i : η.space ≃ₗᵢ⋆[ℂ] η.space} (hi : ∀ u, i (i u) = u)
    {j : ε.space ≃ₗᵢ⋆[ℂ] ε.space} (hj : ∀ u, j (j u) = u) :
    SatisfiesTriangle φ.exchanged ψ.exchanged
      ((η.rotated.turned hi).congrUpper (identityExchanged B).symm)
      ((ε.rotated.turned hj).congrLower (identityExchanged A).symm) := by
  obtain ⟨X, P, Q, Y, a, b, c, d, (α : DefectIso P Q), H, U₁, U₂, V, l, r, hass, hH, h₁, h₂, hV,
    hla, hrd, hVrl⟩ := h
  obtain ⟨k, hk⟩ := exists_conjugation H.space
  obtain ⟨u₁, hu₁⟩ := exists_conjugation U₁.space
  obtain ⟨u₂, hu₂⟩ := exists_conjugation U₂.space
  obtain ⟨v, hv⟩ := exists_conjugation V.space
  obtain ⟨jl, hjl⟩ := exists_conjugation l.space
  obtain ⟨jr, hjr⟩ := exists_conjugation r.space
  have h₂' := h₂.congr (.refl _) (.refl _) (.refl _) (.refl _) (κ₁ := α.symm) (κ₁' := α)
    (κ₂ := .refl _) (κ₂' := .refl _) (fun I x => α.hom_symm_apply I x) fun _ _ => rfl
  rw [Fusion.congr_refl, Sector.congrUpper_refl, Sector.congrLower_refl, Sector.congrUpper_refl,
    Sector.congrLower_refl, Sector.congrLower_refl] at h₂'
  have h₃ := (h₁.rotated.turned hk hi hu₁).congr (.refl _) (.refl _) (identityExchanged B).symm
    (.refl _) (κ₁ := .refl _) (κ₁' := .refl _) (κ₂ := .refl _) (κ₂' := .refl _)
    (fun _ _ => rfl) fun _ _ => rfl
  have h₄ := (h₂'.rotated.turned hj hk (l := u₂) hu₂).congr (.refl _) (identityExchanged A).symm
    (.refl _) (.refl _) (κ₁ := .refl _) (κ₁' := .refl _) (κ₂ := .refl _) (κ₂' := .refl _)
    (fun _ _ => rfl) fun _ _ => rfl
  rw [Fusion.congr_refl, Sector.congrLower_refl, Sector.congrLower_refl, Sector.congrLower_refl,
    Sector.congrUpper_refl, Sector.congrUpper_refl] at h₃
  rw [Fusion.congr_refl, Sector.congrLower_refl, Sector.congrLower_refl, Sector.congrUpper_refl,
    Sector.congrUpper_refl, Sector.congrUpper_refl] at h₄
  exact ⟨X.exchanged, P.exchanged, P.exchanged, Y.exchanged,
    a.exchanged.congr (.refl _) (identityExchanged B).symm (.refl _),
    (c.congr (.refl _) (.refl _) α.symm).exchanged, b.exchanged,
    d.exchanged.congr (identityExchanged A).symm (.refl _) (.refl _), .id _,
    H.rotated.turned hk, U₁.rotated.turned hu₁, (U₂.congrUpper α).rotated.turned (j := u₂) hu₂,
    V.rotated.turned hv, r.rotated.turned hjr, l.rotated.turned hjl,
    hass.exchanged, hH.rotated.turned hk, h₃, h₄,
    Sector.IsVerticalFusion.turned (H := (U₂.congrUpper α).rotated) (j := u₂) hu₂ hV.rotated
      (k := u₁) hu₁ (l := v) hv,
    hrd.mirrored hjr, hla.mirrored hjl,
    Sector.IsVerticalFusion.turned (H := r.rotated) (j := jr) hjr hVrl.rotated (k := v) hv
      (l := jl) hjl⟩

/-- **The first triangle identity is carried along isomorphisms of the defects.** -/
theorem satisfiesTriangle_congr {F' : BicolouredNet A B} {G' : BicolouredNet B A}
    {FG' : BicolouredNet A A} {GF' : BicolouredNet B B} (h : SatisfiesTriangle φ ψ η ε)
    (β : DefectIso F' F) (γ : DefectIso G' G) (κ₁ : DefectIso FG FG') (κ₂ : DefectIso GF GF')
    {κ₁' : DefectIso FG' FG} {κ₂' : DefectIso GF' GF}
    (h₁ : ∀ I x, κ₁'.hom I (κ₁.hom I x) = x) (h₂ : ∀ I x, κ₂'.hom I (κ₂.hom I x) = x) :
    SatisfiesTriangle (φ.congr β γ κ₁) (ψ.congr γ β κ₂) (η.congrLower κ₂')
      (ε.congrUpper κ₁') := by
  obtain ⟨X, P, Q, Y, a, b, c, d, α, H, U₁, U₂, V, l, r, hass, hH, hU₁, hU₂, hV, hl, hr, hVlr⟩ := h
  refine ⟨X, P, Q, Y, a.congr β (.refl _) (.refl _), b.congr κ₁' β (.refl _),
    c.congr β κ₂' (.refl _), d.congr (.refl _) β (.refl _), α,
    (H.congrUpper β).congrLower β, U₁, U₂, V, l.congrLower β, r.congrLower β, fun I => ?_,
    hH.congr β, ?_, ?_, hV, hl.congr β, hr.congr β, hVlr.congrLower β⟩
  · obtain ⟨ha, hb, hc⟩ := hass I
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · show α.hom I (b.left I (κ₁'.hom _ (κ₁.hom _ (φ.left _ (β.hom _ x))))) = _
      rw [h₁]
      exact ha _
    · show α.hom I (b.left I (κ₁'.hom _ (κ₁.hom _ (φ.right _ (γ.hom _ x))))) =
        c.right I (κ₂'.hom _ (κ₂.hom _ (ψ.left _ (γ.hom _ x))))
      rw [h₁, h₂]
      exact hb _
    · show α.hom I (b.right I (β.hom _ x)) =
        c.right I (κ₂'.hom _ (κ₂.hom _ (ψ.right _ (β.hom _ x))))
      rw [h₂]
      exact hc _
  · have h := hU₁.congr β β (.refl _) κ₂' (κ₁ := .refl _) (κ₁' := .refl _) (κ₂ := .refl _)
      (κ₂' := .refl _) (fun _ _ => rfl) fun _ _ => rfl
    rwa [Sector.congrUpper_refl, Sector.congrUpper_refl, Sector.congrLower_refl] at h
  · have h := hU₂.congr κ₁' (.refl _) β β (κ₁ := .refl _) (κ₁' := .refl _) (κ₂ := .refl _)
      (κ₂' := .refl _) (fun _ _ => rfl) fun _ _ => rfl
    rwa [Sector.congrLower_refl, Sector.congrUpper_refl, Sector.congrLower_refl] at h

/-- **The first triangle identity only sees the unit and the counit up to equivalence.** -/
theorem SatisfiesTriangle.of_intertwined (h : SatisfiesTriangle φ ψ η ε) (hA : A.IsConformal)
    (hB : B.IsConformal) (hFG : FG.IsDefect) (hGF : GF.IsDefect) (U : η'.space ≃ₗᵢ[ℂ] η.space)
    (hU : ∀ x v, U (η'.upper _ BiInterval.isUpper_standard x v) =
      η.upper _ BiInterval.isUpper_standard x (U v))
    (hU' : ∀ x v, U (η'.lower _ BiInterval.isLower_standard_reverse x v) =
      η.lower _ BiInterval.isLower_standard_reverse x (U v))
    (V : ε'.space ≃ₗᵢ[ℂ] ε.space)
    (hV : ∀ x v, V (ε'.upper _ BiInterval.isUpper_standard x v) =
      ε.upper _ BiInterval.isUpper_standard x (V v))
    (hV' : ∀ x v, V (ε'.lower _ BiInterval.isLower_standard_reverse x v) =
      ε.lower _ BiInterval.isLower_standard_reverse x (V v)) :
    SatisfiesTriangle φ ψ η' ε' := by
  obtain ⟨X, P, Q, Y, a, b, c, d, α, H, U₁, U₂, W, l, r, hass, hH, h₁, h₂, hW⟩ := h
  exact ⟨X, P, Q, Y, a, b, c, d, α, H, U₁, U₂, W, l, r, hass, hH,
    h₁.congr_second hB hB hB.isDefect_identity hGF U hU hU',
    h₂.congr_first hA hA hFG hA.isDefect_identity V hV hV', hW⟩

end BicolouredNet

end ConformalNet
