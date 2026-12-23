/-
Triangle identities reflected with the colours exchanged.
-/
import Canon.Lemmas.ConformalNet.Dual.HorizontalRotated
import Canon.Lemmas.ConformalNet.Dual.IdentityExchanged

/-!
# Mirrored triangle identities

A half turn followed by turning upside down keeps the order of vertical fusion and reverses that
of horizontal fusion. So it carries the triangle identity on the first defect of an adjunction to
that on the second defect of the adjunction of the exchanged defects.

## Main results

* `ConformalNet.BicolouredNet.satisfiesTriangle'_mirrored`: this triangle identity.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BicolouredNet

variable {A B : Net} {F : BicolouredNet A B} {G : BicolouredNet B A} {FG : BicolouredNet A A}
    {GF : BicolouredNet B B}
  {φ : Fusion F G FG} {ψ : Fusion G F GF} {η : Sector (identity B) GF}
  {ε : Sector FG (identity A)}

/-- An associator, with the colours exchanged. -/
theorem IsAssociator.exchanged {P Q : BicolouredNet A B} {b : Fusion FG F P} {c : Fusion F GF Q}
    {α : DefectIso P Q} (h : IsAssociator φ b ψ c α) :
    IsAssociator ψ.exchanged (c.congr (.refl _) (.refl _) α.symm).exchanged φ.exchanged
      b.exchanged (.id _) := fun I => by
  obtain ⟨h₁, h₂, h₃⟩ := h I.exchanged
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · show α.symm.hom _ (c.right I.exchanged (ψ.right I.exchanged.rightPart x)) =
      b.right I.exchanged x
    exact (congrArg (α.symm.hom _) (h₃ x).symm).trans (α.symm_hom_apply _ _)
  · show α.symm.hom _ (c.right I.exchanged (ψ.left I.exchanged.rightPart
      (G.map I.leftPart.rightPartExchanged x))) =
        b.left I.exchanged (FG.map I.rightPartExchanged (φ.right I.rightPart.exchanged x))
    let f : BiInterval.Emb I.rightPart.exchanged.rightPart I.exchanged.leftPart.rightPart :=
      BiInterval.Emb.incl (show -(1 / 3 : ℝ) ≤ -(1 / 3) from le_rfl)
        (show - -(1 / 3 : ℝ) ≤ 1 / 3 by norm_num)
    refine Eq.trans ?_ (congrArg (b.left I.exchanged)
      (φ.right_natural I.rightPartExchanged f (fun _ => ⟨fun _ => rfl, fun _ hx _ => hx.symm⟩) x))
    exact (congrArg (α.symm.hom _) (h₂ _).symm).trans (α.symm_hom_apply _ _)
  · show α.symm.hom _ (c.left I.exchanged (F.map I.rightPartExchanged x)) =
      b.left I.exchanged (FG.map I.rightPartExchanged
        (φ.left I.rightPart.exchanged (F.map I.rightPart.rightPartExchanged x)))
    let g : BiInterval.Emb I.rightPart.exchanged.leftPart I.exchanged.leftPart.leftPart :=
      BiInterval.Emb.incl (show -I.hi ≤ -I.hi from le_rfl)
        (show (1 / 3 : ℝ) ≤ 1 / 3 from le_rfl)
    refine Eq.trans ?_ (congrArg (b.left I.exchanged)
      (φ.left_natural I.rightPartExchanged g (fun _ => ⟨fun _ => rfl, fun _ hx _ => hx.symm⟩) _))
    refine (congrArg (α.symm.hom _) (h₁ _).symm).trans ((α.symm_hom_apply _ _).trans ?_)
    exact congrArg (fun z => b.left I.exchanged (φ.left I.exchanged.leftPart z))
      (F.map_comp g I.rightPart.rightPartExchanged x)

/-- **The triangle identity on `F`, mirrored**, is the second one of the exchanged defects. -/
theorem satisfiesTriangle'_mirrored (h : SatisfiesTriangle φ ψ η ε)
    {i : η.space ≃ₗᵢ⋆[ℂ] η.space} (hi : ∀ u, i (i u) = u)
    {j : ε.space ≃ₗᵢ⋆[ℂ] ε.space} (hj : ∀ u, j (j u) = u) :
    SatisfiesTriangle' φ.exchanged ψ.exchanged
      ((η.rotated.turned hi).congrUpper (identityExchanged B).symm)
      ((ε.rotated.turned hj).congrLower (identityExchanged A).symm) := by
  obtain ⟨X, P, Q, Y, a, b, c, d, (α : DefectIso P Q), H, U₁, U₂, V, l, r, hass, hH, h₁, h₂, hV,
    hld, hra, hVlr⟩ := h
  obtain ⟨k, hk⟩ := exists_conjugation H.space
  obtain ⟨u₁, hu₁⟩ := exists_conjugation U₁.space
  obtain ⟨u₂, hu₂⟩ := exists_conjugation U₂.space
  obtain ⟨v, hv⟩ := exists_conjugation V.space
  obtain ⟨jl, hjl⟩ := exists_conjugation l.space
  obtain ⟨jr, hjr⟩ := exists_conjugation r.space
  have h₁' := h₁.congr (.refl _) (.refl _) (.refl _) (.refl _) (κ₁ := .refl _)
    (κ₁' := .refl _) (κ₂ := α.symm) (κ₂' := α) (fun _ _ => rfl)
    fun I x => α.hom_symm_apply I x
  rw [Fusion.congr_refl, Sector.congrUpper_refl, Sector.congrLower_refl, Sector.congrUpper_refl,
    Sector.congrLower_refl, Sector.congrUpper_refl] at h₁'
  have h₃ := (h₁'.rotated.turned hi hk (l := u₁) hu₁).congr (identityExchanged B).symm (.refl _)
    (.refl _) (.refl _) (κ₁ := .refl _) (κ₁' := .refl _) (κ₂ := .refl _)
    (κ₂' := .refl _) (fun _ _ => rfl) fun _ _ => rfl
  have h₄ := (h₂.rotated.turned hk hj hu₂).congr (.refl _) (.refl _) (.refl _)
    (identityExchanged A).symm (κ₁ := .refl _) (κ₁' := .refl _) (κ₂ := .refl _)
    (κ₂' := .refl _) (fun _ _ => rfl) fun _ _ => rfl
  rw [Fusion.congr_refl, Sector.congrLower_refl, Sector.congrUpper_refl, Sector.congrLower_refl,
    Sector.congrUpper_refl, Sector.congrLower_refl] at h₃
  rw [Fusion.congr_refl, Sector.congrUpper_refl, Sector.congrLower_refl, Sector.congrUpper_refl,
    Sector.congrUpper_refl, Sector.congrLower_refl] at h₄
  exact ⟨X.exchanged, P.exchanged, P.exchanged, Y.exchanged,
    a.exchanged.congr (identityExchanged B).symm (.refl _) (.refl _),
    (c.congr (.refl _) (.refl _) α.symm).exchanged, b.exchanged,
    d.exchanged.congr (.refl _) (identityExchanged A).symm (.refl _), .id _,
    H.rotated.turned hk, (U₁.congrLower α).rotated.turned (j := u₁) hu₁, U₂.rotated.turned hu₂,
    V.rotated.turned hv, r.rotated.turned hjr, l.rotated.turned hjl,
    hass.exchanged, hH.rotated.turned hk, h₃, h₄,
    Sector.IsVerticalFusion.turned (H := U₂.rotated) (j := u₂) hu₂ hV.rotated (k := u₁) hu₁
      (l := v) hv,
    hra.mirrored hjr, hld.mirrored hjl,
    Sector.IsVerticalFusion.turned (H := l.rotated) (j := jl) hjl hVlr.rotated (k := v) hv
      (l := jr) hjr⟩

end BicolouredNet

end ConformalNet
