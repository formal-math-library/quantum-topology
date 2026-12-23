import Canon.Lemmas.ConformalNet.Dual.SectorRelabel
import Canon.Lemmas.ConformalNet.Dual.IdentitySectorInvertible

/-!
# Adjunctions of defects along any choice of fusions

The composites in a triangle identity are only given up to isomorphism. Relabelled along the
isomorphisms of fusions, the unit and the counit of an adjunction satisfy both triangle identities
in the form that, for every choice of the fusions, the composite of the two whiskered sectors is
invertible.

## Main results

* `ConformalNet.BicolouredNet.SatisfiesTriangle.exists_invertible`,
  `ConformalNet.BicolouredNet.SatisfiesTriangle'.exists_invertible`: one identity.
* `ConformalNet.BicolouredNet.Adjunction.exists_relabel`: both, with unit and counit dualisable
  as before.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B : Net}

namespace Sector

/-- A sector that corresponds along two isomorphisms to a twisted standard one is invertible. -/
theorem isInvertible_of_unitary {D E D₀ E₀ : BicolouredNet A B} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N : VonNeumannAlgebra K} {S : StandardForm N}
    {V : Sector D E} {V₀ : Sector D₀ E₀} {α : NormalStarAlgHom (D₀.alg standard).alg N}
    {β : NormalStarAlgHom (E₀.alg standard).alg N} (hα : Function.Bijective α.toStarAlgHom)
    (hβ : Function.Bijective β.toStarAlgHom) (h : V₀.toBimodule.IsTwistedStandard S α β)
    (π₁ : DefectIso D₀ D) (π₂ : DefectIso E₀ E)
    (W : V₀.space ≃ₗᵢ[ℂ] V.space)
    (hl : ∀ x v, W (V₀.toBimodule.left x v) = V.toBimodule.left (π₁.hom standard x) (W v))
    (hr : ∀ y v, W ((V₀.toBimodule.right y).unop v) =
      (V.toBimodule.right (π₂.hom standard y)).unop (W v))
    {D' : Sector D₀ D₀} (hD : D'.IsVacuum) {E' : Sector E₀ E₀} (hE : E'.IsVacuum) :
    V.IsInvertible := by
  obtain ⟨U, hUl, hUr⟩ := h
  refine isInvertible_of_isTwistedStandard (S := S) (α := α.comp (π₁.symm.hom standard))
    (β := β.comp (π₂.symm.hom standard)) (hα.comp (π₁.symm.bijective standard))
    (hβ.comp (π₂.symm.bijective standard))
    ⟨U.trans W, fun x v => ((congrArg W (hUl (π₁.symm.hom standard x) v)).trans
        (hl (π₁.symm.hom standard x) (U v))).trans
          (congrArg (fun z => V.toBimodule.left z (W (U v))) (π₁.hom_symm_apply standard x)),
      fun y v => ((congrArg W (hUr (π₂.symm.hom standard y) v)).trans
        (hr (π₂.symm.hom standard y) (U v))).trans
          (congrArg (fun z => (V.toBimodule.right z).unop (W (U v)))
            (π₂.hom_symm_apply standard y))⟩
    (hD.congr π₁.symm) (hE.congr π₂.symm)

end Sector

namespace BicolouredNet

variable {F : BicolouredNet A B} {G : BicolouredNet B A} {FG FG' : BicolouredNet A A}
  {GF GF' : BicolouredNet B B} {φ : Fusion F G FG} {ψ : Fusion G F GF}
  {η : Sector (identity B) GF} {ε : Sector FG (identity A)}

/-- **The triangle identity on `F` for all choices of fusions.** -/
theorem SatisfiesTriangle.exists_invertible (h : SatisfiesTriangle φ ψ η ε) (hA : A.IsConformal)
    (hB : B.IsConformal) (hF : F.IsDefect) {φ' : Fusion F G FG'} {ψ' : Fusion G F GF'}
    (κ₁ : DefectIso FG FG') (h₁ : ∀ I x, κ₁.hom I (φ.left I x) = φ'.left I x)
    (h₁' : ∀ I y, κ₁.hom I (φ.right I y) = φ'.right I y)
    (κ₂ : DefectIso GF GF') (h₂ : ∀ I x, κ₂.hom I (ψ.left I x) = ψ'.left I x)
    (h₂' : ∀ I y, κ₂.hom I (ψ.right I y) = ψ'.right I y)
    {X P Q Y : BicolouredNet A B} (fa : Fusion F (identity B) X) (fb : Fusion FG' F P)
    (fc : Fusion F GF' Q) (fd : Fusion (identity A) F Y) :
    ∃ α : DefectIso P Q, IsAssociator φ' fb ψ' fc α ∧
      ∀ (H : Sector F F) (U₁ : Sector X Q) (U₂ : Sector P Y) (V : Sector X Y), H.IsVacuum →
        Sector.IsHorizontalFusion fa fc H (η.congrLower κ₂.symm) U₁ →
        Sector.IsHorizontalFusion fb fd (ε.congrUpper κ₁.symm) H U₂ →
        Sector.IsVerticalFusion (U₁.congrLower α) U₂ V → V.IsInvertible := by
  obtain ⟨X₀, P₀, Q₀, Y₀, a₀, b₀, c₀, d₀, (α₀ : DefectIso P₀ Q₀), H₀, u₁, u₂, V₀, l, r, hass,
    hH₀, hu₁, hu₂, hV₀, hl, hr, hVlr⟩ := h
  obtain ⟨πX, hXl, hXr⟩ := a₀.exists_iso hB fa
  obtain ⟨πP, hPl, hPr⟩ := (b₀.congr κ₁.symm (.refl F) (.refl P₀)).exists_iso hA fb
  obtain ⟨πQ, hQl, hQr⟩ := (c₀.congr (.refl F) κ₂.symm (.refl Q₀)).exists_iso hB fc
  obtain ⟨πY, hYl, hYr⟩ := d₀.exists_iso hA fd
  let α : DefectIso P Q := πP.symm.trans (α₀.trans πQ)
  have hα : ∀ I x, α.hom I (πP.hom I x) = πQ.hom I (α₀.hom I x) := fun I x =>
    congrArg (fun z => πQ.hom I (α₀.hom I z)) (πP.symm_hom_apply I x)
  refine ⟨α, fun I => ?_, fun H U₁ U₂ V hH hU₁ hU₂ hV => ?_⟩
  · obtain ⟨ha, hb, hc⟩ := hass I
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · rw [← h₁ I.leftPart x, ← hPl I, hα]
      refine (congrArg (πQ.hom I) ?_).trans (hQl I x)
      show α₀.hom I (b₀.left I (κ₁.symm.hom _ (κ₁.hom _ (φ.left _ x)))) = _
      rw [κ₁.symm_hom_apply]
      exact ha x
    · rw [← h₁' I.leftPart x, ← h₂ I.rightPart x, ← hPl I, hα, ← hQr I]
      refine congrArg (πQ.hom I) ?_
      show α₀.hom I (b₀.left I (κ₁.symm.hom _ (κ₁.hom _ (φ.right _ x)))) =
        c₀.right I (κ₂.symm.hom _ (κ₂.hom _ (ψ.left _ x)))
      rw [κ₁.symm_hom_apply, κ₂.symm_hom_apply]
      exact hb x
    · rw [← h₂' I.rightPart x, ← hPr I, hα, ← hQr I]
      refine congrArg (πQ.hom I) ?_
      show α₀.hom I (b₀.right I x) = c₀.right I (κ₂.symm.hom _ (κ₂.hom _ (ψ.right _ x)))
      rw [κ₂.symm_hom_apply]
      exact hc x
  obtain ⟨U, hUu, hUl⟩ := hH₀.exists_unitary_halves hH
  have hu₁' := hu₁.congr (.refl F) (.refl F) (DefectIso.refl (identity B)) κ₂.symm
    (κ₁ := .refl X₀) (κ₂ := .refl Q₀) (κ₁' := .refl X₀) (κ₂' := .refl Q₀)
    (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨W₁, hW₁l, hW₁r⟩ := hu₁'.exists_unitary_relabel hB hU₁ πX (hXl standard) (hXr standard)
    πQ (hQl standard.reverse) (hQr standard.reverse) U hUu hUl
    (LinearIsometryEquiv.refl ℂ η.space) (fun _ _ => rfl) fun _ _ => rfl
  have hu₂' := hu₂.congr κ₁.symm (DefectIso.refl (identity A)) (.refl F) (.refl F)
    (κ₁ := .refl P₀) (κ₂ := .refl Y₀) (κ₁' := .refl P₀) (κ₂' := .refl Y₀)
    (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨W₂, hW₂l, hW₂r⟩ := hu₂'.exists_unitary_relabel hA hU₂ πP (hPl standard) (hPr standard)
    πY (hYl standard.reverse) (hYr standard.reverse)
    (LinearIsometryEquiv.refl ℂ ε.space) (fun _ _ => rfl) (fun _ _ => rfl) U hUu hUl
  obtain ⟨W, hWl, hWr⟩ := hV₀.exists_unitary_relabel hV (πX.hom standard) (πP.hom standard)
    (πP.bijective standard) (πY.hom standard) W₁ hW₁l (fun y v => by
      rw [Sector.congrLower_toBimodule_right, Sector.congrLower_toBimodule_right, hα standard y]
      exact hW₁r (α₀.hom standard y) v) W₂ hW₂l hW₂r
  obtain ⟨S, hS⟩ := id hH₀
  obtain ⟨⟨ρl, hρl, hlt⟩, Yv, hYv⟩ := hl.exists_twisted hA hF S
  obtain ⟨⟨ρr, hρr, hrt⟩, Xv, hXv⟩ := hr.exists_twisted hB hF S
  obtain ⟨T, R, hR⟩ := hVlr
  exact Sector.isInvertible_of_unitary hρr hρl
    (hlt.of_fusion hρl Function.surjective_id hrt R hR) πX πY W hWl hWr hXv hYv

/-- **The triangle identity on `G` for all choices of fusions.** -/
theorem SatisfiesTriangle'.exists_invertible (h : SatisfiesTriangle' φ ψ η ε) (hA : A.IsConformal)
    (hB : B.IsConformal) (hG : G.IsDefect) {φ' : Fusion F G FG'} {ψ' : Fusion G F GF'}
    (κ₁ : DefectIso FG FG') (h₁ : ∀ I x, κ₁.hom I (φ.left I x) = φ'.left I x)
    (h₁' : ∀ I y, κ₁.hom I (φ.right I y) = φ'.right I y)
    (κ₂ : DefectIso GF GF') (h₂ : ∀ I x, κ₂.hom I (ψ.left I x) = ψ'.left I x)
    (h₂' : ∀ I y, κ₂.hom I (ψ.right I y) = ψ'.right I y)
    {X P Q Y : BicolouredNet B A} (fa : Fusion (identity B) G X) (fb : Fusion GF' G P)
    (fc : Fusion G FG' Q) (fd : Fusion G (identity A) Y) :
    ∃ α : DefectIso P Q, IsAssociator ψ' fb φ' fc α ∧
      ∀ (H : Sector G G) (U₁ : Sector X P) (U₂ : Sector Q Y) (V : Sector X Y), H.IsVacuum →
        Sector.IsHorizontalFusion fa fb (η.congrLower κ₂.symm) H U₁ →
        Sector.IsHorizontalFusion fc fd H (ε.congrUpper κ₁.symm) U₂ →
        Sector.IsVerticalFusion U₁ (U₂.congrUpper α) V → V.IsInvertible := by
  obtain ⟨X₀, P₀, Q₀, Y₀, a₀, b₀, c₀, d₀, (α₀ : DefectIso P₀ Q₀), H₀, u₁, u₂, V₀, l, r, hass,
    hH₀, hu₁, hu₂, hV₀, hl, hr, hVrl⟩ := h
  obtain ⟨πX, hXl, hXr⟩ := a₀.exists_iso hB fa
  obtain ⟨πP, hPl, hPr⟩ := (b₀.congr κ₂.symm (.refl G) (.refl P₀)).exists_iso hB fb
  obtain ⟨πQ, hQl, hQr⟩ := (c₀.congr (.refl G) κ₁.symm (.refl Q₀)).exists_iso hA fc
  obtain ⟨πY, hYl, hYr⟩ := d₀.exists_iso hA fd
  let α : DefectIso P Q := πP.symm.trans (α₀.trans πQ)
  have hα : ∀ I x, α.hom I (πP.hom I x) = πQ.hom I (α₀.hom I x) := fun I x =>
    congrArg (fun z => πQ.hom I (α₀.hom I z)) (πP.symm_hom_apply I x)
  refine ⟨α, fun I => ?_, fun H U₁ U₂ V hH hU₁ hU₂ hV => ?_⟩
  · obtain ⟨ha, hb, hc⟩ := hass I
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · rw [← h₂ I.leftPart x, ← hPl I, hα]
      refine (congrArg (πQ.hom I) ?_).trans (hQl I x)
      show α₀.hom I (b₀.left I (κ₂.symm.hom _ (κ₂.hom _ (ψ.left _ x)))) = _
      rw [κ₂.symm_hom_apply]
      exact ha x
    · rw [← h₂' I.leftPart x, ← h₁ I.rightPart x, ← hPl I, hα, ← hQr I]
      refine congrArg (πQ.hom I) ?_
      show α₀.hom I (b₀.left I (κ₂.symm.hom _ (κ₂.hom _ (ψ.right _ x)))) =
        c₀.right I (κ₁.symm.hom _ (κ₁.hom _ (φ.left _ x)))
      rw [κ₁.symm_hom_apply, κ₂.symm_hom_apply]
      exact hb x
    · rw [← h₁' I.rightPart x, ← hPr I, hα, ← hQr I]
      refine congrArg (πQ.hom I) ?_
      show α₀.hom I (b₀.right I x) = c₀.right I (κ₁.symm.hom _ (κ₁.hom _ (φ.right _ x)))
      rw [κ₁.symm_hom_apply]
      exact hc x
  obtain ⟨U, hUu, hUl⟩ := hH₀.exists_unitary_halves hH
  have hu₁' := hu₁.congr (DefectIso.refl (identity B)) κ₂.symm (.refl G) (.refl G)
    (κ₁ := .refl X₀) (κ₂ := .refl P₀) (κ₁' := .refl X₀) (κ₂' := .refl P₀)
    (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨W₁, hW₁l, hW₁r⟩ := hu₁'.exists_unitary_relabel hB hU₁ πX (hXl standard) (hXr standard)
    πP (hPl standard.reverse) (hPr standard.reverse)
    (LinearIsometryEquiv.refl ℂ η.space) (fun _ _ => rfl) (fun _ _ => rfl) U hUu hUl
  have hu₂' := hu₂.congr (.refl G) (.refl G) κ₁.symm (DefectIso.refl (identity A))
    (κ₁ := .refl Q₀) (κ₂ := .refl Y₀) (κ₁' := .refl Q₀) (κ₂' := .refl Y₀)
    (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨W₂, hW₂l, hW₂r⟩ := hu₂'.exists_unitary_relabel hA hU₂ πQ (hQl standard) (hQr standard)
    πY (hYl standard.reverse) (hYr standard.reverse) U hUu hUl
    (LinearIsometryEquiv.refl ℂ ε.space) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨W, hWl, hWr⟩ := hV₀.exists_unitary_relabel hV (πX.hom standard) (πP.hom standard)
    (πP.bijective standard) (πY.hom standard) W₁ hW₁l hW₁r W₂ (fun y v =>
      (hW₂l (α₀.hom standard y) v).trans
        (congrArg (fun z => U₂.toBimodule.left z (W₂ v)) (hα standard y).symm)) hW₂r
  obtain ⟨S, hS⟩ := id hH₀
  obtain ⟨⟨ρl, hρl, hlt⟩, Xv, hXv⟩ := hl.exists_twisted hB hG S
  obtain ⟨⟨ρr, hρr, hrt⟩, Yv, hYv⟩ := hr.exists_twisted hA hG S
  obtain ⟨T, R, hR⟩ := hVrl
  exact Sector.isInvertible_of_unitary hρl hρr
    (hrt.of_fusion hρr Function.surjective_id hlt R hR) πX πY W hWl hWr hXv hYv

/-- **An adjunction along any choice of fusions.** -/
theorem Adjunction.exists_relabel (hA : A.IsConformal) (hB : B.IsConformal) (hF : F.IsDefect)
    (hG : G.IsDefect) (a : Adjunction F G) (φ' : Fusion F G FG') (ψ' : Fusion G F GF') :
    ∃ (η : Sector (identity B) GF') (ε : Sector FG' (identity A)),
      (a.unit.IsDualizable → η.IsDualizable) ∧ (a.counit.IsDualizable → ε.IsDualizable) ∧
      (∀ {X P Q Y : BicolouredNet A B} (fa : Fusion F (identity B) X) (fb : Fusion FG' F P)
          (fc : Fusion F GF' Q) (fd : Fusion (identity A) F Y),
        ∃ α : DefectIso P Q, IsAssociator φ' fb ψ' fc α ∧
          ∀ (H : Sector F F) (U₁ : Sector X Q) (U₂ : Sector P Y) (V : Sector X Y), H.IsVacuum →
            Sector.IsHorizontalFusion fa fc H η U₁ → Sector.IsHorizontalFusion fb fd ε H U₂ →
            Sector.IsVerticalFusion (U₁.congrLower α) U₂ V → V.IsInvertible) ∧
      ∀ {X P Q Y : BicolouredNet B A} (fa : Fusion (identity B) G X) (fb : Fusion GF' G P)
          (fc : Fusion G FG' Q) (fd : Fusion G (identity A) Y),
        ∃ α : DefectIso P Q, IsAssociator ψ' fb φ' fc α ∧
          ∀ (H : Sector G G) (U₁ : Sector X P) (U₂ : Sector Q Y) (V : Sector X Y), H.IsVacuum →
            Sector.IsHorizontalFusion fa fb η H U₁ → Sector.IsHorizontalFusion fc fd H ε U₂ →
            Sector.IsVerticalFusion U₁ (U₂.congrUpper α) V → V.IsInvertible := by
  obtain ⟨κ₁, h₁, h₁'⟩ := a.fusionFG.exists_iso hB φ'
  obtain ⟨κ₂, h₂, h₂'⟩ := a.fusionGF.exists_iso hA ψ'
  exact ⟨a.unit.congrLower κ₂.symm, a.counit.congrUpper κ₁.symm, fun h => h.congrLower _,
    fun h => h.congrUpper _,
    fun fa fb fc fd => a.triangle.exists_invertible hA hB hF κ₁ h₁ h₁' κ₂ h₂ h₂' fa fb fc fd,
    fun fa fb fc fd => a.triangle'.exists_invertible hA hB hG κ₁ h₁ h₁' κ₂ h₂ h₂' fa fb fc fd⟩

end BicolouredNet

end ConformalNet
