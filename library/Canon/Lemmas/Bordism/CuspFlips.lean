import Canon.Geometry.Manifold.Bordism.OrientedPresentation
import Canon.Lemmas.Bicategory.WhiskerCancel

/-!
# The cusp flip relations of oriented surfaces

The presentation of the oriented bordism bicategory has a saddle and a cosaddle. The cusp flip
relations compare them along the cusps at the two points, so that each determines the other.

## Main results

* `Bordism.saddle_eq_iff_cosaddle_eq`: two families of values with the same cusps.
-/

open CategoryTheory CategoryTheory.Bicategory

namespace Bordism

open BordTwoOriented

variable {N : SymMonBicat.{1, 1, 1}} {o : ULift.{1} Bool → N.carrier}
  {m : ∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}, BordTwoOrientedGen₁ a b →
    (N.evalWord o a ⟶ N.evalWord o b)}
  {t t' : ∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b}, BordTwoOrientedGen₂ f g →
      (N.evalSentence o m f ⟶ N.evalSentence o m g)}

/-- A cusp at the positive point straightens the zig-zag of a cup on the middle two of four points
and a cap on the first two. -/
private theorem nonempty_capOverCup_iso
    (hi : ∀ s, t (.cusp s) ≫ t (.cuspInv s) = 𝟙 _ ∧ t (.cuspInv s) ≫ t (.cusp s) = 𝟙 _) :
    Nonempty (N.evalSentence o m (BinarySentence.capOverCup ev (swapPos.comp coev)) ≅ 𝟙 _) := by
  obtain ⟨c, hc⟩ := CoherenceQuotient.exists_isCoherence_capOverCup
    (G₂ := @BordTwoOrientedGen₂) ev (swapPos.comp coev)
  have := N.isIso_evalParagraph_of_isCoherence o m t c hc
  let e : N.evalSentence o m (zigzag true) ≅ 𝟙 _ := ⟨_, _, (hi true).1, (hi true).2⟩
  exact ⟨asIso (N.evalParagraph o m t c) ≪≫ N.monoidal.tensorHomIso e (Iso.refl (𝟙 _)) ≪≫
    N.monoidal.tensorIdIso _ _⟩

/-- A cusp at the negative point straightens the zig-zag of a cup on the middle two of four points
and a cap on the last two. -/
private theorem nonempty_cupUnderCap_iso
    (hi : ∀ s, t (.cusp s) ≫ t (.cuspInv s) = 𝟙 _ ∧ t (.cuspInv s) ≫ t (.cusp s) = 𝟙 _) :
    Nonempty (N.evalSentence o m (BinarySentence.cupUnderCap ev (swapPos.comp coev)) ≅ 𝟙 _) := by
  obtain ⟨c, hc⟩ := CoherenceQuotient.exists_isCoherence_cupUnderCap
    (G₂ := @BordTwoOrientedGen₂) ev (swapPos.comp coev)
  obtain ⟨d, hd⟩ := CoherenceQuotient.exists_isCoherence (G₂ := @BordTwoOrientedGen₂)
    ((CoherenceQuotient.homMk_zigzagOne_comp_braid ev coev).trans
      (CoherenceQuotient.homMk_zigzagTwo ev (swapPos.comp coev)).symm)
  have := N.isIso_evalParagraph_of_isCoherence o m t c hc
  have := N.isIso_evalParagraph_of_isCoherence o m t d hd
  let e : N.evalSentence o m (zigzag false) ≅ 𝟙 _ := ⟨_, _, (hi false).1, (hi false).2⟩
  exact ⟨asIso (N.evalParagraph o m t c) ≪≫ N.monoidal.tensorHomIso (Iso.refl (𝟙 _))
    ((asIso (N.evalParagraph o m t d)).symm ≪≫ e) ≪≫ N.monoidal.tensorIdIso _ _⟩

/-- **Each saddle determines the other**: two families of values for the generating 2-morphisms,
with the same values of the cusps and satisfying the cusp flip relations, have the same saddle
exactly when they have the same cosaddle. -/
theorem saddle_eq_iff_cosaddle_eq
    (ht : ∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}
      {f g : BinarySentence BordTwoOrientedGen₁ a b} {p q : Paragraph @BordTwoOrientedGen₂ f g},
      IsOrientedCuspFlipRelation p q → N.evalParagraph o m t p = N.evalParagraph o m t q)
    (ht' : ∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}
      {f g : BinarySentence BordTwoOrientedGen₁ a b} {p q : Paragraph @BordTwoOrientedGen₂ f g},
      IsOrientedCuspFlipRelation p q → N.evalParagraph o m t' p = N.evalParagraph o m t' q)
    (hi : ∀ s, t (.cusp s) ≫ t (.cuspInv s) = 𝟙 _ ∧ t (.cuspInv s) ≫ t (.cusp s) = 𝟙 _)
    (hc : ∀ s, t' (.cusp s) = t (.cusp s) ∧ t' (.cuspInv s) = t (.cuspInv s)) :
    t' .saddle = t .saddle ↔ t' .cosaddle = t .cosaddle := by
  have i (s) : IsIso (t (.cusp s)) ∧ IsIso (t (.cuspInv s)) :=
    ⟨⟨_, (hi s).1, (hi s).2⟩, _, (hi s).2, (hi s).1⟩
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := CoherenceQuotient.exists_isCoherence_cupLast_loop
      (G₂ := @BordTwoOrientedGen₂) ev (swapPos.comp coev) coev (coev.comp ev)
      (CoherenceQuotient.homMk_comp _ _)
    obtain ⟨ψ, hψ⟩ := CoherenceQuotient.exists_isCoherence_cupLast_zigzag
      (G₂ := @BordTwoOrientedGen₂) (swapPos.comp coev) coev (zigzag true) twistedLoop
      (CoherenceQuotient.homMk (ev.comp swapNeg))
      (CoherenceQuotient.homMk_zigzagOne_braid_comp ev coev)
      (CoherenceQuotient.homMk_braid_comp_loop_comp_braid ev coev)
    have F := (N.evalParagraph_append_append o m t _ φ _).symm.trans
      ((ht (.cup true φ ψ hφ hψ)).trans (N.evalParagraph_append_append o m t _ ψ _))
    have F' := (N.evalParagraph_append_append o m t' _ φ _).symm.trans
      ((ht' (.cup true φ ψ hφ hψ)).trans (N.evalParagraph_append_append o m t' _ ψ _))
    rw [N.evalParagraph_eq_of_isCoherence o m t' t φ hφ,
      N.evalParagraph_eq_of_isCoherence o m t' t ψ hψ] at F'
    have e₀ : N.evalParagraph o m t' twistedSaddle = N.evalParagraph o m t twistedSaddle := by
      change (((𝟙 _ ▷ _ ≫ _ ◁ t' .saddle) ▷ _ ≫ _ ◁ 𝟙 _) ≫ _) ≫ _ =
        (((𝟙 _ ▷ _ ≫ _ ◁ t .saddle) ▷ _ ≫ _ ◁ 𝟙 _) ≫ _) ≫ _
      rw [h]
      rfl
    have E := (congrArg (_ ≫ ·) (congrArg (fun c => c ▷ _ ≫ _ ◁ 𝟙 _) (hc true).1)).symm.trans
      (F'.trans ((congrArg₂ (· ≫ ·) (congrArg (· ≫ _) (congrArg (fun c => c ▷ _ ≫ _ ◁ 𝟙 _)
        (hc true).2)) (congrArg (fun c => 𝟙 _ ▷ _ ≫ _ ◁ (𝟙 _ ▷ _ ≫ _ ◁
          (tensorMap₂ N.monoidal.tensor (𝟙 _) c ▷ _ ≫ _ ◁ 𝟙 _))) e₀)).trans F.symm))
    obtain ⟨ε⟩ := nonempty_cupUnderCap_iso hi
    exact eq_of_whiskerLeft_eq_of_iso ε (N.whiskerLeft_eq_of_whiskerLeft_tensor_right_eq _ (m .ev)
      (whiskerLeft_eq_of_pasting_eq' (N.evalSentence o m (lowerCup true)) _
        (N.isIso_evalParagraph_of_isCoherence o m t φ hφ) _ (i true).1 E))
  · intro h
    obtain ⟨φ, hφ⟩ := CoherenceQuotient.exists_isCoherence_cupLast_loop
      (G₂ := @BordTwoOrientedGen₂) (ev.comp swapNeg) coev (swapPos.comp coev) twistedLoop
      (CoherenceQuotient.homMk_braid_comp_loop_comp_braid ev coev)
    obtain ⟨ψ, hψ⟩ := CoherenceQuotient.exists_isCoherence_cupLast_zigzag
      (G₂ := @BordTwoOrientedGen₂) coev (swapPos.comp coev) (zigzag false) (coev.comp ev)
      (CoherenceQuotient.homMk ev) (CoherenceQuotient.homMk_zigzagOne_comp_braid ev coev)
      (CoherenceQuotient.homMk_comp _ _)
    have F := (N.evalParagraph_append_append o m t _ φ _).symm.trans
      ((ht (.cup false φ ψ hφ hψ)).trans (N.evalParagraph_append_append o m t _ ψ _))
    have F' := (N.evalParagraph_append_append o m t' _ φ _).symm.trans
      ((ht' (.cup false φ ψ hφ hψ)).trans (N.evalParagraph_append_append o m t' _ ψ _))
    rw [N.evalParagraph_eq_of_isCoherence o m t' t φ hφ,
      N.evalParagraph_eq_of_isCoherence o m t' t ψ hψ] at F'
    have e₀ : N.evalParagraph o m t' twistedCosaddle = N.evalParagraph o m t twistedCosaddle := by
      change (_ ≫ _) ≫ ((𝟙 _ ▷ _ ≫ _ ◁ t' .cosaddle) ▷ _ ≫ _ ◁ 𝟙 _) =
        (_ ≫ _) ≫ ((𝟙 _ ▷ _ ≫ _ ◁ t .cosaddle) ▷ _ ≫ _ ◁ 𝟙 _)
      rw [h]
      rfl
    have E := (congrArg (· ≫ _) (congrArg (· ≫ _)
      (congrArg (fun c => c ▷ _ ≫ _ ◁ 𝟙 _) (hc false).2))).symm.trans
        (F'.symm.trans ((congrArg₂ (· ≫ ·) (congrArg (· ≫ _) (congrArg
          (fun c => 𝟙 _ ▷ _ ≫ _ ◁ (𝟙 _ ▷ _ ≫ _ ◁ tensorMap₂ N.monoidal.tensor c (𝟙 _))) e₀))
            (congrArg (fun c => c ▷ _ ≫ _ ◁ 𝟙 _) (hc false).1)).trans F))
    obtain ⟨ε⟩ := nonempty_capOverCup_iso hi
    exact eq_of_whiskerLeft_eq_of_iso ε (N.whiskerLeft_eq_of_whiskerLeft_tensor_eq _ (m .ev)
      (whiskerLeft_eq_of_pasting_eq _ (i false).2 (N.evalSentence o m (upperCup false))
        (N.monoidal.assocCounitIso _ _ _).symm _
        (N.isIso_evalParagraph_of_isCoherence o m t ψ hψ) E))

end Bordism
