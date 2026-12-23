/-
Maps of colours and the exchanges of colours with one image.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Behind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassNatural

/-!
# Colours with one image

A natural map of colours may carry the exchange of two colours with one image to the exchange of
that colour with itself or to its flip; such maps compose.

## Main definitions

* `Push.Forest.IsSelfPass`: the exchange of a colour with itself and its flip.
* `Push.Forest.ColourMap.IsBraidNatural`: natural maps which carry exchanges to these.

## Main results

* `Push.Forest.ColourMap.IsBraidNatural.comp`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory BicategoricalCoherence
  BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} (β : m ≅ braiding a a ≫ m)

variable (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  {q q' q'' : ℕ}

variable (m) in
/-- The exchange of a colour with itself, and its flip. -/
inductive IsSelfPass : ∀ {c d : Fin q},
    Carries (shift (act m q c)) (act m q c) (act m q d) → Prop
  /-- The exchange. -/
  | self (c : Fin q) : IsSelfPass (passSelf m α β q c)
  /-- Its flip. -/
  | flip (c : Fin q) : IsSelfPass (passSelf m α β q c).flip

/-- The flip of an exchange of a colour with itself is one. -/
theorem IsSelfPass.symm {c d : Fin q}
    {p : Carries (shift (act m q c)) (act m q c) (act m q d)} (hp : IsSelfPass m β α p) :
    IsSelfPass m β α p.flip := by
  cases hp with
  | self => exact .flip c
  | flip => rw [Carries.flip_flip]; exact .self c

variable (i) in
/-- A natural map of colours which carries the exchange of two colours with one image to an
exchange of that colour with itself. -/
structure ColourMap.IsBraidNatural (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom)
    (F : ColourMap m q q') : Prop extends F.IsNatural α l where
  /-- The exchange of two colours with one image. -/
  collide (c d : Fin q) (h : c ≠ d) : F.toFun c = F.toFun d →
    ∃ p : Carries (shift (act m q' (F.toFun c))) (act m q' (F.toFun c)) (act m q' (F.toFun d)),
      IsSelfPass m β α p ∧ BicatSquare.IsCompatible
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (F.carries d)) (F.carries c))
        (BicatSquare.paste (F.carries c).shift (F.carries d))
        (passDistinct m q c d h) p

variable {β α} {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom}
  {F : ColourMap m q q'} {G : ColourMap m q' q''}

/-- A natural map without two colours of one image carries exchanges. -/
theorem ColourMap.IsNatural.isBraidNatural (hF : F.IsNatural α l)
    (hf : Function.Injective F.toFun) : F.IsBraidNatural i β α l where
  toIsNatural := hF
  collide _ _ h e := absurd (hf e) h

/-- An exchange of a colour with itself is carried to one. -/
theorem IsSelfPass.exists_carried (hG : G.IsNatural α l) {x y : Fin q'}
    {p : Carries (shift (act m q' x)) (act m q' x) (act m q' y)} (hp : IsSelfPass m β α p) :
    ∃ p' : Carries (shift (act m q'' (G.toFun x))) (act m q'' (G.toFun x))
        (act m q'' (G.toFun y)),
      IsSelfPass m β α p' ∧ BicatSquare.IsCompatible
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (G.carries y)) (G.carries x))
        (BicatSquare.paste (G.carries x).shift (G.carries y)) p p' := by
  cases hp with
  | self => exact ⟨_, .self _, isCompatible_passSelf β α (G.carries x) (hG.merge x)⟩
  | flip =>
    exact ⟨_, .flip _, isCompatible_flip (isCompatible_passSelf β α (G.carries x) (hG.merge x))⟩

/-- Maps which carry exchanges compose. -/
theorem ColourMap.IsBraidNatural.comp (hF : F.IsBraidNatural i β α l)
    (hG : G.IsBraidNatural i β α l) : (F.comp G).IsBraidNatural i β α l where
  toIsNatural := hF.toIsNatural.comp hG.toIsNatural
  collide c d h e := by
    change G.toFun (F.toFun c) = G.toFun (F.toFun d) at e
    suffices key : ∀ {p₁ : Carries (shift (act m q' (F.toFun c))) (act m q' (F.toFun c))
        (act m q' (F.toFun d))}
        {p₂ : Carries (shift (act m q'' (G.toFun (F.toFun c)))) (act m q'' (G.toFun (F.toFun c)))
          (act m q'' (G.toFun (F.toFun d)))},
        BicatSquare.IsCompatible
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (F.carries d))
            (F.carries c))
          (BicatSquare.paste (F.carries c).shift (F.carries d))
          (passDistinct m q c d h) p₁ →
        BicatSquare.IsCompatible
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (G.carries (F.toFun d)))
            (G.carries (F.toFun c)))
          (BicatSquare.paste (G.carries (F.toFun c)).shift (G.carries (F.toFun d))) p₁ p₂ →
        IsSelfPass m β α p₂ → ∃ p, IsSelfPass m β α p ∧ BicatSquare.IsCompatible
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ((F.comp G).carries d))
            ((F.comp G).carries c))
          (BicatSquare.paste ((F.comp G).carries c).shift ((F.comp G).carries d))
          (passDistinct m q c d h) p by
      by_cases hne : F.toFun c = F.toFun d
      · obtain ⟨p₁, hs, h₁⟩ := hF.collide c d h hne
        obtain ⟨p₂, hs₂, h₂⟩ := hs.exists_carried hG.toIsNatural
        exact key h₁ h₂ hs₂
      · obtain ⟨p₂, hs₂, h₂⟩ := hG.collide _ _ hne e
        exact key (hF.pass c d h hne) h₂ hs₂
    intro p₁ p₂ h₁ h₂ hs
    refine ⟨p₂, hs, ?_⟩
    have k := h₁.comp h₂
    rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at k
    simp only [ColourMap.comp, Function.comp_apply]
    rw [tensor_carriesComp, Carries.comp_shift, Carries.comp, Carries.comp,
      BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
    exact k.changeSides _ _

end BordismPresentation.Push.Forest
