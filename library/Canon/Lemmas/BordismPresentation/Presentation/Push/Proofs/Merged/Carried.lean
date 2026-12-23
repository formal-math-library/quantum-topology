/-
Exchanges of pairs of single colours carried by maps of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Collide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Exchanges

/-!
# Exchanges carried by maps of colours

A map of colours carries the pairs of single colours to those of the images.  When it carries the
exchanges of colours, it carries an exchange of neighbouring pairs of different colours to one
of their images, or to the inverse of one, also when the two colours have one image.

## Main definitions

* `Push.ColourMap.loopsNat`: a map of colours past pairs of single colours.

## Main results

* `Push.Swaps.exists_carried`: exchanges are carried to exchanges.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ}
  (F : ColourMap D q r)

/-- The inverse of an exchange in front of a factor is that of the inverse. -/
theorem reverse_exchange {B : Type*} [Bicategory B] {a : B} (P Q L : a ⟶ a) (R : P ≫ Q ≅ Q ≫ P) :
    ((α_ P Q L).symm ≪≫ whiskerRightIso R L ≪≫ α_ Q P L).symm =
      (α_ Q P L).symm ≪≫ whiskerRightIso R.symm L ≪≫ α_ P Q L := by
  ext
  simp

/-- A map of colours carries pairs of single colours to those of their images. -/
def ColourMap.loopsNat : (l : List (Fin q)) →
    (F.hom ≫ pairsRun D (loopsOf (l.map F.toFun)) ≅ pairsRun D (loopsOf l) ≫ F.hom)
  | [] => ρ_ _ ≪≫ (λ_ _).symm
  | c :: l => (α_ _ _ _).symm ≪≫ whiskerRightIso (F.pairNat c c) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (loopsNat l) ≪≫ (α_ _ _ _).symm

/-- This is the passage of pairs. -/
theorem ColourMap.loopsNat_eq : ∀ l : List (Fin q),
    (⟨F.mapPairs (loopsOf l), F.pairsNat (loopsOf l)⟩ :
      Σ ps : List (Fin r × Fin r), F.hom ≫ pairsRun D ps ≅ pairsRun D (loopsOf l) ≫ F.hom) =
      ⟨loopsOf (l.map F.toFun), F.loopsNat l⟩
  | [] => rfl
  | c :: l => by
    let step : (Σ ps : List (Fin r × Fin r),
        F.hom ≫ pairsRun D ps ≅ pairsRun D (loopsOf l) ≫ F.hom) →
        Σ ps : List (Fin r × Fin r),
          F.hom ≫ pairsRun D ps ≅ pairsRun D (loopsOf (c :: l)) ≫ F.hom :=
      fun z => ⟨(F.toFun c, F.toFun c) :: z.1,
        (α_ _ _ _).symm ≪≫ whiskerRightIso (F.pairNat c c) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ z.2 ≪≫ (α_ _ _ _).symm⟩
    exact congrArg step (loopsNat_eq l)

/-- Two neighbouring pairs are carried past each other as their images are. -/
theorem ColourMap.isCompatible_loopsNat_swap (c d : Fin q) (l : List (Fin q))
    (h : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (F.carries c))
        (F.carries d))
      (BicatSquare.paste (F.carries d).shift (F.carries c))
      (Forest.pass D.mul D.assoc D.braid q d c)
      (Forest.pass D.mul D.assoc D.braid r (F.toFun d) (F.toFun c))) :
    BicatSquare.IsCompatible
      (F.loopsNat (c :: d :: l) : BicatSquare
        (pairsRun D (loopsOf (c :: d :: l))) (pairsRun D (loopsOf ((c :: d :: l).map F.toFun))) _ _)
      (F.loopsNat (d :: c :: l))
      (swapRun D c d (loopsOf l))
      (swapRun D (F.toFun c) (F.toFun d) (loopsOf (l.map F.toFun))) := by
  have cube := F.isCompatible_pairNat_of_pass (a := c) (b := c) (c := d) (d := d)
    fun x hx y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx hy
      subst hx hy
      exact h
  exact (BicatSquare.isCompatible_paste_assoc _ _ _).symm.trans
    ((cube.pasteRight _).trans (BicatSquare.isCompatible_paste_assoc _ _ _))

/-- An exchange of a colour with itself is its passage or the flip of it. -/
theorem isSelfPass_pass {x y : Fin q}
    {p : Forest.Carries (Forest.shift (Forest.act D.mul q x)) (Forest.act D.mul q x)
      (Forest.act D.mul q y)}
    (hp : Forest.IsSelfPass D.mul D.braid D.assoc p) :
    p = Forest.pass D.mul D.assoc D.braid q x y ∨
      p = (Forest.pass D.mul D.assoc D.braid q y x).flip := by
  cases hp with
  | self => exact .inl (by simp [Forest.pass])
  | flip => exact .inr (by simp [Forest.pass])

variable {F}

/-- **Exchanges of different colours are carried to exchanges.** -/
theorem Swaps.exists_carried (hF : F.IsBraidNatural D.unit D.braid D.assoc D.leftUnit)
    (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
      (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
    {l l' : List (Fin q)} {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')}
    (hκ : Swaps D l l' κ) :
    ∃ κ' : pairsRun D (loopsOf (l.map F.toFun)) ≅ pairsRun D (loopsOf (l'.map F.toFun)),
      BicatSquare.IsCompatible
        (F.loopsNat l : BicatSquare
          (pairsRun D (loopsOf l)) (pairsRun D (loopsOf (l.map F.toFun))) _ _)
        (F.loopsNat l') κ κ' ∧
      (PairSwap D (l.map F.toFun) (l'.map F.toFun) κ' ∨
        PairSwap D (l'.map F.toFun) (l.map F.toFun) κ'.symm) := by
  induction hκ with
  | @head c d h l =>
    by_cases e : F.toFun d = F.toFun c
    · obtain ⟨p, hp, hc⟩ := hF.collide d c h.symm e
      rcases isSelfPass_pass hp with rfl | rfl
      · refine ⟨_, F.isCompatible_loopsNat_swap c d l ?_, .inl (.head _ _ _)⟩
        simpa [Forest.pass, h.symm] using hc
      · have hd := Forest.isCompatible_flip hc
        rw [Forest.Carries.flip_flip, ← Forest.passDistinct_symm D.mul d c h.symm] at hd
        have k := (F.isCompatible_loopsNat_swap d c l (by simpa [Forest.pass, h] using hd)).symm
        have hs : (swapRun D d c (loopsOf l)).symm = swapRun D c d (loopsOf l) := by
          have hi : ((ColourMap.pair D d d).pairNat c c).symm =
              (ColourMap.pair D c c).pairNat d d := by
            ext
            have h' := congrArg Iso.hom (hinv c d h)
            exact ((Iso.comp_hom_eq_id _).1 h').symm
          rw [swapRun, swapRun, reorderRun, reorderRun, ← hi]
          exact reverse_exchange _ _ _ _
        rw [hs] at k
        exact ⟨_, k, .inr (PairSwap.head _ _ _)⟩
    · have k := hF.pass d c h.symm e
      refine ⟨_, F.isCompatible_loopsNat_swap c d l ?_, .inl (.head _ _ _)⟩
      simpa [Forest.pass, h.symm, e] using k
  | cons x _ ih =>
    obtain ⟨κ', hc, hx⟩ := ih
    exact ⟨_, hc.pasteLeft _, hx.imp (fun h => h.cons _) (fun h => h.cons _)⟩

end BordismPresentation.Push
