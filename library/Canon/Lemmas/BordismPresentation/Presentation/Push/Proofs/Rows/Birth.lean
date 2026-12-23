/-
Births and deaths of components without handles.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BornSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.BirthSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairInterchange

/-!
# Births and deaths of components

A colour born in front of pairs passes them, as a cup followed by a cap carries every pair to
itself along the born cell, and in front of the added colours its cup and cap scan to the layers
of a component without handles.  So the push of a birth is a new component and its pull is the
removal of one.

## Main results

* `Push.componentState_birth_pushAt`, `Push.componentState_birth_pullAt`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layers tensorHom₂)
open Canon.SymmetricMonoidalComputad (LayerReading)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type u₁} [Bicategory.{w, v} B] {o c c' x₁ : B} {A : o ⟶ c} {U : c ⟶ c'}
  {C : c' ⟶ c} {S : o ⟶ o}

section Scan

variable {fU U₀ : o ⟶ x₁} {fC C₀ : x₁ ⟶ o} {F : x₁ ⟶ c'} (jU : fU ≅ U₀) (jC : fC ≅ C₀)
  {capC : C₀ ≫ A ≅ F ≫ C} {unitC : U₀ ≫ F ≅ A ≫ U} (cpi : S ≅ fU ≫ 𝟙 x₁ ≫ fC)
  (s : A ≫ U ≫ C ≅ (U₀ ≫ C₀) ≫ A)
  (hk : α_ _ _ _ ≪≫ whiskerLeftIso U₀ capC ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso unitC C =
    s.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (Iso.refl (A ≫ U)) C)

variable (capC unitC) in
/-- The scan of a component without handles. -/
abbrev plainScan : A ≫ U ≫ 𝟙 c' ≫ C ≅ S ≫ A :=
  (whiskerRightIso cpi A ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso fU (α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerRightIso jC A ≪≫ capC) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (λ_ F ≪≫ (ρ_ F).symm) C ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
      whiskerRightIso ((whiskerRightIso jU F ≪≫ unitC ≪≫ (ρ_ _).symm) ≪≫ ρ_ _) _ ≪≫
    α_ _ _ _).symm

include hk

/-- A born cell in front of the added colours scans to a new component. -/
theorem plainScan_born {b₁ : 𝟙 o ⟶ U₀ ≫ C₀} {b₂ : 𝟙 c ⟶ U ≫ C} {n : 𝟙 o ⟶ S}
    (hn : A ◁ b₂ ≫ s.hom = (BicatSquare.id A).hom ≫ b₁ ▷ A)
    (hS : n ≫ cpi.hom = b₁ ≫ U₀ ◁ jC.inv ≫ jU.inv ▷ fC ≫ fU ◁ (λ_ fC).inv) :
    A ◁ (b₂ ≫ U ◁ (λ_ C).inv) ≫ (plainScan jU jC capC unitC cpi).hom =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ n ▷ A := by
  have hs := congrArg Iso.hom hk
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom, id_whiskerRight, Category.comp_id] at hs
  rw [Iso.symm_hom, Iso.comp_inv_eq]
  simp only [BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hn ⊢
  symm
  calc _ = 𝟙 _ ⊗≫ (n ≫ cpi.hom) ▷ A ⊗≫ fU ◁ jC.hom ▷ A ⊗≫
        (fU ◁ capC.hom ≫ jU.hom ▷ (F ≫ C)) ⊗≫ unitC.hom ▷ C ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ b₁ ▷ A ⊗≫ U₀ ◁ jC.inv ▷ A ⊗≫ jU.inv ▷ fC ▷ A ⊗≫
        (fU ◁ jC.hom ≫ jU.hom ▷ C₀) ▷ A ⊗≫ U₀ ◁ capC.hom ⊗≫ unitC.hom ▷ C ⊗≫ 𝟙 _ := by
      rw [hS, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ b₁ ▷ A ⊗≫ U₀ ◁ jC.inv ▷ A ⊗≫ (jU.inv ≫ jU.hom) ▷ fC ▷ A ⊗≫
        U₀ ◁ jC.hom ▷ A ⊗≫ U₀ ◁ capC.hom ⊗≫ unitC.hom ▷ C ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ b₁ ▷ A ⊗≫ U₀ ◁ (jC.inv ≫ jC.hom) ▷ A ⊗≫
        ((α_ U₀ C₀ A).hom ≫ U₀ ◁ capC.hom ≫ (α_ U₀ F C).inv ≫ unitC.hom ▷ C) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (((ρ_ A).hom ≫ (λ_ A).inv) ≫ b₁ ▷ A) ⊗≫ s.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, hs]; bicategory
    _ = 𝟙 _ ⊗≫ A ◁ b₂ ⊗≫ (s.hom ≫ s.inv) ⊗≫ 𝟙 _ := by rw [← hn]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A dying cell in front of the added colours scans to the removal of a component. -/
theorem plainScan_dying {b₁ : U₀ ≫ C₀ ⟶ 𝟙 o} {b₂ : U ≫ C ⟶ 𝟙 c} {n : S ⟶ 𝟙 o}
    (hn : A ◁ b₂ ≫ (BicatSquare.id A).hom = s.hom ≫ b₁ ▷ A)
    (hS : cpi.inv ≫ n = fU ◁ (λ_ fC).hom ≫ jU.hom ▷ fC ≫ U₀ ◁ jC.hom ≫ b₁) :
    (plainScan jU jC capC unitC cpi).hom ≫ n ▷ A =
      A ◁ (U ◁ (λ_ C).hom ≫ b₂) ≫ (ρ_ A).hom ≫ (λ_ A).inv := by
  have hs := congrArg Iso.inv hk
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Iso.refl_inv, id_whiskerRight, Category.id_comp, Category.assoc] at hs
  simp only [BicatSquare.id, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv] at hn ⊢
  calc _ = 𝟙 _ ⊗≫ unitC.inv ▷ C ⊗≫ (jU.inv ▷ (F ≫ C) ≫ fU ◁ capC.inv) ⊗≫
        fU ◁ jC.inv ▷ A ⊗≫ (cpi.inv ≫ n) ▷ A ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ unitC.inv ▷ C ⊗≫ U₀ ◁ capC.inv ⊗≫ (jU.inv ▷ C₀ ≫ fU ◁ jC.inv) ▷ A ⊗≫
        jU.hom ▷ fC ▷ A ⊗≫ U₀ ◁ jC.hom ▷ A ⊗≫ b₁ ▷ A ⊗≫ 𝟙 _ := by
      rw [hS, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ unitC.inv ▷ C ⊗≫ U₀ ◁ capC.inv ⊗≫ U₀ ◁ jC.inv ▷ A ⊗≫
        (jU.inv ≫ jU.hom) ▷ fC ▷ A ⊗≫ U₀ ◁ jC.hom ▷ A ⊗≫ b₁ ▷ A ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (unitC.inv ▷ C ≫ (α_ U₀ F C).hom ≫ U₀ ◁ capC.inv ≫ (α_ U₀ C₀ A).inv) ⊗≫
        U₀ ◁ (jC.inv ≫ jC.hom) ▷ A ⊗≫ b₁ ▷ A ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (s.hom ≫ b₁ ▷ A) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id, hs]; bicategory
    _ = _ := by rw [← hn]; bicategory

end Scan

section Tails

variable {P : c ⟶ c} {P' : c' ⟶ c'} (Dr : c ⟶ o) (pn : U ≫ P' ≅ P ≫ U) (cp : C ≫ P ≅ P' ≫ C)
  (cs : A ≫ U ≫ 𝟙 c' ≫ C ≅ S ≫ A)

/-- A component without handles in front of pairs and dropped colours. -/
abbrev plainState : (A ≫ U) ≫ P' ≫ C ≫ Dr ≅ S ≫ A ≫ P ≫ Dr :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _
      (whiskerLeftIso _ (whiskerRightIso (λ_ P').symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso cp.symm _ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso cs _ ≪≫
    α_ _ _ _

variable {Dr pn cp cs}

/-- A born cell which passes pairs is a new component in front of them. -/
theorem plainState_born {b : 𝟙 c ⟶ U ≫ C} {n : 𝟙 o ⟶ S} {d : Dr ⟶ U ≫ C ≫ Dr}
    (hd : d = (λ_ Dr).inv ≫ b ▷ Dr ≫ (α_ _ _ _).hom)
    (hb : BicatSquare.IsNatural (BicatSquare.idSides P) (BicatSquare.comp pn cp) b b)
    (ha : A ◁ (b ≫ U ◁ (λ_ C).inv) ≫ cs.hom = (ρ_ A).hom ≫ (λ_ A).inv ≫ n ▷ A) :
    (A ◁ (P ◁ d ≫ (α_ _ _ _).inv ≫ pn.inv ▷ (C ≫ Dr) ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
          (Iso.refl (A ≫ U)).hom ▷ (P' ≫ C ≫ Dr)) ≫ (plainState Dr cp cs).hom =
      (λ_ _).inv ≫ n ▷ (A ≫ P ≫ Dr) := by
  subst hd
  have hb' : P ◁ b ≫ (BicatSquare.comp pn cp).inv = (BicatSquare.idSides P).inv ≫ b ▷ P := by
    simp only [BicatSquare.IsNatural] at hb
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hb.symm
  simp only [BicatSquare.comp, BicatSquare.idSides, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc] at hb' ⊢
  calc _ = 𝟙 _ ⊗≫ A ◁ (P ◁ b ≫ (α_ P U C).inv ≫ pn.inv ▷ C ≫ (α_ U P' C).hom ≫
        U ◁ cp.inv ≫ (α_ U C P).inv) ▷ Dr ⊗≫ cs.hom ▷ (P ≫ Dr) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (A ◁ (b ≫ U ◁ (λ_ C).inv) ≫ cs.hom) ▷ (P ≫ Dr) ⊗≫ 𝟙 _ := by
      rw [hb']; bicategory
    _ = _ := by rw [ha]; bicategory

/-- A dying cell which passes pairs is the removal of a component in front of them. -/
theorem plainState_dying {b : U ≫ C ⟶ 𝟙 c} {n : S ⟶ 𝟙 o} {d : U ≫ C ≫ Dr ⟶ Dr}
    (hd : d = (α_ _ _ _).inv ≫ b ▷ Dr ≫ (λ_ Dr).hom)
    (hb : BicatSquare.IsNatural (BicatSquare.comp pn cp) (BicatSquare.idSides P) b b)
    (ha : cs.hom ≫ n ▷ A = A ◁ (U ◁ (λ_ C).hom ≫ b) ≫ (ρ_ A).hom ≫ (λ_ A).inv) :
    (Iso.refl (A ≫ U)).inv ▷ (P' ≫ C ≫ Dr) ≫ (α_ _ _ _).hom ≫
        A ◁ ((α_ _ _ _).inv ≫ pn.hom ▷ (C ≫ Dr) ≫ (α_ _ _ _).hom ≫ P ◁ d) =
      (plainState Dr cp cs).hom ≫ n ▷ (A ≫ P ≫ Dr) ≫ (λ_ _).hom := by
  subst hd
  simp only [BicatSquare.IsNatural, BicatSquare.comp, BicatSquare.idSides, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hb ⊢
  symm
  calc _ = 𝟙 _ ⊗≫ A ◁ U ◁ cp.inv ▷ Dr ⊗≫ (cs.hom ≫ n ▷ A) ▷ (P ≫ Dr) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ cp.inv ▷ Dr ⊗≫
        A ◁ (b ▷ P ≫ (λ_ P).hom ≫ (ρ_ P).inv) ▷ Dr ⊗≫ 𝟙 _ := by rw [ha]; bicategory
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ (cp.inv ≫ cp.hom) ▷ Dr ⊗≫ A ◁ pn.hom ▷ C ▷ Dr ⊗≫
        A ◁ P ◁ b ▷ Dr ⊗≫ 𝟙 _ := by rw [hb]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Tails

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

section Pairs

/-- A cell along which actions are carried to themselves passes their pair. -/
theorem pairCarried {q r : ℕ} {F : Forest.slots D.obj q ⟶ Forest.slots D.obj r}
    {G : Forest.slots D.obj r ⟶ Forest.slots D.obj q} {a b : Fin q} {a' b' : Fin r}
    (ea : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul r a') F)
    (eb : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul r b') F)
    (ga : Forest.Carries (Forest.act D.mul r a') (Forest.act D.mul q a) G)
    (gb : Forest.Carries (Forest.act D.mul r b') (Forest.act D.mul q b) G) :
    (∀ x : 𝟙 _ ⟶ F ≫ G,
      BicatSquare.IsNatural (Forest.Carries.id _) (ea.comp ga) (tensorHom₂ (𝟙 (𝟙 D.obj)) x) x →
      BicatSquare.IsNatural (Forest.Carries.id _) (eb.comp gb) (tensorHom₂ (𝟙 (𝟙 D.obj)) x) x →
      BicatSquare.IsNatural (BicatSquare.idSides (Forest.pairAct D.mul (D.unit ≫ D.comul) a b))
        (BicatSquare.comp (pairPass D ea eb) (pairPass D ga gb)) x x) ∧
    (∀ x : F ≫ G ⟶ 𝟙 _,
      BicatSquare.IsNatural (ea.comp ga) (Forest.Carries.id _) (tensorHom₂ (𝟙 (𝟙 D.obj)) x) x →
      BicatSquare.IsNatural (eb.comp gb) (Forest.Carries.id _) (tensorHom₂ (𝟙 (𝟙 D.obj)) x) x →
      BicatSquare.IsNatural (BicatSquare.comp (pairPass D ea eb) (pairPass D ga gb))
        (BicatSquare.idSides (Forest.pairAct D.mul (D.unit ≫ D.comul) a b)) x x) := by
  rw [← pairPass_comp, pairPass_eq, ← pairSquare_id]
  exact ⟨fun x ha hb => (Canon.SymmetricMonoidalBicategoryData.coevHeadNat_natural _ _).paste
      (((BicatSquare.isNatural_id (𝟙 (𝟙 D.obj))).tensor hb).paste ha),
    fun x ha hb => (Canon.SymmetricMonoidalBicategoryData.coevHeadNat_natural _ _).paste
      (((BicatSquare.isNatural_id (𝟙 (𝟙 D.obj))).tensor hb).paste ha)⟩

variable {B : Type u₁} [Bicategory.{w, v} B]

/-- Cells passing two 1-cells one after the other pass their composite. -/
theorem pairStep {a a' b b' c c' : B} {u : a ⟶ b} {u' : b ⟶ c} {v : a' ⟶ b'} {v' : b' ⟶ c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {k : c ⟶ c'} {f' : a' ⟶ a} {g' : b' ⟶ b} {k' : c' ⟶ c}
    (s : BicatSquare u v f g) (t : BicatSquare u' v' g k) (s' : BicatSquare v u f' g')
    (t' : BicatSquare v' u' g' k') :
    (∀ {x : 𝟙 a ⟶ f ≫ f'} {y : 𝟙 b ⟶ g ≫ g'} {z : 𝟙 c ⟶ k ≫ k'},
      BicatSquare.IsNatural (BicatSquare.idSides u) (BicatSquare.comp s s') x y →
      BicatSquare.IsNatural (BicatSquare.idSides u') (BicatSquare.comp t t') y z →
      BicatSquare.IsNatural (BicatSquare.idSides (u ≫ u'))
        (BicatSquare.comp (BicatSquare.paste s t) (BicatSquare.paste s' t')) x z) ∧
    (∀ {x : f ≫ f' ⟶ 𝟙 a} {y : g ≫ g' ⟶ 𝟙 b} {z : k ≫ k' ⟶ 𝟙 c},
      BicatSquare.IsNatural (BicatSquare.comp s s') (BicatSquare.idSides u) x y →
      BicatSquare.IsNatural (BicatSquare.comp t t') (BicatSquare.idSides u') y z →
      BicatSquare.IsNatural (BicatSquare.comp (BicatSquare.paste s t) (BicatSquare.paste s' t'))
        (BicatSquare.idSides (u ≫ u')) x z) := by
  rw [← BicatSquare.comp_paste, ← BicatSquare.paste_idSides]
  exact ⟨fun h h' => h.paste h', fun h h' => h.paste h'⟩

/-- Any cell passes no pairs. -/
theorem pairNone {c c' : B} {U : c ⟶ c'} {C : c' ⟶ c} :
    (∀ x : 𝟙 c ⟶ U ≫ C, BicatSquare.IsNatural (BicatSquare.idSides (𝟙 c))
      (BicatSquare.comp (ρ_ U ≪≫ (λ_ U).symm) (ρ_ C ≪≫ (λ_ C).symm)) x x) ∧
    (∀ x : U ≫ C ⟶ 𝟙 c, BicatSquare.IsNatural
      (BicatSquare.comp (ρ_ U ≪≫ (λ_ U).symm) (ρ_ C ≪≫ (λ_ C).symm))
      (BicatSquare.idSides (𝟙 c)) x x) := by
  constructor <;> intro x <;> simp only [BicatSquare.IsNatural] <;>
    dsimp [whiskerLeftIso, whiskerRightIso] <;> bicategory

/-- A born colour passes pairs. -/
theorem pairsBorn {q : ℕ} : ∀ ps : List (Fin q × Fin q),
    BicatSquare.IsNatural (BicatSquare.idSides (pairsRun D ps))
      (BicatSquare.comp (ColourMap.pairsNat (Forest.ColourMap.add D.mul D.unit q) ps)
        (capPairs D ps))
      (Forest.bornCell D.nu (Forest.slots D.obj q))
      (Forest.bornCell D.nu (Forest.slots D.obj q))
  | [] => pairNone.1 _
  | p :: ps => (pairStep _ _ _ _).1
      ((pairCarried D (a' := p.1.succ) (b' := p.2.succ)
          (Forest.cupCarries D.unit (Forest.act D.mul q p.1))
          (Forest.cupCarries D.unit (Forest.act D.mul q p.2))
          (Forest.capCarries D.counit (Forest.act D.mul q p.1))
          (Forest.capCarries D.counit (Forest.act D.mul q p.2))).1 _
        (Forest.bornCell_carries _ D.nu) (Forest.bornCell_carries _ D.nu))
      (pairsBorn ps)

/-- A dying colour passes pairs. -/
theorem pairsDying {q : ℕ} : ∀ ps : List (Fin q × Fin q),
    BicatSquare.IsNatural
      (BicatSquare.comp (ColourMap.pairsNat (Forest.ColourMap.add D.mul D.unit q) ps)
        (capPairs D ps))
      (BicatSquare.idSides (pairsRun D ps))
      (Forest.dyingCell D.nuDagger (Forest.slots D.obj q))
      (Forest.dyingCell D.nuDagger (Forest.slots D.obj q))
  | [] => pairNone.2 _
  | p :: ps => (pairStep _ _ _ _).2
      ((pairCarried D (a' := p.1.succ) (b' := p.2.succ)
          (Forest.cupCarries D.unit (Forest.act D.mul q p.1))
          (Forest.cupCarries D.unit (Forest.act D.mul q p.2))
          (Forest.capCarries D.counit (Forest.act D.mul q p.1))
          (Forest.capCarries D.counit (Forest.act D.mul q p.2))).2 _
        (Forest.dyingCell_carries _ D.nuDagger) (Forest.dyingCell_carries _ D.nuDagger))
      (pairsDying ps)

end Pairs

variable {D} (h : D.RigidityLaw)

/-- Between closed sentences of one value the path isomorphism is that of the layered sentence. -/
theorem closedPathIso_zero :
    (closedPathIso.{w, v, u₁, u} h (closedComponentSentence 0)).hom =
      ((ribbonReading D h).closedCell (toLayered (closedComponentSentence 0))).hom := by
  have hr : ∀ {X Y Z W : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (i : X ≅ Y) (hY : Y = Z) (b : Z ≅ W) (hX : X = Z), i.hom = eqToHom (hX.trans hY.symm) →
      (i ≪≫ eqToIso hY ≪≫ b).hom = eqToHom hX ≫ b.hom := by
    intro X Y Z W i hY b hX hi
    subst hY hX
    simp [hi]
  refine (hr _ _ _ rfl ?_).trans (Category.id_comp _)
  have hz : ∀ {a b c d : N.carrier} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d),
      (whiskerRightIso (Iso.refl f) (g ≫ k) ≪≫ whiskerLeftIso f
        (whiskerRightIso (Iso.refl g) k ≪≫ whiskerLeftIso g (Iso.refl k))).hom = 𝟙 _ := by
    intro a b c d f g k
    simp
  exact hz _ _ _

/-- A new component and a removed one, along their paths. -/
theorem componentPathIso_zero :
    (D.nu ≫ D.unit ◁ (λ_ D.counit).inv) ≫ (componentPathIso.{w, v, u₁, u} D h 0).hom =
        nuHead D [] ≫ layerValue D (.cup ([] : List PUnit.{u + 1})) ◁
          ((ρ_ (layerValue D (.cap ([] : List PUnit.{u + 1})))).hom ≫ (λ_ _).inv) ∧
      (componentPathIso.{w, v, u₁, u} D h 0).inv ≫ D.unit ◁ (λ_ D.counit).hom ≫ D.nuDagger =
        layerValue D (.cup ([] : List PUnit.{u + 1})) ◁
          ((λ_ (layerValue D (.cap ([] : List PUnit.{u + 1})))).hom ≫ (ρ_ _).inv) ≫
            nuDaggerHead D [] := by
  let cup : Canon.SymmetricMonoidalComputad.Sentence GeneratorHom.{u} .unit circle := .of .cup
  let cap : Canon.SymmetricMonoidalComputad.Sentence GeneratorHom.{u} circle .unit := .of .cap
  have hl : (ribbonReading D h).Matches (f := .comp cup (.comp (.id circle) cap))
      (g := .comp cup cap) (whiskerLeftIso D.unit (λ_ D.counit)).hom [] (Iso.refl _).hom := by
    have k := (LayerReading.Matches.refl (R := ribbonReading D h) cup []).hcomp
      (LayerReading.matches_idComp (R := ribbonReading D h) cap [])
    simpa using k
  have h₁ := ((matches_nuHead h ([] : List PUnit.{u + 1})).trans hl.inv).closedCell
  have h₂ := (hl.trans (matches_nuDaggerHead h ([] : List PUnit.{u + 1}))).closedCell
  rw [LayerReading.closedCell_id] at h₁ h₂
  have key : ∀ {a b c : N.carrier} (f : a ⟶ b) (g : b ⟶ c) {S : a ⟶ c} (x : S ≅ f ≫ g ≫ 𝟙 c),
      x ≪≫ (whiskerLeftIso f (λ_ _).symm ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso (ρ_ f) _ ≪≫
          whiskerLeftIso f ((λ_ _).symm ≪≫ whiskerLeftIso (𝟙 b) (ρ_ g)) =
        x ≪≫ whiskerLeftIso f (ρ_ g ≪≫ (λ_ g).symm) := by
    intros
    refine congrArg _ (Iso.ext ?_)
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  let x := eqToIso (MappingClass.sentence_closedComponent.{w, v, u₁, u} D 0).symm ≪≫
    closedPathIso.{w, v, u₁, u} h (closedComponentSentence 0)
  have hx : x.hom = ((ribbonReading D h).closedCell
      (toLayered (closedComponentSentence.{u} 0))).hom :=
    (congrArg (_ ≫ ·) (closedPathIso_zero h)).trans (Category.id_comp _)
  have he : componentPathIso.{w, v, u₁, u} D h 0 = x ≪≫ whiskerLeftIso _ (ρ_ _ ≪≫ (λ_ _).symm) :=
    key _ _ x
  rw [he]
  constructor
  · calc _ = ((D.nu ≫ (whiskerLeftIso D.unit (λ_ D.counit)).inv) ≫
          x.hom) ≫ _ := (Category.assoc _ _ _).symm
      _ = _ := by
        rw [hx]
        exact congrArg (· ≫ _) (h₁.trans ((Category.id_comp _).trans (Category.comp_id _)))
  · calc _ = (whiskerLeftIso _ (ρ_ _ ≪≫ (λ_ _).symm)).inv ≫
          (x.inv ≫ (whiskerLeftIso D.unit (λ_ D.counit)).hom ≫ D.nuDagger) :=
          Category.assoc _ _ _
      _ = _ := by
        refine congrArg₂ (· ≫ ·) rfl ((Iso.inv_comp_eq x).2 ?_)
        rw [hx]
        exact (Category.comp_id _).symm.trans (h₂.trans (congrArg (_ ≫ ·) (Category.id_comp _)))

variable (hu : Forest.UnitsAgree D.leftUnit D.rightUnit) (t : State.{u} [])
include hu

/-- **The push of a birth is a new component.** -/
theorem componentState_birth_pushAt :
    (TailMove.birth D t.count t.pairs).pushAt.{w, v, u₁, u} rfl rfl ≫
        (componentState D h 0 t).hom =
      (λ_ _).inv ≫ D.nu ▷ t.value D ≫ (D.unit ◁ (λ_ D.counit).inv) ▷ t.value D := by
  obtain ⟨q, ⟨⟩, ps⟩ := t
  let cs : NestColouring q ([] : List PUnit.{u + 1}) := PUnit.unit
  have hk := Forest.cupCap_openForest (e := D.counit) D.leftUnit D.rightUnit hu cs
  have hn := Forest.bornCell_natural D.nu (Forest.openForest D.mul D.unit q cs)
  simp only [TailMove.pushAt, TailMove.homAt_rfl]
  rw [← comp_whiskerRight]
  refine plainState_born (birth_hom D q) (pairsBorn D ps)
    (plainScan_born (cupLayerIso D ([] : List PUnit.{u + 1})) (capLayerIso D _)
      (componentPathIso.{w, v, u₁, u} D h 0) _ hk hn ?_)
  refine (componentPathIso_zero h).1.trans ?_
  rw [nuHead_eq]
  simp only [twoLayers, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    (((whiskerLeft_comp _ _ _).symm).trans (congrArg (_ ◁ ·) (Iso.inv_hom_id_assoc _ _)))))

/-- **The pull of a birth is the removal of a component.** -/
theorem componentState_birth_pullAt :
    (TailMove.birth D t.count t.pairs).pullAt.{w, v, u₁, u} rfl rfl =
      (componentState D h 0 t).hom ≫ (D.unit ◁ (λ_ D.counit).hom) ▷ t.value D ≫
        D.nuDagger ▷ t.value D ≫ (λ_ _).hom := by
  obtain ⟨q, ⟨⟩, ps⟩ := t
  let cs : NestColouring q ([] : List PUnit.{u + 1}) := PUnit.unit
  have hk := Forest.cupCap_openForest (e := D.counit) D.leftUnit D.rightUnit hu cs
  have hn := Forest.dyingCell_natural D.nuDagger (Forest.openForest D.mul D.unit q cs)
  simp only [TailMove.pullAt, TailMove.invAt_rfl]
  refine (plainState_dying (n := D.unit ◁ (λ_ D.counit).hom ≫ D.nuDagger) (birth_inv D q)
    (pairsDying D ps) (plainScan_dying (cupLayerIso D ([] : List PUnit.{u + 1})) (capLayerIso D _)
      (componentPathIso.{w, v, u₁, u} D h 0) _ hk hn ?_)).trans
    (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans (Category.assoc _ _ _)))
  refine (componentPathIso_zero h).2.trans ?_
  rw [nuDaggerHead_eq]
  simp only [twoLayers, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((whiskerLeft_comp _ _ _).symm.trans (congrArg (_ ◁ ·)
      ((Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id _)).trans
        (Category.comp_id _))))))

end BordismPresentation.Push
