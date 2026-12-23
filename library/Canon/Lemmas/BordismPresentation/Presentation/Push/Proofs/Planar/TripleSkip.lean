/-
The first of three inputs exchanged with the second, at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TripleProduct
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.OneVariable
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Zigzags.Second

/-!
# The first two of three inputs exchanged

The exchange at the head absorbed by the pants is the braiding of the multiplication beside the
other letters, so an exchange carries a cell on three inputs to that cell with the first input
carried past the second.

## Main definitions

* `Push.skipHom`: a cell on three inputs with the first carried past the second.

## Main results

* `Push.Move.comp_absorb`: a move absorbed by the second of two moves is absorbed by both.
* `Push.pull_exchange_tripleHom`: an exchange at three inputs.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {X Y Y' Y'' : B} {f : Y ⟶ X} {f' : Y' ⟶ X}
  {f'' : Y'' ⟶ X}

/-- A move absorbed by the second of two moves is absorbed by their composite. -/
theorem Move.comp_absorb (μ : Move f f') (ν : Move f' f'') (σ : Move f'' f'')
    (θ : σ.map ≫ ν.map ≅ ν.map) (h : (ν.comp σ).iso = whiskerRightIso θ f' ≪≫ ν.iso) :
    ((μ.comp ν).comp σ).iso =
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso θ μ.map) f ≪≫ (μ.comp ν).iso := by
  have h' := congrArg Iso.hom h
  simp only [Move.comp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h'
  refine Iso.ext ?_
  simp only [Move.comp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (σ.map ≫ ν.map) ◁ μ.iso.hom ⊗≫
        ((α_ _ _ _).hom ≫ σ.map ◁ ν.iso.hom ≫ σ.iso.hom) := by bicategory
    _ = 𝟙 _ ⊗≫ ((σ.map ≫ ν.map) ◁ μ.iso.hom ≫ θ.hom ▷ f') ⊗≫ ν.iso.hom := by
      rw [h']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The chase behind `pantsBraid_tripleIso`. -/
theorem skipChase {T₁ T₂ T₃ S₁ S₂ R : B} {α : T₁ ⟶ T₂} {α' : T₂ ⟶ T₁} (U : 𝟙 T₁ ≅ α ≫ α')
    {b₁ : T₁ ⟶ T₁} {m₁ e₁ : T₁ ⟶ S₁} {α₂ : S₁ ⟶ S₂} {m₂ : S₂ ⟶ R} {α₃ : T₁ ⟶ T₃} {M₃ : T₃ ⟶ S₂}
    {b₃ : T₃ ⟶ T₃} {P₃ : T₃ ⟶ R} (β₁ : m₁ ≅ e₁) (C₁ : b₁ ≫ m₁ ≅ e₁)
    (Nm : m₁ ≫ α₂ ≅ α₃ ≫ M₃) (Nb : b₁ ≫ α₃ ≅ α₃ ≫ b₃) (C₂ : M₃ ≫ m₂ ≅ P₃)
    (g : M₃ ⟶ b₃ ≫ M₃) (k : P₃ ⟶ b₃ ≫ P₃)
    (hN : (β₁.hom ≫ C₁.inv) ▷ α₂ ≫ (α_ _ _ _).hom ≫ b₁ ◁ Nm.hom =
      Nm.hom ≫ α₃ ◁ g ≫ (α_ _ _ _).inv ≫ Nb.inv ▷ M₃ ≫ (α_ _ _ _).hom)
    (hT : g ▷ m₂ ≫ (α_ _ _ _).hom ≫ b₃ ◁ C₂.hom = C₂.hom ≫ k) :
    (whiskerLeftIso α' (β₁ ≪≫ C₁.symm ≪≫ whiskerLeftIso b₁ ((λ_ m₁).symm ≪≫
          whiskerRightIso U m₁)) ≪⊗≫ Iso.refl ((α' ≫ b₁ ≫ α) ≫ α' ≫ m₁)).hom ▷ (α₂ ≫ m₂) ≫
        (α_ _ _ _).hom ≫ (α' ≫ b₁ ≫ α) ◁
          (Iso.refl ((α' ≫ m₁) ≫ α₂ ≫ m₂) ≪⊗≫ whiskerLeftIso α' (whiskerRightIso Nm m₂) ≪⊗≫
            whiskerLeftIso (α' ≫ α₃) C₂).hom =
      (Iso.refl ((α' ≫ m₁) ≫ α₂ ≫ m₂) ≪⊗≫ whiskerLeftIso α' (whiskerRightIso Nm m₂) ≪⊗≫
          whiskerLeftIso (α' ≫ α₃) C₂).hom ≫
        (α' ≫ α₃) ◁ k ≫ (α_ _ _ _).inv ≫
        (Iso.refl ((α' ≫ α₃) ≫ b₃) ≪⊗≫ whiskerLeftIso α' Nb.symm ≪⊗≫
          whiskerLeftIso (α' ≫ b₁) (whiskerRightIso U α₃) ≪⊗≫
            Iso.refl ((α' ≫ b₁ ≫ α) ≫ α' ≫ α₃)).hom ▷ P₃ ≫ (α_ _ _ _).hom := by
  dsimp [bicategoricalIsoComp, whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ α' ◁ ((β₁.hom ≫ C₁.inv) ▷ α₂) ▷ m₂ ⊗≫
        (α' ≫ b₁) ◁ (U.hom ▷ (m₁ ≫ α₂ ≫ m₂) ≫
          (α ≫ α') ◁ ((α_ _ _ _).inv ≫ Nm.hom ▷ m₂ ≫ (α_ _ _ _).hom)) ⊗≫
        (α' ≫ b₁ ≫ α ≫ α' ≫ α₃) ◁ C₂.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ α' ◁ (((β₁.hom ≫ C₁.inv) ▷ α₂ ≫ (α_ _ _ _).hom ≫ b₁ ◁ Nm.hom) ▷ m₂) ⊗≫
        (α' ≫ b₁) ◁ (U.hom ▷ (α₃ ≫ M₃ ≫ m₂) ≫ (α ≫ α') ◁ α₃ ◁ C₂.hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ α' ◁ ((Nm.hom ≫ α₃ ◁ g ≫ (α_ _ _ _).inv ≫ Nb.inv ▷ M₃ ≫ (α_ _ _ _).hom) ▷ m₂) ⊗≫
        (α' ≫ b₁) ◁ (𝟙 _ ◁ (α₃ ◁ C₂.hom) ≫ U.hom ▷ (α₃ ≫ P₃)) ⊗≫ 𝟙 _ := by
        rw [hN, ← whisker_exchange]
    _ = 𝟙 _ ⊗≫ α' ◁ Nm.hom ▷ m₂ ⊗≫ (α' ≫ α₃) ◁ g ▷ m₂ ⊗≫
        α' ◁ (Nb.inv ▷ (M₃ ≫ m₂) ≫ (b₁ ≫ α₃) ◁ C₂.hom) ⊗≫
        (α' ≫ b₁) ◁ U.hom ▷ (α₃ ≫ P₃) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ α' ◁ Nm.hom ▷ m₂ ⊗≫
        (α' ≫ α₃) ◁ (g ▷ m₂ ≫ (α_ _ _ _).hom ≫ b₃ ◁ C₂.hom) ⊗≫
        α' ◁ Nb.inv ▷ P₃ ⊗≫ (α' ≫ b₁) ◁ U.hom ▷ (α₃ ≫ P₃) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hT]; bicategory

/-- The chase behind `pull_exchange_tripleHom`. -/
theorem passChase {T₁ T₃ R : B} {sp : T₁ ⟶ T₃} {sw : T₁ ⟶ T₁} {b₃ : T₃ ⟶ T₃} {P₃ : T₃ ⟶ R}
    (S : sp ≫ b₃ ≅ sw ≫ sp) (k : P₃ ⟶ b₃ ≫ P₃) (z z' : P₃ ⟶ P₃)
    (h : k ≫ b₃ ◁ z = z' ≫ k) :
    sp ◁ k ≫ (α_ _ _ _).inv ≫ S.hom ▷ P₃ ≫ (α_ _ _ _).hom ≫ sw ◁ sp ◁ z =
      sp ◁ z' ≫ sp ◁ k ≫ (α_ _ _ _).inv ≫ S.hom ▷ P₃ ≫ (α_ _ _ _).hom := by
  calc _ = sp ◁ k ⊗≫ (S.hom ▷ P₃ ≫ (sw ≫ sp) ◁ z) ⊗≫ 𝟙 _ := by bicategory
    _ = sp ◁ (k ≫ b₃ ◁ z) ⊗≫ S.hom ▷ P₃ ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = sp ◁ (z' ≫ k) ⊗≫ S.hom ▷ P₃ ⊗≫ 𝟙 _ := by rw [h]
    _ = _ := by bicategory

end Plain

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}
  {m : tensorObj a a ⟶ a}

/-- The inverse associator in the first variable respects composites. -/
theorem associatorInvNatFirst_comp {b b' b'' : M} (k : b ⟶ b') (l : b' ⟶ b'') (c d : M) :
    BicatSquare.IsNatural (u := (associator b c d).inv) (v := (associator b'' c d).inv)
      (BicatSquare.comp (u := (associator b c d).inv) (v := (associator b' c d).inv)
        (w := (associator b'' c d).inv) (associatorInvNatFirst k c d)
        (associatorInvNatFirst l c d))
      (associatorInvNatFirst (k ≫ l) c d)
      (compTensorRight k l (tensorObj c d)).hom
      ((compTensorRight (tensorHom k (𝟙 c)) (tensorHom l (𝟙 c)) d).hom ≫
        tensorHom₂ (compTensorRight k l c).hom (𝟙 _)) := by
  simp only [associatorInvNatFirst_eq_mate]
  rw [← BicatSquare.mate_comp]
  exact BicatSquare.mate_natural _ _ _ _ (associatorNatFirst_comp k l c d)

variable (β : m ≅ braiding a a ≫ m)

/-- The braiding of the product on the first two of three inputs. -/
def innerIso : tensorHom m (𝟙 a) ≫ m ≅
    tensorHom (braiding a a) (𝟙 a) ≫ tensorHom m (𝟙 a) ≫ m :=
  whiskerRightIso (tensorIso β (Iso.refl _) ≪≫ (compTensorRight (braiding a a) m a).symm) m ≪≫
    α_ _ _ _

/-- A cell on three inputs with the first carried past the second. -/
def skipHom : Aut (tensorHom m (𝟙 a) ≫ m) →* Aut (tensorHom m (𝟙 a) ≫ m) :=
  (carryHom (innerIso β).symm).comp (beforeHom (tensorHom (braiding a a) (𝟙 a)) _)

/-- The exchange at three inputs, on the three inputs. -/
def spreadExchange (Y : M) :
    ((associator a a (tensorObj a Y)).inv ≫ (associator (tensorObj a a) a Y).inv) ≫
        tensorHom (tensorHom (braiding a a) (𝟙 a)) (𝟙 Y) ≅
      swapHead a a (tensorObj a Y) ≫
        (associator a a (tensorObj a Y)).inv ≫ (associator (tensorObj a a) a Y).inv :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (associator a a (tensorObj a Y)).inv
      (associatorInvNatFirst (braiding a a) a Y).symm ≪⊗≫
    whiskerLeftIso ((associator a a (tensorObj a Y)).inv ≫
        tensorHom (braiding a a) (𝟙 (tensorObj a Y)))
      (whiskerRightIso (associator a a (tensorObj a Y)).unit
        (associator (tensorObj a a) a Y).inv) ≪⊗≫
    Iso.refl _

/-- The pants absorbing an exchange, on three inputs. -/
theorem pantsBraid_tripleIso (Y : M) :
    (Forest.pantsBraid m β (tensorObj a Y)).hom ▷ Forest.pantsHead m Y ≫ (α_ _ _ _).hom ≫
        swapHead a a (tensorObj a Y) ◁ (tripleIso m Y).hom =
      (tripleIso m Y).hom ≫ ((associator a a (tensorObj a Y)).inv ≫
          (associator (tensorObj a a) a Y).inv) ◁
        (tensorHom₂ (innerIso β).hom (𝟙 (𝟙 Y)) ≫
          (compTensorRight (tensorHom (braiding a a) (𝟙 a)) (tensorHom m (𝟙 a) ≫ m) Y).inv) ≫
        (α_ _ _ _).inv ≫
          (spreadExchange Y).hom ▷ tensorHom (tensorHom m (𝟙 a) ≫ m) (𝟙 Y) ≫ (α_ _ _ _).hom := by
  let b := braiding a a
  let β₁ := tensorHom₂ β.hom (𝟙 (𝟙 (tensorObj a Y)))
  let γ := tensorHom₂ β.hom (𝟙 (𝟙 a)) ≫ (compTensorRight b m a).inv
  let Nm := associatorInvNatFirst m a Y
  let Nb := associatorInvNatFirst b a Y
  let Nbm := associatorInvNatFirst (b ≫ m) a Y
  have hn : β₁ ▷ (associator a a Y).inv ≫ Nbm.hom =
      Nm.hom ≫ (associator (tensorObj a a) a Y).inv ◁
        tensorHom₂ (tensorHom₂ β.hom (𝟙 (𝟙 a))) (𝟙 (𝟙 Y)) :=
    associatorInvNatFirst_natural β.hom a Y
  have hcomp := associatorInvNatFirst_comp b m a Y
  have hN : (β₁ ≫ (compTensorRight b m (tensorObj a Y)).inv) ▷ (associator a a Y).inv ≫
        (α_ _ _ _).hom ≫ tensorHom b (𝟙 (tensorObj a Y)) ◁ Nm.hom =
      Nm.hom ≫ (associator (tensorObj a a) a Y).inv ◁
          (tensorHom₂ γ (𝟙 (𝟙 Y)) ≫
            (compTensorRight (tensorHom b (𝟙 a)) (tensorHom m (𝟙 a)) Y).inv) ≫
        (α_ _ _ _).inv ≫ Nb.inv ▷ tensorHom (tensorHom m (𝟙 a)) (𝟙 Y) ≫ (α_ _ _ _).hom := by
    generalize compTensorRight b m (tensorObj a Y) = C₁ at hcomp ⊢
    generalize compTensorRight (tensorHom b (𝟙 a)) (tensorHom m (𝟙 a)) Y = C₂ at hcomp ⊢
    have hγ : tensorHom₂ (tensorHom₂ β.hom (𝟙 (𝟙 a))) (𝟙 (𝟙 Y)) =
        tensorHom₂ γ (𝟙 (𝟙 Y)) ≫ tensorHom₂ (compTensorRight b m a).hom (𝟙 (𝟙 Y)) := by
      rw [← HomFunctor.tensorHom₂_comp]
      simp only [γ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hγ] at hn
    have hD : tensorHom₂ (compTensorRight b m a).hom (𝟙 (𝟙 Y)) =
      (tensorIso (compTensorRight b m a) (Iso.refl (𝟙 Y))).hom := rfl
    rw [hD] at hcomp hn
    generalize tensorIso (compTensorRight b m a) (Iso.refl (𝟙 Y)) = D at hcomp hn
    generalize tensorHom₂ γ (𝟙 (𝟙 Y)) = G at hn ⊢
    change C₁.hom ▷ (associator a a Y).inv ≫ Nbm.hom =
      ((α_ _ _ _).hom ≫ tensorHom b (𝟙 (tensorObj a Y)) ◁ Nm.hom ≫ (α_ _ _ _).inv ≫
        Nb.hom ▷ tensorHom (tensorHom m (𝟙 a)) (𝟙 Y) ≫ (α_ _ _ _).hom) ≫
          (associator (tensorObj a a) a Y).inv ◁ (C₂.hom ≫ D.hom) at hcomp
    rw [← cancel_mono ((α_ _ _ _).inv ≫ Nb.hom ▷ tensorHom (tensorHom m (𝟙 a)) (𝟙 Y) ≫
      (α_ _ _ _).hom ≫ (associator (tensorObj a a) a Y).inv ◁ (C₂.hom ≫ D.hom))]
    calc _ = (β₁ ≫ C₁.inv) ▷ (associator a a Y).inv ≫
          C₁.hom ▷ (associator a a Y).inv ≫ Nbm.hom := by rw [hcomp]; simp
      _ = Nm.hom ≫ (associator (tensorObj a a) a Y).inv ◁ (G ≫ D.hom) := by
        rw [← hn, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
      _ = _ := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
          Iso.inv_hom_id_assoc]
        simp
  have hT : tensorHom₂ γ (𝟙 (𝟙 Y)) ▷ tensorHom m (𝟙 Y) ≫
        (compTensorRight (tensorHom b (𝟙 a)) (tensorHom m (𝟙 a)) Y).inv ▷ tensorHom m (𝟙 Y) ≫
        (α_ _ _ _).hom ≫
          tensorHom (tensorHom b (𝟙 a)) (𝟙 Y) ◁ (compTensorRight (tensorHom m (𝟙 a)) m Y).hom =
      (compTensorRight (tensorHom m (𝟙 a)) m Y).hom ≫
        tensorHom₂ (innerIso β).hom (𝟙 (𝟙 Y)) ≫
          (compTensorRight (tensorHom b (𝟙 a)) (tensorHom m (𝟙 a) ≫ m) Y).inv := by
    have hi : tensorHom₂ (innerIso β).hom (𝟙 (𝟙 Y)) =
        tensorHom₂ (γ ▷ m) (𝟙 (𝟙 Y)) ≫ tensorHom₂ (α_ _ _ _).hom (𝟙 (𝟙 Y)) := by
      rw [← HomFunctor.tensorHom₂_comp]
      simp [innerIso, γ, b]
    have hc := SymmetricMonoidalBicategoryData.SwapWord.compTensorRight_natural γ (𝟙 m) Y
    simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.comp_id] at hc
    have ha := SymmetricMonoidalBicategoryData.SwapWord.compTensorRight_assoc
      (tensorHom b (𝟙 a)) (tensorHom m (𝟙 a)) m Y
    rw [hi]
    generalize compTensorRight (tensorHom b (𝟙 a)) (tensorHom m (𝟙 a) ≫ m) Y = C₄ at ha ⊢
    generalize compTensorRight (tensorHom m (𝟙 a)) m Y = C₂ at hc ha ⊢
    generalize compTensorRight (tensorHom b (𝟙 a) ≫ tensorHom m (𝟙 a)) m Y = C₅ at hc ha ⊢
    generalize compTensorRight (tensorHom b (𝟙 a)) (tensorHom m (𝟙 a)) Y = C₆ at ha ⊢
    rw [← cancel_mono C₄.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [ha, inv_hom_whiskerRight_assoc, reassoc_of% hc]
  exact skipChase (associator a a (tensorObj a Y)).unit
    (tensorIso β (Iso.refl (𝟙 (tensorObj a Y)))) (compTensorRight b m (tensorObj a Y)) Nm Nb
    (compTensorRight (tensorHom m (𝟙 a)) m Y)
    (tensorHom₂ γ (𝟙 (𝟙 Y)) ≫
      (compTensorRight (tensorHom b (𝟙 a)) (tensorHom m (𝟙 a)) Y).inv)
    (tensorHom₂ (innerIso β).hom (𝟙 (𝟙 Y)) ≫
      (compTensorRight (tensorHom b (𝟙 a)) (tensorHom m (𝟙 a) ≫ m) Y).inv)
    hN (by rw [comp_whiskerRight, Category.assoc]; exact hT)

variable {p : tensorObj a X ⟶ X} (μ₀ : Forest.Carries (Forest.pantsHead m X) p p)
  (σ₀ : Forest.Carries (Forest.shift p) p p) (f : Y ⟶ X)

/-- **An exchange at three inputs carries the first past the second.** -/
theorem pull_exchange_tripleHom
    (h : ((Move.merge (cons p f) μ₀).comp (Move.exchange (cons p f) σ₀)).iso =
      whiskerRightIso (Forest.pantsBraid m β (tensorObj a Y)).symm (cons p (cons p f)) ≪≫
        (Move.merge (cons p f) μ₀).iso)
    (x : Aut (tensorHom m (𝟙 a) ≫ m)) :
    (Move.exchange (cons p f) σ₀).pull (tripleHom m μ₀ f x) =
      tripleHom m μ₀ f (skipHom β x) := by
  let J := (Move.merge f μ₀).comp (Move.merge (cons p f) μ₀)
  let T := (carryHom (tripleIso m Y).symm).comp
    ((beforeHom ((associator a a (tensorObj a Y)).inv ≫ (associator (tensorObj a a) a Y).inv)
      _).comp (besideHom (tensorHom m (𝟙 a) ≫ m) Y))
  let Θ : swapHead a a (tensorObj a Y) ≫ J.map ≅ J.map := (α_ _ _ _).symm ≪≫
    whiskerRightIso (Forest.pantsBraid m β (tensorObj a Y)).symm (Forest.pantsHead m Y)
  have hJ := Move.comp_absorb (Move.merge f μ₀) (Move.merge (cons p f) μ₀)
    (Move.exchange (cons p f) σ₀) (Forest.pantsBraid m β (tensorObj a Y)).symm h
  change (Move.exchange (cons p f) σ₀).pull (J.mapHom (T x)) = J.mapHom (T (skipHom β x))
  refine (Move.mapHom_comp_second J (Move.exchange (cons p f) σ₀) (T x)).symm.trans ?_
  refine (Move.mapHom_agrees (μ := J.comp (Move.exchange (cons p f) σ₀)) (ν := J) Θ hJ _).trans
    (congrArg J.mapHom (Iso.ext ?_))
  have K := pantsBraid_tripleIso β Y
  let sp := (associator a a (tensorObj a Y)).inv ≫ (associator (tensorObj a a) a Y).inv
  let C := compTensorRight (tensorHom (braiding a a) (𝟙 a)) (tensorHom m (𝟙 a) ≫ m) Y
  have hC : tensorHom (tensorHom (braiding a a) (𝟙 a)) (𝟙 Y) ◁ tensorHom₂ x.hom (𝟙 (𝟙 Y)) =
      C.hom ≫ tensorHom₂ (tensorHom (braiding a a) (𝟙 a) ◁ x.hom) (𝟙 (𝟙 Y)) ≫ C.inv := by
    have h₁ := SymmetricMonoidalBicategoryData.SwapWord.compTensorRight_natural
      (𝟙 (tensorHom (braiding a a) (𝟙 a))) (x.hom : (tensorHom m (𝟙 a) ≫ m) ⟶ _) Y
    simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp] at h₁
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact h₁
  have hx : tensorHom₂ (innerIso β).hom (𝟙 (𝟙 Y)) ≫
        tensorHom₂ (tensorHom (braiding a a) (𝟙 a) ◁ x.hom) (𝟙 (𝟙 Y)) =
      tensorHom₂ ((innerIso β).hom ≫ tensorHom (braiding a a) (𝟙 a) ◁ x.hom ≫ (innerIso β).inv)
          (𝟙 (𝟙 Y)) ≫ tensorHom₂ (innerIso β).hom (𝟙 (𝟙 Y)) := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  change ((Forest.pantsBraid m β (tensorObj a Y)).hom ▷ Forest.pantsHead m Y ≫ (α_ _ _ _).hom) ≫
      swapHead a a (tensorObj a Y) ◁ ((tripleIso m Y).hom ≫ sp ◁ tensorHom₂ x.hom (𝟙 (𝟙 Y)) ≫
        (tripleIso m Y).inv) ≫
      (α_ _ _ _).inv ≫
        (Forest.pantsBraid m β (tensorObj a Y)).inv ▷ Forest.pantsHead m Y =
    (tripleIso m Y).hom ≫ sp ◁ tensorHom₂ ((innerIso β).hom ≫
      tensorHom (braiding a a) (𝟙 a) ◁ x.hom ≫ (innerIso β).inv) (𝟙 (𝟙 Y)) ≫
        (tripleIso m Y).inv
  generalize tensorHom₂ ((innerIso β).hom ≫
    tensorHom (braiding a a) (𝟙 a) ◁ x.hom ≫ (innerIso β).inv) (𝟙 (𝟙 Y)) = Z' at hx ⊢
  generalize tensorHom₂ x.hom (𝟙 (𝟙 Y)) = Z at hC ⊢
  generalize tensorHom₂ (tensorHom (braiding a a) (𝟙 a) ◁ x.hom) (𝟙 (𝟙 Y)) = Zb at hC hx
  change _ = (tripleIso m Y).hom ≫ sp ◁ (tensorHom₂ (innerIso β).hom (𝟙 (𝟙 Y)) ≫ C.inv) ≫ _ at K
  generalize tensorHom₂ (innerIso β).hom (𝟙 (𝟙 Y)) = I at hx K
  rw [← cancel_mono ((Forest.pantsBraid m β (tensorObj a Y)).hom ▷ Forest.pantsHead m Y ≫
    (α_ _ _ _).hom ≫ swapHead a a (tensorObj a Y) ◁ (tripleIso m Y).hom)]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
    whiskerLeft_inv_hom, Category.comp_id]
  rw [reassoc_of% K, K, Iso.inv_hom_id_assoc]
  congr 1
  exact passChase (spreadExchange Y) (I ≫ C.inv) Z Z'
    (by rw [Category.assoc, hC, Iso.inv_hom_id_assoc, reassoc_of% hx])

end BordismPresentation.Push
