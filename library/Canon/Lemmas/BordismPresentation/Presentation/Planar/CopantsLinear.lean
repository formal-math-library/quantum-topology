/-
The copants on the second input as a map of the multiplications on the left.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Carried
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Module
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TwistNatural

/-!
# The left Frobeniusator is carried by multiplications on the left

Multiplication on the left acts on `A ⊗ A` and on `A ⊗ (A ⊗ A)`.  The copants at the second
input is a map of these actions by an interchange and the naturality of the associator alone; as
these cells are compatible with `ε`, they are the ones bent from those at `m`.  Hence the
pentagon says that the left Frobeniusator is carried.

## Main definitions

* `BordismPresentation.Planar.carryAlong`, `carryDefect`: a map read on an isomorphic 1-cell, and
  the automorphism of an action by which an isomorphism with the identity fails to be carried.
* `BordismPresentation.Planar.comulLinear`: the copants as a map of the actions.

## Main results

* `BordismPresentation.Planar.actBend_leftSwap`: it is the bent comparison.
* `BordismPresentation.Planar.carries_frobeniusatorLeft`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B]

section Carried

variable {S : TensorAssociator B} {Z X Y : B} {μX : S.tensorObj Z X ⟶ X}
  {μY : S.tensorObj Z Y ⟶ Y}

/-- A map read on an isomorphic 1-cell. -/
def carryAlong {P P' : X ⟶ Y} (f : P ≅ P') (i : S.tensorHom (𝟙 Z) P' ≫ μY ≅ μX ≫ P') :
    S.tensorHom (𝟙 Z) P ≫ μY ≅ μX ≫ P :=
  whiskerRightIso (S.tensorHomIso (Iso.refl _) f) μY ≪≫ i ≪≫ (whiskerLeftIso μX f).symm

/-- An isomorphism is carried to the map read along it. -/
theorem carries_carryAlong {P P' : X ⟶ Y} (f : P ≅ P')
    (i : S.tensorHom (𝟙 Z) P' ≫ μY ≅ μX ≫ P') : Carries (carryAlong f i) i f.hom := by
  unfold Carries carryAlong
  simp [TensorAssociator.tensorHomIso, tensorMap₂]

variable {K : X ⟶ Y} {m : Y ⟶ X} (i : S.tensorHom (𝟙 Z) K ≫ μY ≅ μX ≫ K)
  (j : S.tensorHom (𝟙 Z) m ≫ μX ≅ μY ≫ m) (κ : K ≫ m ≅ 𝟙 X)

/-- The automorphism of the action by which `κ` fails to be carried. -/
def carryDefect : μX ≅ μX :=
  (carryComp i j ≪≫ whiskerLeftIso μX κ ≪≫ ρ_ μX).symm ≪≫
    whiskerRightIso (S.tensorHomIso (Iso.refl _) κ ≪≫ S.tensorIdIso Z X) μX ≪≫ λ_ μX

/-- `κ` is carried once the defect is composed to the map. -/
theorem carries_carryDefect :
    Carries (carryComp (i ≪≫ whiskerRightIso (carryDefect i j κ) K) j) (carryId μX) κ.hom := by
  have h : (carryComp i j).hom ≫ μX ◁ κ.hom ≫ (ρ_ μX).hom ≫ (carryDefect i j κ).hom =
      (whiskerRightIso (S.tensorHomIso (Iso.refl _) κ ≪≫ S.tensorIdIso Z X) μX ≪≫ λ_ μX).hom := by
    simp [carryDefect]
  generalize carryDefect i j κ = c at h
  unfold Carries
  simp only [carryComp, carryId, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc, comp_whiskerRight] at h ⊢
  rw [associator_naturality_left_assoc, ← whisker_exchange]
  have hc : c.hom ▷ 𝟙 X = (ρ_ μX).hom ≫ c.hom ≫ (ρ_ μX).inv := by simp
  rw [hc, reassoc_of% h]
  simp [TensorAssociator.tensorHomIso, tensorMap₂]

end Carried

/-- A counit carried by a composite pseudofunctor. -/
theorem mapCounit_comp {C E : Type*} [Bicategory C] [Bicategory E] (P : B ⥤ᵖ C) (Q : C ⥤ᵖ E)
    {x y : B} {f : x ⟶ y} {g : y ⟶ x} (c : f ≫ g ⟶ 𝟙 x) :
    mapCounit (P.comp Q) c = mapCounit Q (mapCounit P c) := by
  simp only [mapCounit, PrelaxFunctor.map₂_comp, Category.assoc]
  change ((Q.mapComp _ _).inv ≫ Q.map₂ (P.mapComp f g).inv) ≫ Q.map₂ (P.map₂ c) ≫
    Q.map₂ (P.mapId x).hom ≫ (Q.mapId (P.obj x)).hom = _
  simp

/-- A pseudofunctor carries the compatibility of squares with counits. -/
theorem mapped_squareCounit {C : Type*} [Bicategory C] (P : B ⥤ᵖ C) {x x' y y' : B}
    {p : x ⟶ y} {q : x' ⟶ y'} {d : y ⟶ y'} {n : y' ⟶ y} {E : x ⟶ x'} {F : x' ⟶ x}
    (s : p ≫ d ⟶ E ≫ q) (t : q ≫ n ⟶ F ≫ p) (C₃ : E ≫ F ⟶ 𝟙 x) (c : d ≫ n ⟶ 𝟙 y)
    (h : s ▷ n ≫ (α_ E q n).hom ≫ E ◁ t ≫ (α_ E F p).inv ≫ C₃ ▷ p ≫ (λ_ p).hom =
      (α_ p d n).hom ≫ p ◁ c ≫ (ρ_ p).hom) :
    𝟙 (P.map p ≫ P.map d ≫ P.map n) ⊗≫ mapSquare P s ▷ P.map n ⊗≫
        P.map E ◁ mapSquare P t ⊗≫ mapCounit P C₃ ▷ P.map p ⊗≫ 𝟙 (P.map p) =
      𝟙 _ ⊗≫ P.map p ◁ mapCounit P c ⊗≫ 𝟙 _ := by
  have := congrArg P.map₂ h
  simp [P.map₂_iso_inv] at this
  simp [mapCounit, mapSquare, bicategoricalComp]
  rw [this]
  simp

/-- A strong transformation is compatible with counits. -/
theorem naturality_counit {C : Type*} [Bicategory C] {P Q : B ⥤ᵖ C} (θ : P ⟶ Q) {x y : B}
    {f : x ⟶ y} {g : y ⟶ x} (c : f ≫ g ⟶ 𝟙 x) :
    𝟙 (P.map f ≫ P.map g ≫ θ.app x) ⊗≫ P.map f ◁ (θ.naturality g).hom ⊗≫
        (θ.naturality f).hom ▷ Q.map g ⊗≫ θ.app x ◁ mapCounit Q c ⊗≫ 𝟙 (θ.app x) =
      𝟙 _ ⊗≫ mapCounit P c ▷ θ.app x ⊗≫ 𝟙 _ := by
  have h := θ.naturality_naturality c
  rw [Pseudofunctor.StrongTrans.naturality_comp_hom,
    Pseudofunctor.StrongTrans.naturality_id_hom] at h
  have h' := congrArg (fun t => (P.mapComp f g).inv ▷ θ.app x ≫ t ≫
    θ.app x ◁ (Q.mapId x).hom ≫ (ρ_ (θ.app x)).hom) h
  simp [mapCounit, bicategoricalComp] at h' ⊢
  rw [h']
  simp

variable {y z t a b : B} {qA' : z ⟶ a} {qA : a ⟶ z} {qB' : t ⟶ b} {qB : b ⟶ t} {PA : a ⟶ y}
  {PB : b ⟶ z} {d₁ : y ⟶ z} {n₁ : z ⟶ y} {EA : a ⟶ b} {FA : b ⟶ a} {D₁ : z ⟶ t} {N₁ : t ⟶ z}
  (ιA : 𝟙 a ≅ qA ≫ qA') (κA : qA' ≫ qA ≅ 𝟙 z) (ιB : 𝟙 b ≅ qB ≫ qB') (κB : qB' ≫ qB ≅ 𝟙 t)
  (swd : PA ≫ d₁ ≅ EA ≫ PB) (swn : PB ≫ n₁ ≅ FA ≫ PA) (natd : EA ≫ qB ≅ qA ≫ D₁)
  (natn : FA ≫ qA ≅ qB ≫ N₁) (c₃ : EA ≫ FA ⟶ 𝟙 a) (C₁ : D₁ ≫ N₁ ⟶ 𝟙 z)
  (c₁ : d₁ ≫ n₁ ⟶ 𝟙 y)

/-- The comparisons of the actions at two 1-cells are compatible with counits. -/
theorem actSwap_counit
    (hA : rightZigzag ιA.hom κA.hom = (ρ_ qA').hom ≫ (λ_ qA').inv)
    (hB : leftZigzag ιB.hom κB.hom = (λ_ qB).hom ≫ (ρ_ qB).inv)
    (hS : 𝟙 (PA ≫ d₁ ≫ n₁) ⊗≫ swd.hom ▷ n₁ ⊗≫ EA ◁ swn.hom ⊗≫ c₃ ▷ PA ⊗≫ 𝟙 PA =
      𝟙 _ ⊗≫ PA ◁ c₁ ⊗≫ 𝟙 PA)
    (hN : 𝟙 (EA ≫ FA ≫ qA) ⊗≫ EA ◁ natn.hom ⊗≫ natd.hom ▷ N₁ ⊗≫ qA ◁ C₁ ⊗≫ 𝟙 qA =
      𝟙 _ ⊗≫ c₃ ▷ qA ⊗≫ 𝟙 qA) :
    𝟙 ((qA' ≫ PA) ≫ d₁ ≫ n₁) ⊗≫ (actSwap ιB κA swd natd).hom ▷ n₁ ⊗≫
        D₁ ◁ (actSwap ιA κB swn natn).hom ⊗≫ C₁ ▷ (qA' ≫ PA) ⊗≫ 𝟙 (qA' ≫ PA) =
      𝟙 _ ⊗≫ (qA' ≫ PA) ◁ c₁ ⊗≫ 𝟙 _ := by
  simp only [actSwap, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ qA' ◁ swd.hom ▷ n₁ ⊗≫ (qA' ≫ EA) ◁ ιB.hom ▷ (PB ≫ n₁) ⊗≫
        qA' ◁ natd.hom ▷ (qB' ≫ PB ≫ n₁) ⊗≫
        (κA.hom ▷ (D₁ ≫ qB' ≫ PB ≫ n₁) ≫
          𝟙 z ◁ (D₁ ◁ (qB' ◁ (swn.hom ⊗≫ FA ◁ ιA.hom ▷ PA ⊗≫ natn.hom ▷ (qA' ≫ PA)) ⊗≫
            κB.hom ▷ (N₁ ≫ qA' ≫ PA))) ) ⊗≫ C₁ ▷ (qA' ≫ PA) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ qA' ◁ swd.hom ▷ n₁ ⊗≫ (qA' ≫ EA) ◁ ιB.hom ▷ (PB ≫ n₁) ⊗≫
        qA' ◁ (natd.hom ▷ (qB' ≫ PB ≫ n₁) ≫
          (qA ≫ D₁) ◁ (qB' ◁ (swn.hom ⊗≫ FA ◁ ιA.hom ▷ PA ⊗≫ natn.hom ▷ (qA' ≫ PA)) ⊗≫
            κB.hom ▷ (N₁ ≫ qA' ≫ PA))) ⊗≫
        κA.hom ▷ (D₁ ≫ N₁ ≫ qA' ≫ PA) ⊗≫ C₁ ▷ (qA' ≫ PA) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ qA' ◁ swd.hom ▷ n₁ ⊗≫
        (qA' ≫ EA) ◁ (ιB.hom ▷ (PB ≫ n₁) ≫
          (qB ≫ qB') ◁ (swn.hom ⊗≫ FA ◁ ιA.hom ▷ PA ⊗≫ natn.hom ▷ (qA' ≫ PA))) ⊗≫
        (qA' ≫ EA ≫ qB) ◁ κB.hom ▷ (N₁ ≫ qA' ≫ PA) ⊗≫
        qA' ◁ natd.hom ▷ (N₁ ≫ qA' ≫ PA) ⊗≫
        κA.hom ▷ (D₁ ≫ N₁ ≫ qA' ≫ PA) ⊗≫ C₁ ▷ (qA' ≫ PA) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ qA' ◁ swd.hom ▷ n₁ ⊗≫
        (qA' ≫ EA) ◁ (swn.hom ⊗≫ FA ◁ ιA.hom ▷ PA ⊗≫ natn.hom ▷ (qA' ≫ PA)) ⊗≫
        (qA' ≫ EA) ◁ leftZigzag ιB.hom κB.hom ▷ (N₁ ≫ qA' ≫ PA) ⊗≫
        qA' ◁ natd.hom ▷ (N₁ ≫ qA' ≫ PA) ⊗≫
        (κA.hom ▷ ((D₁ ≫ N₁) ≫ qA' ≫ PA) ≫ 𝟙 z ◁ (C₁ ▷ (qA' ≫ PA))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ qA' ◁ swd.hom ▷ n₁ ⊗≫ (qA' ≫ EA) ◁ swn.hom ⊗≫
        (qA' ≫ EA ≫ FA) ◁ ιA.hom ▷ PA ⊗≫
        qA' ◁ (𝟙 (EA ≫ FA ≫ qA) ⊗≫ EA ◁ natn.hom ⊗≫ natd.hom ▷ N₁ ⊗≫ qA ◁ C₁ ⊗≫ 𝟙 qA) ▷
          (qA' ≫ PA) ⊗≫ κA.hom ▷ (qA' ≫ PA) ⊗≫ 𝟙 _ := by
        rw [hB, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ qA' ◁ swd.hom ▷ n₁ ⊗≫ (qA' ≫ EA) ◁ swn.hom ⊗≫
        qA' ◁ ((EA ≫ FA) ◁ (ιA.hom ▷ PA) ≫ c₃ ▷ ((qA ≫ qA') ≫ PA)) ⊗≫
        κA.hom ▷ (qA' ≫ PA) ⊗≫ 𝟙 _ := by rw [hN]; bicategory
    _ = 𝟙 _ ⊗≫
        qA' ◁ (𝟙 (PA ≫ d₁ ≫ n₁) ⊗≫ swd.hom ▷ n₁ ⊗≫ EA ◁ swn.hom ⊗≫ c₃ ▷ PA ⊗≫ 𝟙 PA) ⊗≫
        rightZigzag ιA.hom κA.hom ▷ PA ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [rightZigzag]; bicategory
    _ = _ := by rw [hS, hA]; bicategory

/-- A comparison compatible with the counits is the bent one. -/
theorem actBend_eq {n₂ : z ⟶ y} {M' : t ⟶ z} (η₁ : 𝟙 z ⟶ n₁ ≫ d₁) (σ : M' ≫ n₁ ⟶ N₁ ≫ n₂)
    (V : n₂ ≫ d₁ ≅ D₁ ≫ M') (hz : rightZigzag η₁ c₁ = (ρ_ d₁).hom ≫ (λ_ d₁).inv)
    (h : 𝟙 (n₂ ≫ d₁ ≫ n₁) ⊗≫ V.hom ▷ n₁ ⊗≫ D₁ ◁ σ ⊗≫ C₁ ▷ n₂ ⊗≫ 𝟙 n₂ =
      𝟙 _ ⊗≫ n₂ ◁ c₁ ⊗≫ 𝟙 n₂) :
    actBend η₁ C₁ σ = V.inv := by
  rw [← cancel_epi V.hom, Iso.hom_inv_id]
  simp only [actBend]
  calc _ = 𝟙 _ ⊗≫ (V.hom ▷ 𝟙 z ≫ (D₁ ≫ M') ◁ η₁) ⊗≫ D₁ ◁ σ ▷ d₁ ⊗≫
        C₁ ▷ (n₂ ≫ d₁) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (n₂ ≫ d₁) ◁ η₁ ⊗≫
        (𝟙 (n₂ ≫ d₁ ≫ n₁) ⊗≫ V.hom ▷ n₁ ⊗≫ D₁ ◁ σ ⊗≫ C₁ ▷ n₂ ⊗≫ 𝟙 n₂) ▷ d₁ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ n₂ ◁ rightZigzag η₁ c₁ ⊗≫ 𝟙 _ := by
        rw [h]; simp only [rightZigzag]; bicategory
    _ = _ := by rw [hz]; bicategory

/-- The equation of a map of modules, read from the acted composite. -/
theorem coherent_transpose {x : B} {m : y ⟶ x} {d : x ⟶ y} {n : z ⟶ y} {M M' : t ⟶ z}
    (φ : d₁ ≫ n ⟶ m ≫ d) (a : n ≫ m ≅ n₁ ≫ m) (ω : M' ≫ n ≅ M ≫ n) (V : D₁ ≫ M' ⟶ n ≫ d₁)
    (LF : D₁ ≫ M ⟶ n₁ ≫ d₁)
    (h : 𝟙 (D₁ ≫ M' ≫ n) ⊗≫ V ▷ n ⊗≫ n ◁ φ ⊗≫ a.hom ▷ d ⊗≫ 𝟙 (n₁ ≫ m ≫ d) =
      𝟙 _ ⊗≫ D₁ ◁ ω.hom ⊗≫ LF ▷ n ⊗≫ n₁ ◁ φ ⊗≫ 𝟙 _) :
    LF ▷ n ≫ (α_ n₁ d₁ n).hom ≫ n₁ ◁ φ ≫ (α_ n₁ m d).inv ≫ a.inv ▷ d ≫ (α_ n m d).hom =
      ((α_ D₁ M n).hom ≫ D₁ ◁ ω.inv ≫ (α_ D₁ M' n).inv ≫ V ▷ n ≫ (α_ n d₁ n).hom) ≫ n ◁ φ := by
  symm
  calc _ = 𝟙 ((D₁ ≫ M) ≫ n) ⊗≫ D₁ ◁ ω.inv ⊗≫ V ▷ n ⊗≫ n ◁ φ ⊗≫
        (a.hom ≫ a.inv) ▷ d ⊗≫ 𝟙 (n ≫ m ≫ d) := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ D₁ ◁ ω.inv ⊗≫
        (𝟙 (D₁ ≫ M' ≫ n) ⊗≫ V ▷ n ⊗≫ n ◁ φ ⊗≫ a.hom ▷ d ⊗≫ 𝟙 (n₁ ≫ m ≫ d)) ⊗≫
          a.inv ▷ d ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ D₁ ◁ (ω.inv ≫ ω.hom) ⊗≫ LF ▷ n ⊗≫ n₁ ◁ φ ⊗≫ a.inv ▷ d ⊗≫ 𝟙 _ := by
        rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

section Data

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

open MappingClass.Position

/-- The product with `Δ` on the second input. -/
def interchangeComul :
    N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ≅
      N.monoidal.tensorHom (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj)) D.comul ≫
        N.monoidal.tensorHom D.mul (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj)) :=
  N.monoidal.tensorInterchange D.mul D.comul ≪≫
    whiskerRightIso (N.monoidal.tensorHomIso (N.monoidal.tensorIdIso D.obj D.obj).symm
      (Iso.refl D.comul)) _ ≪≫
    whiskerLeftIso _ (N.monoidal.tensorHomIso (Iso.refl D.mul)
      (N.monoidal.tensorIdIso D.obj D.obj).symm)

/-- A copants at the second input is a map of the actions. -/
def comulLinear :
    N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom (𝟙 D.obj) D.comul) ≫
        N.monoidal.assocInvApp D.obj D.obj (N.monoidal.tensorObj D.obj D.obj) ≫
          N.monoidal.tensorHom D.mul (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj)) ≅
      (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.comul :=
  (actSwap (N.monoidal.assocUnitIso D.obj D.obj (N.monoidal.tensorObj D.obj D.obj))
    (N.monoidal.assocCounitIso D.obj D.obj D.obj) (interchangeComul D)
    (N.monoidal.assocNat (𝟙 D.obj) (𝟙 D.obj) D.comul)).symm

/-- The comparison bent round `Δ` is the comparison at `Δ`. -/
theorem actBend_leftSwap (hB : D.BiadjointLaw) :
    actBend (N.monoidal.leftTensorUnit D.obj D.eta)
        (mapCounit (leftTensor D) (N.monoidal.leftTensorCounit D.obj D.epsilon))
        (leftSwap D).hom = (comulLinear D).hom := by
  let S := N.monoidal.toTensorAssociator
  let e := S.tensorHom (𝟙 D.obj) (𝟙 D.obj)
  let ι := S.tensorIdIso D.obj D.obj
  let T := S.tensor
  let sd : (D.mul ×ₘ 𝟙 D.obj) ≫ (𝟙 D.obj ×ₘ D.comul) ⟶ (e ×ₘ D.comul) ≫ (D.mul ×ₘ e) :=
    ((ρ_ D.mul).hom ≫ (λ_ D.mul).inv ≫ ι.inv ▷ D.mul) ×ₘ
      ((λ_ D.comul).hom ≫ (ρ_ D.comul).inv ≫ D.comul ◁ ι.inv)
  let sn : (D.mul ×ₘ e) ≫ (𝟙 D.obj ×ₘ D.mul) ⟶ (e ×ₘ D.mul) ≫ (D.mul ×ₘ 𝟙 D.obj) :=
    ((ρ_ D.mul).hom ≫ (λ_ D.mul).inv ≫ ι.inv ▷ D.mul) ×ₘ
      (ι.hom ▷ D.mul ≫ (λ_ D.mul).hom ≫ (ρ_ D.mul).inv)
  let c₃ : (e ×ₘ D.comul) ≫ (e ×ₘ D.mul) ⟶ 𝟙 (S.tensorObj D.obj D.obj, D.obj) :=
    (e ◁ ι.hom ≫ (ρ_ e).hom ≫ ι.hom) ×ₘ D.epsilon
  let c₁ : (𝟙 D.obj ×ₘ D.comul) ≫ (𝟙 D.obj ×ₘ D.mul) ⟶ 𝟙 (D.obj, D.obj) :=
    (λ_ (𝟙 D.obj)).hom ×ₘ D.epsilon
  have hd : mapSquare T sd = (interchangeComul D).hom := by
    have h' : sd = (show (D.mul ×ₘ 𝟙 D.obj) ≫ (𝟙 D.obj ×ₘ D.comul) ⟶
          (𝟙 (S.tensorObj D.obj D.obj) ×ₘ D.comul) ≫ (D.mul ×ₘ 𝟙 (S.tensorObj D.obj D.obj)) from
        ((ρ_ D.mul).hom ≫ (λ_ D.mul).inv) ×ₘ ((λ_ D.comul).hom ≫ (ρ_ D.comul).inv)) ≫
        (show (𝟙 (S.tensorObj D.obj D.obj) ×ₘ D.comul) ⟶ (e ×ₘ D.comul) from
          ι.inv ×ₘ 𝟙 D.comul) ▷ (D.mul ×ₘ 𝟙 _) ≫
        (e ×ₘ D.comul) ◁ (show (D.mul ×ₘ 𝟙 (S.tensorObj D.obj D.obj)) ⟶ (D.mul ×ₘ e) from
          𝟙 D.mul ×ₘ ι.inv) := by
      apply Prod.ext <;> simp [sd, e]
    rw [h']
    simp only [mapSquare, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_whisker_left, Category.assoc]
    simp [T, e, ι, S, interchangeComul, tensorator, TensorAssociator.tensorInterchange,
      TensorAssociator.tensorHomIso]
  have hn : mapSquare T sn = (S.tensorInterchange₂ D.mul D.mul).hom := by
    have h' : sn = (𝟙 D.mul ×ₘ ι.hom) ▷ (𝟙 D.obj ×ₘ D.mul) ≫
        (((ρ_ D.mul).hom ≫ (λ_ D.mul).inv) ×ₘ ((λ_ D.mul).hom ≫ (ρ_ D.mul).inv)) ≫
          (ι.inv ×ₘ 𝟙 D.mul) ▷ (D.mul ×ₘ 𝟙 D.obj) := by
      apply Prod.ext <;> simp [sn, e]
    rw [h']
    simp only [mapSquare, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
      Category.assoc]
    simp [T, e, ι, S, tensorator, TensorAssociator.tensorInterchange₂,
      TensorAssociator.tensorInterchange, TensorAssociator.tensorHomIso]
  have hc : mapCounit T c₁ =
      S.leftTensorCounit D.obj D.epsilon := by
    simp [mapCounit, T, c₁, S, tensorator, tensorMap₂, TensorAssociator.leftTensorCounit,
      TensorAssociator.tensorIdIso, ← PrelaxFunctor.map₂_comp_assoc,
      TensorAssociator.tensorCompLeft, TensorAssociator.tensorHomIso]
  have hsq : sd ▷ (𝟙 D.obj ×ₘ D.mul) ≫ (α_ _ _ _).hom ≫ (e ×ₘ D.comul) ◁ sn ≫
      (α_ _ _ _).inv ≫ c₃ ▷ (D.mul ×ₘ 𝟙 D.obj) ≫ (λ_ _).hom =
      (α_ _ _ _).hom ≫ (D.mul ×ₘ 𝟙 D.obj) ◁ c₁ ≫ (ρ_ _).hom := by
    apply Prod.ext
    · simp [sd, sn, c₃, c₁]
    · simp [sd, sn, c₃, c₁]
  have hS := mapped_squareCounit T sd sn c₃ c₁ hsq
  rw [hd, hn, hc] at hS
  let c : ((𝟙 D.obj ×ₘ 𝟙 D.obj) ×ₘ D.comul) ≫ ((𝟙 D.obj ×ₘ 𝟙 D.obj) ×ₘ D.mul) ⟶
      𝟙 ((D.obj, D.obj), D.obj) :=
    ((λ_ (𝟙 D.obj)).hom ×ₘ (λ_ (𝟙 D.obj)).hom) ×ₘ D.epsilon
  have hN := naturality_counit S.associator.hom c
  have hP : mapCounit (tensorLeftAssoc S.tensor) c = mapCounit T c₃ := by
    refine (mapCounit_comp (T.prod (Pseudofunctor.id N.carrier)) T c).trans
      (congrArg (mapCounit T) (Prod.ext ?_ ?_))
    · change mapCounit T (f := (𝟙 D.obj ×ₘ 𝟙 D.obj)) (g := (𝟙 D.obj ×ₘ 𝟙 D.obj))
        ((λ_ (𝟙 D.obj)).hom ×ₘ (λ_ (𝟙 D.obj)).hom) = e ◁ ι.hom ≫ (ρ_ e).hom ≫ ι.hom
      rw [show ((λ_ (𝟙 D.obj)).hom ×ₘ (λ_ (𝟙 D.obj)).hom :
          (𝟙 D.obj ×ₘ 𝟙 D.obj) ≫ (𝟙 D.obj ×ₘ 𝟙 D.obj) ⟶ (𝟙 D.obj ×ₘ 𝟙 D.obj)) =
        (ρ_ (𝟙 D.obj ×ₘ 𝟙 D.obj)).hom from Prod.ext unitors_equal unitors_equal]
      simp [mapCounit, T, e, ι, TensorAssociator.tensorIdIso]
    · change 𝟙 _ ≫ D.epsilon ≫ 𝟙 _ = D.epsilon
      simp
  have hQ : mapCounit (tensorRightAssoc S.tensor) c =
      mapCounit (leftTensor D) (S.leftTensorCounit D.obj D.epsilon) := by
    refine ((mapCounit_comp _ _ c).trans (mapCounit_comp _ _ _)).trans
      ((congrArg (mapCounit T) (Prod.ext ?_ ?_)).trans (mapCounit_comp
        (Bicategory.Prod.sectR D.obj N.carrier).toPseudofunctor T
        (S.leftTensorCounit D.obj D.epsilon)).symm)
    · change 𝟙 _ ≫ (𝟙 _ ≫ (λ_ (𝟙 D.obj)).hom ≫ 𝟙 _) ≫ 𝟙 _ = (ρ_ (𝟙 D.obj)).hom ≫ 𝟙 _ ≫ 𝟙 _
      simp [unitors_equal]
    · change (S.tensor.mapComp (𝟙 D.obj ×ₘ D.comul) (𝟙 D.obj ×ₘ D.mul)).inv ≫
        S.tensor.map₂ (𝟙 _ ≫ c₁ ≫ 𝟙 _) ≫ (S.tensor.mapId (D.obj, D.obj)).hom =
          𝟙 _ ≫ S.leftTensorCounit D.obj D.epsilon ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
      exact hc
  rw [hP, hQ] at hN
  exact actBend_eq _ _ _ _ (comulLinear D).symm
    (rightZigzag_leftTensor S (Adjunction.mk D.eta D.epsilon hB.1.1 hB.1.2) D.obj)
    (by
      have h := actSwap_counit (S.assocUnitIso D.obj D.obj D.obj)
          (S.assocCounitIso D.obj D.obj D.obj)
          (S.assocUnitIso D.obj D.obj (S.tensorObj D.obj D.obj))
          (S.assocCounitIso D.obj D.obj (S.tensorObj D.obj D.obj))
          (interchangeComul D) (S.tensorInterchange₂ D.mul D.mul)
          (S.assocNat (𝟙 D.obj) (𝟙 D.obj) D.comul)
          (S.assocNat (𝟙 D.obj) (𝟙 D.obj) D.mul) _ _ _
          (S.assocAdjunction D.obj D.obj D.obj).right_triangle
          (S.assocAdjunction D.obj D.obj (S.tensorObj D.obj D.obj)).left_triangle hS hN
      simp [bicategoricalComp, comulLinear, leftSwap, S] at h ⊢
      refine Eq.trans ?_ h
      bicategory)

/-- **The left Frobeniusator is carried** by the multiplications on the left. -/
theorem carries_frobeniusatorLeft (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    (hP : Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc) :
    Carries (carryComp (comulLinear D) (leftTwice D).symm)
      (carryComp (leftAssoc D).symm (frobeniusatorLeftIso D hR))
      (frobeniusatorLeftIso D hR).hom := by
  have h := close_coherent D.eta (N.monoidal.leftTensorUnit D.obj D.eta)
    (N.monoidal.leftTensorCounit D.obj D.epsilon)
    (mapCounit (leftTensor D) (N.monoidal.leftTensorCounit D.obj D.epsilon)) (d := D.comul)
    (leftAssoc D) (leftSwap D).hom (leftTwice D)
    (leftZigzag_leftTensor N.monoidal.toTensorAssociator ⟨D.eta, D.epsilon, hB.1.1, hB.1.2⟩ D.obj)
    (tensorLeftAssocIso D).hom (tensorSeam D hR).hom (tensorSeam_close D hR hB)
    (leftTwice_pentagon D hP)
  rw [actBend_leftSwap D hB, ← frobeniusatorLeft_eq_paste] at h
  have hs : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.frobeniusatorLeft ≫
      (N.monoidal.tensorCompLeft D.obj D.mul D.comul).hom =
      (N.monoidal.tensorCompLeft D.obj (N.monoidal.tensorHom (𝟙 D.obj) D.comul) _).hom ≫
        (tensorSeam D hR).hom := by
    simp only [tensorSeam, leftTensor_mapComp, Iso.trans_hom]
    exact (Iso.hom_inv_id_assoc _ _).symm
  unfold Carries
  simp only [carryComp, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
  refine Eq.trans (congrArg (CategoryStruct.comp · _) (congrArg (· ▷ _) hs)) ?_
  refine (comp_whiskerRight_assoc _ _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (fun t =>
    (N.monoidal.tensorCompLeft D.obj (N.monoidal.tensorHom (𝟙 D.obj) D.comul)
    (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj))).hom ▷
      (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫ t) ?_
  exact coherent_transpose (D.frobeniusatorLeft) (leftAssoc D) (leftTwice D) (comulLinear D).hom
    (tensorSeam D hR).hom h

end Data

end BordismPresentation.Planar
