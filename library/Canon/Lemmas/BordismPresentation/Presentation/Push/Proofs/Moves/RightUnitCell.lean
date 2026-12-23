/-
The right unit of the algebra at the head of a nested product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.AssocCell

/-!
# The right unit at the head

The cell `ρ` is read at the head of a nested product as a new second circle multiplied into the
first disappearing.  A class of cells of paths with these members matches the paragraphs of
`ρ`, `ρ⁻¹`.

## Main definitions

* `Push.rightUnitHead`.

## Main results

* `Push.isMatchedParagraph_rho`, `Push.isMatchedParagraph_rhoInv`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare WeakInverse IsZigzag)

noncomputable section

namespace BordismPresentation.Push

section

variable {M : Type*} [Bicategory M] {P P₁ R Q Q' : M} (A : P ≌ P₁) {d : P₁ ⟶ R} {d' : R ⟶ P₁}
  (D : WeakInverse d d') (E : Q ≌ Q') {o : P ⟶ R} {o' : R ⟶ P} (O : WeakInverse o' o)
  {f₂ : P ⟶ Q} {g₂ : P₁ ⟶ Q'} {m : Q ⟶ R} (n : BicatSquare A.hom E.hom f₂ g₂)

/-- An invertible cell to an identity commutes with its source. -/
theorem whiskerLeft_inv_of_unit {a : M} {X : a ⟶ a} (ν : X ≅ 𝟙 a) :
    X ◁ ν.inv = 𝟙 _ ⊗≫ ν.inv ▷ X ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (ν.hom ≫ ν.inv) ▷ 𝟙 a ⊗≫ X ◁ ν.inv ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ ν.hom ⊗≫ (ν.inv ▷ 𝟙 a ≫ X ◁ ν.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (ν.hom ≫ ν.inv) ▷ 𝟙 a ⊗≫ ν.inv ▷ X ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A right unit cell, moved to the front through a bracketing and an inserted unit. -/
theorem isNatural_rightUnitAbsorb (hO : IsZigzag O.counit O.unit.symm)
    (μ : o' ≫ A.hom ≫ d ≅ 𝟙 R) (Φ : f₂ ≫ m ≅ o) (τ : d' ≅ o' ≫ A.hom)
    (hτ : τ.hom = 𝟙 _ ⊗≫ μ.inv ▷ d' ⊗≫ (o' ≫ A.hom) ◁ D.unit.inv ⊗≫ 𝟙 _) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (n ≪≫ whiskerLeftIso A.hom ((λ_ g₂).symm ≪≫ whiskerRightIso D.unit g₂ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm : BicatSquare (A.hom ≫ d) E.hom f₂ (d' ≫ g₂))
        (BicatSquare.equivalenceSquare E m (𝟙 R)))
      (whiskerLeftIso o μ.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso O.counit (A.hom ≫ d) ≪≫ λ_ _ ≪≫ (ρ_ _).symm :
          BicatSquare (A.hom ≫ d) (𝟙 R) o (𝟙 R))
      Φ.hom
      (𝟙 _ ⊗≫ (τ.hom ▷ (g₂ ≫ E.inv ≫ m) ⊗≫ o' ◁ n.inv ▷ (E.inv ≫ m) ⊗≫
        (o' ≫ f₂) ◁ E.unit.inv ▷ m ⊗≫ o' ◁ Φ.hom ⊗≫ O.unit.inv) ⊗≫ 𝟙 _) := by
  simp only [IsZigzag, Iso.symm_hom] at hO
  have hU : O.counit.inv ▷ o ⊗≫ o ◁ O.unit.inv = 𝟙 _ ⊗≫ 𝟙 o ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ O.counit.inv ▷ o ⊗≫
          ((α_ o o' o).hom ≫ o ◁ O.unit.inv ≫ (ρ_ o).hom) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (O.counit.inv ≫ O.counit.hom) ▷ o ⊗≫ 𝟙 _ := by rw [← hO]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have hX : (O.counit.inv ⊗≫ o ◁ μ.inv ▷ o' ⊗≫ O.counit.hom ▷ (A.hom ≫ d ≫ o') ⊗≫
        𝟙 (A.hom ≫ d ≫ o')) ▷
      (A.hom ≫ d) = 𝟙 _ ⊗≫ (A.hom ≫ d) ◁ μ.inv ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ O.counit.inv ▷ (A.hom ≫ d) ⊗≫
          o ◁ ((o' ≫ A.hom ≫ d) ◁ μ.inv) ⊗≫
          O.counit.hom ▷ (A.hom ≫ d ≫ o' ≫ A.hom ≫ d) ⊗≫ 𝟙 _ := by
          rw [whiskerLeft_inv_of_unit]; bicategory
      _ = 𝟙 _ ⊗≫ O.counit.inv ▷ (A.hom ≫ d) ⊗≫
          ((o ≫ o') ◁ (A.hom ≫ d) ◁ μ.inv ≫
            O.counit.hom ▷ ((A.hom ≫ d) ≫ o' ≫ A.hom ≫ d)) ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ (O.counit.inv ≫ O.counit.hom) ▷ (A.hom ≫ d) ⊗≫
          (A.hom ≫ d) ◁ μ.inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have hζ : 𝟙 A.hom ⊗≫ A.hom ◁ D.unit.hom ⊗≫ (A.hom ≫ d) ◁ τ.hom =
      𝟙 _ ⊗≫ (O.counit.inv ⊗≫ o ◁ μ.inv ▷ o' ⊗≫ O.counit.hom ▷ (A.hom ≫ d ≫ o') ⊗≫
        𝟙 (A.hom ≫ d ≫ o')) ▷ A.hom ⊗≫
        𝟙 _ := by
    rw [hτ]
    generalize O.counit.inv ⊗≫ o ◁ μ.inv ▷ o' ⊗≫ O.counit.hom ▷ (A.hom ≫ d ≫ o') ⊗≫
    𝟙 (A.hom ≫ d ≫ o') = w at hX ⊢
    calc _ = 𝟙 _ ⊗≫ A.hom ◁ D.unit.hom ⊗≫
          (𝟙 (𝟙 P ≫ A.hom ≫ d) ⊗≫ (A.hom ≫ d) ◁ μ.inv ⊗≫
            𝟙 ((A.hom ≫ d ≫ o') ≫ A.hom ≫ d)) ▷ d' ⊗≫
          (A.hom ≫ d ≫ o' ≫ A.hom) ◁ D.unit.inv ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 P ◁ (A.hom ◁ D.unit.hom) ≫ w ▷ (A.hom ≫ d ≫ d')) ⊗≫
          (A.hom ≫ d ≫ o' ≫ A.hom) ◁ D.unit.inv ⊗≫ 𝟙 _ := by
        rw [← hX]; bicategory
      _ = 𝟙 _ ⊗≫ w ▷ A.hom ⊗≫
          (A.hom ≫ d ≫ o' ≫ A.hom) ◁ (D.unit.hom ≫ D.unit.inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have hw : 𝟙 o ⊗≫ (O.counit.inv ⊗≫ o ◁ μ.inv ▷ o' ⊗≫ O.counit.hom ▷ (A.hom ≫ d ≫ o') ⊗≫
        𝟙 (A.hom ≫ d ≫ o')) ▷ o ⊗≫
      (A.hom ≫ d) ◁ O.unit.inv = 𝟙 _ ⊗≫ o ◁ μ.inv ⊗≫ O.counit.hom ▷ (A.hom ≫ d) ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ O.counit.inv ▷ o ⊗≫ o ◁ μ.inv ▷ (o' ≫ o) ⊗≫
          (O.counit.hom ▷ ((A.hom ≫ d) ≫ o' ≫ o) ≫ 𝟙 P ◁ (A.hom ≫ d) ◁ O.unit.inv) ⊗≫
          𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ O.counit.inv ▷ o ⊗≫
          o ◁ (μ.inv ▷ (o' ≫ o) ≫ (o' ≫ A.hom ≫ d) ◁ O.unit.inv) ⊗≫
          O.counit.hom ▷ (A.hom ≫ d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (O.counit.inv ▷ o ⊗≫ o ◁ O.unit.inv) ⊗≫ o ◁ μ.inv ⊗≫
          O.counit.hom ▷ (A.hom ≫ d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [hU]; bicategory
  generalize O.counit.inv ⊗≫ o ◁ μ.inv ▷ o' ⊗≫ O.counit.hom ▷ (A.hom ≫ d ≫ o') ⊗≫
    𝟙 (A.hom ≫ d ≫ o') = w at hζ hw
  dsimp [BicatSquare.IsNatural, BicatSquare.equivalenceSquare, whiskerLeftIso, whiskerRightIso]
  symm
  calc _ = 𝟙 _ ⊗≫ f₂ ◁ E.unit.hom ▷ m ⊗≫ n.hom ▷ (E.inv ≫ m) ⊗≫
        (𝟙 A.hom ⊗≫ A.hom ◁ D.unit.hom ⊗≫ (A.hom ≫ d) ◁ τ.hom) ▷ (g₂ ≫ E.inv ≫ m) ⊗≫
        (A.hom ≫ d ≫ o') ◁ n.inv ▷ (E.inv ≫ m) ⊗≫
        (A.hom ≫ d ≫ o' ≫ f₂) ◁ E.unit.inv ▷ m ⊗≫ (A.hom ≫ d ≫ o') ◁ Φ.hom ⊗≫
        (A.hom ≫ d) ◁ O.unit.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f₂ ◁ E.unit.hom ▷ m ⊗≫
        (𝟙 P ◁ (n.hom ▷ (E.inv ≫ m)) ≫ w ▷ ((A.hom ≫ g₂) ≫ E.inv ≫ m)) ⊗≫
        (A.hom ≫ d ≫ o') ◁ n.inv ▷ (E.inv ≫ m) ⊗≫
        (A.hom ≫ d ≫ o' ≫ f₂) ◁ E.unit.inv ▷ m ⊗≫ (A.hom ≫ d ≫ o') ◁ Φ.hom ⊗≫
        (A.hom ≫ d) ◁ O.unit.inv ⊗≫ 𝟙 _ := by rw [hζ]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 P ◁ (f₂ ◁ E.unit.hom ▷ m) ≫ w ▷ (f₂ ≫ (E.hom ≫ E.inv) ≫ m)) ⊗≫
        (A.hom ≫ d ≫ o') ◁ (n.hom ≫ n.inv) ▷ (E.inv ≫ m) ⊗≫
        (A.hom ≫ d ≫ o' ≫ f₂) ◁ E.unit.inv ▷ m ⊗≫ (A.hom ≫ d ≫ o') ◁ Φ.hom ⊗≫
        (A.hom ≫ d) ◁ O.unit.inv ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ w ▷ (f₂ ≫ m) ⊗≫
        (A.hom ≫ d ≫ o' ≫ f₂) ◁ (E.unit.hom ≫ E.unit.inv) ▷ m ⊗≫
        (A.hom ≫ d ≫ o') ◁ Φ.hom ⊗≫ (A.hom ≫ d) ◁ O.unit.inv ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id n, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (w ▷ (f₂ ≫ m) ≫ (A.hom ≫ d ≫ o') ◁ Φ.hom) ⊗≫
        (A.hom ≫ d) ◁ O.unit.inv ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ Φ.hom ⊗≫ (𝟙 o ⊗≫ w ▷ o ⊗≫ (A.hom ≫ d) ◁ O.unit.inv) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hw]; bicategory

/-- A move from a composite of two squares, with the sides of both changed. -/
theorem isNatural_changeSides_pair {X₀ X₁ X₂ Y₀ Y₁ Y₂ : M} {u : X₀ ⟶ Y₀} {v : X₁ ⟶ Y₁}
    {w : X₂ ⟶ Y₂} {f : X₀ ⟶ X₁} {g gA : Y₀ ⟶ Y₁} {f' : X₁ ⟶ X₂} {g' gB : Y₁ ⟶ Y₂}
    {h : X₀ ⟶ X₂} {k : Y₀ ⟶ Y₂} {s₁ : BicatSquare u v f g} {s₂ : BicatSquare v w f' g'}
    {t : BicatSquare u w h k} {q₁ : g ≅ gA} {q₂ : g' ≅ gB} {F : X₀ ⟶ X₂} {G : Y₀ ⟶ Y₂}
    {A₀ : f ≫ f' ≅ F} {B₀ : gA ≫ gB ≅ G} {η : f ≫ f' ⟶ h} {θ : g ≫ g' ⟶ k}
    {p' : F ⟶ h} {q' : G ⟶ k} (hn : BicatSquare.IsNatural (BicatSquare.comp s₁ s₂) t η θ)
    (hp : A₀.hom ≫ p' = η) (hq : (q₁.hom ▷ g' ≫ gA ◁ q₂.hom ≫ B₀.hom) ≫ q' = θ) :
    BicatSquare.IsNatural (BicatSquare.changeSides A₀ B₀ (BicatSquare.comp
      (BicatSquare.changeSides (Iso.refl _) q₁ s₁) (BicatSquare.changeSides (Iso.refl _) q₂ s₂)))
      t p' q' := by
  rw [BicatSquare.comp_changeSides, BicatSquare.changeSides_changeSides,
    ← BicatSquare.changeSides_refl t]
  refine hn.changeSides ?_ ?_
  · simpa using hp
  · simpa using hq

/-- A layer behind a letter and the layer after it, read as two heads. -/
theorem cancel_twoLayers {P₀ P₂ P₃ S : M} {Lc X Y : P₀ ⟶ P₂} {X₂ b : P₂ ⟶ P₃} {M₂ : P₃ ⟶ S}
    {W : P₀ ⟶ S} (C : Lc ≅ Y) (T : X ≅ Y) (K : X₂ ≅ b) (PR : Y ≫ b ≫ M₂ ≅ W) :
    ((C.hom ≫ T.inv ≫ (ρ_ X).inv) ▷ (b ≫ M₂ ≫ 𝟙 S) ≫
        (X ≫ 𝟙 P₂) ◁ (whiskerRightIso K.symm _ ≪≫ (ρ_ _).symm).hom ≫
        (whiskerLeftIso X (λ_ ((X₂ ≫ M₂ ≫ 𝟙 S) ≫ 𝟙 S)).symm ≪≫ (α_ _ _ _).symm).symm.hom) ≫
      (whiskerLeftIso X (ρ_ (X₂ ≫ M₂ ≫ 𝟙 S)) ≪≫ whiskerRightIso T _ ≪≫
          whiskerLeftIso Y (whiskerRightIso K _ ≪≫ whiskerLeftIso b (ρ_ M₂)) ≪≫ PR).hom =
      𝟙 (Lc ≫ b ≫ M₂ ≫ 𝟙 S) ⊗≫ (C.hom ▷ (b ≫ M₂) ≫ PR.hom) ⊗≫ 𝟙 W := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ C.hom ▷ (b ≫ M₂) ⊗≫ T.inv ▷ (b ≫ M₂) ⊗≫
        (X ◁ (K.inv ▷ M₂) ≫ T.hom ▷ (X₂ ≫ M₂)) ⊗≫ Y ◁ K.hom ▷ M₂ ⊗≫ PR.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ C.hom ▷ (b ≫ M₂) ⊗≫ (T.inv ≫ T.hom) ▷ (b ≫ M₂) ⊗≫
        Y ◁ (K.inv ≫ K.hom) ▷ M₂ ⊗≫ PR.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory

open Canon.SymmetricMonoidalBicategoryData in
/-- The right unit at the head is the right unit cell behind a bracketing. -/
theorem isNatural_pantsRightUnit {B : Type*} [Bicategory B] [Canon.SymmetricMonoidalBicategory B]
    {a : B} {μ : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a}
    (r : tensorHom (𝟙 a) i ≫ μ ≅ (rightUnitor a).inv) (c : B) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (associatorNatSecond a i c ≪≫
          whiskerLeftIso (associator a Canon.SymmetricMonoidalBicategoryData.unit c).hom
            ((λ_ _).symm ≪≫ whiskerRightIso
              (WeakInverse.tensorLeft a (.ofEquivalence (leftUnitor c))).unit _ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm :
          BicatSquare ((associator a Canon.SymmetricMonoidalBicategoryData.unit c).hom ≫
              tensorHom (𝟙 a) (leftUnitor c).hom)
            (associator a a c).hom (tensorHom (tensorHom (𝟙 a) i) (𝟙 c))
            (tensorHom (𝟙 a) (leftUnitor c).inv ≫ tensorHom (𝟙 a) (tensorHom i (𝟙 c))))
        (BicatSquare.equivalenceSquare (associator a a c) (tensorHom μ (𝟙 c))
          (𝟙 (tensorObj a c))))
      (whiskerLeftIso _ (middleUnit a c).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((WeakInverse.ofEquivalence (rightUnitor a)).tensorRight c).counit _ ≪≫
          λ_ _ ≪≫ (ρ_ _).symm :
        BicatSquare ((associator a Canon.SymmetricMonoidalBicategoryData.unit c).hom ≫
            tensorHom (𝟙 a) (leftUnitor c).hom) (𝟙 (tensorObj a c))
          (tensorHom (rightUnitor a).inv (𝟙 c)) (𝟙 (tensorObj a c)))
      (compTensorRight _ μ c ≪≫ tensorIso r (Iso.refl _)).hom
      (𝟙 _ ⊗≫ ((compTensorLeft a (leftUnitor c).inv (tensorHom i (𝟙 c))).hom ▷
        Forest.pantsHead μ c ≫ (Forest.pantsRightUnit r c).hom) ⊗≫ 𝟙 _) := by
  convert isNatural_rightUnitAbsorb (associator a Canon.SymmetricMonoidalBicategoryData.unit c)
    (WeakInverse.tensorLeft a (.ofEquivalence (leftUnitor c))) (associator a a c)
    ((WeakInverse.ofEquivalence (rightUnitor a)).tensorRight c) (associatorNatSecond a i c)
    (by
      convert isZigzag_cancelTensorRight (Canon.isZigzag_equivalence_inv (rightUnitor a)) c using 1
      ext
      simp [cancelTensorRight])
    (middleUnit a c) (compTensorRight _ μ c ≪≫ tensorIso r (Iso.refl _)) (tensorLeftUnitorInv a c)
    ?_ using 1
  · rw [Forest.pantsRightUnit]
    generalize tensorLeftUnitorInv a c = τ
    generalize compTensorLeft a (leftUnitor c).inv (tensorHom i (𝟙 c)) = L
    generalize associatorNatSecond a i c = n
    generalize compTensorRight (tensorHom (𝟙 a) i) μ c ≪≫ tensorIso r (Iso.refl (𝟙 c)) = Φ
    generalize ((WeakInverse.ofEquivalence (rightUnitor a)).tensorRight c).unit = U
    dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso,
      Forest.pantsHead]
    calc _ = 𝟙 _ ⊗≫ (L.hom ≫ L.inv) ▷ ((associator a a c).inv ≫ tensorHom μ (𝟙 c)) ⊗≫
          (τ.hom ▷ (tensorHom (𝟙 a) (tensorHom i (𝟙 c)) ≫
              (associator a a c).inv ≫ tensorHom μ (𝟙 c)) ⊗≫
            tensorHom (rightUnitor a).hom (𝟙 c) ◁ n.inv ▷
              ((associator a a c).inv ≫ tensorHom μ (𝟙 c)) ⊗≫
            (tensorHom (rightUnitor a).hom (𝟙 c) ≫ tensorHom (tensorHom (𝟙 a) i) (𝟙 c)) ◁
              (associator a a c).unit.inv ▷ tensorHom μ (𝟙 c) ⊗≫
            tensorHom (rightUnitor a).hom (𝟙 c) ◁ Φ.hom ⊗≫ U.inv) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  · delta tensorLeftUnitorInv
    generalize middleUnit a c = μ'
    generalize WeakInverse.tensorLeft a (.ofEquivalence (leftUnitor c)) = D'
    dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
    bicategory

end

open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorId tensorHom tensorHom₂
  tensorIso tensorObj associatorNatSecond compTensorRight compTensorLeft comp₃TensorLeft
  associatorReadingIso readingAfterIso)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading PathReading)

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A new second circle multiplied into the first disappears by `ρ`. -/
def rightUnitHead (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.cons letter (.of (.cup L))) (.cons (.of (.pants L)) (.nil _))) ≅
      pathValue D (.nil (letter :: L)) :=
  whiskerLeftIso _ (ρ_ _) ≪≫
    whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (cupLayerIso D L)) _ ≪≫
      whiskerLeftIso _ (pantsLayerIso D L) ≪≫
        Forest.pantsRightUnit D.rightUnit (nest (letterValue D) L)

open Canon.SymmetricMonoidalBicategoryData in
/-- `ρ` matches its cell at the head. -/
theorem matches_rightUnitHead (h : D.RigidityLaw) (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches
      (f := .comp (.tensor (.id circle) (.of GeneratorHom.cup)) (.of .pants))
      (g := .rightUnitorInv circle) D.rightUnit.hom L (rightUnitHead D L).hom := by
  have h0 := PathReading.isCompatible_id_tensor (cupReading D) (letter : PUnit.{u + 1}) L
  have hE : (cupReading D).square L = BicatSquare.changeSides (Iso.refl _)
      (ρ_ _).symm (BicatSquare.equivalenceSquare (leftUnitor (nest (letterValue D) L))
        (tensorHom D.unit (𝟙 (nest (letterValue D) L)))
        (Word.reading (letterValue D) circle L)) := by
    ext
    simp only [cupReading, headSquare, BicatSquare.equivalenceSquare]
    dsimp [Word.readingInverse, Canon.WeakInverse.ofEquivalence, whiskerLeftIso, whiskerRightIso]
    bicategory
  have hS := BicatSquare.isCompatible_refl ((cupReading D).square L)
  nth_rw 2 [hE] at hS
  have h1 := ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 D.obj))).tensor hS).changeSides
    (Iso.refl _)
    (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter ((cupReading D).path L)).symm
  erw [BicatSquare.tensor_id_changeSides, tensorIso_refl] at h1
  erw [BicatSquare.changeSides_changeSides, Iso.refl_trans,
    tensorIso_rightUnitor_trans_compTensorLeft] at h1
  have h01 := h0.trans (h1.pasteLeft (associatorNatSecond D.obj D.unit (nest (letterValue D) L)))
  have h3 := isCompatible_paste_unitInsertion
    (associatorNatSecond D.obj D.unit (nest (letterValue D) L))
    (Canon.WeakInverse.tensorLeft D.obj (.ofEquivalence (leftUnitor
      (nest (letterValue D) L)))).unit
    (X := tensorHom (𝟙 D.obj) (Word.reading (letterValue D) circle L))
    (tensorId D.obj _) (comp₃TensorLeft D.obj (leftUnitor (nest (letterValue D) L)).inv
      (tensorHom D.unit (𝟙 (nest (letterValue D) L))) (Word.reading (letterValue D) circle L))
    (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (BicatSquare.equivalenceSquare
      (leftUnitor (nest (letterValue D) L))
      (tensorHom D.unit (𝟙 (nest (letterValue D) L))) (Word.reading (letterValue D) circle L)))
    (J := (ρ_ _).symm)
    (tensor_id_equivalenceSquare D.obj (leftUnitor (nest (letterValue D) L))
      (tensorHom D.unit (𝟙 (nest (letterValue D) L))) (Word.reading (letterValue D) circle L))
  have h' := h01.trans h3
  have hS₁ := (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q)
    (show _ = readingAfterIso D.obj _ (nest (letterValue D) L)
        (leftUnitor (nest (letterValue D) L)).hom from by
      ext
      simp only [Iso.trans_hom, whiskerLeftIso_hom]
      rw [show (tensorIso (Iso.refl (𝟙 D.obj))
          (Iso.refl (Word.reading (letterValue D) Word.unit L))).hom = 𝟙 _ from tensor.map₂_id _]
      erw [Bicategory.whiskerLeft_id, Category.comp_id, Category.comp_id])
    (show _ = associatorReadingIso D.obj D.obj (nest (letterValue D) L) from by
      ext
      simp only [readingAfterIso, associatorReadingIso, Iso.trans_hom, whiskerLeftIso_hom]
      rw [show (tensorIso (Iso.refl (𝟙 D.obj))
          (Iso.refl (Word.reading (letterValue D) circle L))).hom = 𝟙 _ from tensor.map₂_id _]
      erw [Bicategory.whiskerLeft_id, Category.comp_id]
      dsimp only [Word.reading, Word.flatten, Word.eval, nest, letterValue, letter]
      rw [Bicategory.whiskerLeft_comp, Category.assoc])).mp h'
  have hA := (hS₁.comp (isCompatible_headSquare_pair D circle D.mul L)).changeSides
    (compTensorRight _ _ _)
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (Layers.lift letter ((cupReading D).path L)) ((pantsReading D).path L)).symm
  have hB := PathReading.isCompatible_rightUnitorInv (G := RibbonLayer)
    (layerHom := fun f => layerValue D f) (obj := letterValue D) (letter : PUnit.{u + 1}) L
  change BicatSquare.IsNatural (BicatSquare.changeSides (compTensorRight _ _ _) _
    (BicatSquare.comp _ _)) _ _ _
  refine BicatSquare.IsNatural.congr hA.symm hB.symm ?_
  refine isNatural_changeSides_pair
    (isNatural_pantsRightUnit D.rightUnit (nest (letterValue D) L)) ?_ ?_
  · rfl
  · refine Eq.trans ?_ ((cancel_twoLayers
      (compTensorLeft D.obj
        (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).inv
        (tensorHom D.unit (𝟙 (nest (letterValue D) L))))
      (tensorIso (Iso.refl (𝟙 D.obj)) (cupLayerIso D L)) (pairReadingInvIso D L)
      (Forest.pantsRightUnit D.rightUnit (nest (letterValue D) L))).trans ?_)
    · refine congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) ?_ ?_) ?_
      · refine congrArg (fun t => t ▷ _) ?_
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (ρ_ _).inv) (comp₃TensorLeft_unit D.obj
          (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).inv
          (tensorHom D.unit (𝟙 (nest (letterValue D) L))))).trans (Category.assoc _ _ _))
      · rfl
      · rfl
    · generalize compTensorLeft D.obj
          (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).inv
          (tensorHom D.unit (𝟙 (nest (letterValue D) L))) = C
      generalize Forest.pantsRightUnit D.rightUnit (nest (letterValue D) L) = X
      dsimp [Forest.pantsHead]
      bicategory

variable {D} {K : CellClass.{w, v, u₁, u} D} {h : D.RigidityLaw}

/-- `ρ` is matched by its cell at the head. -/
theorem isMatchedParagraph_rho (hK : ∀ L, K (rightUnitHead D L).hom) :
    IsMatchedParagraph K h (.ofGen RibbonGen₂.rho) := fun L => by
  refine ⟨_, hK L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.rho)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.rho).trans (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    HEq.rfl))
  exact e ▸ matches_rightUnitHead D h L

/-- `ρ⁻¹` is matched by the inverse cell at the head. -/
theorem isMatchedParagraph_rhoInv (hK : ∀ L, K (rightUnitHead D L).inv) :
    IsMatchedParagraph K h (.ofGen RibbonGen₂.rhoInv) := fun L => by
  refine ⟨_, hK L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.rhoInv)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.rhoInv).trans (heq_normCell D _ rfl rfl
    HEq.rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  exact e ▸ (matches_rightUnitHead D h L).inv

end BordismPresentation.Push
