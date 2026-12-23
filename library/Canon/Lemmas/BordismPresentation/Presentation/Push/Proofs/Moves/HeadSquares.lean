/-
Squares at the head with their unit insertions and changed sides.
-/
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.BraidMove

/-!
# Squares with inserted units

General lemmas for reading composites of squares at the head: an inserted unit below a square,
changed sides of all factors of a move, a layer behind a letter, and the assembly of a move of two
layers.

## Main results

* `Push.isCompatible_paste_unitInsertion`, `Push.isNatural_changeSides_factors`,
  `Push.tensorLeft_layerIso`, `Push.move_twoLayers`.
-/

universe w v

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorId tensorHom tensorHom₂ tensorIso compTensorLeft
  comp₃TensorLeft)

noncomputable section

namespace BordismPresentation.Push

section
variable {M : Type*} [Bicategory M] {P P' Q Q' R Z' : M}

/-- A unit inserted below a square, with the identity below it read away. -/
theorem isCompatible_paste_unitInsertion {A : P ⟶ Q} {A' : P' ⟶ Q'} {F : P ⟶ P'} {G : Q ⟶ Q'}
    (n : BicatSquare A A' F G) {u : Q ⟶ R} {u₁ : R ⟶ Q} (η : 𝟙 Q ≅ u ≫ u₁) {X : Q' ⟶ Q'}
    (t : X ≅ 𝟙 Q') {Z : R ⟶ Q'} (γ : u₁ ≫ G ≫ X ≅ Z) (T : BicatSquare u X G Z) {Z₁ : R ⟶ Q'}
    (J : Z ≅ Z₁)
    (hT : T.hom = 𝟙 _ ⊗≫ η.hom ▷ (G ≫ X) ⊗≫ u ◁ γ.hom) :
    BicatSquare.IsCompatible
      (BicatSquare.paste n (BicatSquare.changeSides (Iso.refl _) J T))
      (BicatSquare.changeSides (Iso.refl _)
        (whiskerLeftIso u₁ ((ρ_ G).symm ≪≫ whiskerLeftIso G t.symm) ≪≫ γ ≪≫ J)
        (n ≪≫ whiskerLeftIso A ((λ_ G).symm ≪≫ whiskerRightIso η G ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm : BicatSquare (A ≫ u) A' F (u₁ ≫ G)))
      (Iso.refl _) (whiskerLeftIso A' t ≪≫ ρ_ A') := by
  dsimp [BicatSquare.IsCompatible, whiskerLeftIso, whiskerRightIso]
  rw [hT]
  calc _ = 𝟙 _ ⊗≫ ((F ≫ A') ◁ t.hom ≫ n.hom ▷ 𝟙 Q') ⊗≫
        A ◁ (η.hom ▷ (G ≫ 𝟙 Q') ≫ (u ≫ u₁) ◁ (G ◁ t.inv)) ⊗≫ A ◁ u ◁ (γ.hom ≫ J.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ X ⊗≫ A ◁ G ◁ (t.hom ≫ t.inv) ⊗≫ A ◁ η.hom ▷ (G ≫ X) ⊗≫
        A ◁ u ◁ (γ.hom ≫ J.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange η.hom]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end

section

variable {M : Type*} [Bicategory M]

/-- A move between two composites, with the sides of all factors changed. -/
theorem isNatural_changeSides_factors {X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₁ W₁ V₁ U₁ : M} {u : X₀ ⟶ Y₀}
    {v : X₁ ⟶ Y₁} {w : X₂ ⟶ Y₂} {f : X₀ ⟶ X₁} {g gA : Y₀ ⟶ Y₁} {f' : X₁ ⟶ X₂} {g' gB : Y₁ ⟶ Y₂}
    {v₁ : Z₁ ⟶ W₁} {v₂ : V₁ ⟶ U₁} {h : X₀ ⟶ Z₁} {k : Y₀ ⟶ W₁} {h₁ : Z₁ ⟶ V₁}
    {k₁ kA : W₁ ⟶ U₁} {h₂ : V₁ ⟶ X₂} {k₂ kB : U₁ ⟶ Y₂}
    {s₁ : BicatSquare u v f g} {s₂ : BicatSquare v w f' g'} {t₀ : BicatSquare u v₁ h k}
    {t₁ : BicatSquare v₁ v₂ h₁ k₁} {t₂ : BicatSquare v₂ w h₂ k₂}
    {q₁ : g ≅ gA} {q₂ : g' ≅ gB} {r₁ : k₁ ≅ kA} {r₂ : k₂ ≅ kB}
    {F : X₀ ⟶ X₂} {G : Y₀ ⟶ Y₂} {H : X₀ ⟶ X₂} {K : Y₀ ⟶ Y₂} {H' : Z₁ ⟶ X₂} {K' : W₁ ⟶ Y₂}
    {A : f ≫ f' ≅ F} {B : gA ≫ gB ≅ G} {A₂ : h₁ ≫ h₂ ≅ H'} {B₂ : kA ≫ kB ≅ K'}
    {A₁ : h ≫ H' ≅ H} {B₁ : k ≫ K' ≅ K} {η : f ≫ f' ⟶ h ≫ h₁ ≫ h₂}
    {θ : g ≫ g' ⟶ k ≫ k₁ ≫ k₂} {p' : F ⟶ H} {q' : G ⟶ K}
    (hn : BicatSquare.IsNatural (BicatSquare.comp s₁ s₂)
      (BicatSquare.comp t₀ (BicatSquare.comp t₁ t₂)) η θ)
    (hp : A.hom ≫ p' = η ≫ h ◁ A₂.hom ≫ A₁.hom)
    (hq : (q₁.hom ▷ g' ≫ gA ◁ q₂.hom ≫ B.hom) ≫ q' =
      θ ≫ k ◁ (r₁.hom ▷ k₂ ≫ kA ◁ r₂.hom ≫ B₂.hom) ≫ B₁.hom) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides A B (BicatSquare.comp
        (BicatSquare.changeSides (Iso.refl _) q₁ s₁) (BicatSquare.changeSides (Iso.refl _) q₂ s₂)))
      (BicatSquare.changeSides A₁ B₁ (BicatSquare.comp t₀ (BicatSquare.changeSides A₂ B₂
        (BicatSquare.comp (BicatSquare.changeSides (Iso.refl _) r₁ t₁)
          (BicatSquare.changeSides (Iso.refl _) r₂ t₂))))) p' q' := by
  rw [BicatSquare.comp_changeSides, BicatSquare.comp_changeSides,
    BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides,
    BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides]
  refine hn.changeSides ?_ ?_
  · simpa using hp
  · simpa using hq

end

open Canon.SymmetricMonoidalBicategoryData in
/-- A composite of two tensored on the left, with an identity appended. -/
theorem comp₃TensorLeft_unit {B : Type*} [Bicategory B] [Canon.SymmetricMonoidalBicategory B]
    (x : B) {p q r : B} (v₀ : p ⟶ q) (v₁ : q ⟶ r) :
    tensorHom (𝟙 x) v₀ ◁ ((ρ_ (tensorHom (𝟙 x) v₁)).inv ≫
        tensorHom (𝟙 x) v₁ ◁ (tensorId x r).inv) ≫ (comp₃TensorLeft x v₀ v₁ (𝟙 r)).hom =
      (compTensorLeft x v₀ v₁).hom ≫ tensorHom₂ (𝟙 _) (v₀ ◁ (ρ_ v₁).inv) := by
  have hn := Canon.HomFunctor.compTensorLeft_natural_right x v₀ (ρ_ v₁).inv
  have he := compTensorLeft_comp_id x v₁
  have hk : (ρ_ (tensorHom (𝟙 x) v₁)).inv ≫ tensorHom (𝟙 x) v₁ ◁ (tensorId x r).inv ≫
      (compTensorLeft x v₁ (𝟙 r)).hom = tensorHom₂ (𝟙 (𝟙 x)) (ρ_ v₁).inv := by
    have h := congrArg (fun t => (ρ_ (tensorHom (𝟙 x) v₁)).inv ≫ t ≫
      tensorHom₂ (𝟙 (𝟙 x)) (ρ_ v₁).inv) he
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Canon.HomFunctor.tensorHom₂_comp,
      Category.comp_id, Iso.hom_inv_id, Canon.HomFunctor.tensorHom₂_id] at h
    exact h
  rw [comp₃TensorLeft, Iso.trans_hom, whiskerLeftIso_hom, ← Category.assoc,
    ← Bicategory.whiskerLeft_comp, Category.assoc, hk]
  exact hn

open Canon.SymmetricMonoidalBicategoryData in
/-- A layer behind a letter, with its bracketing read away. -/
theorem tensorLeft_layerIso {B : Type*} [Bicategory B] [Canon.SymmetricMonoidalBicategory B]
    (x : B) {p q r : B} {v₀ v₀' : p ⟶ q} (v₁ : q ⟶ r) (K : v₀' ≅ v₀) :
    (whiskerLeftIso (tensorHom (𝟙 x) v₀) ((ρ_ (tensorHom (𝟙 x) v₁)).symm ≪≫
          whiskerLeftIso _ (tensorId x r).symm) ≪≫
      comp₃TensorLeft x v₀ v₁ (𝟙 r) ≪≫
        tensorIso (Iso.refl (𝟙 x)) (whiskerRightIso K.symm _ ≪≫ (ρ_ _).symm) ≪≫
          (whiskerLeftIso (tensorHom (𝟙 x) (v₀' ≫ v₁ ≫ 𝟙 r)) (tensorId x r).symm ≪≫
            compTensorLeft x (v₀' ≫ v₁ ≫ 𝟙 r) (𝟙 r)).symm).hom =
      (compTensorLeft x v₀ v₁).hom ≫
        (tensorIso (Iso.refl (𝟙 x))
          (whiskerRightIso K _ ≪≫ whiskerLeftIso v₀ (ρ_ v₁)).symm).hom ≫ (ρ_ _).inv := by
  have e₂ := congrArg Iso.hom (tensorIso_rightUnitor_trans_compTensorLeft x (v₀' ≫ v₁ ≫ 𝟙 r))
  have e₁ := comp₃TensorLeft_unit x v₀ v₁
  generalize (whiskerLeftIso (tensorHom (𝟙 x) (v₀' ≫ v₁ ≫ 𝟙 r)) (tensorId x r).symm ≪≫
    compTensorLeft x (v₀' ≫ v₁ ≫ 𝟙 r) (𝟙 r)).symm = E at e₂ ⊢
  rw [Iso.trans_hom, Iso.symm_hom] at e₂
  change tensorHom (𝟙 x) v₀ ◁ ((ρ_ (tensorHom (𝟙 x) v₁)).inv ≫
      tensorHom (𝟙 x) v₁ ◁ (tensorId x r).inv) ≫ (comp₃TensorLeft x v₀ v₁ (𝟙 r)).hom ≫
    (tensorIso (Iso.refl (𝟙 x)) (whiskerRightIso K.symm _ ≪≫ (ρ_ _).symm)).hom ≫ E.hom = _
  rw [← Category.assoc, e₁, Category.assoc, ← e₂]
  refine congrArg₂ CategoryStruct.comp rfl ?_
  rw [← Category.assoc]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ E.hom) ?_
  change tensorHom₂ (𝟙 (𝟙 x)) _ ≫ tensorHom₂ (𝟙 (𝟙 x)) _ =
    tensorHom₂ (𝟙 (𝟙 x)) _ ≫ tensorHom₂ (𝟙 (𝟙 x)) _
  rw [← Canon.HomFunctor.tensorHom₂_comp, ← Canon.HomFunctor.tensorHom₂_comp]
  refine congrArg (tensorHom₂ _) ?_
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

section

variable {M : Type*} [Bicategory M] {P₀ P₁ P₂ P₃ S : M} {X₁ a₁ : P₀ ⟶ P₁} {M₁ : P₁ ⟶ P₂}
  {X₂ b : P₂ ⟶ P₃} {M₂ : P₃ ⟶ S} {Lc Ts Z : P₀ ⟶ P₂}

/-- The assembly of a move of two layers from its parts. -/
theorem move_twoLayers (K₁ : X₁ ≅ a₁) (K₂ : X₂ ≅ b)
    (PA : Ts ≫ b ≫ M₂ ≅ (a₁ ≫ M₁) ≫ b ≫ M₂) (C : Lc ≅ Ts) (T : Ts ≅ Z) :
    (((whiskerLeftIso a₁ ((ρ_ M₁).symm ≪≫ whiskerLeftIso M₁ (Iso.refl (𝟙 P₂)).symm) ≪≫
          Iso.refl _ ≪≫ whiskerRightIso K₁.symm _ ≪≫ (ρ_ _).symm).hom ▷ (b ≫ M₂ ≫ 𝟙 S) ≫
        ((X₁ ≫ M₁ ≫ 𝟙 P₂) ≫ 𝟙 P₂) ◁ (whiskerRightIso K₂.symm _ ≪≫ (ρ_ _).symm).hom ≫
        (whiskerLeftIso (X₁ ≫ M₁ ≫ 𝟙 P₂) (λ_ ((X₂ ≫ M₂ ≫ 𝟙 S) ≫ 𝟙 S)).symm ≪≫
          (α_ _ _ _).symm).symm.hom) ≫
      ((whiskerLeftIso (X₁ ≫ M₁ ≫ 𝟙 P₂) (ρ_ (X₂ ≫ M₂ ≫ 𝟙 S)) ≪≫
          whiskerRightIso (whiskerRightIso K₁ _ ≪≫ whiskerLeftIso a₁ (ρ_ M₁)) _ ≪≫
          whiskerLeftIso (a₁ ≫ M₁) (whiskerRightIso K₂ _ ≪≫ whiskerLeftIso b (ρ_ M₂))) ≪≫
        PA.symm ≪≫ whiskerRightIso T (b ≫ M₂) ≪≫
        whiskerLeftIso Z ((whiskerRightIso K₂ _ ≪≫ whiskerLeftIso b (ρ_ M₂)).symm ≪≫
          (ρ_ _).symm)).hom) =
      (𝟙 ((a₁ ≫ M₁) ≫ b ≫ M₂ ≫ 𝟙 S) ⊗≫ (PA.inv ≫ C.inv ▷ (b ≫ M₂)) ▷ 𝟙 S ⊗≫
          𝟙 (𝟙 P₀ ≫ Lc ≫ b ≫ M₂ ≫ 𝟙 S)) ≫
        𝟙 P₀ ◁ ((C.hom ≫ T.hom ≫ (ρ_ Z).inv) ▷ (b ≫ M₂ ≫ 𝟙 S) ≫
          (Z ≫ 𝟙 P₂) ◁ (whiskerRightIso K₂.symm _ ≪≫ (ρ_ _).symm).hom ≫
          (whiskerLeftIso Z (λ_ ((X₂ ≫ M₂ ≫ 𝟙 S) ≫ 𝟙 S)).symm ≪≫ (α_ _ _ _).symm).symm.hom) ≫
        (λ_ (Z ≫ (X₂ ≫ M₂ ≫ 𝟙 S) ≫ 𝟙 S)).symm.symm.hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ K₁.inv ▷ (M₁ ≫ b ≫ M₂) ⊗≫
        ((X₁ ≫ M₁) ◁ K₂.inv ≫ (K₁.hom ▷ M₁) ▷ X₂) ▷ M₂ ⊗≫
        (a₁ ≫ M₁) ◁ K₂.hom ▷ M₂ ⊗≫ PA.inv ⊗≫ (T.hom ▷ b ≫ Z ◁ K₂.inv) ▷ M₂ ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (K₁.inv ≫ K₁.hom) ▷ (M₁ ≫ b ≫ M₂) ⊗≫
        (a₁ ≫ M₁) ◁ (K₂.inv ≫ K₂.hom) ▷ M₂ ⊗≫ PA.inv ⊗≫
        (T.hom ▷ b ≫ Z ◁ K₂.inv) ▷ M₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ PA.inv ⊗≫ (C.inv ≫ C.hom) ▷ (b ≫ M₂) ⊗≫
        (T.hom ▷ b ≫ Z ◁ K₂.inv) ▷ M₂ ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

end

end BordismPresentation.Push
