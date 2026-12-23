import Canon.Lemmas.DouglasReutter.Strictification.Duals
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.TensorCat.ExactPairing

/-!
# The pairings of signed words

The pairing of a tensor product of signed words is the tensor product of the pairings, and the
pairing of a dual word is the pairing of the word turned around by the braiding and the twist.
For a ribbon structure the turned coevaluation is the coevaluation followed by the twist and the
braiding, and closing a crossing of a word with itself gives the twist.

## Main results

* `DouglasReutter.SignedWord.pairing_tensor`, `DouglasReutter.SignedWord.pairing_dual`.
* `Pivotal.twistedSwap_loop`: the closed crossing is the twist.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

namespace Pivotal

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- A pairing of two objects is a pairing of any two objects equal to them. -/
@[instance_reducible]
def castPairing {X X' Y Y' : D} (hX : X = X') (hY : Y = Y') (p : ExactPairing X Y) :
    ExactPairing X' Y' :=
  hX ▸ hY ▸ p

/-- Transporting along reflexivity does nothing. -/
theorem castPairing_refl {X Y : D} (hX : X = X) (hY : Y = Y) (p : ExactPairing X Y) :
    castPairing hX hY p = p :=
  rfl

/-- Two transports of a pairing are one. -/
theorem castPairing_castPairing {X X' X'' Y Y' Y'' : D} (hX : X = X') (hY : Y = Y')
    (hX' : X' = X'') (hY' : Y' = Y'') (p : ExactPairing X Y) :
    castPairing hX' hY' (castPairing hX hY p) = castPairing (hX.trans hX') (hY.trans hY') p := by
  subst hX hY hX' hY'
  rfl

/-- The evaluation of a transported pairing. -/
theorem castPairing_evaluation {X X' Y Y' : D} (hX : X = X') (hY : Y = Y')
    (p : ExactPairing X Y) :
    @ExactPairing.evaluation _ _ _ X' Y' (castPairing hX hY p) =
      (eqToHom hY.symm ⊗ₘ eqToHom hX.symm) ≫ @ExactPairing.evaluation _ _ _ X Y p := by
  subst hX hY
  simp

/-- The coevaluation of a transported pairing. -/
theorem castPairing_coevaluation {X X' Y Y' : D} (hX : X = X') (hY : Y = Y')
    (p : ExactPairing X Y) :
    @ExactPairing.coevaluation _ _ _ X' Y' (castPairing hX hY p) =
      @ExactPairing.coevaluation _ _ _ X Y p ≫ (eqToHom hX ⊗ₘ eqToHom hY) := by
  subst hX hY
  simp

/-- A pairing is determined by its evaluation. -/
theorem pairing_ext {X Y : D} (p p' : ExactPairing X Y)
    (h : @ExactPairing.evaluation _ _ _ X Y p = @ExactPairing.evaluation _ _ _ X Y p') :
    p = p' := by
  have h' := ExactPairing.coevaluation_eq_of_evaluation_eq p p' h
  cases p
  cases p'
  congr

/-- The tensor product of transported pairings is a transport of the tensor product. -/
theorem tensor_castPairing {X X' Y Y' U U' V V' : D} (hX : X = X') (hY : Y = Y') (hU : U = U')
    (hV : V = V') (p : ExactPairing X Y) (q : ExactPairing U V) :
    @ExactPairing.tensor D _ _ X' U' Y' V' (castPairing hX hY p) (castPairing hU hV q) =
      castPairing (by rw [hX, hU]) (by rw [hY, hV])
        (@ExactPairing.tensor D _ _ X U Y V p q) := by
  subst hX hY hU hV
  rfl

/-- The evaluations of the two bracketings of the tensor product of three pairings. -/
theorem tensor_assoc_evaluation {X₁ X₂ X₃ Y₁ Y₂ Y₃ : D} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] [ExactPairing X₃ Y₃] :
    ε_ ((X₁ ⊗ X₂) ⊗ X₃) (Y₃ ⊗ (Y₂ ⊗ Y₁)) =
      ((α_ Y₃ Y₂ Y₁).inv ⊗ₘ (α_ X₁ X₂ X₃).hom) ≫ ε_ (X₁ ⊗ (X₂ ⊗ X₃)) ((Y₃ ⊗ Y₂) ⊗ Y₁) := by
  simp only [ExactPairing.tensor_evaluation]
  monoidal

/-- When the associators are identifications, the tensor product of three pairings does not
depend on the bracketing, up to these identifications. -/
theorem castPairing_tensor_assoc {X₁ X₂ X₃ Y₁ Y₂ Y₃ : D} (p₁ : ExactPairing X₁ Y₁)
    (p₂ : ExactPairing X₂ Y₂) (p₃ : ExactPairing X₃ Y₃)
    (hX : X₁ ⊗ (X₂ ⊗ X₃) = (X₁ ⊗ X₂) ⊗ X₃) (hY : (Y₃ ⊗ Y₂) ⊗ Y₁ = Y₃ ⊗ (Y₂ ⊗ Y₁))
    (hα : (α_ X₁ X₂ X₃).hom = eqToHom hX.symm) (hα' : (α_ Y₃ Y₂ Y₁).inv = eqToHom hY.symm) :
    castPairing hX hY (@ExactPairing.tensor D _ _ X₁ (X₂ ⊗ X₃) Y₁ (Y₃ ⊗ Y₂) p₁
        (@ExactPairing.tensor D _ _ X₂ X₃ Y₂ Y₃ p₂ p₃)) =
      @ExactPairing.tensor D _ _ (X₁ ⊗ X₂) X₃ (Y₂ ⊗ Y₁) Y₃
        (@ExactPairing.tensor D _ _ X₁ X₂ Y₁ Y₂ p₁ p₂) p₃ := by
  apply pairing_ext
  rw [castPairing_evaluation, ← hα, ← hα', tensor_assoc_evaluation]

/-- The evaluation of the tensor product with the pairing of the unit object. -/
theorem tensor_unit_evaluation {X Y : D} [ExactPairing X Y] :
    ε_ (X ⊗ 𝟙_ D) (𝟙_ D ⊗ Y) = ((λ_ Y).hom ⊗ₘ (ρ_ X).hom) ≫ ε_ X Y := by
  have h : ε_ (𝟙_ D) (𝟙_ D) = (ρ_ (𝟙_ D)).hom := rfl
  rw [ExactPairing.tensor_evaluation, h]
  monoidal

/-- The evaluation of the tensor product of the pairing of the unit object with a pairing. -/
theorem unit_tensor_evaluation {X Y : D} [ExactPairing X Y] :
    ε_ (𝟙_ D ⊗ X) (Y ⊗ 𝟙_ D) = ((ρ_ Y).hom ⊗ₘ (λ_ X).hom) ≫ ε_ X Y := by
  have h : ε_ (𝟙_ D) (𝟙_ D) = (ρ_ (𝟙_ D)).hom := rfl
  rw [ExactPairing.tensor_evaluation, h]
  monoidal

/-- The mate for two pairings transported in their second objects. -/
theorem rightMate_castPairing {X X' X'' Y Y' Y'' : D} (hX : X' = X'') (hY : Y' = Y'')
    (p : ExactPairing X X') (q : ExactPairing Y Y') (f : X ⟶ Y) :
    @rightMate D _ _ X X'' Y Y'' (castPairing rfl hX p) (castPairing rfl hY q) f =
      eqToHom hY.symm ≫ @rightMate D _ _ X X' Y Y' p q f ≫ eqToHom hX := by
  subst hX hY
  simp

variable [BraidedCategory D]

/-- For a natural automorphism of the identity, the mate for the turned pairings of the mate of
a morphism is the morphism. -/
theorem rightMate_rightMate_twistedSwap (θ : 𝟭 D ≅ 𝟭 D) (X X' Y Y' : D) [ExactPairing X X']
    [ExactPairing Y Y'] (f : X ⟶ Y) :
    @rightMate D _ _ Y' Y X' X (twistedSwap Y Y' (θ.app Y)) (twistedSwap X X' (θ.app X))
      (rightMate X X' Y Y' f) = f := by
  have h : (θ.app X).hom ≫ f = f ≫ (θ.app Y).hom := (θ.hom.naturality f).symm
  rw [show rightMate X X' Y Y' f = _ from matesAgree_twistedSwap X X' Y Y' _ _ f h]
  exact @rightMate_leftMate D _ _ Y' Y X' X (twistedSwap Y Y' (θ.app Y))
    (twistedSwap X X' (θ.app X)) f

variable [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D}

omit [RightRigidCategory D] in
/-- The evaluation absorbs the twist of the tensor product of the two objects. -/
theorem app_tensor_comp_evaluation (hθ : IsTwist θ) (X Y : D) [ExactPairing X Y] :
    θ.hom.app (Y ⊗ X) ≫ ε_ X Y = ε_ X Y := by
  have h := θ.hom.naturality (ε_ X Y)
  simp only [Functor.id_map, Functor.id_obj] at h
  rw [hθ.app_unit, Category.comp_id] at h
  exact h.symm

omit [RightRigidCategory D] in
/-- The coevaluation absorbs the twist of the tensor product of the two objects. -/
theorem coevaluation_comp_app_tensor (hθ : IsTwist θ) (X Y : D) [ExactPairing X Y] :
    η_ X Y ≫ θ.hom.app (X ⊗ Y) = η_ X Y := by
  have h := θ.hom.naturality (η_ X Y)
  simp only [Functor.id_map, Functor.id_obj] at h
  rw [hθ.app_unit, Category.id_comp] at h
  exact h

omit [RightRigidCategory D] in
/-- Turning a pairing around twice gives it back. -/
theorem twistedSwap_twistedSwap (hθ : IsTwist θ) {X Y : D} (p : ExactPairing X Y) :
    @twistedSwap D _ _ _ Y X (@twistedSwap D _ _ _ X Y p (θ.app X)) (θ.app Y) = p := by
  apply pairing_ext
  rw [twistedSwap_evaluation]
  dsimp only [swapEvaluation]
  rw [twistedSwap_evaluation]
  dsimp only [swapEvaluation, Iso.app_hom, Functor.id_obj]
  have h := app_tensor_comp_evaluation hθ X Y
  rw [hθ Y X] at h
  calc
    _ = ((θ.hom.app Y ▷ X ≫ (β_ Y X).hom) ≫ θ.hom.app X ▷ Y) ≫ (β_ X Y).hom ≫ ε_ X Y := by
      simp
    _ = ((β_ Y X).hom ≫ (X ◁ θ.hom.app Y ≫ θ.hom.app X ▷ Y ≫ (β_ X Y).hom)) ≫ ε_ X Y := by
      simp
    _ = ((β_ Y X).hom ≫ (β_ X Y).hom ≫ (θ.hom.app Y ⊗ₘ θ.hom.app X)) ≫ ε_ X Y := by
      have hn := braiding_naturality (θ.hom.app X) (θ.hom.app Y)
      dsimp only [Functor.id_obj] at hn
      rw [← hn]
      simp only [tensorHom_def', Category.assoc]
    _ = _ := by
      simpa using h

omit [RightRigidCategory D] in
/-- Turning the tensor product of two pairings around gives the tensor product of the turned
pairings, in the opposite order. -/
theorem twistedSwap_tensor (hθ : IsTwist θ) {X X' Y Y' : D} (p : ExactPairing X X')
    (q : ExactPairing Y Y') :
    @ExactPairing.tensor D _ _ Y' X' Y X (@twistedSwap D _ _ _ Y Y' q (θ.app Y))
        (@twistedSwap D _ _ _ X X' p (θ.app X)) =
      @twistedSwap D _ _ _ (X ⊗ Y) (Y' ⊗ X') (@ExactPairing.tensor D _ _ X Y X' Y' p q)
        (θ.app (X ⊗ Y)) := by
  have hm : (θ.app (X ⊗ Y)).hom = monodromy X Y ≫ ((θ.app X).hom ⊗ₘ (θ.app Y).hom) :=
    (hθ X Y).trans (by simp [monodromy])
  have h := matesAgree_twistedSwap_tensor X X' Y Y' (Y' ⊗ X') (θ.app X) (θ.app Y)
    (θ.app (X ⊗ Y)) hm
  let a := @twistedSwap D _ _ _ (X ⊗ Y) (Y' ⊗ X') inferInstance (θ.app (X ⊗ Y))
  let b := @ExactPairing.tensor D _ _ Y' X' Y X (twistedSwap Y Y' (θ.app Y))
    (twistedSwap X X' (θ.app X))
  apply pairing_ext
  have hid : rightMate (X ⊗ Y) (Y' ⊗ X') (X ⊗ Y) (Y' ⊗ X') (𝟙 (X ⊗ Y)) = 𝟙 (Y' ⊗ X') := by
    apply eq_of_whiskerRight_comp_evaluation_eq (X := X ⊗ Y) (X' := Y' ⊗ X')
    rw [rightMate_evaluation (X ⊗ Y) (Y' ⊗ X') (X ⊗ Y) (Y' ⊗ X') (𝟙 (X ⊗ Y)),
      whiskerLeft_id, id_whiskerRight]
  have h' := @leftMate_evaluation D _ _ (X ⊗ Y) (Y' ⊗ X') (X ⊗ Y) (Y' ⊗ X') a b (𝟙 (X ⊗ Y))
  have h'' : @leftMate D _ _ (X ⊗ Y) (Y' ⊗ X') (X ⊗ Y) (Y' ⊗ X') a b (𝟙 (X ⊗ Y)) =
      𝟙 (Y' ⊗ X') := h.symm.trans hid
  rw [h'', whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.id_comp] at h'
  exact h'.symm

/-- For a ribbon structure the turned coevaluation is the coevaluation, the twist and the
braiding. -/
theorem twistedSwap_coevaluation_eq_of_isRibbon (hθ : IsRibbon θ) (X Y : D) [ExactPairing X Y] :
    @ExactPairing.coevaluation D _ _ Y X (twistedSwap X Y (θ.app X)) =
      η_ X Y ≫ θ.hom.app X ▷ Y ≫ (β_ X Y).hom := by
  rw [twistedSwap_coevaluation]
  have h1 := coevaluation_comp_app_tensor hθ.1 X Y
  rw [hθ.1 X Y] at h1
  have h2 : η_ X Y ≫ X ◁ θ.hom.app Y = η_ X Y ≫ θ.hom.app X ▷ Y := by
    rw [← hθ.rightMate_app X Y]
    exact coevaluation_rightMate X Y X Y _
  have e : (θ.hom.app X ⊗ₘ θ.hom.app Y) =
      X ◁ θ.hom.app Y ≫ θ.hom.app X ▷ Y := tensorHom_def' _ _
  dsimp only [Functor.id_obj] at h1 h2 e ⊢
  have hn : (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) =
      X ◁ θ.hom.app Y ≫ θ.hom.app X ▷ Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
    have h := monodromy_naturality_right X (θ.hom.app Y)
    have h' := monodromy_naturality_left (θ.hom.app X) Y
    dsimp only [monodromy, Functor.id_obj] at h h'
    simp only [Category.assoc] at h h'
    rw [e, h', reassoc_of% h]
  rw [hn, ← Category.assoc, h2, Category.assoc] at h1
  have h3 : (η_ X Y ≫ θ.hom.app X ▷ Y ≫ (β_ X Y).hom) ≫ Y ◁ θ.hom.app X ≫ (β_ Y X).hom =
      η_ X Y := by
    refine Eq.trans ?_ h1
    simp
  have h4 : η_ X Y ≫ (β_ Y X).inv ≫ Y ◁ (θ.app X).inv =
      η_ X Y ≫ θ.hom.app X ▷ Y ≫ (β_ X Y).hom := by
    conv_lhs => rw [← h3]
    simp
  simpa using h4

/-- Closing the crossing of an object with itself on the left gives its twist. -/
theorem twistedSwap_loop (hθ : IsRibbon θ) (X Y : D) [ExactPairing X Y] :
    (λ_ X).inv ≫ @ExactPairing.coevaluation D _ _ Y X (twistedSwap X Y (θ.app X)) ▷ X ≫
        (α_ Y X X).hom ≫ Y ◁ (β_ X X).hom ≫ (α_ Y X X).inv ≫ ε_ X Y ▷ X ≫ (λ_ X).hom =
      θ.hom.app X := by
  rw [twistedSwap_coevaluation_eq_of_isRibbon hθ X Y]
  dsimp only [Functor.id_obj]
  have h1 : (β_ X Y).hom ▷ X ≫ (α_ Y X X).hom ≫ Y ◁ (β_ X X).hom ≫ (α_ Y X X).inv ≫
      ε_ X Y ▷ X ≫ (λ_ X).hom =
      (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom := by
    have h := braiding_naturality_right X (ε_ X Y)
    rw [braiding_tensor_right_hom] at h
    rw [← braiding_leftUnitor, ← Category.assoc (X ◁ ε_ X Y), h]
    simp
  calc
    _ = (λ_ X).inv ≫ (η_ X Y ≫ θ.hom.app X ▷ Y) ▷ X ≫ ((β_ X Y).hom ▷ X ≫ (α_ Y X X).hom ≫
          Y ◁ (β_ X X).hom ≫ (α_ Y X X).inv ≫ ε_ X Y ▷ X ≫ (λ_ X).hom) := by
      simp only [comp_whiskerRight, Category.assoc]
    _ = 𝟙 _ ⊗≫ η_ X Y ▷ X ⊗≫ ((show X ⟶ X from θ.hom.app X) ▷ (Y ⊗ X) ≫ X ◁ ε_ X Y) ⊗≫ 𝟙 _ := by
      dsimp only [Functor.id_obj]
      rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ⊗≫ (show X ⟶ X from θ.hom.app X) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Pivotal

namespace DouglasReutter.SignedWord

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The chosen right duals of the words. -/
@[instance_reducible]
noncomputable def rightRigid : RightRigidCategory (SignedWord C) where
  rightDual w := @HasRightDual.mk _ _ _ w (dual w) (pairing θ w)

variable {θ}

/-- A ribbon structure of the category gives one of the words, for the chosen duals. -/
theorem isRibbon_twist (hθ : IsRibbon θ) :
    @IsRibbon _ _ _ _ (rightRigid θ) (twist θ) := by
  let _ := rightRigid θ
  refine ⟨isTwist_twist hθ.1, fun w => ?_⟩
  apply Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := w) (X' := (wᘁ : SignedWord C))
  exact (rightAdjointMate_comp_evaluation _).trans
    (twist_whiskerRight_evaluation hθ w (wᘁ : SignedWord C)).symm

omit [BraidedCategory C] in
/-- The associator of three words as an identification. -/
theorem associator_hom_eq (u v w : SignedWord C) :
    (α_ u v w).hom = eqToHom (SignedWord.ext (List.append_assoc _ _ _)) :=
  rfl

omit [BraidedCategory C] in
/-- The left unitor of a word as an identification. -/
theorem leftUnitor_hom_eq (w : SignedWord C) :
    (λ_ w).hom = eqToHom (SignedWord.ext (List.nil_append _)) :=
  rfl

omit [BraidedCategory C] in
/-- The right unitor of a word as an identification. -/
theorem rightUnitor_hom_eq (w : SignedWord C) :
    (ρ_ w).hom = eqToHom (SignedWord.ext (List.append_nil _)) :=
  rfl

omit [BraidedCategory C] in
/-- The tensor product of two identifications is an identification. -/
theorem eqToHom_tensorHom_eqToHom {u u' w w' : SignedWord C} (h : u = u') (h' : w = w') :
    eqToHom h ⊗ₘ eqToHom h' = eqToHom (by rw [h, h']) := by
  subst h h'
  simp

/-- The pairing of a one-letter word is the pairing of its letter. -/
theorem listPairing_singleton (a : C × Bool) : listPairing θ [a] = letterPairing θ a := by
  apply Pivotal.pairing_ext
  let _ := letterPairing θ a
  refine (Pivotal.tensor_unit_evaluation (D := SignedWord C) (X := (⟨[a]⟩ : SignedWord C))
    (Y := ⟨[flipLetter a]⟩)).trans ?_
  change (𝟙 (⟨[flipLetter a]⟩ : SignedWord C) ⊗ₘ 𝟙 (⟨[a]⟩ : SignedWord C)) ≫ _ = _
  rw [id_tensorHom_id]
  exact Category.id_comp _

/-- The pairing of a concatenation of lists is the tensor product of their pairings. -/
theorem listPairing_append : ∀ l l' : List (C × Bool),
    listPairing θ (l ++ l') = Pivotal.castPairing rfl (SignedWord.ext (dualList_append l l').symm)
      (@ExactPairing.tensor (SignedWord C) _ _ ⟨l⟩ ⟨l'⟩ ⟨dualList l⟩ ⟨dualList l'⟩
        (listPairing θ l) (listPairing θ l'))
  | [], l' => by
    apply Pivotal.pairing_ext
    rw [Pivotal.castPairing_evaluation]
    let _ := listPairing θ l'
    change ε_ (⟨l'⟩ : SignedWord C) ⟨dualList l'⟩ =
      _ ≫ ε_ (𝟙_ (SignedWord C) ⊗ ⟨l'⟩) ((⟨dualList l'⟩ : SignedWord C) ⊗ 𝟙_ _)
    rw [Pivotal.unit_tensor_evaluation]
    rw [rightUnitor_hom_eq, leftUnitor_hom_eq, eqToHom_tensorHom_eqToHom,
      eqToHom_tensorHom_eqToHom]
    exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm
  | a :: l, l' => by
    have ih := listPairing_append l l'
    change @ExactPairing.tensor (SignedWord C) _ _ ⟨[a]⟩ ⟨l ++ l'⟩ ⟨[flipLetter a]⟩
      ⟨dualList (l ++ l')⟩ (letterPairing θ a) (listPairing θ (l ++ l')) = _
    rw [ih]
    refine (Pivotal.tensor_castPairing rfl rfl rfl _ (letterPairing θ a) _).trans ?_
    refine Eq.trans ?_ (congrArg (Pivotal.castPairing _ _)
      (Pivotal.castPairing_tensor_assoc (letterPairing θ a) (listPairing θ l) (listPairing θ l')
        rfl (SignedWord.ext (List.append_assoc _ _ _)) rfl rfl))
    exact (Pivotal.castPairing_castPairing _ _ _ _ _).symm

/-- The pairing of a tensor product of words is the tensor product of their pairings. -/
theorem pairing_tensor (w w' : SignedWord C) :
    pairing θ (w ⊗ w') = Pivotal.castPairing rfl (dual_tensor w w').symm
      (@ExactPairing.tensor (SignedWord C) _ _ w w' (dual w) (dual w')
        (pairing θ w) (pairing θ w')) :=
  listPairing_append w.letters w'.letters

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- The opposite of the opposite of a letter is the letter. -/
theorem flipLetter_flipLetter (a : C × Bool) : flipLetter (flipLetter a) = a := by
  simp [flipLetter]

/-- The pairing of an opposite letter is the turned pairing of the letter. -/
theorem letterPairing_flip (hθ : IsTwist θ) : ∀ a : C × Bool,
    letterPairing θ (flipLetter a) = Pivotal.castPairing rfl
      (congrArg (fun b => (⟨[b]⟩ : SignedWord C)) (flipLetter_flipLetter a).symm)
      (@Pivotal.twistedSwap (SignedWord C) _ _ _ ⟨[a]⟩ ⟨[flipLetter a]⟩ (letterPairing θ a)
        ((twist θ).app _))
  | (X, true) => rfl
  | (X, false) => by
    let _ := rightRigid θ
    exact ((Pivotal.castPairing_refl _ _ _).trans
      (Pivotal.twistedSwap_twistedSwap (isTwist_twist hθ) (positivePairing X))).symm

/-- The pairing of a dual list is the turned pairing of the list. -/
theorem listPairing_dualList (hθ : IsTwist θ) : ∀ l : List (C × Bool),
    listPairing θ (dualList l) = Pivotal.castPairing rfl
      (SignedWord.ext (dualList_dualList l).symm)
      (@Pivotal.twistedSwap (SignedWord C) _ _ _ ⟨l⟩ ⟨dualList l⟩ (listPairing θ l)
        ((twist θ).app _))
  | [] => by
    apply Pivotal.pairing_ext
    rw [Pivotal.castPairing_evaluation, Pivotal.twistedSwap_evaluation]
    let _ := rightRigid θ
    change (ρ_ (𝟙_ (SignedWord C))).hom = (eqToHom rfl ⊗ₘ eqToHom rfl) ≫
      (twist θ).hom.app (𝟙_ _) ▷ 𝟙_ _ ≫ (β_ (𝟙_ _) (𝟙_ _)).hom ≫ (ρ_ (𝟙_ _)).hom
    rw [(isTwist_twist hθ).app_unit]
    simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp,
      braiding_tensorUnit_left, Category.assoc]
    rw [unitors_equal]
    simp
  | a :: l => by
    let _ := rightRigid θ
    have ih := listPairing_dualList hθ l
    change listPairing θ (dualList l ++ [flipLetter a]) = _
    rw [listPairing_append]
    have key : @ExactPairing.tensor (SignedWord C) _ _ ⟨dualList l⟩ ⟨[flipLetter a]⟩
        ⟨dualList (dualList l)⟩ ⟨[flipLetter (flipLetter a)]⟩ (listPairing θ (dualList l))
        (letterPairing θ (flipLetter a)) =
      Pivotal.castPairing rfl (congrArg₂ MonoidalCategory.tensorObj
          (congrArg (fun b => (⟨[b]⟩ : SignedWord C)) (flipLetter_flipLetter a).symm)
          (SignedWord.ext (dualList_dualList l).symm))
        (@Pivotal.twistedSwap (SignedWord C) _ _ _ ((⟨[a]⟩ : SignedWord C) ⊗ ⟨l⟩)
          ((⟨dualList l⟩ : SignedWord C) ⊗ ⟨[flipLetter a]⟩)
          (@ExactPairing.tensor (SignedWord C) _ _ ⟨[a]⟩ ⟨l⟩ ⟨[flipLetter a]⟩ ⟨dualList l⟩
            (letterPairing θ a) (listPairing θ l)) ((twist θ).app _)) := by
      rw [ih, letterPairing_flip hθ, Pivotal.tensor_castPairing,
        Pivotal.twistedSwap_tensor (isTwist_twist hθ)]
    refine (congrArg (Pivotal.castPairing _ _) (((congrArg _ (listPairing_singleton _)).trans
      key))).trans ?_
    exact Pivotal.castPairing_castPairing _ _ _ _ _

/-- The pairing of a dual word is the turned pairing of the word. -/
theorem pairing_dual (hθ : IsTwist θ) (w : SignedWord C) :
    pairing θ (dual w) = Pivotal.castPairing rfl (dual_dual w).symm
      (@Pivotal.twistedSwap (SignedWord C) _ _ _ w (dual w) (pairing θ w) ((twist θ).app w)) :=
  listPairing_dualList hθ w.letters

end DouglasReutter.SignedWord
