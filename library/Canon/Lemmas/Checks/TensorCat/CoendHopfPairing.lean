/-
The pairing of the coend of a braided category is a Hopf pairing.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.CoendPairingMul
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation

/-!
# The pairing of the coend is a Hopf pairing

The coend `F` of `X* ⊗ X` in a braided category has a product `m`, a coproduct `Δ`, a unit `u` and
a counit `e`, given on the legs `X* ⊗ X ⟶ F`.  The pairing `ω` of `TensorCat.IsRightCoendPairing`
turns the one structure into the other.

* `mul_pairing`: `ω ∘ (m ⊗ F) = ω ∘ (F ⊗ ω ⊗ F) ∘ (F ⊗ F ⊗ Δ)`.
* `pairing_mul`: `ω ∘ (F ⊗ m) = ω ∘ (F ⊗ ω ⊗ F) ∘ (Δ ⊗ F ⊗ F)`.
* `unit_pairing`: `ω ∘ (u ⊗ F) = e = ω ∘ (F ⊗ u)`.
-/

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

universe v u

namespace Checks.CoendHopfPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The loop of `A` around `R`, closed with `P` by `a`. -/
def loop {P A : C} (a : P ⊗ A ⟶ 𝟙_ C) (R : C) : (P ⊗ A) ⊗ R ⟶ R :=
  (α_ P A R).hom ≫ P ◁ ((β_ A R).hom ≫ (β_ R A).hom) ≫ (α_ P A R).inv ≫ a ▷ R ≫ (λ_ R).hom

/-- The linked pairing is a loop around the first strand of the second pair. -/
theorem linkedPairing_eq {P A R D : C} (a : P ⊗ A ⟶ 𝟙_ C) (c : R ⊗ D ⟶ 𝟙_ C) :
    linkedPairing a c = (α_ (P ⊗ A) R D).inv ≫ loop a R ▷ D ≫ c := by
  simp only [linkedPairing, doubleBraidingLink, loop, MonoidalCategory.tensorHom_def]
  monoidal

/-- The evaluation of a tensor product: first `P ⊗ A`, then `Q ⊗ B`. -/
def nest {P A Q B : C} (a : P ⊗ A ⟶ 𝟙_ C) (b : Q ⊗ B ⟶ 𝟙_ C) : (Q ⊗ P) ⊗ (A ⊗ B) ⟶ 𝟙_ C :=
  (α_ Q P (A ⊗ B)).hom ≫ Q ◁ ((α_ P A B).inv ≫ a ▷ B ≫ (λ_ B).hom) ≫ b

/-- The strand `Q`, `B` passes `R` and is closed by `b`. -/
def cap {Q B : C} (b : Q ⊗ B ⟶ 𝟙_ C) (R : C) : Q ⊗ R ⊗ B ⟶ R :=
  Q ◁ (β_ R B).hom ≫ (α_ Q B R).inv ≫ b ▷ R ≫ (λ_ R).hom

/-- A strand that passes `R` and a morphism `K : T ⊗ R ⟶ R` pass each other. -/
theorem braiding_comp_cap {T Q B R : C} (b : Q ⊗ B ⟶ 𝟙_ C) (K : T ⊗ R ⟶ R) :
    (α_ T Q (R ⊗ B)).inv ≫ (β_ T Q).hom ▷ (R ⊗ B) ≫ (α_ Q T (R ⊗ B)).hom ≫
        Q ◁ ((α_ T R B).inv ≫ K ▷ B) ≫ cap b R =
      T ◁ cap b R ≫ K := by
  have h1 : K ▷ B ≫ (β_ R B).hom = (β_ (T ⊗ R) B).hom ≫ B ◁ K :=
    BraidedCategory.braiding_naturality_left K B
  have h2 : (β_ T (Q ⊗ B)).hom ≫ b ▷ T = T ◁ b ≫ (β_ T (𝟙_ C)).hom :=
    (BraidedCategory.braiding_naturality_right T b).symm
  calc _ = 𝟙 _ ⊗≫ (β_ T Q).hom ▷ (R ⊗ B) ⊗≫ Q ◁ (K ▷ B ≫ (β_ R B).hom) ⊗≫ b ▷ R ⊗≫ 𝟙 _ := by
        simp only [cap]
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ T Q).hom ▷ (R ⊗ B) ≫ (Q ⊗ T) ◁ (β_ R B).hom) ⊗≫ Q ◁ (β_ T B).hom ▷ R ⊗≫
          ((Q ⊗ B) ◁ K ≫ b ▷ R) ⊗≫ 𝟙 _ := by
        rw [h1, BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ T ◁ Q ◁ (β_ R B).hom ⊗≫ ((β_ T (Q ⊗ B)).hom ≫ b ▷ T) ▷ R ⊗≫ K := by
        rw [← whisker_exchange, whisker_exchange b K, BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = _ := by
        rw [h2, braiding_tensorUnit_right]
        simp only [cap]
        monoidal

/-- The loop of the product of two strands is the loop of the one after that of the other. -/
theorem coendBraid_comp_loop {P A Q B : C} (a : P ⊗ A ⟶ 𝟙_ C) (b : Q ⊗ B ⟶ 𝟙_ C) (R : C) :
    coendBraid P A Q B ▷ R ≫ loop (nest a b) R =
      (α_ (P ⊗ A) (Q ⊗ B) R).hom ≫ (P ⊗ A) ◁ loop b R ≫ loop a R := by
  have hb : loop b R = (α_ Q B R).hom ≫ Q ◁ (β_ B R).hom ≫ cap b R := by
    simp only [loop, cap]
    monoidal
  calc coendBraid P A Q B ▷ R ≫ loop (nest a b) R
      = 𝟙 _ ⊗≫ ((β_ (P ⊗ A) Q).hom ▷ (B ⊗ R) ≫ (Q ⊗ P ⊗ A) ◁ (β_ B R).hom) ⊗≫
          Q ◁ P ◁ ((β_ A R).hom ≫ (β_ R A).hom) ▷ B ⊗≫
          Q ◁ ((P ⊗ A) ◁ (β_ R B).hom ≫ a ▷ (B ⊗ R)) ⊗≫ b ▷ R ⊗≫ 𝟙 _ := by
        simp only [coendBraid, loop, nest, doubleBraiding_tensor_left]
        monoidal
    _ = (α_ (P ⊗ A) (Q ⊗ B) R).hom ≫ (P ⊗ A) ◁ ((α_ Q B R).hom ≫ Q ◁ (β_ B R).hom) ≫
          (α_ (P ⊗ A) Q (R ⊗ B)).inv ≫ (β_ (P ⊗ A) Q).hom ▷ (R ⊗ B) ≫
          (α_ Q (P ⊗ A) (R ⊗ B)).hom ≫ Q ◁ ((α_ (P ⊗ A) R B).inv ≫ loop a R ▷ B) ≫ cap b R := by
        rw [← whisker_exchange, whisker_exchange a]
        simp only [loop, cap]
        monoidal
    _ = _ := by
        rw [braiding_comp_cap, hb, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]

/-- The strand `R` runs around `P ⊗ A`, which is closed by `a`. -/
def link {P A : C} (R : C) (a : P ⊗ A ⟶ 𝟙_ C) : R ⊗ (P ⊗ A) ⟶ R :=
  (α_ R P A).inv ≫ ((β_ R P).hom ≫ (β_ P R).hom) ▷ A ≫ (α_ R P A).hom ≫ R ◁ a ≫ (ρ_ R).hom

/-- The linked pairing runs the second strand of the first pair around the second pair. -/
theorem linkedPairing_eq_link {P A R D : C} (a : P ⊗ A ⟶ 𝟙_ C) (c : R ⊗ D ⟶ 𝟙_ C) :
    linkedPairing c a = (α_ R D (P ⊗ A)).hom ≫ R ◁ link D a ≫ c := by
  simp only [linkedPairing, doubleBraidingLink, link, MonoidalCategory.tensorHom_def']
  monoidal

/-- A strand that runs around a product runs around the one factor, then around the other. -/
theorem coendBraid_comp_link {P A Q B : C} (a : P ⊗ A ⟶ 𝟙_ C) (b : Q ⊗ B ⟶ 𝟙_ C) (R : C) :
    R ◁ coendBraid P A Q B ≫ link R (nest a b) =
      (α_ R (P ⊗ A) (Q ⊗ B)).inv ≫ link R a ▷ (Q ⊗ B) ≫ link R b := by
  have h : (β_ (R ⊗ (P ⊗ A)) Q).hom ≫ Q ◁ link R a = link R a ▷ Q ≫ (β_ R Q).hom :=
    (BraidedCategory.braiding_naturality_left (link R a) Q).symm
  calc _ = 𝟙 _ ⊗≫ R ◁ (β_ (P ⊗ A) Q).hom ▷ B ⊗≫ (β_ R Q).hom ▷ (P ⊗ A ⊗ B) ⊗≫
          Q ◁ ((β_ R P).hom ≫ (β_ P R).hom) ▷ (A ⊗ B) ⊗≫
          ((β_ Q R).hom ▷ (P ⊗ A) ≫ (R ⊗ Q) ◁ a) ▷ B ⊗≫ R ◁ b ⊗≫ 𝟙 _ := by
        simp only [link, nest, coendBraid, BraidedCategory.braiding_tensor_right_hom R Q P,
          BraidedCategory.braiding_tensor_left_hom Q P R]
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (R ⊗ (P ⊗ A)) Q).hom ≫ Q ◁ link R a) ▷ B ⊗≫ (β_ Q R).hom ▷ B ⊗≫
          R ◁ b ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, BraidedCategory.braiding_tensor_left_hom R (P ⊗ A) Q]
        simp only [link]
        monoidal
    _ = _ := by
        rw [h]
        simp only [link]
        monoidal

variable [RightRigidCategory C]

/-- The coproduct before the legs of the coend: the coevaluation of `X` between `X*` and `X`. -/
def comulLeg (X : C) : (Xᘁ : C) ⊗ X ⟶ ((Xᘁ : C) ⊗ X) ⊗ ((Xᘁ : C) ⊗ X) :=
  𝟙 _ ⊗≫ (Xᘁ : C) ◁ η_ X (Xᘁ : C) ▷ X ⊗≫ 𝟙 _

omit [BraidedCategory C] in
/-- The evaluation of `X ⊗ Y`, read on `Y* ⊗ X*`, is nested. -/
theorem tensor_evaluation (X Y : C) :
    (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) =
      nest (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : C)) := by
  have := @rightAdjointMate_comp_evaluation C _ _ (X ⊗ Y) (X ⊗ Y) _
    ⟨(Yᘁ : C) ⊗ (Xᘁ : C)⟩ (𝟙 _)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
  refine this.trans ?_
  rw [ExactPairing.tensor_evaluation]
  simp only [nest]
  monoidal

/-- A loop around the first of two strands that come from `X` and its coevaluation. -/
theorem comulLeg_comp_linkedPairing {P A : C} (a : P ⊗ A ⟶ 𝟙_ C) (Z : C) :
    (P ⊗ A) ◁ comulLeg Z ≫ (α_ _ _ _).inv ≫
        linkedPairing a (ε_ Z (Zᘁ : C)) ▷ ((Zᘁ : C) ⊗ Z) ≫ (λ_ _).hom =
      (α_ _ _ _).inv ≫ loop a (Zᘁ : C) ▷ Z := by
  calc _ = 𝟙 _ ⊗≫ (((P ⊗ A) ⊗ (Zᘁ : C)) ◁ η_ Z (Zᘁ : C) ≫
          loop a (Zᘁ : C) ▷ (Z ⊗ (Zᘁ : C))) ▷ Z ⊗≫ ε_ Z (Zᘁ : C) ▷ (Zᘁ : C) ▷ Z ⊗≫ 𝟙 _ := by
        simp only [comulLeg, linkedPairing_eq]; monoidal
    _ = 𝟙 _ ⊗≫ (loop a (Zᘁ : C) ▷ 𝟙_ C ⊗≫ ((Zᘁ : C) ◁ η_ Z (Zᘁ : C) ≫ (α_ _ _ _).inv ≫
          ε_ Z (Zᘁ : C) ▷ (Zᘁ : C))) ▷ Z ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation]; monoidal

/-- A strand of the second copy of `X` that runs around `P ⊗ A`. -/
theorem comulLeg_comp_linkedPairing' {P A : C} (a : P ⊗ A ⟶ 𝟙_ C) (X : C) :
    comulLeg X ▷ (P ⊗ A) ≫ (α_ _ _ _).hom ≫
        ((Xᘁ : C) ⊗ X) ◁ linkedPairing (ε_ X (Xᘁ : C)) a ≫ (ρ_ _).hom =
      (α_ _ _ _).hom ≫ (Xᘁ : C) ◁ link X a := by
  calc _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (η_ X (Xᘁ : C) ▷ (X ⊗ (P ⊗ A)) ≫
          (X ⊗ (Xᘁ : C)) ◁ link X a) ⊗≫ (Xᘁ : C) ◁ X ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
        simp only [comulLeg, linkedPairing_eq_link]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (𝟙_ C ◁ link X a ⊗≫ (η_ X (Xᘁ : C) ▷ X ≫ (α_ _ _ _).hom ≫
          X ◁ ε_ X (Xᘁ : C))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- Morphisms out of `(F ⊗ F) ⊗ F` are determined by their composites with the legs. -/
theorem triple_hom_ext {F : C} {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (h : IsRightDualCoend F i)
    {T : C} {a b : (F ⊗ F) ⊗ F ⟶ T}
    (hab : ∀ X Y Z : C, ((i X ⊗ₘ i Y) ⊗ₘ i Z) ≫ a = ((i X ⊗ₘ i Y) ⊗ₘ i Z) ≫ b) : a = b := by
  let _ : LeftRigidCategory C :=
    { leftDual := fun X => BraidedCategory.hasLeftDualOfHasRightDual (X := X) }
  let _ : RigidCategory C := {}
  refine h.isDualCoend_toLeftCoendLeg.triple_hom_ext fun L M Y => ?_
  simp only [toLeftCoendLeg, ← tensorHom_comp_tensorHom, Category.assoc, hab]

section Laws

variable {F : C} {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C}

/-- The pairing on two legs links their evaluations. -/
theorem legs_comp_pairing (h : IsRightCoendPairing F i ω) (X Y : C) :
    (i X ⊗ₘ i Y) ≫ ω = linkedPairing (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : C)) :=
  (h.2 X Y).trans (rightCoendPairingTangle_eq_linkedPairing X Y)

/-- The product of the coend against its coproduct. -/
theorem mul_pairing (h : IsRightCoendPairing F i ω) {m : F ⊗ F ⟶ F}
    (hm : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ m = coendBraid (Xᘁ : C) X (Yᘁ : C) Y ≫
      (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ i (X ⊗ Y))
    {Δ : F ⟶ F ⊗ F} (hΔ : ∀ X : C, i X ≫ Δ = comulLeg X ≫ (i X ⊗ₘ i X)) :
    m ▷ F ≫ ω = (α_ F F F).hom ≫
      F ◁ (F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω := by
  refine triple_hom_ext h.1 fun X Y Z => ?_
  have hω := legs_comp_pairing h
  have hinner : (i Y ⊗ₘ i Z) ≫ F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom =
      ((α_ _ _ _).inv ≫ loop (ε_ Y (Yᘁ : C)) (Zᘁ : C) ▷ Z) ≫ i Z := by
    have e1 : (i Y ⊗ₘ i Z) ≫ F ◁ Δ = ((Yᘁ : C) ⊗ Y) ◁ comulLeg Z ≫
        (i Y ⊗ₘ (i Z ⊗ₘ i Z)) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        hΔ, Category.comp_id, Category.id_comp]
    calc _ = ((Yᘁ : C) ⊗ Y) ◁ comulLeg Z ≫ (i Y ⊗ₘ (i Z ⊗ₘ i Z)) ≫
          (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom := by rw [reassoc_of% e1]
      _ = ((Yᘁ : C) ⊗ Y) ◁ comulLeg Z ≫ (α_ _ _ _).inv ≫
          (((i Y ⊗ₘ i Z) ≫ ω) ⊗ₘ i Z) ≫ (λ_ F).hom := by
        rw [MonoidalCategory.associator_inv_naturality_assoc, ← tensorHom_id ω F,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = _ := by
        rw [hω, MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
          ← comulLeg_comp_linkedPairing]
        simp only [Category.assoc]
  calc ((i X ⊗ₘ i Y) ⊗ₘ i Z) ≫ m ▷ F ≫ ω
      = (coendBraid (Xᘁ : C) X (Yᘁ : C) Y ≫
          (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ i (X ⊗ Y) ⊗ₘ i Z) ≫ ω := by
        rw [← tensorHom_id m F, tensorHom_comp_tensorHom_assoc, hm, Category.comp_id]
    _ = coendBraid (Xᘁ : C) X (Yᘁ : C) Y ▷ ((Zᘁ : C) ⊗ Z) ≫
          ((rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ⊗ₘ (𝟙 (Zᘁ : C)) ▷ Z) ≫
          (i (X ⊗ Y) ⊗ₘ i Z) ≫ ω := by
        simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, id_whiskerRight,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc]
    _ = coendBraid (Xᘁ : C) X (Yᘁ : C) Y ▷ ((Zᘁ : C) ⊗ Z) ≫ (α_ _ _ _).inv ≫
          loop (nest (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : C))) (Zᘁ : C) ▷ Z ≫ ε_ Z (Zᘁ : C) := by
        rw [hω, tensorHom_whiskerRight_comp_linkedPairing, tensor_evaluation,
          id_whiskerRight, Category.id_comp, linkedPairing_eq]
    _ = (α_ _ _ _).hom ≫ ((Xᘁ : C) ⊗ X) ◁ ((α_ _ _ _).inv ≫
          loop (ε_ Y (Yᘁ : C)) (Zᘁ : C) ▷ Z) ≫
          linkedPairing (ε_ X (Xᘁ : C)) (ε_ Z (Zᘁ : C)) := by
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
          coendBraid_comp_loop, linkedPairing_eq]
        monoidal
    _ = _ := by
        rw [← hω, MonoidalCategory.associator_naturality_assoc, ← id_tensorHom F,
          tensorHom_comp_tensorHom_assoc, hinner, Category.comp_id, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The coproduct of the coend against its product. -/
theorem pairing_mul (h : IsRightCoendPairing F i ω) {m : F ⊗ F ⟶ F}
    (hm : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ m = coendBraid (Xᘁ : C) X (Yᘁ : C) Y ≫
      (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ i (X ⊗ Y))
    {Δ : F ⟶ F ⊗ F} (hΔ : ∀ X : C, i X ≫ Δ = comulLeg X ≫ (i X ⊗ₘ i X)) :
    F ◁ m ≫ ω = (α_ F F F).inv ≫
      (Δ ▷ F ≫ (α_ F F F).hom ≫ F ◁ ω ≫ (ρ_ F).hom) ▷ F ≫ ω := by
  rw [← cancel_epi (α_ F F F).hom, Iso.hom_inv_id_assoc]
  refine triple_hom_ext h.1 fun X Y Z => ?_
  have hω := legs_comp_pairing h
  have hinner : (i X ⊗ₘ i Y) ≫ Δ ▷ F ≫ (α_ F F F).hom ≫ F ◁ ω ≫ (ρ_ F).hom =
      ((α_ _ _ _).hom ≫ (Xᘁ : C) ◁ link X (ε_ Y (Yᘁ : C))) ≫ i X := by
    have e1 : (i X ⊗ₘ i Y) ≫ Δ ▷ F = comulLeg X ▷ ((Yᘁ : C) ⊗ Y) ≫
        ((i X ⊗ₘ i X) ⊗ₘ i Y) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        hΔ, Category.comp_id, Category.id_comp]
    calc _ = comulLeg X ▷ ((Yᘁ : C) ⊗ Y) ≫ ((i X ⊗ₘ i X) ⊗ₘ i Y) ≫
          (α_ F F F).hom ≫ F ◁ ω ≫ (ρ_ F).hom := by rw [reassoc_of% e1]
      _ = comulLeg X ▷ ((Yᘁ : C) ⊗ Y) ≫ (α_ _ _ _).hom ≫
          (i X ⊗ₘ ((i X ⊗ₘ i Y) ≫ ω)) ≫ (ρ_ F).hom := by
        rw [MonoidalCategory.associator_naturality_assoc, ← id_tensorHom F ω,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = _ := by
        rw [hω, MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality,
          ← comulLeg_comp_linkedPairing']
        simp only [Category.assoc]
  calc ((i X ⊗ₘ i Y) ⊗ₘ i Z) ≫ (α_ F F F).hom ≫ F ◁ m ≫ ω
      = (α_ _ _ _).hom ≫ (i X ⊗ₘ (coendBraid (Yᘁ : C) Y (Zᘁ : C) Z ≫
          (rightDualTensorIso Y Z).inv ▷ (Y ⊗ Z) ≫ i (Y ⊗ Z))) ≫ ω := by
        rw [MonoidalCategory.associator_naturality_assoc, ← id_tensorHom F m,
          tensorHom_comp_tensorHom_assoc, hm, Category.comp_id]
    _ = (α_ _ _ _).hom ≫ ((Xᘁ : C) ⊗ X) ◁ coendBraid (Yᘁ : C) Y (Zᘁ : C) Z ≫
          ((𝟙 (Xᘁ : C)) ▷ X ⊗ₘ (rightDualTensorIso Y Z).inv ▷ (Y ⊗ Z)) ≫
          (i X ⊗ₘ i (Y ⊗ Z)) ≫ ω := by
        simp only [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp,
          id_whiskerRight, Category.id_comp, Category.assoc]
    _ = (α_ _ _ _).hom ≫ ((Xᘁ : C) ⊗ X) ◁ coendBraid (Yᘁ : C) Y (Zᘁ : C) Z ≫
          (α_ _ _ _).hom ≫ (Xᘁ : C) ◁ link X (nest (ε_ Y (Yᘁ : C)) (ε_ Z (Zᘁ : C))) ≫
          ε_ X (Xᘁ : C) := by
        rw [hω, tensorHom_whiskerRight_comp_linkedPairing, tensor_evaluation,
          id_whiskerRight, Category.id_comp, linkedPairing_eq_link]
    _ = ((α_ _ _ _).hom ≫ (Xᘁ : C) ◁ link X (ε_ Y (Yᘁ : C))) ▷ ((Zᘁ : C) ⊗ Z) ≫
          linkedPairing (ε_ X (Xᘁ : C)) (ε_ Z (Zᘁ : C)) := by
        rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          coendBraid_comp_link, linkedPairing_eq_link]
        monoidal
    _ = _ := by
        rw [← hω, ← tensorHom_id _ F, tensorHom_comp_tensorHom_assoc, hinner, Category.comp_id,
          ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

attribute [local instance 1100] RightRigidCategory.rightDual in
/-- The unit of the coend: the leg at the unit object, on `𝟙 = 𝟙* ⊗ 𝟙`. -/
def unit (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) : 𝟙_ C ⟶ F :=
  (λ_ (𝟙_ C)).inv ≫ (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (λ_ _).hom) ▷ 𝟙_ C ≫ i (𝟙_ C)

attribute [local instance 1100] RightRigidCategory.rightDual in
omit [BraidedCategory C] in
/-- The evaluation of the unit object on `𝟙 = 𝟙* ⊗ 𝟙`. -/
theorem unit_evaluation :
    (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (λ_ _).hom) ▷ 𝟙_ C ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) =
      (λ_ (𝟙_ C)).hom := by
  have h := ExactPairing.evaluation_coevaluation (𝟙_ C) ((𝟙_ C)ᘁ : C)
  calc _ = (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
        𝟙_ C ◁ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C)) ≫ (λ_ (𝟙_ C)).hom := by monoidal
    _ = _ := by rw [h]; monoidal

attribute [local instance 1100] RightRigidCategory.rightDual in
/-- The unit of the coend against the coend, on either side, is the counit. -/
theorem unit_pairing (h : IsRightCoendPairing F i ω) {e : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ e = ε_ X (Xᘁ : C)) :
    (λ_ F).inv ≫ unit i ▷ F ≫ ω = e ∧ (ρ_ F).inv ≫ F ◁ unit i ≫ ω = e := by
  have hω := legs_comp_pairing h
  have hext : ∀ a : F ⟶ 𝟙_ C, (∀ X : C, i X ≫ a = ε_ X (Xᘁ : C)) → a = e := fun a ha =>
    (h.1.universal (fun X => i X ≫ e) fun X Y f => by
      rw [← Category.assoc, h.1.dinatural, Category.assoc]).unique
      (fun X => (ha X).trans (he X).symm) fun _ => rfl
  set w : 𝟙_ C ⟶ ((𝟙_ C)ᘁ : C) := η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (λ_ _).hom with hw
  constructor
  · refine hext _ fun X => ?_
    calc i X ≫ (λ_ F).inv ≫ unit i ▷ F ≫ ω
        = (λ_ _).inv ≫ (λ_ (𝟙_ C)).inv ▷ _ ≫ (w ▷ 𝟙_ C ⊗ₘ 𝟙 (Xᘁ : C) ▷ X) ≫
            (i (𝟙_ C) ⊗ₘ i X) ≫ ω := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
          simp only [unit, ← hw, MonoidalCategory.tensorHom_def, id_whiskerRight,
            MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc, comp_whiskerRight]
      _ = _ := by
          rw [hω, tensorHom_whiskerRight_comp_linkedPairing, hw, unit_evaluation,
            id_whiskerRight, Category.id_comp]
          simp only [linkedPairing, doubleBraidingLink, braiding_tensorUnit_left,
            braiding_tensorUnit_right, MonoidalCategory.tensorHom_def]
          monoidal
  · refine hext _ fun X => ?_
    calc i X ≫ (ρ_ F).inv ≫ F ◁ unit i ≫ ω
        = (ρ_ _).inv ≫ _ ◁ (λ_ (𝟙_ C)).inv ≫ (𝟙 (Xᘁ : C) ▷ X ⊗ₘ w ▷ 𝟙_ C) ≫
            (i X ⊗ₘ i (𝟙_ C)) ≫ ω := by
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
          simp only [unit, ← hw, MonoidalCategory.tensorHom_def', id_whiskerRight,
            Category.id_comp, Category.assoc, MonoidalCategory.whiskerLeft_comp]
      _ = _ := by
          rw [hω, tensorHom_whiskerRight_comp_linkedPairing, hw, unit_evaluation,
            id_whiskerRight, Category.id_comp]
          simp only [linkedPairing, doubleBraidingLink, braiding_tensorUnit_left,
            braiding_tensorUnit_right, MonoidalCategory.tensorHom_def]
          monoidal

end Laws

end Checks.CoendHopfPairing
