import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Canon.Lemmas.CategoryTheory.Monoidal.SelfDualTurn
import Canon.Lemmas.CategoryTheory.Monoidal.LoopTurn

/-!
# Curls in braided categories

The curl of an object is a closed braiding. The curl of a tensor product is the product of the
curls with the double braiding, and a curl of a self-dual object turns a maximum into the
maximum with a crossing.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Curl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The curl on the right of `A` through `η` and `e`. -/
def curl {A A' : C} (η : 𝟙_ C ⟶ A ⊗ A') (e : A ⊗ A' ⟶ 𝟙_ C) : A ⟶ A :=
  𝟙 _ ⊗≫ A ◁ η ⊗≫ (β_ A A).hom ▷ A' ⊗≫ A ◁ e ⊗≫ 𝟙 A

/-- The curl of a tensor product. -/
theorem curl_tensor {A A' B B' : C} (ηA : 𝟙_ C ⟶ A ⊗ A') (eA : A ⊗ A' ⟶ 𝟙_ C)
    (ηB : 𝟙_ C ⟶ B ⊗ B') (eB : B ⊗ B' ⟶ 𝟙_ C) :
    curl (A := A ⊗ B) (A' := B' ⊗ A')
        (ηA ≫ (ρ_ A).inv ▷ A' ≫ (A ◁ ηB) ▷ A' ≫ (α_ A B B').inv ▷ A' ≫ (α_ (A ⊗ B) B' A').hom)
        ((α_ (A ⊗ B) B' A').inv ≫ (α_ A B B').hom ▷ A' ≫ (A ◁ eB) ▷ A' ≫ (ρ_ A).hom ▷ A' ≫ eA) =
      A ◁ curl ηB eB ≫ (β_ A B).hom ≫ B ◁ curl ηA eA ≫ (β_ B A).hom := by
  have hb : (β_ (A ⊗ B) (A ⊗ B)).hom = 𝟙 _ ⊗≫ (A ◁ (β_ B A).hom) ▷ B ⊗≫
      (β_ A A).hom ▷ B ▷ B ⊗≫ A ◁ A ◁ (β_ B B).hom ⊗≫ A ◁ (β_ A B).hom ▷ B ⊗≫ 𝟙 _ := by
    simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
    monoidal
  have hn : A ◁ (β_ B A).hom ≫ (β_ A (A ⊗ B)).hom = (β_ A (B ⊗ A)).hom ≫ (β_ B A).hom ▷ A :=
    BraidedCategory.braiding_naturality_right _ _
  simp only [BraidedCategory.braiding_tensor_right_hom] at hn
  simp only [curl, hb]
  calc _ = 𝟙 _ ⊗≫ (A ⊗ B) ◁ ηA ⊗≫
        (((A ⊗ B) ⊗ A) ◁ ηB ≫
          (𝟙 ((A ⊗ B) ⊗ A) ⊗≫ A ◁ (β_ B A).hom ⊗≫ (β_ A A).hom ▷ B ⊗≫ 𝟙 (A ⊗ A ⊗ B)) ▷
            (B ⊗ B')) ▷ A' ⊗≫
        ((A ⊗ A) ◁ ((β_ B B).hom ▷ B') ⊗≫
          A ◁ ((β_ A B).hom ▷ (B ⊗ B') ≫ (B ⊗ A) ◁ eB)) ▷ A' ⊗≫
        (A ⊗ B) ◁ eA ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ B) ◁ ηA ⊗≫
        (𝟙 ((A ⊗ B) ⊗ A) ⊗≫ A ◁ (β_ B A).hom ⊗≫ (β_ A A).hom ▷ B ⊗≫
          𝟙 (A ⊗ A ⊗ B)) ▷ A' ⊗≫
        ((A ⊗ A) ◁ (B ◁ ηB ⊗≫ (β_ B B).hom ▷ B') ⊗≫
          A ◁ ((A ⊗ B) ◁ eB ≫ (β_ A B).hom ▷ 𝟙_ C)) ▷ A' ⊗≫
        (A ⊗ B) ◁ eA ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← whisker_exchange (β_ A B).hom eB]
        monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ B) ◁ ηA ⊗≫
        ((A ◁ (β_ B A).hom) ▷ A' ⊗≫ (((β_ A A).hom ▷ B ≫
          (A ⊗ A) ◁ curl ηB eB) ⊗≫ A ◁ (β_ A B).hom) ▷ A') ⊗≫
        (A ⊗ B) ◁ eA ⊗≫ 𝟙 _ := by
        simp only [curl]
        monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ B) ◁ ηA ⊗≫
        (A ◁ ((β_ B A).hom ≫ A ◁ curl ηB eB)) ▷ A' ⊗≫ ((β_ A A).hom ▷ B ⊗≫
          A ◁ (β_ A B).hom) ▷ A' ⊗≫ (A ⊗ B) ◁ eA ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        simp only [curl]
        monoidal
    _ = 𝟙 _ ⊗≫ ((A ⊗ B) ◁ ηA ≫ (A ◁ curl ηB eB) ▷ (A ⊗ A')) ⊗≫
        (A ◁ (β_ B A).hom ≫ ((α_ A A B).inv ≫ (β_ A A).hom ▷ B ≫ (α_ A A B).hom ≫
          A ◁ (β_ A B).hom ≫ (α_ A B A).inv)) ▷ A' ⊗≫ (A ⊗ B) ◁ eA ⊗≫ 𝟙 _ := by
        rw [← BraidedCategory.braiding_naturality_left (curl ηB eB) A]
        simp only [curl]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ curl ηB eB ⊗≫ ((A ⊗ B) ◁ ηA ≫ (β_ A B).hom ▷ (A ⊗ A')) ⊗≫
        B ◁ (β_ A A).hom ▷ A' ⊗≫ ((β_ B A).hom ▷ (A ⊗ A') ≫ (A ⊗ B) ◁ eA) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, hn]
        simp only [curl]
        monoidal
    _ = _ := by
        rw [whisker_exchange, ← whisker_exchange (β_ B A).hom eA]
        simp only [curl]
        monoidal

/-- The curl of the unit is trivial. -/
theorem curl_unit :
    curl (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
  simp [curl]
  monoidal

variable {X : C} [ExactPairing X X]

/-- A curl of a self-dual object on its right. -/
def curlRight (X : C) [ExactPairing X X] : X ⟶ X :=
  curl (η_ X X) (ε_ X X)

/-- A curl of a self-dual object on its left. -/
def curlLeft (X : C) [ExactPairing X X] : X ⟶ X :=
  𝟙 _ ⊗≫ η_ X X ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ ε_ X X ▷ X ⊗≫ 𝟙 X

theorem whiskerLeft_braiding_evaluation :
    (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ ε_ X X ▷ X =
      (β_ X X).inv ▷ X ⊗≫ X ◁ ε_ X X ⊗≫ 𝟙 _ := by
  have h := BraidedCategory.braiding_naturality_right X (ε_ X X)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  rw [← cancel_epi ((β_ X X).hom ▷ X)]
  simp only [Category.assoc] at h
  rw [← cancel_epi (α_ X X X).inv, ← h]
  monoidal_nf
  simp

theorem braiding_whiskerRight_evaluation :
    (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ ε_ X X =
      (α_ X X X).hom ≫ X ◁ (β_ X X).inv ≫ (α_ X X X).inv ≫ ε_ X X ▷ X ≫
        (λ_ X).hom ≫ (ρ_ X).inv := by
  have h := BraidedCategory.braiding_naturality_left (ε_ X X) X
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  simp only [Category.assoc] at h
  rw [h]
  simp

theorem whiskerLeft_curlRight_evaluation :
    X ◁ curlRight X ≫ ε_ X X = (β_ X X).inv ≫ ε_ X X :=
  calc _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ η_ X X ⊗≫ (X ◁ (β_ X X).hom) ▷ X ⊗≫
        ((X ⊗ X) ◁ ε_ X X ≫ ε_ X X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        simp only [curlRight, curl]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ η_ X X ⊗≫
        ((α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ ε_ X X ▷ X) ▷ X ⊗≫
        ε_ X X := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ X) ◁ η_ X X ≫ (β_ X X).inv ▷ (X ⊗ X)) ⊗≫
        X ◁ ε_ X X ▷ X ⊗≫ ε_ X X := by
        rw [whiskerLeft_braiding_evaluation]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ X X).inv ⊗≫ X ◁ (X ◁ η_ X X ⊗≫ ε_ X X ▷ X) ⊗≫ ε_ X X := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal

theorem curlLeft_whiskerRight_evaluation :
    curlLeft X ▷ X ≫ ε_ X X = (β_ X X).inv ≫ ε_ X X :=
  calc _ = 𝟙 _ ⊗≫ η_ X X ▷ (X ⊗ X) ⊗≫ (X ◁ (β_ X X).hom) ▷ X ⊗≫
        (ε_ X X ▷ (X ⊗ X) ≫ 𝟙_ C ◁ ε_ X X) ⊗≫ 𝟙 _ := by
        simp only [curlLeft]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ X X ▷ (X ⊗ X) ⊗≫
        X ◁ ((β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ ε_ X X) ⊗≫ ε_ X X := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (β_ X X).inv) ⊗≫
        X ◁ ε_ X X ▷ X ⊗≫ ε_ X X := by
        rw [braiding_whiskerRight_evaluation]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ X X).inv ⊗≫ (η_ X X ▷ X ⊗≫ X ◁ ε_ X X) ▷ X ⊗≫ ε_ X X := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

theorem coevaluation_curlLeft :
    η_ X X ≫ curlLeft X ▷ X = η_ X X ≫ (β_ X X).inv :=
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ X X ≫ η_ X X ▷ (X ⊗ X)) ⊗≫
        ((α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ ε_ X X ▷ X) ▷ X ⊗≫ 𝟙 _ := by
        simp only [curlLeft]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ X X ⊗≫ ((X ⊗ X) ◁ η_ X X ≫ (β_ X X).inv ▷ (X ⊗ X)) ⊗≫
        X ◁ ε_ X X ▷ X ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_braiding_evaluation, whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ X X ⊗≫ (β_ X X).inv ⊗≫ X ◁ (X ◁ η_ X X ⊗≫ ε_ X X ▷ X) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal

omit [BraidedCategory C] in
/-- Two endomorphisms with the same mate are equal. -/
theorem ext_whiskerLeft {f g : X ⟶ X} (h : X ◁ f ≫ ε_ X X = X ◁ g ≫ ε_ X X) : f = g := by
  have e : ∀ k : X ⟶ X, k =
      𝟙 _ ⊗≫ η_ X X ▷ X ⊗≫ X ◁ (X ◁ k ≫ ε_ X X) ⊗≫ 𝟙 _ := fun k => by
    symm
    calc _ = 𝟙 _ ⊗≫ (η_ X X ▷ X ≫ (X ⊗ X) ◁ k) ⊗≫ X ◁ ε_ X X ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ k ⊗≫ (η_ X X ▷ X ⊗≫ X ◁ ε_ X X) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'']
          monoidal
  rw [e f, e g, h]

section

variable (hX : curlRight X = curlLeft X)
include hX

theorem curl_turn : curlRight X ▷ X ≫ ε_ X X = X ◁ curlRight X ≫ ε_ X X := by
  nth_rewrite 1 [hX]
  rw [curlLeft_whiskerRight_evaluation, whiskerLeft_curlRight_evaluation]

theorem braiding_curl_evaluation :
    (β_ X X).hom ≫ curlRight X ▷ X ≫ ε_ X X = ε_ X X := by
  rw [curl_turn hX, whiskerLeft_curlRight_evaluation, Iso.hom_inv_id_assoc]

theorem coevaluation_braiding_curl :
    η_ X X ≫ (β_ X X).hom ≫ curlRight X ▷ X = η_ X X := by
  rw [← BraidedCategory.braiding_naturality_right, ← Category.assoc,
    ← ExactPairing.coevaluation_turn _ _ (curl_turn hX)]
  nth_rewrite 1 [hX]
  rw [coevaluation_curlLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The curl with the opposite crossing is inverse to the curl. -/
theorem curl_inverse (K : X ⟶ X) (hK : X ◁ K ≫ ε_ X X = (β_ X X).hom ≫ ε_ X X) :
    curlRight X ≫ K = 𝟙 X ∧ K ≫ curlRight X = 𝟙 X := by
  have h1 : curlRight X ≫ K = 𝟙 X := by
    refine ext_whiskerLeft ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hK,
      BraidedCategory.braiding_naturality_right_assoc, braiding_curl_evaluation hX,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  let K' : X ⟶ X :=
    𝟙 _ ⊗≫ X ◁ η_ X X ⊗≫ ((β_ X X).hom ≫ ε_ X X) ▷ X ⊗≫ 𝟙 _
  have hK' : K' ▷ X ≫ ε_ X X = (β_ X X).hom ≫ ε_ X X :=
    calc _ = 𝟙 _ ⊗≫ X ◁ η_ X X ▷ X ⊗≫
          (((β_ X X).hom ≫ ε_ X X) ▷ (X ⊗ X) ≫ 𝟙_ C ◁ ε_ X X) ⊗≫ 𝟙 _ := by
          simp only [K']
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (η_ X X ▷ X ⊗≫ X ◁ ε_ X X) ⊗≫ (β_ X X).hom ≫ ε_ X X := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'']
          monoidal
  have h2 : K' ≫ curlRight X = 𝟙 X := by
    refine ext_whiskerLeft ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_curlRight_evaluation,
      BraidedCategory.braiding_inv_naturality_right_assoc, hK', Iso.inv_hom_id_assoc,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have e : K' = K := by
    rw [← Category.comp_id K', ← h1, ← Category.assoc, h2, Category.id_comp]
  exact ⟨h1, e ▸ h2⟩

end

/-- A coupon turned around the maxima of the pair acts as the transpose of the coupon: the pair
crosses, gets a curl and acts on the other side. -/
theorem act_transpose {A A' : C} [ExactPairing A A'] (g : X ⊗ A ⟶ X ⊗ A) (g' : X ⊗ A' ⟶ X ⊗ A')
    (f : A' ⊗ X ⟶ A' ⊗ X) (K : X ⟶ X)
    (hf : f ▷ (X ⊗ A) ≫ ε_ (X ⊗ A) (A' ⊗ X) = (A' ⊗ X) ◁ g ≫ ε_ (X ⊗ A) (A' ⊗ X))
    (hg : g' ≫ (β_ X A').hom = (β_ X A').hom ≫ f)
    (hK : K ▷ A' ≫ g' = g' ≫ K ▷ A')
    (hε : (β_ X X).hom ≫ K ▷ X ≫ ε_ X X = ε_ X X) :
    LoopTurn.act g' ▷ A ≫ ε_ A A' =
      (β_ (X ⊗ X) A').hom ▷ A ≫ (α_ A' (X ⊗ X) A).hom ≫
        A' ◁ (((β_ X X).hom ≫ K ▷ X) ▷ A ≫ LoopTurn.act g) ≫ ε_ A A' := by
  have hc : (β_ X A').hom ▷ X ≫ (α_ A' X X).hom ≫ A' ◁ ε_ X X =
      (α_ X A' X).hom ≫ X ◁ (β_ X A').inv ≫ (α_ X X A').inv ≫ ε_ X X ▷ A' ≫
        (λ_ A').hom ≫ (ρ_ A').inv := by
    have h := BraidedCategory.braiding_naturality_left (ε_ X X) A'
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    simp only [Category.assoc] at h
    rw [h]
    simp
  have hconj : X ◁ (β_ X A').hom ≫ (α_ X A' X).inv ≫ g' ▷ X ≫ (α_ X A' X).hom ≫
      X ◁ (β_ X A').inv = (α_ X X A').inv ≫ (β_ X X).inv ▷ A' ≫ (α_ X X A').hom ≫ X ◁ g' ≫
        (α_ X X A').inv ≫ (β_ X X).hom ▷ A' ≫ (α_ X X A').hom := by
    have h := BraidedCategory.braiding_naturality_right X g'
    rw [BraidedCategory.braiding_tensor_right_hom] at h
    simp only [Category.assoc] at h
    rw [← cancel_epi (α_ X X A').hom, ← cancel_epi ((β_ X X).hom ▷ A'),
      ← cancel_epi (α_ X X A').inv, ← cancel_mono (X ◁ (β_ X A').hom)]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [← cancel_mono (α_ X A' X).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← h]
    simp
  simp only [LoopTurn.act]
  symm
  calc _ = 𝟙 _ ⊗≫ (β_ (X ⊗ X) A').hom ▷ A ⊗≫ A' ◁ (β_ X X).hom ▷ A ⊗≫
        A' ◁ (K ▷ (X ⊗ A) ≫ X ◁ g) ⊗≫ A' ◁ ε_ X X ▷ A ⊗≫ ε_ A A' := by monoidal
    _ = 𝟙 _ ⊗≫ (β_ (X ⊗ X) A').hom ▷ A ⊗≫ A' ◁ (β_ X X).hom ▷ A ⊗≫
        A' ◁ (K ▷ (X ⊗ A)) ⊗≫ ((A' ⊗ X) ◁ g ≫ ε_ (X ⊗ A) (A' ⊗ X)) := by
        rw [ExactPairing.tensor_evaluation]
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (X ⊗ X) A').hom ≫ A' ◁ ((β_ X X).hom ≫ K ▷ X)) ▷ A ⊗≫
        (f ▷ X) ▷ A ⊗≫ A' ◁ ε_ X X ▷ A ⊗≫ ε_ A A' := by
        rw [← hf, ExactPairing.tensor_evaluation]
        monoidal
    _ = 𝟙 _ ⊗≫ (((β_ X X).hom ≫ K ▷ X) ▷ A' ⊗≫ X ◁ (β_ X A').hom ⊗≫
          ((β_ X A').hom ≫ f) ▷ X ⊗≫ A' ◁ ε_ X X ⊗≫ 𝟙 A') ▷ A ⊗≫ ε_ A A' := by
        rw [← BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ (((β_ X X).hom ≫ K ▷ X) ▷ A' ⊗≫ X ◁ (β_ X A').hom ⊗≫ g' ▷ X ⊗≫
          ((β_ X A').hom ▷ X ≫ (α_ A' X X).hom ≫ A' ◁ ε_ X X) ⊗≫ 𝟙 A') ▷ A ⊗≫ ε_ A A' := by
        rw [← hg]
        monoidal
    _ = 𝟙 _ ⊗≫ (((β_ X X).hom ≫ K ▷ X) ▷ A' ⊗≫
          (X ◁ (β_ X A').hom ≫ (α_ X A' X).inv ≫ g' ▷ X ≫ (α_ X A' X).hom ≫
            X ◁ (β_ X A').inv) ⊗≫ ε_ X X ▷ A' ⊗≫ 𝟙 A') ▷ A ⊗≫ ε_ A A' := by
        rw [hc]
        monoidal
    _ = 𝟙 _ ⊗≫ (((β_ X X).hom ≫ K ▷ X ≫ (β_ X X).inv) ▷ A' ⊗≫ X ◁ g' ⊗≫
          (β_ X X).hom ▷ A' ⊗≫ ε_ X X ▷ A' ⊗≫ 𝟙 A') ▷ A ⊗≫ ε_ A A' := by
        rw [hconj]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ (K ▷ A' ≫ g') ⊗≫
          ((β_ X X).hom ≫ ε_ X X) ▷ A' ⊗≫ 𝟙 A') ▷ A ⊗≫ ε_ A A' := by
        rw [BraidedCategory.braiding_inv_naturality_left, Iso.hom_inv_id_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ g' ⊗≫
          (X ◁ K ≫ (β_ X X).hom ≫ ε_ X X) ▷ A' ⊗≫ 𝟙 A') ▷ A ⊗≫ ε_ A A' := by
        rw [hK]
        monoidal
    _ = _ := by
        rw [BraidedCategory.braiding_naturality_right_assoc, hε]
        monoidal

end CategoryTheory.Curl
