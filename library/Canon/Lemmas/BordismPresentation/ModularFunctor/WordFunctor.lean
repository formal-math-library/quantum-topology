/-
Products of words of named letters under monoidal functors.
-/
import Canon.TensorCat.TensorWord
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Words of letters under monoidal functors

Let `H : C ⥤ D` be a monoidal functor and let a set of letters be sent to objects `f x` of `C` and
`g x ≅ H (f x)` of `D`.  Then the product of a word of letters in `C` goes to the product in `D`,
and, when `H` is braided, the braiding of two letters, a twist of a letter and the contraction of
two letters go to those in `D`.  The morphism of the S-move goes to that of the image duals.

## Main definitions and results

* `BordismPresentation.ModularFunctor.braidLetters`, `twistLetters`, `contractLetters`: the
  elementary morphisms on words of letters.
* `BordismPresentation.ModularFunctor.letterWordIso`: the comparison of products, with
  `map_braidLetters`, `map_twistLetters`, `map_contractLetters`.
* `BordismPresentation.ModularFunctor.exists_dual_iso`: duals under the functor.
* `BordismPresentation.ModularFunctor.loopWith`, `map_loopMap`: the S-move under the functor.
-/

universe v₁ v₂ u₁ u₂ w

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace BordismPresentation.ModularFunctor

open TensorCat

variable {α : Type w}

section Moves

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (f : α → C)

/-- An automorphism of the identity functor on one letter of a word. -/
def twistLetters (θ : 𝟭 C ≅ 𝟭 C) : ∀ (A : List α) (p : α) (B : List α),
    tensorWord ((A ++ p :: B).map f) ⟶ tensorWord ((A ++ p :: B).map f)
  | [], p, B => θ.hom.app (f p) ▷ tensorWord (B.map f)
  | x :: A, p, B => f x ◁ twistLetters θ A p B

/-- The contraction of two neighbouring letters by a pairing. -/
def contractLetters : ∀ (A : List α) {p q : α} (_c : f q ⊗ f p ⟶ 𝟙_ C) (B : List α),
    tensorWord ((A ++ [q]).map f) ⊗ tensorWord ((p :: B).map f) ⟶ tensorWord ((A ++ B).map f)
  | [], p, q, c, B => (ρ_ (f q)).hom ▷ (f p ⊗ tensorWord (B.map f)) ≫
      (α_ (f q) (f p) (tensorWord (B.map f))).inv ≫ c ▷ tensorWord (B.map f) ≫
        (λ_ (tensorWord (B.map f))).hom
  | x :: A, p, q, c, B => (α_ (f x) (tensorWord ((A ++ [q]).map f))
      (tensorWord ((p :: B).map f))).hom ≫ f x ◁ contractLetters A c B

variable [BraidedCategory C]

/-- The braiding of two neighbouring letters. -/
def braidLetters : ∀ (A : List α) (p q : α) (B : List α),
    tensorWord ((A ++ p :: q :: B).map f) ⟶ tensorWord ((A ++ q :: p :: B).map f)
  | [], p, q, B => (α_ (f p) (f q) (tensorWord (B.map f))).inv ≫
      (β_ (f p) (f q)).hom ▷ tensorWord (B.map f) ≫
        (α_ (f q) (f p) (tensorWord (B.map f))).hom
  | x :: A, p, q, B => f x ◁ braidLetters A p q B

omit [BraidedCategory C] in
/-- The product of a word of letters cut at a letter. -/
theorem tensorWord_map_append (A B : List α) :
    tensorWord ((A ++ B).map f) = tensorWord (A.map f ++ B.map f) :=
  congrArg tensorWord List.map_append

/-- The braiding of letters is the braiding of objects. -/
theorem braidLetters_eq (A : List α) (p q : α) (B : List α) :
    braidLetters f A p q B = eqToHom (tensorWord_map_append f A (p :: q :: B)) ≫
      braidAt (A.map f) (f p) (f q) (B.map f) ≫
        eqToHom (tensorWord_map_append f A (q :: p :: B)).symm := by
  induction A with
  | nil =>
    erw [Category.id_comp, Category.comp_id]
    rfl
  | cons x A ih =>
    show f x ◁ braidLetters f A p q B = _
    rw [ih, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_eqToHom, whiskerLeft_eqToHom]
    rfl

omit [BraidedCategory C] in
/-- The twist of a letter is the twist of an object. -/
theorem twistLetters_eq (θ : 𝟭 C ≅ 𝟭 C) (A : List α) (p : α) (B : List α) :
    twistLetters f θ A p B = eqToHom (tensorWord_map_append f A (p :: B)) ≫
      twistAt θ (A.map f) (f p) (B.map f) ≫
        eqToHom (tensorWord_map_append f A (p :: B)).symm := by
  induction A with
  | nil =>
    erw [Category.id_comp, Category.comp_id]
    rfl
  | cons x A ih =>
    show f x ◁ twistLetters f θ A p B = _
    rw [ih, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_eqToHom, whiskerLeft_eqToHom]
    rfl

end Moves

section Comparison

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (H : C ⥤ D) [H.Monoidal]
  {f : α → C} {g : α → D} (a : ∀ x, g x ≅ H.obj (f x))

/-- The image of the product of a word of letters is the product of the image letters. -/
def letterWordIso : ∀ L : List α, H.obj (tensorWord (L.map f)) ≅ tensorWord (L.map g)
  | [] => (Functor.Monoidal.εIso H).symm
  | x :: L => (Functor.Monoidal.μIso H (f x) (tensorWord (L.map f))).symm ≪≫
      tensorIso (a x).symm (letterWordIso L)

/-- A map under a further first factor, seen through comparisons. -/
private theorem comparison_whiskerLeft {X T T' : C} {Y U U' : D} (b : H.obj X ⟶ Y) (q : T ⟶ T')
    (e : H.obj T ⟶ U) (e' : H.obj T' ⟶ U') (q' : U ⟶ U') (hq : H.map q ≫ e' = e ≫ q') :
    H.map (X ◁ q) ≫ δ H X T' ≫ (b ⊗ₘ e') = (δ H X T ≫ (b ⊗ₘ e)) ≫ Y ◁ q' := by
  rw [← δ_natural_right_assoc, Category.assoc, whiskerLeft_comp_tensorHom,
    tensorHom_comp_whiskerLeft, hq]

/-- A contraction under a further first factor, seen through comparisons. -/
private theorem comparison_associator {X T S R : C} {Y T' S' R' : D} (b : H.obj X ⟶ Y)
    (e : H.obj T ⟶ T') (e' : H.obj S ⟶ S') (e'' : H.obj R ⟶ R') (k : T ⊗ S ⟶ R)
    (k' : T' ⊗ S' ⟶ R') (hk : μ H T S ≫ H.map k ≫ e'' = (e ⊗ₘ e') ≫ k') :
    μ H (X ⊗ T) S ≫ H.map ((α_ X T S).hom ≫ X ◁ k) ≫ δ H X R ≫ (b ⊗ₘ e'') =
      ((δ H X T ≫ (b ⊗ₘ e)) ⊗ₘ e') ≫ (α_ Y T' S').hom ≫ Y ◁ k' := by
  rw [H.map_comp, Category.assoc, ← δ_natural_right_assoc, Functor.Monoidal.map_associator]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [whiskerLeft_comp_tensorHom, whiskerLeft_comp_tensorHom, hk, ← tensorHom_comp_whiskerLeft,
    ← associator_naturality_assoc, whiskerRight_comp_tensorHom_assoc]

/-- A contraction of two first factors, seen through comparisons. -/
private theorem comparison_pairing {Q P T : C} {Q' P' T' : D} (bq : H.obj Q ⟶ Q')
    (bp : H.obj P ⟶ P') (e : H.obj T ⟶ T') (c : Q ⊗ P ⟶ 𝟙_ C) (c' : Q' ⊗ P' ⟶ 𝟙_ D)
    (hc : (bq ⊗ₘ bp) ≫ c' = μ H Q P ≫ H.map c ≫ η H) :
    μ H (Q ⊗ 𝟙_ C) (P ⊗ T) ≫
        H.map ((ρ_ Q).hom ▷ (P ⊗ T) ≫ (α_ Q P T).inv ≫ c ▷ T ≫ (λ_ T).hom) ≫ e =
      ((δ H Q (𝟙_ C) ≫ (bq ⊗ₘ η H)) ⊗ₘ (δ H P T ≫ (bp ⊗ₘ e))) ≫
        (ρ_ Q').hom ▷ (P' ⊗ T') ≫ (α_ Q' P' T').inv ≫ c' ▷ T' ≫ (λ_ T').hom := by
  have hρ : (δ H Q (𝟙_ C) ≫ (bq ⊗ₘ η H)) ≫ (ρ_ Q').hom = H.map (ρ_ Q).hom ≫ bq := by
    rw [Functor.Monoidal.map_rightUnitor, tensorHom_def', Category.assoc, Category.assoc,
      rightUnitor_naturality]
    simp only [Category.assoc]
  have hl : μ H (𝟙_ C) T ≫ H.map (λ_ T).hom ≫ e = η H ▷ H.obj T ≫ (λ_ (H.obj T)).hom ≫ e := by
    rw [Functor.Monoidal.map_leftUnitor]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [tensorHom_comp_whiskerRight_assoc, hρ, ← tensorHom_comp_tensorHom, Category.assoc,
    associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, hc]
  simp only [Functor.map_comp, Category.assoc]
  rw [← μ_natural_left_assoc, Functor.Monoidal.map_associator_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← μ_natural_left_assoc, hl, tensorHom_def (H.map (ρ_ Q).hom), Category.assoc]
  simp only [tensorHom_def, comp_whiskerRight, Category.assoc, leftUnitor_naturality]

/-- A map under a further first letter. -/
theorem map_whiskerLeft_letter (x : α) {L L' : List α}
    (q : tensorWord (L.map f) ⟶ tensorWord (L'.map f))
    (q' : tensorWord (L.map g) ⟶ tensorWord (L'.map g))
    (hq : H.map q ≫ (letterWordIso H a L').hom = (letterWordIso H a L).hom ≫ q') :
    H.map (f x ◁ q) ≫ (letterWordIso H a (x :: L')).hom =
      (letterWordIso H a (x :: L)).hom ≫ g x ◁ q' :=
  comparison_whiskerLeft H _ q _ _ q' hq

/-- The pairing of image letters given by a pairing of letters. -/
def pairImage {p q : α} (c : f q ⊗ f p ⟶ 𝟙_ C) : g q ⊗ g p ⟶ 𝟙_ D :=
  ((a q).hom ⊗ₘ (a p).hom) ≫ μ H (f q) (f p) ≫ H.map c ≫ η H

/-- The contraction of the image letters is the image of the contraction. -/
theorem map_contractLetters (A : List α) {p q : α} (c : f q ⊗ f p ⟶ 𝟙_ C) (B : List α) :
    μ H _ _ ≫ H.map (contractLetters f A c B) ≫ (letterWordIso H a (A ++ B)).hom =
      ((letterWordIso H a (A ++ [q])).hom ⊗ₘ (letterWordIso H a (p :: B)).hom) ≫
        contractLetters g A (pairImage H a c) B := by
  induction A with
  | nil =>
    refine comparison_pairing H (a q).inv (a p).inv (letterWordIso H a B).hom c _ ?_
    simp [pairImage, tensorHom_comp_tensorHom_assoc]
  | cons x A ih => exact comparison_associator H _ _ _ _ _ _ ih

end Comparison

section Duals

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RightRigidCategory D]
  (H : C ⥤ D) [H.Monoidal]

/-- An isomorphism with an image object gives one of the duals, compatible with the evaluations and
the coevaluations. -/
theorem exists_dual_iso {X : C} {Y : D} (a : Y ≅ H.obj X) :
    ∃ b : (Yᘁ : D) ≅ H.obj (Xᘁ),
      (b.hom ⊗ₘ a.hom) ≫ μ H (Xᘁ) X ≫ H.map (ε_ X (Xᘁ)) ≫ η H = ε_ Y (Yᘁ) ∧
        η_ Y (Yᘁ) ≫ (a.hom ⊗ₘ b.hom) = ε H ≫ H.map (η_ X (Xᘁ)) ≫ δ H X (Xᘁ) := by
  let p : ExactPairing (H.obj X) (H.obj (Xᘁ)) := Functor.Monoidal.mapExactPairing H X (Xᘁ)
  let _ : HasRightDual (H.obj X) := ⟨H.obj (Xᘁ)⟩
  refine ⟨⟨rightAdjointMate a.inv, rightAdjointMate a.hom, ?_, ?_⟩, ?_, ?_⟩
  · rw [← comp_rightAdjointMate, a.hom_inv_id, rightAdjointMate_id]
  · rw [← comp_rightAdjointMate, a.inv_hom_id, rightAdjointMate_id]; rfl
  · show _ ≫ ε_ (H.obj X) ((H.obj X)ᘁ) = _
    rw [tensorHom_def', Category.assoc]
    erw [rightAdjointMate_comp_evaluation a.inv]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, a.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · show _ = η_ (H.obj X) ((H.obj X)ᘁ)
    rw [tensorHom_def', ← Category.assoc]
    erw [coevaluation_comp_rightAdjointMate a.inv]
    erw [Category.assoc, ← comp_whiskerRight, a.inv_hom_id, id_whiskerRight, Category.comp_id]

end Duals

section Braided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] (H : C ⥤ D)
  [H.Braided] {f : α → C} {g : α → D} (a : ∀ x, g x ≅ H.obj (f x))

/-- The braiding of two letters before a comparison of the rest. -/
theorem map_braid_comparison (p q : α) {T : C} {T' : D} (e : H.obj T ≅ T') :
    H.map ((α_ (f p) (f q) T).inv ≫ (β_ (f p) (f q)).hom ▷ T ≫ (α_ (f q) (f p) T).hom) ≫
        δ H (f q) (f p ⊗ T) ≫ ((a q).inv ⊗ₘ (δ H (f p) T ≫ ((a p).inv ⊗ₘ e.hom))) =
      (δ H (f p) (f q ⊗ T) ≫ ((a p).inv ⊗ₘ (δ H (f q) T ≫ ((a q).inv ⊗ₘ e.hom)))) ≫
        (α_ (g p) (g q) T').inv ≫ (β_ (g p) (g q)).hom ▷ T' ≫ (α_ (g q) (g p) T').hom := by
  have hβ : H.map (β_ (f p) (f q)).hom =
      δ H (f p) (f q) ≫ (β_ (H.obj (f p)) (H.obj (f q))).hom ≫ μ H (f q) (f p) := by
    rw [← Functor.LaxBraided.braided, Functor.Monoidal.δ_μ_assoc]
  have split : ∀ (x y : α),
      ((a x).inv ⊗ₘ (δ H (f y) T ≫ ((a y).inv ⊗ₘ e.hom))) =
        H.obj (f x) ◁ δ H (f y) T ≫ ((a x).inv ⊗ₘ ((a y).inv ⊗ₘ e.hom)) := fun x y => by
    rw [whiskerLeft_comp_tensorHom]
  rw [split q p, split p q]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, hβ, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    comp_whiskerRight]
  rw [← comp_whiskerRight_assoc (μ H (f p) (f q)), Functor.Monoidal.μ_δ, id_whiskerRight,
    Category.id_comp, ← comp_whiskerRight_assoc (μ H (f q) (f p)), Functor.Monoidal.μ_δ,
    id_whiskerRight, Category.id_comp,
    ← MonoidalCategory.whiskerLeft_comp_assoc (H.obj (f q)) (μ H (f p) T),
    Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    associator_inv_naturality_assoc, ← associator_naturality, whiskerRight_comp_tensorHom_assoc,
    tensorHom_comp_whiskerRight_assoc, BraidedCategory.braiding_naturality]

/-- The braiding of the image letters is the image of the braiding. -/
theorem map_braidLetters (A : List α) (p q : α) (B : List α) :
    H.map (braidLetters f A p q B) ≫ (letterWordIso H a (A ++ q :: p :: B)).hom =
      (letterWordIso H a (A ++ p :: q :: B)).hom ≫ braidLetters g A p q B := by
  induction A with
  | nil => exact map_braid_comparison H a p q (letterWordIso H a B)
  | cons x A ih => exact map_whiskerLeft_letter H a x _ _ ih

/-- The twist of an image letter is the image of the twist, for functors which preserve the
twists. -/
theorem map_twistLetters {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} (h : PreservesTwist H θ θ')
    (A : List α) (p : α) (B : List α) :
    H.map (twistLetters f θ A p B) ≫ (letterWordIso H a (A ++ p :: B)).hom =
      (letterWordIso H a (A ++ p :: B)).hom ≫ twistLetters g θ' A p B := by
  induction A with
  | nil =>
    show H.map (θ.hom.app (f p) ▷ tensorWord (B.map f)) ≫ δ H (f p) (tensorWord (B.map f)) ≫
        ((a p).inv ⊗ₘ (letterWordIso H a B).hom) =
      (δ H (f p) (tensorWord (B.map f)) ≫ ((a p).inv ⊗ₘ (letterWordIso H a B).hom)) ≫
        θ'.hom.app (g p) ▷ tensorWord (B.map g)
    have hn : θ'.hom.app (H.obj (f p)) ≫ (a p).inv = (a p).inv ≫ θ'.hom.app (g p) :=
      (θ'.hom.naturality (a p).inv).symm
    erw [← δ_natural_left_assoc (F := H) (θ.hom.app (f p))]
    rw [h (f p)]
    erw [whiskerRight_comp_tensorHom, hn, Category.assoc, tensorHom_comp_whiskerRight]
    rfl
  | cons x A ih => exact map_whiskerLeft_letter H a x _ _ ih


/-- The morphism of the S-move with any evaluation and coevaluation. -/
def loopWith {X X' Y Y' : C} (r : X ⊗ X' ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ Y ⊗ Y') : X ⊗ X' ⟶ Y ⊗ Y' :=
  X ◁ ((λ_ X').inv ≫ n ▷ X' ≫ (α_ Y Y' X').hom) ≫ (α_ X Y (Y' ⊗ X')).inv ≫
    ((β_ X Y).hom ⊗ₘ (β_ Y' X').hom) ≫ (α_ Y X (X' ⊗ Y')).hom ≫
      Y ◁ ((α_ X X' Y').inv ≫ r ▷ Y' ≫ (λ_ Y').hom)

/-- The morphism of the S-move is natural in its four objects. -/
theorem loopWith_natural {X X' Y Y' P P' Q Q' : C} (r : X ⊗ X' ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ Y ⊗ Y')
    (r₁ : P ⊗ P' ⟶ 𝟙_ C) (n₁ : 𝟙_ C ⟶ Q ⊗ Q') (a : P ⟶ X) (a' : P' ⟶ X') (c : Q ⟶ Y)
    (c' : Q' ⟶ Y') (hr : (a ⊗ₘ a') ≫ r = r₁) (hn : n₁ ≫ (c ⊗ₘ c') = n) :
    (a ⊗ₘ a') ≫ loopWith r n = loopWith r₁ n₁ ≫ (c ⊗ₘ c') := by
  have first : a' ≫ (λ_ X').inv ≫ n ▷ X' ≫ (α_ Y Y' X').hom =
      ((λ_ P').inv ≫ n₁ ▷ P' ≫ (α_ Q Q' P').hom) ≫ (c ⊗ₘ c' ⊗ₘ a') := by
    rw [← hn, leftUnitor_inv_naturality_assoc, comp_whiskerRight, Category.assoc,
      whisker_exchange_assoc, ← tensorHom_def'_assoc, associator_naturality]
    simp only [Category.assoc]
  have last : (a ⊗ₘ a' ⊗ₘ c') ≫ (α_ X X' Y').inv ≫ r ▷ Y' ≫ (λ_ Y').hom =
      ((α_ P P' Q').inv ≫ r₁ ▷ Q' ≫ (λ_ Q').hom) ≫ c' := by
    rw [← hr, associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc]
    simp only [tensorHom_def, Category.assoc, leftUnitor_naturality]
  simp only [loopWith, Category.assoc]
  rw [tensorHom_comp_whiskerLeft_assoc, first, ← whiskerLeft_comp_tensorHom_assoc,
    associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    BraidedCategory.braiding_naturality, BraidedCategory.braiding_naturality,
    ← tensorHom_comp_tensorHom_assoc, associator_naturality_assoc, tensorHom_comp_whiskerLeft,
    last, ← whiskerLeft_comp_tensorHom]

/-- The image of the morphism of the S-move. -/
theorem map_loopWith {X X' Y Y' : C} (r : X ⊗ X' ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ Y ⊗ Y') :
    μ H X X' ≫ H.map (loopWith r n) =
      loopWith (μ H X X' ≫ H.map r ≫ η H) (ε H ≫ H.map n ≫ δ H Y Y') ≫ μ H Y Y' := by
  have hβ : ∀ A B : C, H.map (β_ A B).hom =
      δ H A B ≫ (β_ (H.obj A) (H.obj B)).hom ≫ μ H B A := fun A B => by
    rw [← Functor.LaxBraided.braided, Functor.Monoidal.δ_μ_assoc]
  simp only [loopWith, Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_leftUnitor_inv, hβ,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, tensorHom_def, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc _ (μ H Y' X'),
    whisker_exchange_assoc (μ H Y X), Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    whisker_exchange_assoc (δ H Y X), whisker_exchange_assoc (δ H Y X),
    Functor.Monoidal.whiskerRight_μ_δ_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc _ (_ ◁ μ H X' Y'),
    ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]


/-- The morphism of the S-move of image duals is the image of that of the duals. -/
theorem map_loopMap [RightRigidCategory C] [RightRigidCategory D] {θ : 𝟭 C ≅ 𝟭 C}
    {θ' : 𝟭 D ≅ 𝟭 D} (h : PreservesTwist H θ θ') {X Y : C} {P Q : D} (a : P ≅ H.obj X)
    (a' : (Pᘁ : D) ≅ H.obj (Xᘁ)) (c : Q ≅ H.obj Y) (c' : (Qᘁ : D) ≅ H.obj (Yᘁ))
    (ha : (a'.hom ⊗ₘ a.hom) ≫ μ H (Xᘁ) X ≫ H.map (ε_ X (Xᘁ)) ≫ η H = ε_ P (Pᘁ))
    (hc : η_ Q (Qᘁ) ≫ (c.hom ⊗ₘ c'.hom) = ε H ≫ H.map (η_ Y (Yᘁ)) ≫ δ H Y (Yᘁ)) :
    (a.hom ⊗ₘ a'.hom) ≫ μ H X (Xᘁ) ≫ H.map (loopMap θ X Y) =
      loopMap θ' P Q ≫ (c.hom ⊗ₘ c'.hom) ≫ μ H Y (Yᘁ) := by
  have hr : (a.hom ⊗ₘ a'.hom) ≫ μ H X (Xᘁ) ≫ H.map (rightEval θ X) ≫ η H = rightEval θ' P := by
    simp only [rightEval, Functor.map_comp, Category.assoc]
    rw [← μ_natural_left_assoc, h X]
    erw [Functor.LaxBraided.braided_assoc, tensorHom_comp_whiskerRight_assoc,
      θ'.hom.naturality a.hom]
    erw [← whiskerRight_comp_tensorHom_assoc, BraidedCategory.braiding_naturality_assoc, ha]
    rfl
  show _ ≫ _ ≫ H.map (loopWith (rightEval θ X) (η_ Y (Yᘁ))) =
    loopWith (rightEval θ' P) (η_ Q (Qᘁ)) ≫ _
  rw [map_loopWith, ← Category.assoc,
    loopWith_natural _ _ _ _ a.hom a'.hom c.hom c'.hom hr hc, Category.assoc]

end Braided

end BordismPresentation.ModularFunctor
