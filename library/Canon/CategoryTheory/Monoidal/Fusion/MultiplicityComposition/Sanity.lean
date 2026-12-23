import Canon.CategoryTheory.Monoidal.Fusion.MultiplicityComposition
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests for the composition map on multiplicity spaces

The regrouping isomorphism of a concatenated list is an associator, a unit isomorphism or the
identity on short lists, and it is the comparison `tensorListAppendIso` of the older part of the library.

The composition map sends a pure tensor `φ ⊗ ψ` to the composite `φ ∘_X ψ`.  Along the unit
object, with no other factors, it multiplies two scalars.  Composing with the coevaluation
`𝟙 ⟶ X* ⊗ X` gives the morphism back, which fixes the normalisation of the evaluation.  With
other factors present it contracts the two middle factors and leaves the others alone:
`(a ⊗ x) ∘_X (ξ ⊗ b) = a ⊗ ⟨x, ξ⟩ ⊗ b`, also when the first list has two objects, where the
regrouping is an associator, and it is natural in the other factors.  For rational vector spaces
it sends `2u ⊗ 3u` to `6u` and is not zero.  For finite-dimensional rational vector spaces, with
`X*` the dual space, `(a ⊗ x) ∘_X (ξ ⊗ b) = ξ(x) • (a ⊗ b)`; in the plane, with `x = (1, 2)` and
`ξ = 3 e₁* + 4 e₂*`, the factor is `11`.  It agrees with `compositionMap` of the older part of the library on
pure tensors.
-/

namespace CategoryTheory.MonoidalCategory.MultiplicityCompositionSanity

open CategoryTheory MonoidalCategory TensorProduct

universe w v u

section Regrouping

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Value: regrouping `[a, b] ++ [c]` is the associator `a ⊗ (b ⊗ c) ≅ (a ⊗ b) ⊗ c`. -/
theorem tensorListConcat_pair_singleton (a b c : C) :
    (tensorListConcat [a, b] [c]).hom = (α_ a b c).inv := by
  change (a ◁ 𝟙 (b ⊗ c)) ≫ (α_ a b c).inv = _
  rw [whiskerLeft_id, Category.id_comp]

/-- Value: regrouping `[a] ++ (b :: l)` is the identity: both sides are `a ⊗ (b ⊗ ⋯)`. -/
theorem tensorListConcat_singleton_cons (a b : C) (l : List C) :
    (tensorListConcat [a] (b :: l)).hom = 𝟙 (a ⊗ tensorList (b :: l)) := rfl

/-- Value: regrouping `[] ++ l` is the unit isomorphism `X_l ≅ 𝟙 ⊗ X_l`. -/
theorem tensorListConcat_nil (l : List C) :
    (tensorListConcat [] l).hom = (λ_ (tensorList l)).inv := rfl

/-- Value: regrouping `[a] ++ []` is the unit isomorphism `a ≅ a ⊗ 𝟙`. -/
theorem tensorListConcat_singleton_nil (a : C) :
    (tensorListConcat [a] []).hom = (ρ_ a).inv := rfl

/-- Link: the regrouping is the comparison isomorphism `tensorListAppendIso`. -/
theorem tensorListConcat_eq_tensorListAppendIso :
    ∀ l l' : List C, tensorListConcat l l' = tensorListAppendIso l l'
  | [], _ => rfl
  | [_], [] => rfl
  | [_], _ :: _ => rfl
  | a :: b :: l, l' => by
    rw [tensorListConcat, tensorListAppendIso, tensorListConcat_eq_tensorListAppendIso (b :: l) l']

end Regrouping

section Composition

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (k : Type w) [Field k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The composition map on a pure tensor is the composite `φ ∘_X ψ`. -/
theorem multiplicityComposition_tmul (V W : List C) (X : C) [HasLeftDual X]
    (φ : 𝟙_ C ⟶ tensorList (V ++ [X])) (ψ : 𝟙_ C ⟶ tensorList ((ᘁX : C) :: W)) :
    multiplicityComposition k V W X (φ ⊗ₜ[k] ψ) = multiplicityContract V W X φ ψ := rfl

/-- Link: on pure tensors the composition map is `compositionMap` of the older part of the library. -/
theorem multiplicityComposition_tmul_eq_compositionMap (V W : List C) (X : C) [HasLeftDual X]
    (φ : 𝟙_ C ⟶ tensorList (V ++ [X])) (ψ : 𝟙_ C ⟶ tensorList ((ᘁX : C) :: W)) :
    multiplicityComposition k V W X (φ ⊗ₜ[k] ψ) = compositionMap k V W X φ ψ := by
  change multiplicityContract V W X φ ψ = (λ_ (𝟙_ C)).inv ≫
      ((φ ≫ (tensorListAppendIso V [X]).hom) ⊗ₘ (ψ ≫ (tensorListAppendIso [(ᘁX : C)] W).hom)) ≫
      (α_ (tensorList V) X ((ᘁX : C) ⊗ tensorList W)).hom ≫
      tensorList V ◁ (α_ X (ᘁX : C) (tensorList W)).inv ≫
      tensorList V ◁ (ε_ (ᘁX : C) X ▷ tensorList W) ≫ tensorList V ◁ (λ_ (tensorList W)).hom ≫
      (tensorListAppendIso V W).inv
  rw [multiplicityContract, ← tensorHom_comp_tensorHom, Category.assoc]
  simp only [tensorListConcat_eq_tensorListAppendIso]

/-- Value: along the unit object, which is its own dual, and with no other objects, the
composition map multiplies two endomorphisms of the unit (two scalars). -/
theorem multiplicityComposition_unit (φ ψ : 𝟙_ C ⟶ 𝟙_ C) :
    multiplicityComposition k ([] : List C) [] (𝟙_ C) (φ ⊗ₜ[k] ψ) = φ ≫ ψ := by
  change (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (ρ_ (𝟙_ C)).inv) ≫
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C ⊗ 𝟙_ C)).hom ≫ 𝟙_ C ◁ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
      𝟙_ C ◁ ((ρ_ (𝟙_ C)).hom ▷ 𝟙_ C) ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = φ ≫ ψ
  have h : ((λ_ (𝟙_ C)).inv ⊗ₘ (ρ_ (𝟙_ C)).inv) ≫
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C ⊗ 𝟙_ C)).hom ≫ 𝟙_ C ◁ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
      𝟙_ C ◁ ((ρ_ (𝟙_ C)).hom ▷ 𝟙_ C) ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).hom := by
    monoidal_coherence
  rw [h, tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    ← Category.assoc (φ ▷ 𝟙_ C), rightUnitor_naturality, ← unitors_equal, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- Property: composing `φ : 𝟙 ⟶ X` with the coevaluation `𝟙 ⟶ X* ⊗ X` gives `φ` back: the
evaluation is applied to the adjacent factors `X ⊗ X*`, and the zigzag identity removes it.  So
the evaluation is the one that is paired with the coevaluation, with no stray scalar. -/
theorem multiplicityComposition_coevaluation (X : C) [HasLeftDual X] (φ : 𝟙_ C ⟶ X) :
    multiplicityComposition k ([] : List C) [X] X (φ ⊗ₜ[k] η_ (ᘁX : C) X) = φ := by
  change (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ η_ (ᘁX : C) X) ≫ ((λ_ X).inv ⊗ₘ 𝟙 _) ≫
      (α_ (𝟙_ C) X ((ᘁX : C) ⊗ X)).hom ≫ 𝟙_ C ◁ (α_ X (ᘁX : C) X).inv ≫
      𝟙_ C ◁ (ε_ (ᘁX : C) X ▷ X) ≫ 𝟙_ C ◁ (λ_ X).hom ≫ (λ_ X).hom = φ
  have key : (λ_ (𝟙_ C)).inv ≫ (φ ▷ 𝟙_ C ≫ X ◁ η_ (ᘁX : C) X) ≫
      ((λ_ X).inv ▷ ((ᘁX : C) ⊗ X) ≫ (𝟙_ C ⊗ X) ◁ 𝟙 _) ≫
      (α_ (𝟙_ C) X ((ᘁX : C) ⊗ X)).hom ≫ 𝟙_ C ◁ (α_ X (ᘁX : C) X).inv ≫
      𝟙_ C ◁ (ε_ (ᘁX : C) X ▷ X) ≫ 𝟙_ C ◁ (λ_ X).hom ≫ (λ_ X).hom =
      (λ_ (𝟙_ C)).inv ≫ φ ▷ 𝟙_ C ≫
        (X ◁ η_ (ᘁX : C) X ≫ (α_ X (ᘁX : C) X).inv ≫ ε_ (ᘁX : C) X ▷ X) ≫ (λ_ X).hom := by
    monoidal
  rw [tensorHom_def, tensorHom_def, key, ExactPairing.coevaluation_evaluation]
  monoidal

/-- The scalar `⟨x, ξ⟩ : 𝟙 ⟶ 𝟙` got by evaluating `x : 𝟙 ⟶ X` against `ξ : 𝟙 ⟶ X*`. -/
def pairing {X : C} [HasLeftDual X] (x : 𝟙_ C ⟶ X) (ξ : 𝟙_ C ⟶ (ᘁX : C)) : 𝟙_ C ⟶ 𝟙_ C :=
  (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ ξ) ≫ ε_ (ᘁX : C) X

/-- Value with other factors present: for `φ = a ⊗ x : 𝟙 ⟶ A ⊗ X` and `ψ = ξ ⊗ b : 𝟙 ⟶ X* ⊗ B`
the composition contracts the adjacent factors `x` and `ξ` and leaves `a` and `b` alone:
`φ ∘_X ψ = a ⊗ ⟨x, ξ⟩ ⊗ b`, read as a morphism `𝟙 ⟶ A ⊗ B`. -/
theorem multiplicityComposition_tmul_tmul {A B X : C} [HasLeftDual X] (a : 𝟙_ C ⟶ A)
    (x : 𝟙_ C ⟶ X) (ξ : 𝟙_ C ⟶ (ᘁX : C)) (b : 𝟙_ C ⟶ B) :
    multiplicityComposition k [A] [B] X
        (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ x)) ⊗ₜ[k] ((λ_ (𝟙_ C)).inv ≫ (ξ ⊗ₘ b))) =
      (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (pairing x ξ ⊗ₘ b) ≫ (λ_ B).hom)) := by
  change (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ x)) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ξ ⊗ₘ b))) ≫
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (α_ A X ((ᘁX : C) ⊗ B)).hom ≫ A ◁ (α_ X (ᘁX : C) B).inv ≫
      A ◁ (ε_ (ᘁX : C) X ▷ B) ≫ A ◁ (λ_ B).hom ≫ 𝟙 _ = _
  simp only [pairing, Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
  monoidal

/-- The same with two objects in the first list, where the regrouping is an associator:
`(a ⊗ a' ⊗ x) ∘_X (ξ ⊗ b) = a ⊗ a' ⊗ ⟨x, ξ⟩ ⊗ b`. -/
theorem multiplicityComposition_tmul_tmul_pair {A A' B X : C} [HasLeftDual X] (a : 𝟙_ C ⟶ A)
    (a' : 𝟙_ C ⟶ A') (x : 𝟙_ C ⟶ X) (ξ : 𝟙_ C ⟶ (ᘁX : C)) (b : 𝟙_ C ⟶ B) :
    multiplicityComposition k [A, A'] [B] X
        (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (a' ⊗ₘ x)))) ⊗ₜ[k]
          ((λ_ (𝟙_ C)).inv ≫ (ξ ⊗ₘ b))) =
      (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫
        (a' ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (pairing x ξ ⊗ₘ b) ≫ (λ_ B).hom)))) := by
  change (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (a' ⊗ₘ x)))) ⊗ₘ
        ((λ_ (𝟙_ C)).inv ≫ (ξ ⊗ₘ b))) ≫
      ((tensorListConcat [A, A'] [X]).hom ⊗ₘ 𝟙 _) ≫ (α_ (A ⊗ A') X ((ᘁX : C) ⊗ B)).hom ≫
      (A ⊗ A') ◁ (α_ X (ᘁX : C) B).inv ≫ (A ⊗ A') ◁ (ε_ (ᘁX : C) X ▷ B) ≫
      (A ⊗ A') ◁ (λ_ B).hom ≫ (tensorListConcat [A, A'] [B]).inv = _
  have hB : (tensorListConcat [A, A'] [B]).inv = (α_ A A' B).hom := by
    change (α_ A A' B).hom ≫ A ◁ 𝟙 (A' ⊗ B) = _
    rw [whiskerLeft_id, Category.comp_id]
  rw [tensorListConcat_pair_singleton, hB]
  simp only [pairing]
  monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The contraction of the two middle factors commutes with a map of the last factor. -/
theorem contraction_natural_right {B B' X : C} [HasLeftDual X] (g : B ⟶ B') :
    X ◁ (ᘁX : C) ◁ g ≫ (α_ X (ᘁX : C) B').inv ≫ ε_ (ᘁX : C) X ▷ B' ≫ (λ_ B').hom =
      (α_ X (ᘁX : C) B).inv ≫ ε_ (ᘁX : C) X ▷ B ≫ (λ_ B).hom ≫ g := by
  calc _ = (α_ X (ᘁX : C) B).inv ≫ ((X ⊗ (ᘁX : C)) ◁ g ≫ ε_ (ᘁX : C) X ▷ B') ≫
        (λ_ B').hom := by monoidal
    _ = (α_ X (ᘁX : C) B).inv ≫ (ε_ (ᘁX : C) X ▷ B ≫ 𝟙_ C ◁ g) ≫ (λ_ B').hom := by
        rw [whisker_exchange]
    _ = _ := by monoidal

/-- Naturality in the other factors: composing commutes with maps `f : A ⟶ A'` and
`g : B ⟶ B'` of the factors that are not contracted. -/
theorem multiplicityComposition_natural {A A' B B' X : C} [HasLeftDual X] (f : A ⟶ A')
    (g : B ⟶ B') (φ : 𝟙_ C ⟶ A ⊗ X) (ψ : 𝟙_ C ⟶ (ᘁX : C) ⊗ B) :
    multiplicityComposition k [A'] [B'] X ((φ ≫ f ▷ X) ⊗ₜ[k] (ψ ≫ (ᘁX : C) ◁ g)) =
      multiplicityComposition k [A] [B] X (φ ⊗ₜ[k] ψ) ≫ (f ⊗ₘ g) := by
  change (λ_ (𝟙_ C)).inv ≫ ((φ ≫ f ▷ X) ⊗ₘ (ψ ≫ (ᘁX : C) ◁ g)) ≫
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (α_ A' X ((ᘁX : C) ⊗ B')).hom ≫ A' ◁ (α_ X (ᘁX : C) B').inv ≫
      A' ◁ (ε_ (ᘁX : C) X ▷ B') ≫ A' ◁ (λ_ B').hom ≫ 𝟙 _ =
    ((λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (α_ A X ((ᘁX : C) ⊗ B)).hom ≫ A ◁ (α_ X (ᘁX : C) B).inv ≫
      A ◁ (ε_ (ᘁX : C) X ▷ B) ≫ A ◁ (λ_ B).hom ≫ 𝟙 _) ≫ (f ⊗ₘ g)
  simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
  rw [← tensorHom_comp_tensorHom, tensorHom_def (f ▷ X) ((ᘁX : C) ◁ g), tensorHom_def f g]
  calc _ = (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ (α_ A X ((ᘁX : C) ⊗ B)).hom ≫
        f ▷ (X ⊗ (ᘁX : C) ⊗ B) ≫ A' ◁ (X ◁ (ᘁX : C) ◁ g ≫ (α_ X (ᘁX : C) B').inv ≫
          ε_ (ᘁX : C) X ▷ B' ≫ (λ_ B').hom) := by monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ (α_ A X ((ᘁX : C) ⊗ B)).hom ≫
        (f ▷ (X ⊗ (ᘁX : C) ⊗ B) ≫ A' ◁ ((α_ X (ᘁX : C) B).inv ≫
          ε_ (ᘁX : C) X ▷ B ≫ (λ_ B).hom)) ≫ A' ◁ g := by
        rw [contraction_natural_right]; monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ (α_ A X ((ᘁX : C) ⊗ B)).hom ≫
        (A ◁ ((α_ X (ᘁX : C) B).inv ≫ ε_ (ᘁX : C) X ▷ B ≫ (λ_ B).hom) ≫ f ▷ B) ≫
        A' ◁ g := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- Value: the unit isomorphism `u : 𝟙 ≅ 𝟙 ⊗ 𝟙`, as an element of the multiplicity spaces
`⟨𝟙, 𝟙⟩` and `⟨𝟙*, 𝟙⟩`, composed with itself along the unit object is `u` again. -/
theorem multiplicityComposition_leftUnitor_inv :
    multiplicityComposition k [𝟙_ C] [𝟙_ C] (𝟙_ C)
      ((λ_ (𝟙_ C)).inv ⊗ₜ[k] (λ_ (𝟙_ C)).inv) = (λ_ (𝟙_ C)).inv := by
  change (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C ⊗ 𝟙_ C)).hom ≫
      𝟙_ C ◁ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ 𝟙_ C ◁ ((ρ_ (𝟙_ C)).hom ▷ 𝟙_ C) ≫
      𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (λ_ (𝟙_ C)).inv
  monoidal_coherence

end Composition

/-! ### Rational vector spaces -/

section Vect

/-- Instance of the source's kind (vector spaces over `ℚ`): composing the identity of the unit
with itself along the unit gives the identity of the unit. -/
theorem multiplicityComposition_unit_moduleCat :
    multiplicityComposition ℚ ([] : List (ModuleCat.{0} ℚ)) [] (𝟙_ (ModuleCat.{0} ℚ))
      (𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ⊗ₜ[ℚ] 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  rw [multiplicityComposition_unit]
  exact Category.comp_id _

/-- Non-degeneracy: over `ℚ` the composition map along the unit is not the zero map. -/
theorem multiplicityComposition_unit_moduleCat_ne_zero :
    multiplicityComposition ℚ ([] : List (ModuleCat.{0} ℚ)) [] (𝟙_ (ModuleCat.{0} ℚ)) ≠ 0 := by
  intro h
  have h1 := multiplicityComposition_unit_moduleCat
  rw [h] at h1
  have h2 := congrArg
    (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => f.hom (1 : ℚ)) h1
  simp at h2
  have h3 : (0 : ℚ) = 1 := h2
  norm_num at h3

/-- Value with other factors present, over `ℚ`: with `u : ℚ ≅ ℚ ⊗ ℚ` the unit isomorphism, the
composite of `2u ∈ ⟨ℚ, ℚ⟩` and `3u ∈ ⟨ℚ*, ℚ⟩` along `ℚ` is `6u`: the middle factors are
contracted to the product of the two scalars. -/
theorem multiplicityComposition_two_three :
    multiplicityComposition ℚ [𝟙_ (ModuleCat.{0} ℚ)] [𝟙_ (ModuleCat.{0} ℚ)] (𝟙_ (ModuleCat.{0} ℚ))
      (((2 : ℚ) • (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv) ⊗ₜ[ℚ]
        ((3 : ℚ) • (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)) =
      (6 : ℚ) • (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv := by
  refine (congrArg _ (TensorProduct.smul_tmul_smul (2 : ℚ) 3 _ _)).trans ?_
  refine (map_smul _ _ _).trans ?_
  refine (congrArg _ (multiplicityComposition_leftUnitor_inv ℚ)).trans ?_
  exact congrArg (fun c : ℚ => c • (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
    (by norm_num : (2 : ℚ) * 3 = 6)

/-- The value `6u` above is not zero. -/
theorem six_smul_leftUnitor_inv_ne_zero :
    (6 : ℚ) • (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≠ 0 := by
  intro h
  have h1 : ((6 : ℚ) • (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom =
      (6 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
    rw [Linear.smul_comp, Iso.inv_hom_id]
  rw [h, Limits.zero_comp] at h1
  have h2 := congrArg
    (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => f.hom (1 : ℚ)) h1
  simp at h2
  have h3 : (0 : ℚ) = 6 := h2
  norm_num at h3

end Vect

/-! ### Finite-dimensional rational vector spaces -/

section FiniteDimensional

attribute [local instance] BraidedCategory.hasLeftDualOfHasRightDual

/-- In finite-dimensional rational vector spaces, where `X*` is the dual space and the evaluation
is `x ⊗ ξ ↦ ξ(x)`, the scalar `⟨x, ξ⟩` is `ξ(x)`. -/
theorem pairing_fgModuleCat (X : FGModuleCat.{0} ℚ) (x : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ X)
    (ξ : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ (ᘁX : FGModuleCat.{0} ℚ)) :
    pairing x ξ = Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)) •
      𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have h1 : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv.hom (1 : ℚ) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) :=
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply (M := 𝟙_ (ModuleCat.{0} ℚ)) (1 : ℚ)
  have h2 : (x.hom ⊗ₘ ξ.hom).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
      x.hom.hom (1 : ℚ) ⊗ₜ[ℚ] ξ.hom.hom (1 : ℚ) := rfl
  have h3 : (β_ X.obj (FGModuleCat.FGModuleCatDual ℚ X).obj).hom.hom
      (x.hom.hom (1 : ℚ) ⊗ₜ[ℚ] ξ.hom.hom (1 : ℚ)) =
      ξ.hom.hom (1 : ℚ) ⊗ₜ[ℚ] x.hom.hom (1 : ℚ) := rfl
  have h4 : (FGModuleCat.FGModuleCatEvaluation ℚ X).hom.hom
      (ξ.hom.hom (1 : ℚ) ⊗ₜ[ℚ] x.hom.hom (1 : ℚ)) =
      Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)) :=
    FGModuleCat.FGModuleCatEvaluation_apply ℚ X _ _
  have h5 : InducedCategory.Hom.hom
      (Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)) •
        𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) =
      Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)) •
        InducedCategory.Hom.hom (𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) := rfl
  change (FGModuleCat.FGModuleCatEvaluation ℚ X).hom.hom
    ((β_ X.obj (FGModuleCat.FGModuleCatDual ℚ X).obj).hom.hom
      ((x.hom ⊗ₘ ξ.hom).hom ((λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv.hom (1 : ℚ)))) = _
  refine ((congrArg _ ((congrArg _ ((congrArg _ h1).trans h2)).trans h3)).trans h4).trans ?_
  rw [h5, ModuleCat.hom_smul, LinearMap.smul_apply]
  exact (mul_one (Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)))).symm

/-- Instance of the source's kind along an object that is not the unit: for finite-dimensional
rational vector spaces `A`, `B`, `X`, vectors `a`, `x`, `b` and a functional `ξ` on `X`, each given
as a map out of `ℚ`, the composite of `a ⊗ x ∈ ⟨A, X⟩` and `ξ ⊗ b ∈ ⟨X*, B⟩` along `X` is
`ξ(x) • (a ⊗ b) ∈ ⟨A, B⟩`: the middle factors `x` and `ξ` are contracted to the number `ξ(x)`. -/
theorem multiplicityComposition_fgModuleCat {A B X : FGModuleCat.{0} ℚ}
    (a : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ A) (x : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ X)
    (ξ : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ (ᘁX : FGModuleCat.{0} ℚ)) (b : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ B) :
    multiplicityComposition ℚ [A] [B] X
        (((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (a ⊗ₘ x)) ⊗ₜ[ℚ]
          ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (ξ ⊗ₘ b))) =
      Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)) •
        ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (a ⊗ₘ b)) := by
  rw [multiplicityComposition_tmul_tmul, pairing_fgModuleCat]
  have h : (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ⊗ₘ b) ≫ (λ_ B).hom = b := by
    rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [tensorHom_def (_ • 𝟙 _) b, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.smul_comp, Linear.comp_smul, ← tensorHom_def, h, tensorHom_def a,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul, ← tensorHom_def]

/-- The vector `v` of a finite-dimensional rational vector space as a map out of `ℚ`. -/
def vec (V : FGModuleCat.{0} ℚ) (v : V) : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ V :=
  InducedCategory.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V v))

theorem vec_apply (V : FGModuleCat.{0} ℚ) (v : V) : (vec V v).hom.hom (1 : ℚ) = v :=
  one_smul ℚ v

/-- A number: in the plane `X = ℚ²` take the vector `x = (1, 2)` and the functional
`ξ = 3 e₁* + 4 e₂*`, so that `ξ(x) = 11`.  Then `(a ⊗ x) ∘_X (ξ ⊗ b) = 11 • (a ⊗ b)`. -/
theorem multiplicityComposition_fgModuleCat_plane {A B : FGModuleCat.{0} ℚ}
    (a : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ A) (b : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ B) :
    multiplicityComposition ℚ [A] [B] (FGModuleCat.of ℚ (Fin 2 → ℚ))
        (((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫
            (a ⊗ₘ vec (FGModuleCat.of ℚ (Fin 2 → ℚ)) ![1, 2])) ⊗ₜ[ℚ]
          ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫
            (vec (ᘁ(FGModuleCat.of ℚ (Fin 2 → ℚ)) : FGModuleCat.{0} ℚ)
              ((3 : ℚ) • LinearMap.proj 0 + (4 : ℚ) • LinearMap.proj 1) ⊗ₘ b))) =
      (11 : ℚ) • ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (a ⊗ₘ b)) := by
  rw [multiplicityComposition_fgModuleCat, vec_apply, vec_apply]
  congr 1
  show (3 : ℚ) * 1 + 4 * 2 = 11
  norm_num

end FiniteDimensional

end CategoryTheory.MonoidalCategory.MultiplicityCompositionSanity
