import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity.Widening.Agreement3

namespace CategoryTheory.MonoidalCategory

namespace FurtherChecks3

open PivotalCategory

universe w v u

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Auxiliary: bending `ψ ⊗ 1` back with the pairing `(ᘁB, B)` and then up again with its
coevaluation gives `ψ`.
Catalogue: qt-con-cyclic-isomorphism-z-on-multiplicity-spaces. -/
theorem coev_comp_bend {A B : C} [HasLeftDual B] (φ : 𝟙_ C ⟶ A ⊗ B) :
    η_ (ᘁB : C) B ≫ ((λ_ (ᘁB : C)).inv ≫ φ ▷ (ᘁB : C) ≫ (α_ A B (ᘁB : C)).hom ≫
      A ◁ ε_ (ᘁB : C) B ≫ (ρ_ A).hom) ▷ B = φ := by
  have h := (tensorRightHomEquiv (𝟙_ C) (ᘁB : C) B A).apply_symm_apply φ
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at h
  have key : η_ (ᘁB : C) B ≫ (λ_ (ᘁB : C)).inv ▷ B =
      (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ (ᘁB : C) B ≫ (α_ _ _ _).inv := by
    rw [← unitors_inv_equal, ← leftUnitor_inv_naturality_assoc]
    monoidal
  conv_rhs => rw [← h]
  rw [comp_whiskerRight, ← Category.assoc, key]
  simp only [Category.assoc]

end Rigid

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [LeftRigidCategory C] [PivotalCategory C]

/-- Auxiliary: `z` on `⟨A, B⟩` written out: `B` is bent down by `ε_B` and up by `η_{ᘁᘁB}`, and
`ᘁᘁB` is identified with `B` by the pivotal component.
Catalogue: qt-con-cyclic-isomorphism-z-on-multiplicity-spaces. -/
theorem pivotalMultiplicityRotation_pair_apply (A B : C) (φ : 𝟙_ C ⟶ A ⊗ B) :
    rotateMultiplicity k [A] B (pivot B) φ = η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫
      (ᘁ(ᘁB : C) : C) ◁ ((λ_ (ᘁB : C)).inv ≫ φ ▷ (ᘁB : C) ≫ (α_ A B (ᘁB : C)).hom ≫
        A ◁ ε_ (ᘁB : C) B ≫ (ρ_ A).hom) ≫ (pivot B).inv ▷ A := by
  show η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫ (ᘁ(ᘁB : C) : C) ◁ ((λ_ (ᘁB : C)).inv ≫
      (φ ≫ 𝟙 (A ⊗ B)) ▷ (ᘁB : C) ≫ (α_ A B (ᘁB : C)).hom ≫ A ◁ ε_ (ᘁB : C) B ≫
      (ρ_ A).hom) ≫ (pivot B).inv ▷ A ≫ 𝟙 (B ⊗ A) = _
  simp

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Auxiliary: `i_{ᘁA} ≫ (i_A)^* = 1` (Selinger, Lemma 4.11), from
`PivotalDualEvaluation.pivot_whiskerRight_pivotEv`.
Catalogue: qt-con-cyclic-isomorphism-z-on-multiplicity-spaces. -/
theorem pivot_leftDual_comp_leftAdjointMate (A : C) :
    (pivot (ᘁA : C)).hom ≫ (ᘁ(pivot A).hom) = 𝟙 _ := by
  apply PivotalDualEvaluation.eq_of_whisker_comp_ev (P := (ᘁA : C)) (Y := A)
  rw [MonoidalCategory.whiskerLeft_comp_assoc, leftAdjointMate_comp_evaluation,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← PivotalDualEvaluation.pivot_whiskerRight_pivotEv A, whisker_exchange_assoc]
  rfl

/-- The cyclic isomorphism `z` of the pivotal structure, applied twice on two-strand coupons, is
the identity: `z(z(φ)) = φ` for `φ ∈ ⟨A, B⟩`, with `z : ⟨A, B⟩ → ⟨B, A⟩` and then
`z : ⟨B, A⟩ → ⟨A, B⟩` (the case `n = 2` of the source's `zⁿ = id`).
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.3).
Catalogue: qt-con-cyclic-isomorphism-z-on-multiplicity-spaces. -/
theorem pivotalMultiplicityRotation_pivotalMultiplicityRotation_pair (A B : C)
    (φ : MultiplicitySpace [A, B]) :
    rotateMultiplicity k [B] A (pivot A) (rotateMultiplicity k [A] B (pivot B) φ) = φ := by
  set f : (ᘁB : C) ⟶ A := (λ_ (ᘁB : C)).inv ≫ φ ▷ (ᘁB : C) ≫ (α_ A B (ᘁB : C)).hom ≫
    A ◁ ε_ (ᘁB : C) B ≫ (ρ_ A).hom with hf
  have h1 : (rotateMultiplicity k [A] B (pivot B) φ : 𝟙_ C ⟶ B ⊗ A) =
      η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫ ((pivot B).inv ⊗ₘ f) := by
    rw [tensorHom_def']
    exact pivotalMultiplicityRotation_pair_apply k A B φ
  have h2 : (λ_ (ᘁA : C)).inv ≫ (η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫ ((pivot B).inv ⊗ₘ f)) ▷ (ᘁA : C) ≫
      (α_ B A (ᘁA : C)).hom ≫ B ◁ ε_ (ᘁA : C) A ≫ (ρ_ B).hom = (ᘁf) ≫ (pivot B).inv := by
    rw [leftAdjointMate_comp, comp_whiskerRight, Category.assoc]
  refine (pivotalMultiplicityRotation_pair_apply k B A _).trans ?_
  rw [h1, h2]
  have hn : f ≫ (pivot A).hom = (pivot (ᘁB : C)).hom ≫ (ᘁ(ᘁf)) := pivot_naturality f
  have hn' : (ᘁ(ᘁf)) ≫ (pivot A).inv = (pivot (ᘁB : C)).inv ≫ f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hd : (pivot (ᘁB : C)).inv = (ᘁ(pivot B).hom) := by
    rw [← Category.comp_id (pivot (ᘁB : C)).inv, ← pivot_leftDual_comp_leftAdjointMate B,
      Iso.inv_hom_id_assoc]
  refine Eq.trans (?_ : _ = η_ (ᘁB : C) B ≫ f ▷ B) ?_
  swap
  · rw [hf]; exact coev_comp_bend φ
  calc η_ (ᘁ(ᘁA : C) : C) (ᘁA : C) ≫ (ᘁ(ᘁA : C) : C) ◁ ((ᘁf) ≫ (pivot B).inv) ≫
        (pivot A).inv ▷ B
      = (η_ (ᘁ(ᘁA : C) : C) (ᘁA : C) ≫ (ᘁ(ᘁA : C) : C) ◁ (ᘁf)) ≫
          (pivot A).inv ▷ _ ≫ A ◁ (pivot B).inv := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [whisker_exchange]
    _ = η_ (ᘁ(ᘁ(ᘁB : C) : C) : C) (ᘁ(ᘁB : C) : C) ≫ ((ᘁ(ᘁf)) ≫ (pivot A).inv) ▷ _ ≫
          A ◁ (pivot B).inv := by
        rw [← coevaluation_comp_leftAdjointMate, comp_whiskerRight]
        simp only [Category.assoc]
    _ = (η_ (ᘁ(ᘁ(ᘁB : C) : C) : C) (ᘁ(ᘁB : C) : C) ≫ (ᘁ(pivot B).hom) ▷ _) ≫
          (ᘁB : C) ◁ (pivot B).inv ≫ f ▷ B := by
        rw [hn', hd, comp_whiskerRight]
        simp only [Category.assoc]
        rw [whisker_exchange]
    _ = η_ (ᘁB : C) B ≫ f ▷ B := by
        rw [coevaluation_comp_leftAdjointMate]
        simp only [Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]

end FurtherChecks3

end CategoryTheory.MonoidalCategory
