import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity.Widening.FurtherChecks2

namespace CategoryTheory.MonoidalCategory

namespace RotationSquare

open PivotalCategory SphericalDimension

universe w v u

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- Auxiliary: the pivotal component of a dual is the mate of the inverse pivotal component,
`i_{ᘁB} = ᘁ(i_B⁻¹)`; from `pivot_whiskerRight_pivotEv` (monoidality and naturality of `i`).
Catalogue: qt-con-cyclic-isomorphism-z-on-multiplicity-spaces. -/
theorem leftAdjointMate_pivot_inv (B : C) :
    leftAdjointMate (pivot B).inv = (pivot (ᘁB : C)).hom := by
  apply SphericalDimension.eq_of_whisker_comp_ev (P := (ᘁ(ᘁ(ᘁB : C) : C) : C))
    (Y := (ᘁ(ᘁB : C) : C))
  rw [leftAdjointMate_comp_evaluation]
  have h := pivot_whiskerRight_pivotEv B
  rw [← h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rfl

/-- Auxiliary: the rotation in the coordinates `g : ᘁB ⟶ A`, taken twice, is the identity:
`i_A⁻¹ ∘ ᘁ(i_B⁻¹ ∘ ᘁg) = g`.
Catalogue: qt-con-cyclic-isomorphism-z-on-multiplicity-spaces. -/
theorem leftAdjointMate_rotate_rotate (A B : C) (g : (ᘁB : C) ⟶ A) :
    leftAdjointMate (leftAdjointMate g ≫ (pivot B).inv) ≫ (pivot A).inv = g := by
  rw [comp_leftAdjointMate, leftAdjointMate_pivot_inv, Category.assoc, ← Category.assoc,
    ← pivot_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [PivotalCategory C] in
/-- Auxiliary: every `φ : 𝟙 ⟶ A ⊗ B` is `(g ⊗ 1) ∘ η_{ᘁB}` for some `g : ᘁB ⟶ A`.
Catalogue: qt-con-cyclic-isomorphism-z-on-multiplicity-spaces. -/
theorem exists_coevaluation_comp (A B : C) (φ : 𝟙_ C ⟶ A ⊗ B) :
    ∃ g : (ᘁB : C) ⟶ A, φ = η_ (ᘁB : C) B ≫ g ▷ B := by
  obtain ⟨f, rfl⟩ := (tensorRightHomEquiv (𝟙_ C) (ᘁB : C) B A).surjective φ
  refine ⟨(λ_ (ᘁB : C)).inv ≫ f, ?_⟩
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  monoidal

end Rigid

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- Auxiliary: on `⟨A, B⟩`, the pivotal rotation of `(g ⊗ 1) ∘ η_{ᘁB}` is
`((i_B⁻¹ ∘ ᘁg) ⊗ 1) ∘ η_{ᘁA}`.
Catalogue: qt-con-cyclic-isomorphism-z-on-multiplicity-spaces. -/
theorem pivotalMultiplicityRotation_coevaluation_comp (A B : C) (g : (ᘁB : C) ⟶ A) :
    rotateMultiplicity k [A] B (pivot B) (η_ (ᘁB : C) B ≫ g ▷ B) =
      η_ (ᘁA : C) A ≫ (leftAdjointMate g ≫ (pivot B).inv) ▷ A := by
  have hz : (λ_ (ᘁB : C)).inv ≫ ((η_ (ᘁB : C) B ≫ g ▷ B) ≫ 𝟙 (A ⊗ B)) ▷ (ᘁB : C) ≫
      (α_ A B (ᘁB : C)).hom ≫ A ◁ ε_ (ᘁB : C) B ≫ (ρ_ A).hom = g := by
    calc _ = (λ_ (ᘁB : C)).inv ≫ η_ (ᘁB : C) B ▷ (ᘁB : C) ≫ (α_ _ _ _).hom ≫
          (g ▷ (B ⊗ (ᘁB : C)) ≫ A ◁ ε_ (ᘁB : C) B) ≫ (ρ_ A).hom := by monoidal
      _ = (λ_ (ᘁB : C)).inv ≫ η_ (ᘁB : C) B ▷ (ᘁB : C) ≫ (α_ _ _ _).hom ≫
          ((ᘁB : C) ◁ ε_ (ᘁB : C) B ≫ g ▷ 𝟙_ C) ≫ (ρ_ A).hom := by rw [whisker_exchange]
      _ = ((λ_ (ᘁB : C)).inv ≫ (η_ (ᘁB : C) B ▷ (ᘁB : C) ≫ (α_ _ _ _).hom ≫
          (ᘁB : C) ◁ ε_ (ᘁB : C) B)) ≫ g ▷ 𝟙_ C ≫ (ρ_ A).hom := by
        simp only [Category.assoc]
      _ = g := by
        rw [ExactPairing.evaluation_coevaluation]
        simp
  show η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫ (ᘁ(ᘁB : C) : C) ◁ ((λ_ (ᘁB : C)).inv ≫
      ((η_ (ᘁB : C) B ≫ g ▷ B) ≫ 𝟙 (A ⊗ B)) ▷ (ᘁB : C) ≫ (α_ A B (ᘁB : C)).hom ≫
        A ◁ ε_ (ᘁB : C) B ≫ (ρ_ A).hom) ≫ (pivot B).inv ▷ A ≫ 𝟙 (B ⊗ A) = _
  rw [hz, Category.comp_id, comp_whiskerRight, coevaluation_comp_leftAdjointMate_assoc,
    whisker_exchange]

end Linear

end RotationSquare

open PivotalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- The pivotal rotation `z = rotateMultiplicity` of
`Canon.CategoryTheory.Monoidal.Fusion.Multiplicity` on a two-strand multiplicity space is an
involution: `z(z φ) = φ` for `φ ∈ ⟨A, B⟩`, the case `n = 2` of the source's `zⁿ = id`, for the
pivotal structure of `C` (natural and monoidal). Not claimed: `zⁿ = id` for `n ≠ 2`.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.3).
Catalogue: qt-con-cyclic-isomorphism-z-on-multiplicity-spaces. -/
theorem pivotalMultiplicityRotation_pivotalMultiplicityRotation (A B : C)
    (φ : MultiplicitySpace ([A] ++ [B])) :
    rotateMultiplicity k [B] A (pivot A) (rotateMultiplicity k [A] B (pivot B) φ) = φ := by
  obtain ⟨g, hg⟩ := RotationSquare.exists_coevaluation_comp A B φ
  have e1 := RotationSquare.pivotalMultiplicityRotation_coevaluation_comp k A B g
  have e2 := RotationSquare.pivotalMultiplicityRotation_coevaluation_comp k B A
    (leftAdjointMate g ≫ (pivot B).inv)
  rw [RotationSquare.leftAdjointMate_rotate_rotate] at e2
  subst hg
  exact (congrArg (rotateMultiplicity k [B] A (pivot A)) e1).trans e2

end CategoryTheory.MonoidalCategory
