import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.NormMap

universe u

open CategoryTheory CartesianMonoidalCategory Bicategory

namespace SSet.NormMapSanity

section Generic

variable {B : Type*} [Bicategory B] {F K G : B} {δ : K ⟶ F} {h c : F ⟶ K} {p₁ p₂ : F ⟶ G}
  {s : G ⟶ F} (adjL : h ⊣ δ) (adjR : δ ⊣ c) (adjS : s ⊣ p₂) (σ : δ ≫ p₁ ⟶ δ ≫ p₂)

/-- The component map `p₁ ⟶ h δ p₁ ⟶ h δ p₂ ⟶ c δ p₂ ⟶ p₂` of `N : h ⟶ c` is the composite of
the bijections `(h ⟶ c) ≃ (h δ ⟶ id)`, precomposition with the base change
`p₁ s ⟶ h δ`, and `(p₁ s ⟶ id) ≃ (p₁ ⟶ p₂)`. -/
theorem normMate_eq (N : h ⟶ c) :
    (λ_ p₁).inv ≫ adjL.unit ▷ p₁ ≫ (α_ _ _ _).hom ≫ h ◁ σ ≫ N ▷ _ ≫ (α_ _ _ _).inv ≫
      adjR.counit ▷ p₂ ≫ (λ_ p₂).hom =
    adjS.homEquiv₂ ((mateEquiv adjL adjS).symm σ ≫ adjR.homEquiv₂.symm (N ≫ (λ_ c).inv)) ≫
      (λ_ p₂).hom := by
  have hK := (mateEquiv_eq_iff adjL adjS _ σ).1 ((mateEquiv adjL adjS).apply_symm_apply σ)
  rw [Adjunction.homEquiv₁_symm_apply] at hK
  rw [reassoc_of% hK]
  simp only [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₂_symm_apply, comp_whiskerRight,
    Category.assoc]
  bicategory

/-- The component map of the assembly of `Φ` is `Φ`. -/
theorem normMate_assemble [IsIso ((mateEquiv adjL adjS).symm σ)] (Φ : p₁ ⟶ p₂) :
    (λ_ p₁).inv ≫ adjL.unit ▷ p₁ ≫ (α_ _ _ _).hom ≫ h ◁ σ ≫
      (adjR.homEquiv₂ (inv ((mateEquiv adjL adjS).symm σ) ≫
        adjS.homEquiv₂.symm (Φ ≫ (λ_ p₂).inv)) ≫ (λ_ c).hom) ▷ _ ≫ (α_ _ _ _).inv ≫
      adjR.counit ▷ p₂ ≫ (λ_ p₂).hom = Φ := by
  rw [normMate_eq adjL adjR adjS σ]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply,
    IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply, Iso.inv_hom_id]

/-- The assembly of the component map of `N` is `N`. -/
theorem assemble_normMate [IsIso ((mateEquiv adjL adjS).symm σ)] (N : h ⟶ c) :
    adjR.homEquiv₂ (inv ((mateEquiv adjL adjS).symm σ) ≫ adjS.homEquiv₂.symm
      (((λ_ p₁).inv ≫ adjL.unit ▷ p₁ ≫ (α_ _ _ _).hom ≫ h ◁ σ ≫ N ▷ _ ≫ (α_ _ _ _).inv ≫
        adjR.counit ▷ p₂ ≫ (λ_ p₂).hom) ≫ (λ_ p₂).inv)) ≫ (λ_ c).hom = N := by
  rw [normMate_eq adjL adjR adjS σ]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply,
    IsIso.inv_hom_id_assoc, Equiv.apply_symm_apply, Iso.inv_hom_id]

end Generic

local instance homCategoryQCatNormMapSanity (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {X : SSet.{u}} [KanComplex X] {C : QCat.{u}} (H : LocalSystemHomology X C)
  (E : LocalSystemPushforward (pathFibration X) C) (μ : E.pushRight ⟶ E.pushLeft)
  (ρ : {ρ : localSystemPullback (fst X X) C ≫ localSystemPullback (pathFibration X) C ⟶
      localSystemPullback (snd X X) C ≫ localSystemPullback (pathFibration X) C //
    IsHomotopyClassOf ρ (pathTransport X C)})
  (hsq : constLocalSystem X C ≫ localSystemPullback (fst X X) C =
    constLocalSystem X C ≫ localSystemPullback (snd X X) C)

/-- Characterisation (the source's defining property): the `(x, y)`-components
`L_x ⟶ colim_x L_x ⟶ lim_y L_y ⟶ L_y` of `Nm_X` are the integrals `∫_{P_{x,y}} φ_{x,y} dμ`, i.e.
`localSystemNormMate Nm_X = ∫_e ρ dμ`.
Catalogue: ht-con-norm-map-2. -/
theorem normMate_normMap (S : LocalSystemPushforward (snd X X) C)
    [hS : IsIso (localSystemNormBaseChange H.homologyAdj hsq S)] :
    localSystemNormMate H.homologyAdj H.cohomologyAdj hsq (H.normMap E μ ρ hsq S) =
      E.integral μ ρ.1 := by
  have : IsIso ((mateEquiv H.homologyAdj S.leftAdj).symm (eqToHom hsq)) := hS
  exact normMate_assemble H.homologyAdj H.cohomologyAdj S.leftAdj (eqToHom hsq) (E.integral μ ρ.1)

/-- Characterisation (uniqueness): a transformation `C_*(X; -) ⟶ C^*(X; -)` whose components
`L_x ⟶ L_y` are the integrals `∫_{P_{x,y}} φ_{x,y} dμ` is `Nm_X`.
Catalogue: ht-con-norm-map-2. -/
theorem eq_normMap_of_normMate_eq (S : LocalSystemPushforward (snd X X) C)
    [hS : IsIso (localSystemNormBaseChange H.homologyAdj hsq S)] (N : H.homology ⟶ H.cohomology)
    (hN : localSystemNormMate H.homologyAdj H.cohomologyAdj hsq N = E.integral μ ρ.1) :
    N = H.normMap E μ ρ hsq S := by
  have : IsIso ((mateEquiv H.homologyAdj S.leftAdj).symm (eqToHom hsq)) := hS
  have h2 := assemble_normMate H.homologyAdj H.cohomologyAdj S.leftAdj (eqToHom hsq) N
  change localSystemNormOfFamily H.homologyAdj H.cohomologyAdj hsq S
    (localSystemNormMate H.homologyAdj H.cohomologyAdj hsq N) = N at h2
  rw [← h2, hN]
  rfl

/-- Agreement: `Nm_X` does not depend on the left adjoint `π₂!` (with invertible base change)
used to assemble its components.
Catalogue: ht-con-norm-map-2. -/
theorem normMap_eq_of_pushforward (S S' : LocalSystemPushforward (snd X X) C)
    [IsIso (localSystemNormBaseChange H.homologyAdj hsq S)]
    [IsIso (localSystemNormBaseChange H.homologyAdj hsq S')] :
    H.normMap E μ ρ hsq S = H.normMap E μ ρ hsq S' :=
  eq_normMap_of_normMate_eq H E μ ρ hsq S' _ (normMate_normMap H E μ ρ hsq S)

end SSet.NormMapSanity
