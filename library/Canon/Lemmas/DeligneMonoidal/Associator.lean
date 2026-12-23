/-
The associator of the Deligne product.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.DeligneMonoidal.AssociatorCells

/-!
# The associator of the Deligne product

The reassociation functors form an adjoint equivalence of homomorphisms; its cells are identities
on pure tensors.
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- The reassociations `(C ⊠ D) ⊠ E ⟶ C ⊠ (D ⊠ E)` as a strong transformation. -/
noncomputable def assocTrans :
    tensorLeftAssoc (tensor.{w, v, u} k) ⟶ tensorRightAssoc (tensor.{w, v, u} k) where
  app X := assocHom X.1.1 X.1.2 X.2
  naturality f := assocNatIso f.1.1 f.1.2 f.2
  naturality_naturality η := assocNatIso_naturality η.1.1 η.1.2 η.2
  naturality_id X := by
    obtain ⟨⟨A, B⟩, C⟩ := X
    dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Bicategory.Prod.reassoc,
      Pseudofunctor.id, PrelaxFunctor.id, PrelaxFunctorStruct.id, StrictPseudofunctor.mk',
      Prefunctor.id, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans,
      Iso.prod, Iso.refl]
    refine EqAlong.ext dense₃ ?_ ?_ <;>
      repeat' first
        | with_reducible exact eqAlong_id _ _
        | with_reducible exact eqAlong_tensorId _ _
        | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
        | with_reducible exact eqAlong_leftUnitor _ _
        | with_reducible exact eqAlong_rightUnitor_inv _ _
        | with_reducible apply EqAlong.comp
        | with_reducible apply EqAlong.whiskerLeft
        | with_reducible apply EqAlong.whiskerRight
        | with_reducible apply EqAlong.tensorHom₂
  naturality_comp := by
    intro X Y Z f g
    obtain ⟨⟨A, B⟩, C⟩ := X
    obtain ⟨⟨A', B'⟩, C'⟩ := Y
    obtain ⟨⟨A'', B''⟩, C''⟩ := Z
    obtain ⟨⟨f₁, f₂⟩, f₃⟩ := f
    obtain ⟨⟨g₁, g₂⟩, g₃⟩ := g
    dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Bicategory.Prod.reassoc,
      Pseudofunctor.id, PrelaxFunctor.id, PrelaxFunctorStruct.id, StrictPseudofunctor.mk',
      Prefunctor.id, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans,
      Iso.prod, Iso.refl]
    refine EqAlong.ext dense₃ ?_ ?_ <;>
      repeat' first
        | with_reducible exact eqAlong_id _ _
        | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
        | with_reducible exact (eqAlong_tensorComp _ _ _ _ _ _).inv
        | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
        | with_reducible exact eqAlong_associator _ _ _ _
        | with_reducible exact eqAlong_associator_inv _ _ _ _
        | with_reducible apply EqAlong.comp
        | with_reducible apply EqAlong.whiskerLeft
        | with_reducible apply EqAlong.whiskerRight
        | with_reducible apply EqAlong.tensorHom₂

/-- The inverse reassociations `C ⊠ (D ⊠ E) ⟶ (C ⊠ D) ⊠ E` as a strong transformation. -/
noncomputable def assocInvTrans :
    tensorRightAssoc (tensor.{w, v, u} k) ⟶ tensorLeftAssoc (tensor.{w, v, u} k) where
  app X := assocInvHom X.1.1 X.1.2 X.2
  naturality f := assocInvNatIso f.1.1 f.1.2 f.2
  naturality_naturality η := assocInvNatIso_naturality η.1.1 η.1.2 η.2
  naturality_id X := by
    obtain ⟨⟨A, B⟩, C⟩ := X
    dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Bicategory.Prod.reassoc,
      Pseudofunctor.id, PrelaxFunctor.id, PrelaxFunctorStruct.id, StrictPseudofunctor.mk',
      Prefunctor.id, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans,
      Iso.prod, Iso.refl]
    refine EqAlong.ext dense₃' ?_ ?_ <;>
      repeat' first
        | with_reducible exact eqAlong_id _ _
        | with_reducible exact eqAlong_tensorId _ _
        | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
        | with_reducible exact eqAlong_leftUnitor _ _
        | with_reducible exact eqAlong_rightUnitor_inv _ _
        | with_reducible apply EqAlong.comp
        | with_reducible apply EqAlong.whiskerLeft
        | with_reducible apply EqAlong.whiskerRight
        | with_reducible apply EqAlong.tensorHom₂
  naturality_comp := by
    intro X Y Z f g
    obtain ⟨⟨A, B⟩, C⟩ := X
    obtain ⟨⟨A', B'⟩, C'⟩ := Y
    obtain ⟨⟨A'', B''⟩, C''⟩ := Z
    obtain ⟨⟨f₁, f₂⟩, f₃⟩ := f
    obtain ⟨⟨g₁, g₂⟩, g₃⟩ := g
    dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Bicategory.Prod.reassoc,
      Pseudofunctor.id, PrelaxFunctor.id, PrelaxFunctorStruct.id, StrictPseudofunctor.mk',
      Prefunctor.id, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans,
      Iso.prod, Iso.refl]
    refine EqAlong.ext dense₃' ?_ ?_ <;>
      repeat' first
        | with_reducible exact eqAlong_id _ _
        | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
        | with_reducible exact (eqAlong_tensorComp _ _ _ _ _ _).inv
        | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
        | with_reducible exact eqAlong_associator _ _ _ _
        | with_reducible exact eqAlong_associator_inv _ _ _ _
        | with_reducible apply EqAlong.comp
        | with_reducible apply EqAlong.whiskerLeft
        | with_reducible apply EqAlong.whiskerRight
        | with_reducible apply EqAlong.tensorHom₂

variable (C D E : FinSemisimpleLinCat.{w, v, u} k)

/-- The unit `𝟙 ≅ a ≫ a⁻¹` of the reassociation. -/
noncomputable def assocUnit :
    𝟙 (prodObj (prodObj C D) E) ≅ assocHom C D E ≫ assocInvHom C D E :=
  pureIso dense₃ _ _

/-- The counit `a⁻¹ ≫ a ≅ 𝟙` of the reassociation. -/
noncomputable def assocCounit :
    assocInvHom C D E ≫ assocHom C D E ≅ 𝟙 (prodObj C (prodObj D E)) :=
  pureIso dense₃' _ _

variable {C D E} {I : Type u} [Category.{v} I] (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier)
  (R : I ⥤ E.carrier)

theorem eqAlong_assocUnit : EqAlong (tens (tens P Q) R) (assocUnit C D E).hom := fun i =>
  eqAlong_pureIso dense₃ _ _ ((P.obj i, Q.obj i), R.obj i)

theorem eqAlong_assocCounit : EqAlong (tens P (tens Q R)) (assocCounit C D E).hom := fun i =>
  eqAlong_pureIso dense₃' _ _ (P.obj i, Q.obj i, R.obj i)

set_option maxHeartbeats 2000000 in
/-- The unit of the reassociation equivalence. -/
noncomputable def assocUnitMod :
    𝟙 (tensorLeftAssoc (tensor.{w, v, u} k)) ≅ assocTrans ≫ assocInvTrans :=
  Pseudofunctor.StrongTrans.isoMk (fun X => assocUnit X.1.1 X.1.2 X.2) (by
  intro X Y f
  obtain ⟨⟨A, B⟩, C⟩ := X
  obtain ⟨⟨A', B'⟩, C'⟩ := Y
  obtain ⟨⟨f₁, f₂⟩, f₃⟩ := f
  dsimp [assocTrans, assocInvTrans, tensorLeftAssoc, tensorRightAssoc, tensor,
    Pseudofunctor.prod, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
    Prefunctor.comp, Bicategory.Prod.reassoc, Pseudofunctor.id, PrelaxFunctor.id,
    PrelaxFunctorStruct.id, StrictPseudofunctor.mk', Prefunctor.id, Iso.trans]
  refine EqAlong.ext dense₃ ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocUnit _ _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight)

set_option maxHeartbeats 2000000 in
/-- The counit of the reassociation equivalence. -/
noncomputable def assocCounitMod :
    assocInvTrans ≫ assocTrans ≅ 𝟙 (tensorRightAssoc (tensor.{w, v, u} k)) :=
  Pseudofunctor.StrongTrans.isoMk (fun X => assocCounit X.1.1 X.1.2 X.2) (by
  intro X Y f
  obtain ⟨⟨A, B⟩, C⟩ := X
  obtain ⟨⟨A', B'⟩, C'⟩ := Y
  obtain ⟨⟨f₁, f₂⟩, f₃⟩ := f
  dsimp [assocTrans, assocInvTrans, tensorLeftAssoc, tensorRightAssoc, tensor,
    Pseudofunctor.prod, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
    Prefunctor.comp, Bicategory.Prod.reassoc, Pseudofunctor.id, PrelaxFunctor.id,
    PrelaxFunctorStruct.id, StrictPseudofunctor.mk', Prefunctor.id, Iso.trans]
  refine EqAlong.ext dense₃' ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocCounit _ _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight)

/-- A triangle identity between modifications holds once it holds at every component. -/
theorem triangle_of_app {B : Type*} [Bicategory B] {M : Type*} [Bicategory M] {F G : B ⥤ᵖ M}
    {σ : F ⟶ G} {τ : G ⟶ F} (η : 𝟙 F ≅ σ ≫ τ) (ε : τ ≫ σ ≅ 𝟙 G)
    (h : ∀ X, η.hom.as.app X ▷ σ.app X ≫ (α_ (σ.app X) (τ.app X) (σ.app X)).hom ≫
        σ.app X ◁ ε.hom.as.app X = (λ_ (σ.app X)).hom ≫ (ρ_ (σ.app X)).inv) :
    leftZigzagIso η ε = λ_ σ ≪≫ (ρ_ σ).symm := by
  apply Iso.ext
  refine Pseudofunctor.StrongTrans.homCategory.ext fun X => ?_
  refine Eq.trans ?_ (h X)
  simp [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso]

theorem assoc_left_triangle :
    leftZigzagIso (assocUnitMod.{w, v, u} (k := k)) assocCounitMod =
      λ_ assocTrans ≪≫ (ρ_ assocTrans).symm := by
  refine triangle_of_app _ _ fun X => ?_
  obtain ⟨⟨A, B⟩, C⟩ := X
  change (assocUnit A B C).hom ▷ assocHom A B C ≫
      (α_ (assocHom A B C) (assocInvHom A B C) (assocHom A B C)).hom ≫
        assocHom A B C ◁ (assocCounit A B C).hom =
      (λ_ (assocHom A B C)).hom ≫ (ρ_ (assocHom A B C)).inv
  exact EqAlong.ext dense₃
    (((eqAlong_assocUnit _ _ _).whiskerRight _).comp
      ((eqAlong_associator _ _ _ _).comp
        (EqAlong.whiskerLeft (eqAlong_assocCounit _ _ _))))
    ((eqAlong_leftUnitor _ _).comp (eqAlong_rightUnitor_inv _ _))

/-- The reassociations as an adjoint equivalence of homomorphisms: unit and counit are
identities on pure tensors. -/
noncomputable def associator :
    Bicategory.Equivalence (tensorLeftAssoc (tensor.{w, v, u} k))
      (tensorRightAssoc (tensor.{w, v, u} k)) where
  hom := assocTrans
  inv := assocInvTrans
  unit := assocUnitMod
  counit := assocCounitMod
  left_triangle := assoc_left_triangle

end CategoryTheory.FinSemisimpleLinCat.Deligne
