import Canon.AlgebraicTopology.CofibrationCategory.HomotopyCategory
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

universe v u

open CategoryTheory Limits ZeroObject

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [CategoryWithWeakEquivalences C]
  [CategoryWithCofibrations C] [HasZeroMorphisms C] [HasZeroObject C]

variable {C} in
/-- An object `A` of a pointed category with weak equivalences is weakly contractible if the
unique morphism `A ⟶ *` to the zero object is a weak equivalence.
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 394, prose (unnumbered).
Catalogue: ht-def-cone-functor. -/
def IsWeaklyContractible (A : C) : Prop := weakEquivalences C (0 : A ⟶ 0)

/-- A cone functor on a pointed cofibration category `C`: a functor `Cone : C ⥤ C` with a natural
transformation `i : Id ⟶ Cone` such that every `i_A : A ⟶ Cone(A)` is a cofibration and every
`Cone(A)` is weakly contractible.
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 394, prose (unnumbered).
Catalogue: ht-def-cone-functor. -/
structure ConeFunctor where
  /-- the functor `Cone : C ⥤ C` -/
  cone : C ⥤ C
  /-- the cone inclusion `i : Id ⟶ Cone` -/
  ι : 𝟭 C ⟶ cone
  /-- every `i_A : A ⟶ Cone(A)` is a cofibration -/
  cofibrations_ι (A : C) : cofibrations C (ι.app A)
  /-- every `Cone(A)` is weakly contractible -/
  isWeaklyContractible_cone (A : C) : IsWeaklyContractible (cone.obj A)

/-- The category of cones `Cone(C)`: the full subcategory of `cof C` on the cofibrations
`i : A ⟶ X` whose target `X` is weakly contractible.
See more: Schwede, Symmetric spectra, Ch. IV, Exercise E.IV.6.
Catalogue: ht-con-category-of-cones-in-a-pointed-cofibration-category. -/
abbrev ConeCategory : Type (max u v) :=
  ObjectProperty.FullSubcategory fun i : CofibrationArrow C ↦ IsWeaklyContractible i.obj.right

/-- A morphism of `Cone(C)` is a cofibration when it is one in `cof C` (the weak equivalences are
likewise inherited from `cof C`, by Mathlib's instance on full subcategories).
See more: Schwede, Symmetric spectra, Ch. IV, Exercise E.IV.6.
Catalogue: ht-con-category-of-cones-in-a-pointed-cofibration-category. -/
instance ConeCategory.categoryWithCofibrations : CategoryWithCofibrations (ConeCategory C) where
  cofibrations := (cofibrations (CofibrationArrow C)).inverseImage (ObjectProperty.ι _)

variable {C}

/-- The cone inclusion `i_A : A ⟶ Cone(A)`, the component of `ι` at `A`.
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 394, prose (unnumbered).
Catalogue: ht-def-cone-functor. -/
def ConeFunctor.inc (K : ConeFunctor C) (A : C) : A ⟶ K.cone.obj A := K.ι.app A

section Plumbing

/-- The cone inclusion `i_A` is a cofibration (plumbing).
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 394, prose (unnumbered).
Catalogue: ht-def-cone-functor. -/
instance ConeFunctor.cofibration_inc (K : ConeFunctor C) (A : C) : Cofibration (K.inc A) :=
  ⟨K.cofibrations_ι A⟩

variable [CofibrationCategory C] [∀ X : C, IsCofibrant X] in
/-- When every object is cofibrant, a cofibration has a pushout along any morphism
(plumbing: C3 for all-cofibrant C, so that the pushouts below exist).
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 394, prose (unnumbered, after the cone functor).
Catalogue: ht-def-cofibration-category-3. -/
instance CofibrationCategory.hasPushout_of_cofibration {A B A' : C} (i : A ⟶ B) [Cofibration i]
    (v : A ⟶ A') : HasPushout i v :=
  CofibrationCategory.hasPushout i v inferInstance inferInstance inferInstance Cofibration.mem

end Plumbing

variable [CofibrationCategory C] [∀ X : C, IsCofibrant X]

namespace ConeFunctor

variable (K : ConeFunctor C)

/-- The suspension functor `Σ : C ⥤ C`, `Σ A = Cone(A)/A`, the pushout of `i_A` along `A ⟶ *`.
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 394, prose (unnumbered, after the cone functor).
Catalogue: ht-con-suspension-functor. -/
noncomputable def suspension : C ⥤ C where
  obj A := pushout (K.inc A) (0 : A ⟶ 0)
  map {A B} f := pushout.desc (K.cone.map f ≫ pushout.inl (K.inc B) (0 : B ⟶ 0))
    (pushout.inr (K.inc B) (0 : B ⟶ 0)) (by
      have h : K.inc A ≫ K.cone.map f = f ≫ K.inc B := (K.ι.naturality f).symm
      rw [← Category.assoc, h, Category.assoc, pushout.condition]
      simp only [zero_comp, comp_zero])
  map_id A := by
    ext; simp only [CategoryTheory.Functor.map_id, Category.id_comp, pushout.desc_inl_inr,
      Category.comp_id]
  map_comp f g := by
    ext; simp only [pushout.inl_desc, pushout.inl_desc_assoc, Functor.map_comp, Category.assoc]

/-- The quotient morphism `p_A : Cone(A) ⟶ Σ A`.
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 394, prose (unnumbered, after the cone functor).
Catalogue: ht-con-suspension-functor. -/
noncomputable def toSuspension (A : C) : K.cone.obj A ⟶ K.suspension.obj A :=
  pushout.inl (K.inc A) (0 : A ⟶ 0)

/-- The suspension functor `Σ : Ho(C) ⥤ Ho(C)` with `γ ⋙ Σ = Σ ⋙ γ`, given that `Σ` preserves weak
equivalences (the gluing lemma).
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 394, prose (unnumbered, after the cone functor).
Catalogue: ht-con-suspension-functor. -/
noncomputable def hoSuspension (hK : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), weakEquivalences C f →
    weakEquivalences C (K.suspension.map f)) : HoCat C ⥤ HoCat C :=
  Localization.Construction.lift (K.suspension ⋙ (weakEquivalences C).Q) fun _ _ f hf ↦
    (weakEquivalences C).Q_inverts _ (hK f hf)

/-- The morphism `0 ∪ Id : Cone(A) ⊔_A Cone(A) ⟶ Σ A`, zero on the first cone and `p_A` on the
second.
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 395, prose (unnumbered, before Prop. 1.18).
Catalogue: ht-con-collapse-morphism-kappa-a-on-a-suspension-object. -/
noncomputable def doubleConeToSuspension (A : C) :
    pushout (K.inc A) (K.inc A) ⟶ K.suspension.obj A :=
  pushout.desc 0 (K.toSuspension A) (by
    rw [comp_zero]; exact (pushout.condition.trans zero_comp).symm)

/-- The morphism `p ∪ p : Cone(A) ⊔_A Cone(A) ⟶ Σ A ∨ Σ A`, the `k`-th cone to the `k`-th summand.
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 395, prose (unnumbered, before Prop. 1.18).
Catalogue: ht-con-collapse-morphism-kappa-a-on-a-suspension-object. -/
noncomputable def doubleConeToWedge [HasBinaryCoproducts C] (A : C) :
    pushout (K.inc A) (K.inc A) ⟶ K.suspension.obj A ⨿ K.suspension.obj A :=
  pushout.desc (K.toSuspension A ≫ coprod.inl) (K.toSuspension A ≫ coprod.inr)
    (by
      have h : K.inc A ≫ K.toSuspension A = 0 := pushout.condition.trans zero_comp
      simp only [← Category.assoc, h, zero_comp])

/-- The collapse morphism `κ_A = γ(p ∪ p) ∘ γ(0 ∪ Id)⁻¹ : Σ A ⟶ Σ A ∨ Σ A` in `Ho(C)`, given
that `0 ∪ Id` is a weak equivalence (the gluing lemma).
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 395, prose (unnumbered, before Prop. 1.18).
Catalogue: ht-con-collapse-morphism-kappa-a-on-a-suspension-object. -/
noncomputable def collapse [HasBinaryCoproducts C] (A : C)
    (hA : weakEquivalences C (K.doubleConeToSuspension A)) :
    (weakEquivalences C).Q.obj (K.suspension.obj A) ⟶
      (weakEquivalences C).Q.obj (K.suspension.obj A ⨿ K.suspension.obj A) :=
  (Localization.isoOfHom (weakEquivalences C).Q (weakEquivalences C) _ hA).inv ≫
    (weakEquivalences C).Q.map (K.doubleConeToWedge A)

variable {A B : C} (i : A ⟶ B) [Cofibration i]

/-- The morphism `0 ∪ q : C(i) = Cone(A) ⊔_A B ⟶ B/A` collapsing `Cone(A)`.
See more: Schwede, Symmetric spectra, Ch. IV §1, equation (1.22), p. 396.
Catalogue: ht-con-connecting-map-of-a-cofiber-sequence. -/
noncomputable def mappingConeToQuotient : pushout (K.inc A) i ⟶ pushout i (0 : A ⟶ 0) :=
  pushout.desc 0 (pushout.inl i (0 : A ⟶ 0)) (by
    rw [comp_zero]; exact (pushout.condition.trans zero_comp).symm)

/-- The morphism `p ∪ 0 : C(i) = Cone(A) ⊔_A B ⟶ Σ A` collapsing `B`.
See more: Schwede, Symmetric spectra, Ch. IV §1, equation (1.22), p. 396.
Catalogue: ht-con-connecting-map-of-a-cofiber-sequence. -/
noncomputable def mappingConeToSuspension : pushout (K.inc A) i ⟶ K.suspension.obj A :=
  pushout.desc (K.toSuspension A) 0 (by
    rw [comp_zero]; exact pushout.condition.trans zero_comp)

/-- The connecting morphism `δ(i) = γ(p ∪ 0) ∘ γ(0 ∪ q)⁻¹ : B/A ⟶ Σ A` in `Ho(C)` of a cofibration
`i : A ⟶ B`, given that `0 ∪ q` is a weak equivalence (the gluing lemma).
See more: Schwede, Symmetric spectra, Ch. IV §1, equation (1.22), p. 396.
Catalogue: ht-con-connecting-map-of-a-cofiber-sequence. -/
noncomputable def connectingMap (hi : weakEquivalences C (K.mappingConeToQuotient i)) :
    (weakEquivalences C).Q.obj (pushout i (0 : A ⟶ 0)) ⟶
      (weakEquivalences C).Q.obj (K.suspension.obj A) :=
  (Localization.isoOfHom (weakEquivalences C).Q (weakEquivalences C) _ hi).inv ≫
    (weakEquivalences C).Q.map (K.mappingConeToSuspension i)

/-- The elementary distinguished triangle `A ⟶ B ⟶ B/A ⟶ Σ A` of a cofibration `i` in `Ho(C)`,
with morphisms `γ(i)`, `γ(q)` and `δ(i)`.
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 397, prose (unnumbered).
Catalogue: ht-def-cofiber-sequence-2. -/
noncomputable def cofiberSequence (hi : weakEquivalences C (K.mappingConeToQuotient i)) :
    ComposableArrows (HoCat C) 3 :=
  ComposableArrows.mk₃ ((weakEquivalences C).Q.map i)
    ((weakEquivalences C).Q.map (pushout.inl i (0 : A ⟶ 0))) (K.connectingMap i hi)

end ConeFunctor

end HomotopicalAlgebra
