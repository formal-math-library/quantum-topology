/-
Objects with a unitary isomorphism between their images under two functors.
-/
import Canon.Lemmas.CategoryTheory.Dagger.Semistrict

/-!
# The unitary inserter of two functors

Let `F` and `G` be functors from a category `C` to a dagger category.  The objects `X` of `C` with a
unitary isomorphism between `F X` and `G X` form a category.  If `C` is a strict monoidal category
with duals, and the functors respect this structure up to unitary isomorphisms, then it is a strict
monoidal category with duals too.  So a functor from `C` that is a section of the projection to `C`
is a monoidal isomorphism of `F` and `G`.

## Main definitions

* `CategoryTheory.UnitaryInserter F G`: the category.
* `CategoryTheory.UnitaryInserter.withDuals`: its duals.

## Main results

* `CategoryTheory.UnitaryInserter.isBraidedWithDuals`: if `C` and the functors are braided, so is
  the category.
* `CategoryTheory.UnitaryInserter.exists_iso_of_section`: a section of the projection gives a
  unitary monoidal isomorphism of the two functors.
-/

universe v₁ v₂ u₁ u₂ u w

open CategoryTheory MonoidalCategory ExactPairing TensorCat ComplementaryLemmas.DaggerDuals
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E] [DaggerCategory E]

/-- An object with a unitary isomorphism between its images under two functors. -/
structure UnitaryInserter (F G : C ⥤ E) where
  /-- The object. -/
  as : C
  /-- The isomorphism. -/
  iso : F.obj as ⟶ G.obj as
  isUnitary_iso : IsUnitary iso

/-- The monoidal functor from a monoidal category with duals respects adjoints, and the images of an
object and its dual are paired unitarily. -/
structure MonoidalCategoryWithDuals.IsUnitaryFunctor [MonoidalCategory C] [MonoidalCategory E]
    [LeftRigidCategory E] [IsDaggerMonoidal E] (D : MonoidalCategoryWithDuals C) (F : C ⥤ E)
    [F.Monoidal] : Prop where
  map_dagger {X Y : C} (f : X ⟶ Y) : F.map (D.dagger f) = (F.map f)†
  isUnitary_pairing (X : C) :
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ X (D.star X) (D.pairing X)).IsUnitary

namespace UnitaryInserter

variable {F G : C ⥤ E}

instance : Category (UnitaryInserter F G) where
  Hom a b := { f : a.as ⟶ b.as // F.map f ≫ b.iso = a.iso ≫ G.map f }
  id a := ⟨𝟙 a.as, by rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [F.map_comp, G.map_comp, Category.assoc, g.2, reassoc_of% f.2]⟩

variable (F G) in
/-- The projection forgets the isomorphisms. -/
def proj : UnitaryInserter F G ⥤ C where
  obj := as
  map f := f.1

instance : (proj F G).Faithful := ⟨Subtype.ext⟩

/-- An isomorphism of objects that respects the given isomorphisms. -/
def isoMk {a b : UnitaryInserter F G} (e : a.as ≅ b.as)
    (h : F.map e.hom ≫ b.iso = a.iso ≫ G.map e.hom) : a ≅ b where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← cancel_epi (F.map e.hom), ← Category.assoc (F.map e.hom), ← F.map_comp, e.hom_inv_id,
      F.map_id, Category.id_comp, reassoc_of% h, ← G.map_comp, e.hom_inv_id, G.map_id,
      Category.comp_id]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

section Equalities

/-- Two objects are equal if the identification of the underlying objects respects the
isomorphisms. -/
theorem ext_of {a b : UnitaryInserter F G} (h : a.as = b.as)
    (h' : F.map (eqToHom h) ≫ b.iso = a.iso ≫ G.map (eqToHom h)) : a = b := by
  obtain ⟨a, u, _⟩ := a
  obtain ⟨b, v, _⟩ := b
  obtain rfl : a = b := h
  rw [eqToHom_refl, F.map_id, G.map_id, Category.id_comp, Category.comp_id] at h'
  obtain rfl : v = u := h'
  rfl

/-- The identification of equal objects identifies the underlying objects. -/
theorem eqToHom_val {a b : UnitaryInserter F G} (h : a = b) :
    (eqToHom h).1 = eqToHom (congrArg as h) := by
  subst h
  rfl

/-- The isomorphism of an object, moved to an equal object of the category. -/
def castIso {a : UnitaryInserter F G} {X : C} (h : a.as = X) : F.obj X ⟶ G.obj X :=
  F.map (eqToHom h.symm) ≫ a.iso ≫ G.map (eqToHom h)

/-- Equal objects have the same isomorphism. -/
theorem castIso_eq {a b : UnitaryInserter F G} (hb : b = a) (h : b.as = a.as) :
    castIso h = a.iso := by
  subst hb
  simp [castIso]

/-- The isomorphism of an object stays unitary. -/
theorem isUnitary_castIso {a : UnitaryInserter F G} {X : C} (h : a.as = X) :
    IsUnitary (castIso h) := by
  subst h
  rw [castIso_eq rfl]
  exact a.isUnitary_iso

/-- The isomorphisms of two objects stay compatible with morphisms. -/
theorem map_comp_castIso {a b : UnitaryInserter F G} {X Y : C} (h : a.as = X) (h' : b.as = Y)
    (f : a ⟶ b) {g : X ⟶ Y} (hg : f.1 = eqToHom h ≫ g ≫ eqToHom h'.symm) :
    F.map g ≫ castIso h' = castIso h ≫ G.map g := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hg
  rw [castIso_eq rfl, castIso_eq rfl, ← hg]
  exact f.2

end Equalities

variable [MonoidalCategory C] [MonoidalCategory E] [F.Monoidal] [G.Monoidal]

section Duals

variable (D : MonoidalCategoryWithDuals C) (a : UnitaryInserter F G)

/-- The dual of the isomorphism of an object. -/
noncomputable def starIso : F.obj (D.star a.as) ⟶ G.obj (D.star a.as) :=
  letI := D.pairing a.as
  @rightAdjointMate E _ _ (G.obj a.as) (F.obj a.as)
    (.mk _ (exact := Functor.Monoidal.mapExactPairing G a.as (D.star a.as)))
    (.mk _ (exact := Functor.Monoidal.mapExactPairing F a.as (D.star a.as))) a.iso†

/-- The dual of the isomorphism is the mate of its adjoint. -/
theorem areMates_starIso :
    letI := D.pairing a.as
    @AreMates E _ _ (G.obj a.as) (G.obj (D.star a.as)) (F.obj a.as) (F.obj (D.star a.as))
      (Functor.Monoidal.mapExactPairing G a.as (D.star a.as))
      (Functor.Monoidal.mapExactPairing F a.as (D.star a.as)) a.iso† (starIso D a) :=
  letI := D.pairing a.as
  @areMates_rightAdjointMate E _ _ (G.obj a.as) (F.obj a.as)
    (.mk _ (exact := Functor.Monoidal.mapExactPairing G a.as (D.star a.as)))
    (.mk _ (exact := Functor.Monoidal.mapExactPairing F a.as (D.star a.as))) a.iso†

/-- The unit of an object respects the isomorphisms. -/
theorem map_unit_comp :
    F.map (D.unit a.as) ≫ δ F _ _ ≫ (a.iso ⊗ₘ starIso D a) ≫ μ G _ _ =
      (η F ≫ ε G) ≫ G.map (D.unit a.as) := by
  let _ := D.pairing a.as
  have h : (ε G ≫ G.map (D.unit a.as) ≫ δ G _ _) ≫ a.iso† ▷ G.obj (D.star a.as) =
      (ε F ≫ F.map (D.unit a.as) ≫ δ F _ _) ≫ F.obj a.as ◁ starIso D a :=
    @coevaluation_comp_of_areMates _ _ _ _ _ _ _
      (Functor.Monoidal.mapExactPairing G a.as (D.star a.as))
      (Functor.Monoidal.mapExactPairing F a.as (D.star a.as)) _ _ (areMates_starIso D a)
  rw [tensorHom_def', ← cancel_epi (ε F)]
  have h' := h =≫ (a.iso ▷ G.obj (D.star a.as) ≫ μ G _ _)
  simp only [Category.assoc] at h' ⊢
  rw [← h', ← comp_whiskerRight_assoc, a.isUnitary_iso.dagger_hom_id]
  simp

/-- The counit of an object respects the isomorphisms. -/
theorem map_counit_comp :
    F.map (D.counit a.as) ≫ η F ≫ ε G =
      (δ F _ _ ≫ (starIso D a ⊗ₘ a.iso) ≫ μ G _ _) ≫ G.map (D.counit a.as) := by
  let _ := D.pairing a.as
  have h : F.obj (D.star a.as) ◁ a.iso† ≫ μ F _ _ ≫ F.map (D.counit a.as) ≫ η F =
      starIso D a ▷ G.obj a.as ≫ μ G _ _ ≫ G.map (D.counit a.as) ≫ η G := areMates_starIso D a
  rw [tensorHom_def', ← cancel_epi (μ F _ _), ← cancel_mono (η G)]
  simp only [Category.assoc]
  rw [← h, ← MonoidalCategory.whiskerLeft_comp_assoc, a.isUnitary_iso.hom_dagger_id]
  simp

variable {a}

/-- The dual of a morphism respects the isomorphisms. -/
theorem map_star_comp {b : UnitaryInserter F G} (f : a ⟶ b) {g : D.star b.as ⟶ D.star a.as}
    (h : D.unit a.as ≫ f.1 ▷ D.star a.as = D.unit b.as ≫ b.as ◁ g) :
    F.map g ≫ starIso D a = starIso D b ≫ G.map g := by
  let _ := D.pairing a.as
  let _ := D.pairing b.as
  have h₁ : AreMates f.1 g := areMates_of_coevaluation_comp h
  have h₂ := @AreMates.comp _ _ _ _ _ _ _ _ _ (_) (_) (_) _ _ _ _ (areMates_starIso D a)
    (h₁.map F)
  have h₃ := @AreMates.comp _ _ _ _ _ _ _ _ _ (_) (_) (_) _ _ _ _ (h₁.map G)
    (areMates_starIso D b)
  refine @AreMates.ext_right _ _ _ _ _ _ _ (_) (_) _ _ _ _ h₂ h₃ ?_
  have h' := a.iso† ≫= f.2 =≫ b.iso†
  rw [Category.assoc, Category.assoc, b.isUnitary_iso.hom_dagger_id, Category.comp_id] at h'
  rw [h', ← Category.assoc, ← Category.assoc, a.isUnitary_iso.dagger_hom_id, Category.id_comp]

end Duals

/-- Tensor products of morphisms respect the isomorphisms. -/
theorem map_tensorHom_comp {a b c d : UnitaryInserter F G} (f : a ⟶ b) (g : c ⟶ d) :
    F.map (f.1 ⊗ₘ g.1) ≫ δ F b.as d.as ≫ (b.iso ⊗ₘ d.iso) ≫ μ G b.as d.as =
      (δ F a.as c.as ≫ (a.iso ⊗ₘ c.iso) ≫ μ G a.as c.as) ≫ G.map (f.1 ⊗ₘ g.1) := by
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, f.2, g.2, Category.assoc, Category.assoc,
    ← μ_natural, tensorHom_comp_tensorHom_assoc]

section Monoidal

variable [IsDaggerMonoidal E] [F.IsUnitaryMonoidal] [G.IsUnitaryMonoidal]

open Functor.IsUnitaryMonoidal in
instance : MonoidalCategoryStruct (UnitaryInserter F G) where
  tensorObj a b := ⟨a.as ⊗ b.as, δ F a.as b.as ≫ (a.iso ⊗ₘ b.iso) ≫ μ G a.as b.as,
    ((isUnitary_μ a.as b.as).inv (e := Functor.Monoidal.μIso F a.as b.as)).comp
      ((a.isUnitary_iso.tensorHom b.isUnitary_iso).comp (isUnitary_μ a.as b.as))⟩
  tensorUnit := ⟨𝟙_ C, η F ≫ ε G,
    (isUnitary_ε.inv (e := Functor.Monoidal.εIso F)).comp isUnitary_ε⟩
  whiskerLeft a _ _ f := ⟨a.as ◁ f.1, by
    rw [← id_tensorHom]
    exact map_tensorHom_comp (𝟙 a) f⟩
  whiskerRight f c := ⟨f.1 ▷ c.as, by
    rw [← tensorHom_id]
    exact map_tensorHom_comp f (𝟙 c)⟩
  tensorHom f g := ⟨f.1 ⊗ₘ g.1, map_tensorHom_comp f g⟩
  associator a b c := isoMk (α_ a.as b.as c.as) (by
    have h : a.iso ⊗ₘ (δ F b.as c.as ≫ (b.iso ⊗ₘ c.iso) ≫ μ G b.as c.as) =
        F.obj a.as ◁ δ F b.as c.as ≫ (a.iso ⊗ₘ b.iso ⊗ₘ c.iso) ≫ G.obj a.as ◁ μ G b.as c.as := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    have h' : (δ F a.as b.as ≫ (a.iso ⊗ₘ b.iso) ≫ μ G a.as b.as) ⊗ₘ c.iso =
        δ F a.as b.as ▷ F.obj c.as ≫ ((a.iso ⊗ₘ b.iso) ⊗ₘ c.iso) ≫ μ G a.as b.as ▷ G.obj c.as := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    simp only [h, h', Category.assoc]
    rw [Functor.LaxMonoidal.associativity, ← Functor.OplaxMonoidal.associativity_assoc,
      associator_naturality_assoc])
  leftUnitor a := isoMk (λ_ a.as) (by
    have h : (η F ≫ ε G) ⊗ₘ a.iso = η F ▷ F.obj a.as ≫ 𝟙_ E ◁ a.iso ≫ ε G ▷ G.obj a.as := by
      rw [← tensorHom_id, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.id_comp]
    simp only [h, Category.assoc]
    rw [← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality,
      Functor.OplaxMonoidal.left_unitality_hom_assoc])
  rightUnitor a := isoMk (ρ_ a.as) (by
    have h : a.iso ⊗ₘ (η F ≫ ε G) = F.obj a.as ◁ η F ≫ a.iso ▷ 𝟙_ E ≫ G.obj a.as ◁ ε G := by
      rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.id_comp]
    simp only [h, Category.assoc]
    rw [← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality,
      Functor.OplaxMonoidal.right_unitality_hom_assoc])

instance : MonoidalCategory (UnitaryInserter F G) :=
  Monoidal.induced (proj F G)
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      whiskerRight_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      tensorHom_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      associator_eq a b c := by
        have h : (α_ a.as b.as c.as).hom = (((Iso.refl ((a.as ⊗ b.as) ⊗ c.as)).symm ≪≫
            ((Iso.refl (a.as ⊗ b.as)).symm ⊗ᵢ .refl c.as)) ≪≫ α_ a.as b.as c.as ≪≫
              ((.refl a.as ⊗ᵢ Iso.refl (b.as ⊗ c.as)) ≪≫ .refl (a.as ⊗ b.as ⊗ c.as))).hom := by
          simp
        exact h
      leftUnitor_eq a := by
        have h : (λ_ a.as).hom = (((Iso.refl (𝟙_ C ⊗ a.as)).symm ≪≫
            ((Iso.refl (𝟙_ C)).symm ⊗ᵢ .refl a.as)) ≪≫ λ_ a.as).hom := by simp
        exact h
      rightUnitor_eq a := by
        have h : (ρ_ a.as).hom = (((Iso.refl (a.as ⊗ 𝟙_ C)).symm ≪≫
            (.refl a.as ⊗ᵢ (Iso.refl (𝟙_ C)).symm)) ≪≫ ρ_ a.as).hom := by simp
        exact h }

/-- The isomorphism of a tensor product is the tensor product of the isomorphisms. -/
theorem castIso_tensor {a b c : UnitaryInserter F G} {X Y : C} (hc : c = a ⊗ b) (h : a.as = X)
    (h' : b.as = Y) (h'' : c.as = X ⊗ Y) :
    castIso h'' = δ F X Y ≫ (castIso h ⊗ₘ castIso h') ≫ μ G X Y := by
  subst hc h h'
  rw [castIso_eq (a := a) rfl, castIso_eq (a := b) rfl]
  exact castIso_eq (a := a ⊗ b) rfl _

instance [IsStrictMonoidal C] : IsStrictMonoidal (UnitaryInserter F G) where
  tensor_assoc a b c := ext_of (IsStrictMonoidal.tensor_assoc a.as b.as c.as)
    (IsStrictMonoidal.associator_eq a.as b.as c.as ▸ (α_ a b c).hom.2)
  tensor_unit a := ext_of (IsStrictMonoidal.tensor_unit a.as)
    (IsStrictMonoidal.unitor_tensor_unit_eq a.as ▸ (ρ_ a).hom.2)
  unit_tensor a := ext_of (IsStrictMonoidal.unit_tensor a.as)
    (IsStrictMonoidal.unitor_unit_tensor_eq a.as ▸ (λ_ a).hom.2)
  associator_eq a b c := Subtype.ext ((IsStrictMonoidal.associator_eq a.as b.as c.as).trans
    (eqToHom_val (a := (a ⊗ b) ⊗ c) (b := a ⊗ b ⊗ c) _).symm)
  unitor_tensor_unit_eq a := Subtype.ext ((IsStrictMonoidal.unitor_tensor_unit_eq a.as).trans
    (eqToHom_val (a := a ⊗ 𝟙_ (UnitaryInserter F G)) _).symm)
  unitor_unit_tensor_eq a := Subtype.ext ((IsStrictMonoidal.unitor_unit_tensor_eq a.as).trans
    (eqToHom_val (a := 𝟙_ (UnitaryInserter F G) ⊗ a) _).symm)

end Monoidal

variable [LeftRigidCategory E] [PivotalCategory E] [IsDaggerPivotal E]
  {D : MonoidalCategoryWithDuals C} (hF : D.IsUnitaryFunctor F) (hG : D.IsUnitaryFunctor G)

include hF hG

/-- The dual of the isomorphism is unitary. -/
theorem isUnitary_starIso (a : UnitaryInserter F G) : IsUnitary (starIso D a) := by
  let _ := D.pairing a.as
  have h := comp_rightDualIso_adjointPairing
    (Functor.Monoidal.mapExactPairing G a.as (D.star a.as))
    (Functor.Monoidal.mapExactPairing F a.as (D.star a.as)) (areMates_starIso D a)
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  have h' : IsUnitary a.iso† :=
    ⟨by rw [DaggerCategory.dagger_dagger, a.isUnitary_iso.dagger_hom_id],
      by rw [DaggerCategory.dagger_dagger, a.isUnitary_iso.hom_dagger_id]⟩
  exact ((hF.isUnitary_pairing a.as).comp (isUnitary_leftAdjointMate h')).comp
    (CategoryTheory.IsUnitary.inv (hG.isUnitary_pairing a.as))

/-- The adjoint of a morphism respects the isomorphisms. -/
theorem map_dagger_comp {a b : UnitaryInserter F G} (f : a ⟶ b) :
    F.map (D.dagger f.1) ≫ a.iso = b.iso ≫ G.map (D.dagger f.1) := by
  have h := congrArg (fun g => b.iso ≫ g† ≫ a.iso) f.2
  simp only [DaggerCategory.dagger_comp, Category.assoc] at h
  rw [hF.map_dagger, hG.map_dagger]
  rwa [← Category.assoc b.iso, b.isUnitary_iso.hom_dagger_id, Category.id_comp,
    a.isUnitary_iso.dagger_hom_id, Category.comp_id] at h

/-- The dual of an object, with the dual isomorphism. -/
noncomputable def star (a : UnitaryInserter F G) : UnitaryInserter F G :=
  ⟨D.star a.as, starIso D a, isUnitary_starIso hF hG a⟩

/-- The dual isomorphism is the only one that the unit respects. -/
theorem eq_star {a s : UnitaryInserter F G} (h : s.as = D.star a.as)
    (h' : F.map (D.unit a.as ≫ a.as ◁ eqToHom h.symm) ≫ δ F _ _ ≫ (a.iso ⊗ₘ s.iso) ≫ μ G _ _ =
      (η F ≫ ε G) ≫ G.map (D.unit a.as ≫ a.as ◁ eqToHom h.symm)) : s = star hF hG a := by
  obtain ⟨s, v, hv⟩ := s
  obtain rfl : s = D.star a.as := h
  rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id, ← map_unit_comp,
    ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, cancel_mono,
    tensorHom_def', tensorHom_def'] at h'
  have h₁ := ε F ≫= h' =≫ (a.iso† ▷ G.obj (D.star a.as))
  simp only [Category.assoc, ← comp_whiskerRight, a.isUnitary_iso.hom_dagger_id] at h₁
  simp only [id_whiskerRight, Category.comp_id] at h₁
  let _ := D.pairing a.as
  obtain rfl : v = starIso D a := @eq_of_coevaluation_comp _ _ _ _ _ _
    (Functor.Monoidal.mapExactPairing F a.as (D.star a.as)) _ _ (by
      change (ε F ≫ F.map (D.unit a.as) ≫ δ F _ _) ≫ _ = (ε F ≫ F.map (D.unit a.as) ≫ δ F _ _) ≫ _
      simpa using h₁)
  rfl

variable [F.IsUnitaryMonoidal] [G.IsUnitaryMonoidal]

/-- The unit of an object. -/
noncomputable def unit (a : UnitaryInserter F G) : 𝟙_ _ ⟶ a ⊗ star hF hG a :=
  ⟨D.unit a.as, map_unit_comp D a⟩

/-- The counit of an object. -/
noncomputable def counit (a : UnitaryInserter F G) : star hF hG a ⊗ a ⟶ 𝟙_ _ :=
  ⟨D.counit a.as, map_counit_comp D a⟩

/-- Every object is the dual of its dual. -/
theorem star_star (a : UnitaryInserter F G) : star hF hG (star hF hG a) = a := by
  refine (eq_star hF hG (D.star_star a.as).symm ?_).symm
  have h := map_dagger_comp hF hG (counit hF hG a)
  have e : D.dagger (D.counit a.as) = D.unit (D.star a.as) ≫
      D.star a.as ◁ eqToHom (D.star_star a.as) := by
    rw [D.dagger_counit, whiskerLeft_eqToHom]
  change F.map (D.dagger (D.counit a.as)) ≫ _ = _ ≫ G.map (D.dagger (D.counit a.as)) at h
  rw [e] at h
  exact h

/-- The dual of a tensor product is the tensor product of the duals in the opposite order. -/
theorem star_tensor (a b : UnitaryInserter F G) :
    star hF hG (a ⊗ b) = star hF hG b ⊗ star hF hG a := by
  refine (eq_star hF hG (D.star_tensor a.as b.as).symm ?_).symm
  have h := (unit hF hG a ≫ a ◁ ((λ_ (star hF hG a)).inv ≫ unit hF hG b ▷ star hF hG a ≫
    (α_ b (star hF hG b) (star hF hG a)).hom) ≫
      (α_ a b (star hF hG b ⊗ star hF hG a)).inv).2
  have e : D.unit (a.as ⊗ b.as) ≫ (a.as ⊗ b.as) ◁ eqToHom (D.star_tensor a.as b.as) =
      D.unit a.as ≫ a.as ◁ ((λ_ (D.star a.as)).inv ≫ D.unit b.as ▷ D.star a.as ≫
        (α_ b.as (D.star b.as) (D.star a.as)).hom) ≫
          (α_ a.as b.as (D.star b.as ⊗ D.star a.as)).inv := by
    rw [D.unit_tensor, whiskerLeft_eqToHom]
    simp
  exact e ▸ h

/-- The objects with unitary isomorphisms form a monoidal category with duals. -/
noncomputable def withDuals : MonoidalCategoryWithDuals (UnitaryInserter F G) where
  star := star hF hG
  star_star := star_star hF hG
  dagger f := ⟨D.dagger f.1, map_dagger_comp hF hG f⟩
  dagger_dagger f := Subtype.ext (D.dagger_dagger f.1)
  dagger_comp f g := Subtype.ext (D.dagger_comp f.1 g.1)
  star_tensor := star_tensor hF hG
  dagger_tensor f g := Subtype.ext (D.dagger_tensor f.1 g.1)
  unit := unit hF hG
  counit := counit hF hG
  triangle_left a := Subtype.ext (D.triangle_left a.as)
  triangle_right a := Subtype.ext (D.triangle_right a.as)
  dagger_counit a := Subtype.ext ((D.dagger_counit a.as).trans
    (congrArg (D.unit (D.star a.as) ≫ ·) (eqToHom_val
      (a := star hF hG a ⊗ star hF hG (star hF hG a)) (b := star hF hG a ⊗ a) _).symm))
  unit_natural {a b} f := by
    obtain ⟨g, h, h'⟩ := D.unit_natural f.1
    exact ⟨⟨g, map_star_comp D f h⟩, Subtype.ext h, Subtype.ext h'⟩
  unit_tensor a b := Subtype.ext ((D.unit_tensor a.as b.as).trans
    (congrArg (D.unit a.as ≫ a.as ◁ ((λ_ (D.star a.as)).inv ≫ D.unit b.as ▷ D.star a.as ≫
      (α_ b.as (D.star b.as) (D.star a.as)).hom) ≫ (α_ a.as b.as (D.star b.as ⊗ D.star a.as)).inv ≫
        ·) (eqToHom_val (a := (a ⊗ b) ⊗ star hF hG b ⊗ star hF hG a)
          (b := (a ⊗ b) ⊗ star hF hG (a ⊗ b)) _).symm))

omit hF hG

section Sections

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsStrictMonoidal C] {E : Type w}
  [Category.{u} E] [MonoidalCategory E] [DaggerCategory E] [LeftRigidCategory E] [PivotalCategory E]
  [IsDaggerPivotal E] {F G : C ⥤ E} [F.Monoidal] [G.Monoidal] [F.IsUnitaryMonoidal]
  [G.IsUnitaryMonoidal] {D : MonoidalCategoryWithDuals C} (hF : D.IsUnitaryFunctor F)
  (hG : D.IsUnitaryFunctor G)

/-- The projection preserves the whole structure. -/
def projHom : MonoidalCategoryWithDuals.Hom (withDuals hF hG) D where
  toFunctor := proj F G
  map_star _ := rfl
  map_dagger _ := rfl
  obj_one := rfl
  obj_tensor _ _ := rfl
  map_tensor _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_unit _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_counit _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {hF hG}

/-- A section of the projection gives a unitary monoidal isomorphism of the two functors. -/
theorem exists_iso_of_section (K : MonoidalCategoryWithDuals.Hom D (withDuals hF hG))
    (hK : K.toFunctor ⋙ proj F G = 𝟭 C) {a : UnitaryInserter F G} (ha : K.obj a.as = a) :
    ∃ α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ (∀ X, IsUnitary (α.hom.app X)) ∧
      α.hom.app a.as = a.iso := by
  have h (X : C) : (K.obj X).as = X := Functor.congr_obj hK X
  have hu (X : C) := isUnitary_castIso (h X)
  refine ⟨NatIso.ofComponents (fun X => ⟨castIso (h X), (castIso (h X))†, (hu X).hom_dagger_id,
    (hu X).dagger_hom_id⟩) fun {X Y} f => map_comp_castIso (h X) (h Y) (K.map f)
      (Functor.congr_hom hK f), ⟨?_, fun X Y => ?_⟩, hu, castIso_eq ha (h a.as)⟩
  · change ε F ≫ castIso (h _) = _
    rw [castIso_eq K.obj_one]
    exact Functor.Monoidal.ε_η_assoc F _
  · change μ F X Y ≫ castIso (h _) = (castIso (h X) ⊗ₘ castIso (h Y)) ≫ _
    rw [castIso_tensor (K.obj_tensor X Y) (h X) (h Y)]
    simp

end Sections

end UnitaryInserter

namespace UnitaryInserter

variable {F G : C ⥤ E} [MonoidalCategory C] [MonoidalCategory E] [BraidedCategory E]

section Braiding

variable [IsDaggerMonoidal E]

instance [BraidedCategory C] [F.Braided] [G.Braided] [F.IsUnitaryMonoidal] [G.IsUnitaryMonoidal] :
    BraidedCategory (UnitaryInserter F G) where
  braiding a b := isoMk (β_ a.as b.as) (by
    change _ ≫ δ F _ _ ≫ (b.iso ⊗ₘ a.iso) ≫ μ G _ _ = (δ F _ _ ≫ (a.iso ⊗ₘ b.iso) ≫ μ G _ _) ≫ _
    rw [Category.assoc, Category.assoc, Functor.LaxBraided.braided, Functor.map_braiding]
    simp)
  braiding_naturality_right a _ _ f :=
    Subtype.ext (BraidedCategory.braiding_naturality_right a.as f.1)
  braiding_naturality_left f a := Subtype.ext (BraidedCategory.braiding_naturality_left f.1 a.as)
  hexagon_forward a b c := Subtype.ext (BraidedCategory.hexagon_forward a.as b.as c.as)
  hexagon_reverse a b c := Subtype.ext (BraidedCategory.hexagon_reverse a.as b.as c.as)

instance [SymmetricCategory C] [F.Braided] [G.Braided] [F.IsUnitaryMonoidal]
    [G.IsUnitaryMonoidal] : SymmetricCategory (UnitaryInserter F G) where
  symmetry a b := Subtype.ext (SymmetricCategory.symmetry a.as b.as)

end Braiding

/-- The objects with unitary isomorphisms form a braided monoidal category with duals. -/
theorem isBraidedWithDuals [BraidedCategory C] [LeftRigidCategory E] [PivotalCategory E]
    [IsDaggerPivotal E] [F.Braided] [G.Braided] [F.IsUnitaryMonoidal] [G.IsUnitaryMonoidal]
    {D : MonoidalCategoryWithDuals C} (hF : D.IsUnitaryFunctor F) (hG : D.IsUnitaryFunctor G)
    (hD : D.IsBraidedWithDuals) : (withDuals hF hG).IsBraidedWithDuals :=
  ⟨fun a b => ⟨Subtype.ext (hD.1 a.as b.as).1, Subtype.ext (hD.1 a.as b.as).2⟩,
    fun a => ⟨Subtype.ext (hD.2 a.as).1, Subtype.ext (hD.2 a.as).2⟩⟩

/-- The projection preserves the braiding too. -/
def projBraidedHom {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsStrictMonoidal C]
    [BraidedCategory C] {E : Type w} [Category.{u} E] [MonoidalCategory E] [BraidedCategory E]
    [DaggerCategory E] [LeftRigidCategory E] [PivotalCategory E] [IsDaggerPivotal E] {F G : C ⥤ E}
    [F.Braided] [G.Braided] [F.IsUnitaryMonoidal] [G.IsUnitaryMonoidal]
    {D : MonoidalCategoryWithDuals C} (hF : D.IsUnitaryFunctor F) (hG : D.IsUnitaryFunctor G) :
    MonoidalCategoryWithDuals.BraidedHom (withDuals hF hG) D where
  toMonoidalHom := projHom hF hG
  map_braiding _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

end UnitaryInserter

end CategoryTheory
