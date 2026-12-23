/-
The 2-category of symmetric monoidal categories with strict fibre products.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The 2-category of symmetric monoidal categories

The pseudo fibre product of two strong symmetric monoidal functors is symmetric monoidal
componentwise. When the second functor is an isofibration, the strict fibre product is equivalent
to the pseudo one, and the structure transports along this equivalence; it has the universal
property of the pullback for strong symmetric monoidal functors and monoidal natural
transformations.

## Main definitions

* `FieldTheoryResults.ConcreteTwoCategory.SymMonStr`: symmetric monoidal structures on a category.
* `FieldTheoryResults.ConcreteTwoCategory.smc`: the 2-category of symmetric monoidal categories.
-/

universe u v

noncomputable section

namespace FieldTheoryResults

open CategoryTheory Limits
open scoped CategoryTheory.Limits.CategoricalPullback

namespace StrictPullback

variable {A B C : Type*} [Category A] [Category B] [Category C] (F : A ⥤ B) (G : C ⥤ B)

/-- The strict fibre product in the pseudo one. -/
@[simps]
def toPseudo : StrictPullback F G ⥤ F ⊡ G where
  obj x := ⟨x.fst, x.snd, eqToIso x.eq⟩
  map f := ⟨f.fst, f.snd, f.w⟩

/-- The inclusion is fully faithful. -/
def fullyFaithfulToPseudo : (toPseudo F G).FullyFaithful where
  preimage f := { fst := f.fst, snd := f.snd, w := f.w }

instance : (toPseudo F G).Faithful := (fullyFaithfulToPseudo F G).faithful

instance : (toPseudo F G).Full := (fullyFaithfulToPseudo F G).full

variable {F G}

section Strictification

variable [IsIsofibration G]

/-- A pair with one image isomorphic to a triple, through the identity on the first component. -/
theorem exists_strictify (x : F ⊡ G) : ∃ (c : C) (e : c ≅ x.snd) (h : F.obj x.fst = G.obj c),
    eqToHom h ≫ G.map e.hom = x.iso.hom := by
  obtain ⟨c, e, h, w⟩ := IsIsofibration.exists_lift (F := G) x.snd x.iso.symm
  refine ⟨c, e.symm, h.symm, ?_⟩
  have w' := w =≫ x.iso.hom
  simp only [Iso.symm_hom, Iso.inv_hom_id, Category.assoc] at w'
  rw [Iso.symm_hom, ← cancel_epi (G.map e.hom ≫ eqToHom h)]
  simpa using w'.symm

/-- A pair with one image isomorphic to a triple. -/
noncomputable def strictify (x : F ⊡ G) : StrictPullback F G :=
  ⟨x.fst, (exists_strictify x).choose, (exists_strictify x).choose_spec.choose_spec.choose⟩

/-- The isomorphism of the second component of the pair with that of the triple. -/
noncomputable def strictifySnd (x : F ⊡ G) : (strictify x).snd ≅ x.snd :=
  (exists_strictify x).choose_spec.choose

/-- The pair is isomorphic to the triple. -/
noncomputable def strictifyIso (x : F ⊡ G) : (toPseudo F G).obj (strictify x) ≅ x :=
  CategoricalPullback.mkIso (Iso.refl _) (strictifySnd x) (by
    have h := (exists_strictify x).choose_spec.choose_spec.choose_spec
    show F.map (𝟙 x.fst) ≫ x.iso.hom = eqToHom (strictify x).eq ≫ G.map (strictifySnd x).hom
    rw [Functor.map_id, Category.id_comp]
    exact h.symm)

/-- Along an isofibration the strict fibre product is equivalent to the pseudo one. -/
instance : (toPseudo F G).EssSurj where
  mem_essImage x := ⟨strictify x, ⟨strictifyIso x⟩⟩

end Strictification

end StrictPullback

namespace ConcreteTwoCategory

section SMC

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {A B C X : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Category.{v} X]

/-- A symmetric monoidal structure on a category.

See more: bdh-conformal-nets-iv p.5 -/
structure SymMonStr (C : Type u) [Category.{v} C] where
  /-- The monoidal structure. -/
  monoidal : MonoidalCategory C
  /-- The symmetry. -/
  symmetric : @SymmetricCategory C _ monoidal

variable [MonoidalCategory A] [SymmetricCategory A] [MonoidalCategory B] [SymmetricCategory B]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory X] [SymmetricCategory X]
  (F : A ⥤ B) (G : C ⥤ B) [F.Braided] [G.Braided]

/-- The isomorphism of a tensor product of two triples. -/
def pullbackTensorIso (x y : F ⊡ G) : F.obj (x.fst ⊗ y.fst) ≅ G.obj (x.snd ⊗ y.snd) :=
  (μIso F _ _).symm ≪≫ MonoidalCategory.tensorIso x.iso y.iso ≪≫ μIso G _ _

/-- The square of a tensor product of two morphisms of triples. -/
theorem pullback_tensorHom_w {x x' y y' : F ⊡ G} (f : x ⟶ x') (g : y ⟶ y') :
    F.map (f.fst ⊗ₘ g.fst) ≫ (pullbackTensorIso F G x' y').hom =
      (pullbackTensorIso F G x y).hom ≫ G.map (f.snd ⊗ₘ g.snd) := by
  have hG := Functor.LaxMonoidal.μ_natural (F := G) f.snd g.snd
  simp only [pullbackTensorIso, Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom,
    tensorIso_hom, Category.assoc]
  rw [← hG, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, f.w, g.w,
    ← tensorHom_comp_tensorHom_assoc]

section Componentwise

/-- The tensor product of triples, componentwise. -/
@[instance_reducible]
def pullbackStruct : MonoidalCategoryStruct (F ⊡ G) where
  tensorObj x y := ⟨x.fst ⊗ y.fst, x.snd ⊗ y.snd, pullbackTensorIso F G x y⟩
  tensorHom f g := ⟨f.fst ⊗ₘ g.fst, f.snd ⊗ₘ g.snd, pullback_tensorHom_w F G f g⟩
  whiskerLeft x _ _ g := ⟨x.fst ◁ g.fst, x.snd ◁ g.snd, by
    rw [← id_tensorHom, ← id_tensorHom]
    exact pullback_tensorHom_w F G (𝟙 x) g⟩
  whiskerRight f y := ⟨f.fst ▷ y.fst, f.snd ▷ y.snd, by
    rw [← tensorHom_id, ← tensorHom_id]
    exact pullback_tensorHom_w F G f (𝟙 y)⟩
  tensorUnit := ⟨𝟙_ A, 𝟙_ C, (εIso F).symm ≪≫ εIso G⟩
  associator x y z := CategoricalPullback.mkIso (α_ x.fst y.fst z.fst) (α_ x.snd y.snd z.snd) (by
    simp only [pullbackTensorIso, Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom,
      tensorIso_hom, Category.assoc]
    rw [← cancel_epi (μ F (x.fst ⊗ y.fst) z.fst), ← cancel_epi (μ F x.fst y.fst ▷ F.obj z.fst),
      Functor.LaxMonoidal.associativity_assoc]
    simp [tensorHom_comp_tensorHom_assoc, ← tensorHom_id, ← id_tensorHom]
    rw [← tensorHom_comp_whiskerLeft, ← tensorHom_comp_whiskerRight, Category.assoc,
      Category.assoc, ← associator_naturality_assoc, Functor.LaxMonoidal.associativity])
  leftUnitor x := CategoricalPullback.mkIso (λ_ x.fst) (λ_ x.snd) (by
    simp only [pullbackTensorIso, Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom, εIso_inv,
      εIso_hom, tensorIso_hom, Category.assoc]
    rw [← cancel_epi (μ F (𝟙_ A) x.fst), ← cancel_epi (ε F ▷ F.obj x.fst)]
    simp only [tensorHom_def, Category.assoc, MonoidalCategory.comp_whiskerRight,
      Functor.Monoidal.μ_δ_assoc, whiskerRight_ε_η_assoc]
    rw [← Functor.LaxMonoidal.left_unitality_assoc, ← MonoidalCategory.whisker_exchange_assoc,
      ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality])
  rightUnitor x := CategoricalPullback.mkIso (ρ_ x.fst) (ρ_ x.snd) (by
    simp only [pullbackTensorIso, Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom, εIso_inv,
      εIso_hom, tensorIso_hom, Category.assoc]
    rw [← cancel_epi (μ F x.fst (𝟙_ A)), ← cancel_epi (F.obj x.fst ◁ ε F)]
    simp only [tensorHom_def', Category.assoc, MonoidalCategory.whiskerLeft_comp,
      Functor.Monoidal.μ_δ_assoc, whiskerLeft_ε_η_assoc]
    rw [← Functor.LaxMonoidal.right_unitality_assoc, MonoidalCategory.whisker_exchange_assoc,
      ← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality])

attribute [local instance] pullbackStruct

@[simp] theorem pullback_tensorObj_fst (x y : F ⊡ G) : (x ⊗ y).fst = x.fst ⊗ y.fst := rfl

@[simp] theorem pullback_tensorObj_snd (x y : F ⊡ G) : (x ⊗ y).snd = x.snd ⊗ y.snd := rfl

@[simp] theorem pullback_tensorObj_iso (x y : F ⊡ G) :
    (x ⊗ y).iso = pullbackTensorIso F G x y := rfl

@[simp] theorem pullback_tensorUnit_iso :
    (𝟙_ (F ⊡ G)).iso = (εIso F).symm ≪≫ εIso G := rfl

@[simp] theorem pullback_associator_fst (x y z : F ⊡ G) :
    (α_ x y z).hom.fst = (α_ x.fst y.fst z.fst).hom := rfl

@[simp] theorem pullback_associator_snd (x y z : F ⊡ G) :
    (α_ x y z).hom.snd = (α_ x.snd y.snd z.snd).hom := rfl

@[simp] theorem pullback_leftUnitor_fst (x : F ⊡ G) : (λ_ x).hom.fst = (λ_ x.fst).hom := rfl

@[simp] theorem pullback_leftUnitor_snd (x : F ⊡ G) : (λ_ x).hom.snd = (λ_ x.snd).hom := rfl

@[simp] theorem pullback_rightUnitor_fst (x : F ⊡ G) : (ρ_ x).hom.fst = (ρ_ x.fst).hom := rfl

@[simp] theorem pullback_rightUnitor_snd (x : F ⊡ G) : (ρ_ x).hom.snd = (ρ_ x.snd).hom := rfl

/-- The monoidal structure of the pseudo fibre product of two strong monoidal functors,
componentwise.

See more: standard textbooks -/
@[instance_reducible]
def pullbackMonoidal : MonoidalCategory (F ⊡ G) where
  tensorHom_def _ _ := CategoricalPullback.hom_ext (tensorHom_def _ _) (tensorHom_def _ _)
  id_tensorHom_id _ _ := CategoricalPullback.hom_ext (id_tensorHom_id _ _) (id_tensorHom_id _ _)
  tensorHom_comp_tensorHom _ _ _ _ := CategoricalPullback.hom_ext
    (tensorHom_comp_tensorHom _ _ _ _) (tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id _ _ := CategoricalPullback.hom_ext (whiskerLeft_id _ _) (whiskerLeft_id _ _)
  id_whiskerRight _ _ := CategoricalPullback.hom_ext (id_whiskerRight _ _) (id_whiskerRight _ _)
  associator_naturality _ _ _ := CategoricalPullback.hom_ext
    (associator_naturality _ _ _) (associator_naturality _ _ _)
  leftUnitor_naturality _ := CategoricalPullback.hom_ext
    (leftUnitor_naturality _) (leftUnitor_naturality _)
  rightUnitor_naturality _ := CategoricalPullback.hom_ext
    (rightUnitor_naturality _) (rightUnitor_naturality _)
  pentagon _ _ _ _ := CategoricalPullback.hom_ext (pentagon _ _ _ _) (pentagon _ _ _ _)
  triangle _ _ := CategoricalPullback.hom_ext (triangle _ _) (triangle _ _)

end Componentwise

attribute [local instance] pullbackMonoidal

/-- The symmetry of triples, componentwise. -/
@[instance_reducible]
def pullbackBraided : BraidedCategory (F ⊡ G) where
  braiding x y := CategoricalPullback.mkIso (β_ x.fst y.fst) (β_ x.snd y.snd) (by
    show F.map (β_ x.fst y.fst).hom ≫ (pullbackTensorIso F G y x).hom =
      (pullbackTensorIso F G x y).hom ≫ G.map (β_ x.snd y.snd).hom
    simp [pullbackTensorIso])
  braiding_naturality_right x _ _ f := CategoricalPullback.hom_ext
    (BraidedCategory.braiding_naturality_right _ _) (BraidedCategory.braiding_naturality_right _ _)
  braiding_naturality_left f z := CategoricalPullback.hom_ext
    (BraidedCategory.braiding_naturality_left _ _) (BraidedCategory.braiding_naturality_left _ _)
  hexagon_forward x y z := CategoricalPullback.hom_ext
    (BraidedCategory.hexagon_forward _ _ _) (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse x y z := CategoricalPullback.hom_ext
    (BraidedCategory.hexagon_reverse _ _ _) (BraidedCategory.hexagon_reverse _ _ _)

attribute [local instance] pullbackBraided

/-- The symmetry is its own inverse. -/
@[instance_reducible]
def pullbackSymmetric : SymmetricCategory (F ⊡ G) where
  symmetry _ _ := CategoricalPullback.hom_ext
    (SymmetricCategory.symmetry _ _) (SymmetricCategory.symmetry _ _)

attribute [local instance] pullbackSymmetric

/-- The first projection of triples is strictly symmetric monoidal. -/
@[instance_reducible]
def pseudoFstBraided : (CategoricalPullback.π₁ F G).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun x y z => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, whiskerLeft_id, Category.comp_id]
        exact (Category.comp_id _).symm
      left_unitality := fun x => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]; rfl
      right_unitality := fun x => by
        erw [whiskerLeft_id, Category.id_comp, Category.id_comp]; rfl }
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

attribute [local instance] pseudoFstBraided

/-- The second projection of triples is strictly symmetric monoidal. -/
@[instance_reducible]
def pseudoSndBraided : (CategoricalPullback.π₂ F G).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun x y z => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, whiskerLeft_id, Category.comp_id]
        exact (Category.comp_id _).symm
      left_unitality := fun x => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]; rfl
      right_unitality := fun x => by
        erw [whiskerLeft_id, Category.id_comp, Category.id_comp]; rfl }
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

attribute [local instance] pseudoSndBraided

variable [IsIsofibration G]

open StrictPullback (toPseudo strictify strictifyIso strictifySnd fullyFaithfulToPseudo)

section Transport

/-- The tensor product of pairs with one image: the pair isomorphic to that of the triples. -/
@[instance_reducible]
def strictStruct : MonoidalCategoryStruct (StrictPullback F G) where
  tensorObj x y := strictify ((toPseudo F G).obj x ⊗ (toPseudo F G).obj y)
  tensorHom f g := (fullyFaithfulToPseudo F G).preimage
    ((strictifyIso _).hom ≫ ((toPseudo F G).map f ⊗ₘ (toPseudo F G).map g) ≫ (strictifyIso _).inv)
  whiskerLeft x _ _ g := (fullyFaithfulToPseudo F G).preimage
    ((strictifyIso _).hom ≫ ((toPseudo F G).obj x ◁ (toPseudo F G).map g) ≫ (strictifyIso _).inv)
  whiskerRight f y := (fullyFaithfulToPseudo F G).preimage
    ((strictifyIso _).hom ≫ ((toPseudo F G).map f ▷ (toPseudo F G).obj y) ≫ (strictifyIso _).inv)
  tensorUnit := strictify (𝟙_ (F ⊡ G))
  associator _ _ _ := (fullyFaithfulToPseudo F G).preimageIso
    (strictifyIso _ ≪≫ whiskerRightIso (strictifyIso _) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (strictifyIso _).symm ≪≫ (strictifyIso _).symm)
  leftUnitor _ := (fullyFaithfulToPseudo F G).preimageIso
    (strictifyIso _ ≪≫ whiskerRightIso (strictifyIso _) _ ≪≫ λ_ _)
  rightUnitor _ := (fullyFaithfulToPseudo F G).preimageIso
    (strictifyIso _ ≪≫ whiskerLeftIso _ (strictifyIso _) ≪≫ ρ_ _)

attribute [local instance] strictStruct

/-- The inclusion into the pseudo fibre product preserves the tensor product. -/
def strictInducingData : CategoryTheory.Monoidal.InducingFunctorData (toPseudo F G) where
  μIso _ _ := (strictifyIso _).symm
  εIso := (strictifyIso _).symm
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  associator_eq _ _ _ := by
    refine Eq.trans rfl ?_
    simp
    rfl
  leftUnitor_eq _ := by
    refine Eq.trans rfl ?_
    simp
    rfl
  rightUnitor_eq _ := by
    refine Eq.trans rfl ?_
    simp
    rfl

/-- The monoidal structure of the strict fibre product along an isofibration, transported from the
componentwise one of the pseudo fibre product along their equivalence: the tensor product of two
pairs is a chosen pair with one image isomorphic to the componentwise tensor product.

See more: standard textbooks
Convention: the tensor product of pairs is a chosen one among the isomorphic pairs with one image over the componentwise product. -/
instance strictMonoidal : MonoidalCategory (StrictPullback F G) :=
  CategoryTheory.Monoidal.induced (toPseudo F G) (strictInducingData F G)

/-- The inclusion into the pseudo fibre product is monoidal. -/
@[instance_reducible]
def toPseudoMonoidal : (toPseudo F G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (strictifyIso _).symm
      μIso := fun _ _ => (strictifyIso _).symm
      μIso_hom_natural_left := (CategoryTheory.Monoidal.fromInducedCoreMonoidal (toPseudo F G)
        (strictInducingData F G)).μIso_hom_natural_left
      μIso_hom_natural_right := (CategoryTheory.Monoidal.fromInducedCoreMonoidal (toPseudo F G)
        (strictInducingData F G)).μIso_hom_natural_right
      associativity := (CategoryTheory.Monoidal.fromInducedCoreMonoidal (toPseudo F G)
        (strictInducingData F G)).associativity
      left_unitality := (CategoryTheory.Monoidal.fromInducedCoreMonoidal (toPseudo F G)
        (strictInducingData F G)).left_unitality
      right_unitality := (CategoryTheory.Monoidal.fromInducedCoreMonoidal (toPseudo F G)
        (strictInducingData F G)).right_unitality }

end Transport

attribute [local instance] toPseudoMonoidal

/-- The symmetry of pairs with one image. -/
instance strictBraided : BraidedCategory (StrictPullback F G) :=
  .ofFaithful (toPseudo F G)
    (fun x y => (fullyFaithfulToPseudo F G).preimageIso
      (strictifyIso _ ≪≫ β_ _ _ ≪≫ (strictifyIso _).symm))
    (fun x y => by
      show (strictifyIso _).inv ≫ (strictifyIso _).hom ≫ (β_ _ _).hom ≫ (strictifyIso _).inv =
        (β_ _ _).hom ≫ (strictifyIso _).inv
      simp)

/-- The inclusion into the pseudo fibre product is braided. -/
@[instance_reducible]
def toPseudoBraided : (toPseudo F G).Braided where
  braided x y := by
    show (strictifyIso _).inv ≫ (strictifyIso _).hom ≫ (β_ _ _).hom ≫ (strictifyIso _).inv =
      (β_ _ _).hom ≫ (strictifyIso _).inv
    simp

attribute [local instance] toPseudoBraided

/-- Pairs with one image form a symmetric monoidal category. -/
instance strictSymmetric : SymmetricCategory (StrictPullback F G) :=
  .ofFaithful (toPseudo F G)

/-- The first projection is symmetric monoidal. -/
instance fstBraided : (StrictPullback.π₁ F G).Braided :=
  (inferInstance : (toPseudo F G ⋙ CategoricalPullback.π₁ F G).Braided)

/-- The second projection is symmetric monoidal. -/
instance sndBraided : (StrictPullback.π₂ F G).Braided :=
  (inferInstance : (toPseudo F G ⋙ CategoricalPullback.π₂ F G).Braided)

/-- A functor into the pairs with one image, with symmetric monoidal components equalising the
two structures, is symmetric monoidal. -/
@[instance_reducible]
def liftBraided {L : X ⥤ A} {M : X ⥤ C} [L.Braided] [M.Braided] (h : L ⋙ F = M ⋙ G)
    [NatTrans.IsMonoidal (eqToHom h)] : (StrictPullback.lift L M h).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := (fullyFaithfulToPseudo F G).preimageIso ((εIso (toPseudo F G)).symm ≪≫
        CategoricalPullback.mkIso (εIso L) (εIso M) (by
          have w := NatTrans.IsMonoidal.unit (τ := eqToHom h)
          simp only [Functor.comp_obj, Functor.LaxMonoidal.comp_ε, Category.assoc,
            eqToHom_app] at w
          show F.map (ε L) ≫ eqToHom (Functor.congr_obj h _) = ((εIso F).symm ≪≫ εIso G).hom ≫ G.map (ε M)
          rw [← cancel_epi (ε F)]
          simpa using w))
      μIso := fun x y => (fullyFaithfulToPseudo F G).preimageIso
        ((μIso (toPseudo F G) _ _).symm ≪≫ CategoricalPullback.mkIso (μIso L x y) (μIso M x y) (by
          have w := NatTrans.IsMonoidal.tensor (τ := eqToHom h) x y
          simp only [Functor.comp_obj, Functor.LaxMonoidal.comp_μ, Category.assoc,
            eqToHom_app] at w
          show F.map (μ L x y) ≫ eqToHom (Functor.congr_obj h _) =
            (δ F (L.obj x) (L.obj y) ≫
              (eqToHom (Functor.congr_obj h x) ⊗ₘ eqToHom (Functor.congr_obj h y)) ≫ μ G (M.obj x) (M.obj y)) ≫
              G.map (μ M x y)
          rw [← cancel_epi (μ F (L.obj x) (L.obj y))]
          simpa using w))
      μIso_hom_natural_left := fun {x x'} f y => (toPseudo F G).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.FullyFaithful.preimageIso_hom,
          Functor.FullyFaithful.map_preimage, Iso.trans_hom, Category.assoc,
          Iso.symm_hom, μIso_inv, Functor.Monoidal.μ_δ_assoc
]
        refine congrArg₂ (· ≫ ·) rfl ?_
        exact CategoricalPullback.hom_ext (Functor.LaxMonoidal.μ_natural_left L _ _)
          (Functor.LaxMonoidal.μ_natural_left M _ _)
      μIso_hom_natural_right := fun {x x'} y f => (toPseudo F G).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.FullyFaithful.preimageIso_hom,
          Functor.FullyFaithful.map_preimage, Iso.trans_hom, Category.assoc,
          Iso.symm_hom, μIso_inv, Functor.Monoidal.μ_δ_assoc
]
        refine congrArg₂ (· ≫ ·) rfl ?_
        exact CategoricalPullback.hom_ext (Functor.LaxMonoidal.μ_natural_right L _ _)
          (Functor.LaxMonoidal.μ_natural_right M _ _)
      associativity := fun x y z => (toPseudo F G).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
          Functor.Monoidal.map_associator, Functor.FullyFaithful.preimageIso_hom,
          Functor.FullyFaithful.map_preimage, Iso.trans_hom, Category.assoc,
          Iso.symm_hom, μIso_inv, Functor.Monoidal.μ_δ_assoc,
          MonoidalCategory.comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
        refine congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl ?_)
        exact CategoricalPullback.hom_ext (Functor.LaxMonoidal.associativity L _ _ _)
          (Functor.LaxMonoidal.associativity M _ _ _)
      left_unitality := fun x => (toPseudo F G).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor,
          Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage,
          Iso.trans_hom, Category.assoc, Iso.symm_hom, μIso_inv, εIso_inv, Functor.Monoidal.μ_δ_assoc,

          MonoidalCategory.comp_whiskerRight]
        refine congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl ?_)
        exact CategoricalPullback.hom_ext (Functor.LaxMonoidal.left_unitality L _)
          (Functor.LaxMonoidal.left_unitality M _)
      right_unitality := fun x => (toPseudo F G).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor,
          Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage,
          Iso.trans_hom, Category.assoc, Iso.symm_hom, μIso_inv, εIso_inv, Functor.Monoidal.μ_δ_assoc,

          MonoidalCategory.whiskerLeft_comp]
        refine congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl ?_)
        exact CategoricalPullback.hom_ext (Functor.LaxMonoidal.right_unitality L _)
          (Functor.LaxMonoidal.right_unitality M _) }
  braided x y := (toPseudo F G).map_injective <| by
    show (toPseudo F G).map ((fullyFaithfulToPseudo F G).preimage _ ≫ _) =
      (toPseudo F G).map (_ ≫ (fullyFaithfulToPseudo F G).preimage _)
    simp only [Functor.map_comp, Functor.map_braiding,
      Functor.FullyFaithful.map_preimage, Iso.trans_hom, Category.assoc, Iso.symm_hom, μIso_inv, Functor.Monoidal.μ_δ_assoc

]
    refine congrArg₂ (· ≫ ·) rfl ?_
    exact CategoricalPullback.hom_ext (Functor.LaxBraided.braided (F := L) x y)
      (Functor.LaxBraided.braided (F := M) x y)

omit [SymmetricCategory A] [SymmetricCategory B] in
/-- Symmetric monoidal structures on one functor with equal structure maps are equal. -/
theorem braided_eq [BraidedCategory A] [BraidedCategory B] {F : A ⥤ B} {a b : F.Braided}
    (h₁ : a.toLaxMonoidal.ε = b.toLaxMonoidal.ε)
    (h₂ : ∀ x y, a.toLaxMonoidal.μ x y = b.toLaxMonoidal.μ x y) : a = b := by
  refine Functor.Braided.toMonoidal_injective F (Functor.Monoidal.toLaxMonoidal_injective F ?_)
  exact Functor.LaxMonoidal.ext h₁ (funext fun x => funext fun y => h₂ x y)

/-- The functor induced by a monoidal square has the given first component. -/
theorem liftBraided_fst {L : X ⥤ A} {M : X ⥤ C} [L.Braided] [M.Braided] (h : L ⋙ F = M ⋙ G)
    [NatTrans.IsMonoidal (eqToHom h)] :
    letI := liftBraided F G h
    (inferInstanceAs (StrictPullback.lift L M h ⋙ StrictPullback.π₁ F G).Braided : L.Braided) =
      ‹L.Braided› := by
  let := liftBraided F G h
  refine braided_eq ?_ fun x y => ?_
  · show (𝟙 _ ≫ (ε (toPseudo F G)).fst) ≫
      ((toPseudo F G).map (ε (StrictPullback.lift L M h))).fst = ε L
    rw [Category.id_comp, ← CategoricalPullback.comp_fst]
    erw [(fullyFaithfulToPseudo F G).map_preimage]
    erw [Functor.Monoidal.ε_η_assoc]
    rfl
  · show (𝟙 _ ≫ (μ (toPseudo F G) _ _).fst) ≫
      ((toPseudo F G).map (μ (StrictPullback.lift L M h) x y)).fst = μ L x y
    rw [Category.id_comp, ← CategoricalPullback.comp_fst]
    erw [(fullyFaithfulToPseudo F G).map_preimage]
    erw [Functor.Monoidal.μ_δ_assoc]
    rfl

/-- The functor induced by a monoidal square has the given second component. -/
theorem liftBraided_snd {L : X ⥤ A} {M : X ⥤ C} [L.Braided] [M.Braided] (h : L ⋙ F = M ⋙ G)
    [NatTrans.IsMonoidal (eqToHom h)] :
    letI := liftBraided F G h
    (inferInstanceAs (StrictPullback.lift L M h ⋙ StrictPullback.π₂ F G).Braided : M.Braided) =
      ‹M.Braided› := by
  let := liftBraided F G h
  refine braided_eq ?_ fun x y => ?_
  · show (𝟙 _ ≫ (ε (toPseudo F G)).snd) ≫
      ((toPseudo F G).map (ε (StrictPullback.lift L M h))).snd = ε M
    rw [Category.id_comp, ← CategoricalPullback.comp_snd]
    erw [(fullyFaithfulToPseudo F G).map_preimage]
    erw [Functor.Monoidal.ε_η_assoc]
    rfl
  · show (𝟙 _ ≫ (μ (toPseudo F G) _ _).snd) ≫
      ((toPseudo F G).map (μ (StrictPullback.lift L M h) x y)).snd = μ M x y
    rw [Category.id_comp, ← CategoricalPullback.comp_snd]
    erw [(fullyFaithfulToPseudo F G).map_preimage]
    erw [Functor.Monoidal.μ_δ_assoc]
    rfl

/-- The square of the pairs with one image is monoidal. -/
theorem square_isMonoidal :
    NatTrans.IsMonoidal
      (eqToHom (StrictPullback.π₁_comp_eq : StrictPullback.π₁ F G ⋙ F = _)) := by
  refine ⟨?_, fun x y => ?_⟩
  · have w := (ε (toPseudo F G)).w
    rw [eqToHom_app]
    show (ε F ≫ F.map (𝟙 _ ≫ (ε (toPseudo F G)).fst)) ≫ eqToHom (𝟙_ (StrictPullback F G)).eq =
      ε G ≫ G.map (𝟙 _ ≫ (ε (toPseudo F G)).snd)
    rw [Category.id_comp, Category.id_comp, Category.assoc]
    erw [w]
    simp
    erw [Functor.Monoidal.ε_η_assoc]
  · have w := (μ (toPseudo F G) x y).w
    rw [eqToHom_app, eqToHom_app, eqToHom_app]
    show (μ F _ _ ≫ F.map (𝟙 _ ≫ (μ (toPseudo F G) x y).fst)) ≫ eqToHom (x ⊗ y).eq =
      (eqToHom x.eq ⊗ₘ eqToHom y.eq) ≫ μ G _ _ ≫ G.map (𝟙 _ ≫ (μ (toPseudo F G) x y).snd)
    erw [Category.id_comp, Category.id_comp, Category.assoc]
    erw [w]
    simp [pullbackTensorIso]
    erw [Functor.Monoidal.μ_δ_assoc]
    rfl

/-- A symmetric monoidal structure on a functor into the pairs with one image is determined by
its two components. -/
theorem braided_ext {J : X ⥤ StrictPullback F G} (a b : J.Braided)
    (h₁ : (letI := a; (inferInstance : (J ⋙ StrictPullback.π₁ F G).Braided)) =
      (letI := b; (inferInstance : (J ⋙ StrictPullback.π₁ F G).Braided)))
    (h₂ : (letI := a; (inferInstance : (J ⋙ StrictPullback.π₂ F G).Braided)) =
      (letI := b; (inferInstance : (J ⋙ StrictPullback.π₂ F G).Braided))) : a = b := by
  refine braided_eq ?_ fun x y => ?_
  · have e₁ := congrArg (fun c => c.toLaxMonoidal.ε) h₁
    have e₂ := congrArg (fun c => c.toLaxMonoidal.ε) h₂
    exact StrictPullback.hom_ext ((cancel_epi (εIso (StrictPullback.π₁ F G)).hom).1 e₁)
      ((cancel_epi (εIso (StrictPullback.π₂ F G)).hom).1 e₂)
  · have e₁ := congrArg (fun c => c.toLaxMonoidal.μ x y) h₁
    have e₂ := congrArg (fun c => c.toLaxMonoidal.μ x y) h₂
    exact StrictPullback.hom_ext ((cancel_epi (μIso (StrictPullback.π₁ F G) (J.obj x) (J.obj y)).hom).1 e₁)
      ((cancel_epi (μIso (StrictPullback.π₂ F G) (J.obj x) (J.obj y)).hom).1 e₂)

/-- A natural transformation into the pairs with one image is monoidal when both components
are. -/
theorem isMonoidal_ext {J K : X ⥤ StrictPullback F G} [J.Braided] [K.Braided] (α : J ⟶ K)
    (h₁ : NatTrans.IsMonoidal (Functor.whiskerRight α (StrictPullback.π₁ F G)))
    (h₂ : NatTrans.IsMonoidal (Functor.whiskerRight α (StrictPullback.π₂ F G))) :
    NatTrans.IsMonoidal α where
  unit := StrictPullback.hom_ext
    ((cancel_epi (εIso (StrictPullback.π₁ F G)).hom).1
      ((Category.assoc _ _ _).symm.trans h₁.unit))
    ((cancel_epi (εIso (StrictPullback.π₂ F G)).hom).1
      ((Category.assoc _ _ _).symm.trans h₂.unit))
  tensor x y := by
    refine StrictPullback.hom_ext ((cancel_epi (μIso (StrictPullback.π₁ F G) (J.obj x) (J.obj y)).hom).1 ?_)
      ((cancel_epi (μIso (StrictPullback.π₂ F G) (J.obj x) (J.obj y)).hom).1 ?_)
    · refine ((Category.assoc _ _ _).symm.trans (h₁.tensor x y)).trans ?_
      exact (μ_natural_assoc (StrictPullback.π₁ F G) (α.app x) (α.app y)
        ((StrictPullback.π₁ F G).map (μ K x y))).trans
          (congrArg (_ ≫ ·) ((StrictPullback.π₁ F G).map_comp _ _).symm)
    · refine ((Category.assoc _ _ _).symm.trans (h₂.tensor x y)).trans ?_
      exact (μ_natural_assoc (StrictPullback.π₂ F G) (α.app x) (α.app y)
        ((StrictPullback.π₂ F G).map (μ K x y))).trans
          (congrArg (_ ≫ ·) ((StrictPullback.π₂ F G).map_comp _ _).symm)

omit [SymmetricCategory A] [SymmetricCategory B] in
/-- Equal functors with structure are related by a monoidal natural transformation. -/
theorem isMonoidal_of_sigma_eq [BraidedCategory A] [BraidedCategory B] {P Q : A ⥤ B}
    {a : P.Braided} {b : Q.Braided}
    (h : (⟨P, a⟩ : Σ J : A ⥤ B, J.Braided) = ⟨Q, b⟩) :
    @NatTrans.IsMonoidal _ _ _ _ _ _ P Q (eqToHom (congrArg Sigma.fst h)) a.toLaxMonoidal
      b.toLaxMonoidal := by
  cases h
  exact NatTrans.IsMonoidal.id

omit [SymmetricCategory A] [SymmetricCategory B] in
/-- Functors with structure related by a monoidal identity are equal. -/
theorem braided_sigma_eq [BraidedCategory A] [BraidedCategory B] {P Q : A ⥤ B}
    [a : P.Braided] [b : Q.Braided] (h : P = Q) (hm : NatTrans.IsMonoidal (eqToHom h)) :
    (⟨P, a⟩ : Σ J : A ⥤ B, J.Braided) = ⟨Q, b⟩ := by
  subst h
  obtain rfl : a = b := braided_eq (by simpa using hm.unit) fun x y => by
    simpa using hm.tensor x y
  rfl

/-- The 2-category of symmetric monoidal categories, strong symmetric monoidal functors and
monoidal natural transformations, with strict fibre products along isofibrations.

See more: bdh-conformal-nets-iv p.5 -/
def smc : ConcreteTwoCategory.{u, v} where
  Str C _ := SymMonStr C
  MapStr {C D} _ _ S T F :=
    @Functor.Braided C _ S.monoidal S.symmetric.toBraidedCategory D _ T.monoidal
      T.symmetric.toBraidedCategory F
  IsTwoCell {C D} _ _ S T F G a b α :=
    @NatTrans.IsMonoidal C _ S.monoidal D _ T.monoidal F G α a.toLaxMonoidal b.toLaxMonoidal
  idStr S := letI := S.monoidal; letI := S.symmetric; inferInstance
  compStr {_ _ _} _ _ _ {S T U F G} a b :=
    letI := S.monoidal; letI := S.symmetric; letI := T.monoidal; letI := T.symmetric
    letI := U.monoidal; letI := U.symmetric; letI := a; letI := b
    inferInstance
  id_compStr {_ _} _ _ {S T F} a := by
    let := S.monoidal; let := S.symmetric; let := T.monoidal; let := T.symmetric; let := a
    refine braided_eq ?_ fun x y => ?_
    · simp; rfl
    · simp; rfl
  compStr_id {_ _} _ _ {S T F} a := by
    let := S.monoidal; let := S.symmetric; let := T.monoidal; let := T.symmetric; let := a
    refine braided_eq ?_ fun x y => ?_
    · simp; rfl
    · simp; rfl
  compStr_assoc {_ _ _ _} _ _ _ _ {R S T U F G H} a b c := by
    let := R.monoidal; let := R.symmetric; let := S.monoidal; let := S.symmetric
    let := T.monoidal; let := T.symmetric; let := U.monoidal; let := U.symmetric
    let := a; let := b; let := c
    refine braided_eq ?_ fun x y => ?_
    · show ε H ≫ H.map (ε G ≫ G.map (ε F)) = (ε H ≫ H.map (ε G)) ≫ H.map (G.map (ε F))
      simp
    · show μ H _ _ ≫ H.map (μ G _ _ ≫ G.map (μ F x y)) =
        (μ H _ _ ≫ H.map (μ G _ _)) ≫ H.map (G.map (μ F x y))
      simp
  twoCell_id {_ _} _ _ {S T F} a :=
    letI := S.monoidal; letI := T.monoidal; letI := a.toLaxMonoidal
    NatTrans.IsMonoidal.id
  twoCell_comp {_ _} _ _ {S T F G H a b c α β} h h' :=
    letI := S.monoidal; letI := T.monoidal; letI := a.toLaxMonoidal; letI := b.toLaxMonoidal
    letI := c.toLaxMonoidal; haveI := h; haveI := h'
    NatTrans.IsMonoidal.comp _ _
  twoCell_inv {_ _} _ _ {S T F G a b α} h :=
    letI := S.monoidal; letI := T.monoidal; letI := a.toLaxMonoidal; letI := b.toLaxMonoidal
    haveI := h
    inferInstanceAs (NatTrans.IsMonoidal α.inv)
  twoCell_whiskerLeft {_ _ _} _ _ _ {R S T F} a {G H b c α} h :=
    letI := R.monoidal; letI := R.symmetric; letI := S.monoidal; letI := S.symmetric
    letI := T.monoidal; letI := T.symmetric; letI := a; letI := b; letI := c
    haveI : NatTrans.IsMonoidal α := h
    NatTrans.IsMonoidal.whiskerLeft (F₁ := F) α
  twoCell_whiskerRight {_ _ _} _ _ _ {R S T F G a b α} h {H} c :=
    letI := R.monoidal; letI := R.symmetric; letI := S.monoidal; letI := S.symmetric
    letI := T.monoidal; letI := T.symmetric; letI := a; letI := b; letI := c
    haveI : NatTrans.IsMonoidal α := h
    NatTrans.IsMonoidal.whiskerRight α
  pullbackStr {_ _ _} _ _ _ {R S T F G} _ a b :=
    letI := R.monoidal; letI := R.symmetric; letI := S.monoidal; letI := S.symmetric
    letI := T.monoidal; letI := T.symmetric; letI := a; letI := b
    ⟨strictMonoidal F G, strictSymmetric F G⟩
  fstStr {_ _ _} _ _ _ {R S T F G} _ a b :=
    letI := R.monoidal; letI := R.symmetric; letI := S.monoidal; letI := S.symmetric
    letI := T.monoidal; letI := T.symmetric; letI := a; letI := b
    fstBraided F G
  sndStr {_ _ _} _ _ _ {R S T F G} _ a b :=
    letI := R.monoidal; letI := R.symmetric; letI := S.monoidal; letI := S.symmetric
    letI := T.monoidal; letI := T.symmetric; letI := a; letI := b
    sndBraided F G
  square {_ _ _} _ _ _ {R S T F G} _ a b := by
    let := R.monoidal; let := R.symmetric; let := S.monoidal; let := S.symmetric
    let := T.monoidal; let := T.symmetric; let := a; let := b
    exact braided_sigma_eq StrictPullback.π₁_comp_eq (square_isMonoidal F G)
  liftStr {_ _ _ _} _ _ _ _ {R S T W F G} _ {a b L M} l m h :=
    letI := R.monoidal; letI := R.symmetric; letI := S.monoidal; letI := S.symmetric
    letI := T.monoidal; letI := T.symmetric; letI := W.monoidal; letI := W.symmetric
    letI := a; letI := b; letI := l; letI := m
    haveI := isMonoidal_of_sigma_eq h
    liftBraided F G (congrArg Sigma.fst h)
  liftStr_fst {_ _ _ _} _ _ _ _ {R S T W F G} _ {a b L M} l m h := by
    let := R.monoidal; let := R.symmetric; let := S.monoidal; let := S.symmetric
    let := T.monoidal; let := T.symmetric; let := W.monoidal; let := W.symmetric
    let := a; let := b; let := l; let := m
    have := isMonoidal_of_sigma_eq h
    exact liftBraided_fst F G (congrArg Sigma.fst h)
  liftStr_snd {_ _ _ _} _ _ _ _ {R S T W F G} _ {a b L M} l m h := by
    let := R.monoidal; let := R.symmetric; let := S.monoidal; let := S.symmetric
    let := T.monoidal; let := T.symmetric; let := W.monoidal; let := W.symmetric
    let := a; let := b; let := l; let := m
    have := isMonoidal_of_sigma_eq h
    exact liftBraided_snd F G (congrArg Sigma.fst h)
  mapStr_ext {_ _ _ _} _ _ _ _ {R S T W F G} _ {a b J j k} h₁ h₂ := by
    let := R.monoidal; let := R.symmetric; let := S.monoidal; let := S.symmetric
    let := T.monoidal; let := T.symmetric; let := W.monoidal; let := W.symmetric
    let := a; let := b
    exact braided_ext F G j k h₁ h₂
  twoCell_ext {_ _ _ _} _ _ _ _ {R S T W F G} _ {a b J K j k α} h₁ h₂ := by
    let := R.monoidal; let := R.symmetric; let := S.monoidal; let := S.symmetric
    let := T.monoidal; let := T.symmetric; let := W.monoidal; let := W.symmetric
    let := a; let := b; let := j; let := k
    exact isMonoidal_ext F G α h₁ h₂

end SMC

end ConcreteTwoCategory

end FieldTheoryResults
