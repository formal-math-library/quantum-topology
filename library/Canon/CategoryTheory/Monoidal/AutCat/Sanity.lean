import Canon.CategoryTheory.Monoidal.AutCat
import Canon.CategoryTheory.Monoidal.EndComp
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Tests for the monoidal category `Aut(C)` of autoequivalences

The objects are characterised, every morphism is invertible, the tensor product and the
constraints are computed on components, every object has a tensor inverse, and the inclusion into
`End(C)` preserves the monoidal structure. `AutoequivCat C` is equivalent to the category
`Autoequivalences C`. For a discrete category the isomorphism classes of objects are the
permutations, with their product.
-/

namespace CategoryTheory.AutoequivCatSanity

open MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C]

/-- The objects of `Aut(C)` are the endofunctors that are full, faithful and essentially
surjective. -/
theorem exists_functor_eq_iff (Φ : C ⥤ C) :
    (∃ F : AutoequivCat C, F.functor = Φ) ↔ Φ.Full ∧ Φ.Faithful ∧ Φ.EssSurj := by
  constructor
  · rintro ⟨F, rfl⟩
    have := F.isEquivalence
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · rintro ⟨_, _, _⟩
    exact ⟨AutoequivCat.mk Φ { }, rfl⟩

/-- Every morphism of `Aut(C)` is an isomorphism. -/
theorem isIso_hom {F G : AutoequivCat C} (f : F ⟶ G) : IsIso f :=
  ⟨⟨Iso.symm f, Iso.self_symm_id f, Iso.symm_self_id f⟩⟩

/-- Every endomorphism of the unit object of `Aut(C)` is invertible. -/
theorem isIso_unit_end (f : 𝟙_ (AutoequivCat C) ⟶ 𝟙_ (AutoequivCat C)) : IsIso f :=
  isIso_hom f

/-- The tensor product of two morphisms of `Aut(C)` is invertible. -/
theorem isIso_tensorHom {F F' G G' : AutoequivCat C} (α : F ⟶ F') (β : G ⟶ G') : IsIso (α ⊗ₘ β) :=
  isIso_hom (α ⊗ₘ β)

/-- A natural transformation between autoequivalences underlies a morphism of `Aut(C)` exactly
when it is a natural isomorphism. -/
theorem exists_hom_iff {F G : AutoequivCat C} (τ : F.functor ⟶ G.functor) :
    (∃ f : F ⟶ G, Iso.hom f = τ) ↔ IsIso τ :=
  ⟨by rintro ⟨f, rfl⟩; infer_instance, fun _ => ⟨asIso τ, rfl⟩⟩

/-- Morphisms of `Aut(C)` compose componentwise, as natural transformations. -/
theorem comp_app {F G H : AutoequivCat C} (f : F ⟶ G) (g : G ⟶ H) (X : C) :
    (Iso.hom (f ≫ g)).app X = (Iso.hom f).app X ≫ (Iso.hom g).app X :=
  rfl

/-- The tensor product `F ⊗ G` sends an object `X` to `F (G X)`. -/
theorem tensor_obj (F G : AutoequivCat C) (X : C) :
    (F ⊗ G).functor.obj X = F.functor.obj (G.functor.obj X) :=
  rfl

/-- The tensor product `F ⊗ G` sends a morphism `f` to `F (G f)`. -/
theorem tensor_map (F G : AutoequivCat C) {X Y : C} (f : X ⟶ Y) :
    (F ⊗ G).functor.map f = F.functor.map (G.functor.map f) :=
  rfl

/-- The unit object of `Aut(C)` is the identity functor. -/
theorem unit_functor : (𝟙_ (AutoequivCat C)).functor = 𝟭 C :=
  rfl

/-- The tensor product of two morphisms is the horizontal composite: first the component of `α`,
then the image of the component of `β`. -/
theorem tensorHom_app {F F' G G' : AutoequivCat C} (α : F ⟶ F') (β : G ⟶ G') (X : C) :
    (Iso.hom (α ⊗ₘ β)).app X =
      (Iso.hom α).app (G.functor.obj X) ≫ F'.functor.map ((Iso.hom β).app X) := by
  rw [MonoidalCategory.tensorHom_def]
  rfl

/-- The horizontal composite in the other order: first the image of the component of `β`, then
the component of `α`. -/
theorem tensorHom_app' {F F' G G' : AutoequivCat C} (α : F ⟶ F') (β : G ⟶ G') (X : C) :
    (Iso.hom (α ⊗ₘ β)).app X =
      F.functor.map ((Iso.hom β).app X) ≫ (Iso.hom α).app (G'.functor.obj X) := by
  rw [tensorHom_app, NatTrans.naturality]

/-- The associativity constraint of `Aut(C)` has identity components. -/
theorem associator_hom_app (F G H : AutoequivCat C) (X : C) :
    (Iso.hom (α_ F G H).hom).app X = 𝟙 (F.functor.obj (G.functor.obj (H.functor.obj X))) :=
  rfl

/-- The left unit constraint of `Aut(C)` has identity components. -/
theorem leftUnitor_hom_app (F : AutoequivCat C) (X : C) :
    (Iso.hom (λ_ F).hom).app X = 𝟙 (F.functor.obj X) :=
  rfl

/-- The right unit constraint of `Aut(C)` has identity components. -/
theorem rightUnitor_hom_app (F : AutoequivCat C) (X : C) :
    (Iso.hom (ρ_ F).hom).app X = 𝟙 (F.functor.obj X) :=
  rfl

/-- A natural isomorphism of the underlying functors is an isomorphism of `Aut(C)`. -/
def isoMk {F G : AutoequivCat C} (e : F.functor ≅ G.functor) : F ≅ G :=
  ⟨e, e.symm, e.self_symm_id, e.symm_self_id⟩

/-- The autoequivalence given by an equivalence of `C` with itself. -/
def ofEquivalence (e : C ≌ C) : AutoequivCat C :=
  AutoequivCat.mk e.functor inferInstance

/-- The inverse equivalence is a tensor inverse on both sides. -/
theorem ofEquivalence_symm (e : C ≌ C) :
    Nonempty (ofEquivalence e ⊗ ofEquivalence e.symm ≅ 𝟙_ (AutoequivCat C)) ∧
      Nonempty (ofEquivalence e.symm ⊗ ofEquivalence e ≅ 𝟙_ (AutoequivCat C)) :=
  ⟨⟨isoMk e.counitIso⟩, ⟨isoMk e.unitIso.symm⟩⟩

/-- Every object of `Aut(C)` has a tensor inverse. -/
theorem exists_tensor_iso_unit (F : AutoequivCat C) :
    ∃ G : AutoequivCat C,
      Nonempty (F ⊗ G ≅ 𝟙_ (AutoequivCat C)) ∧ Nonempty (G ⊗ F ≅ 𝟙_ (AutoequivCat C)) := by
  have := F.isEquivalence
  exact ⟨ofEquivalence F.functor.asEquivalence.symm,
    ⟨isoMk F.functor.asEquivalence.counitIso⟩, ⟨isoMk F.functor.asEquivalence.unitIso.symm⟩⟩

/-- The inclusion of `Aut(C)` into the category `End(C)` of endofunctors and natural
transformations. -/
def forget : AutoequivCat C ⥤ (C ⥤ C) where
  obj F := F.functor
  map f := Iso.hom f

/-- The inclusion of `Aut(C)` into `End(C)` is faithful. -/
theorem forget_faithful : (forget (C := C)).Faithful :=
  ⟨fun h => Iso.ext h⟩

section End

attribute [local instance] endofunctorCompMonoidalCategory

/-- The inclusion into `End(C)` preserves the tensor product of objects. -/
theorem forget_obj_tensor (F G : AutoequivCat C) :
    forget.obj (F ⊗ G) = forget.obj F ⊗ forget.obj G :=
  rfl

/-- The inclusion into `End(C)` preserves the unit object. -/
theorem forget_obj_unit : forget.obj (𝟙_ (AutoequivCat C)) = 𝟙_ (C ⥤ C) :=
  rfl

/-- The inclusion into `End(C)` preserves the tensor product of morphisms. -/
theorem forget_map_tensorHom {F F' G G' : AutoequivCat C} (α : F ⟶ F') (β : G ⟶ G') :
    forget.map (α ⊗ₘ β) = forget.map α ⊗ₘ forget.map β :=
  NatTrans.ext (funext fun X => tensorHom_app α β X)

/-- The inclusion into `End(C)` preserves the associativity constraint. -/
theorem forget_map_associator (F G H : AutoequivCat C) :
    forget.map (α_ F G H).hom = (α_ (forget.obj F) (forget.obj G) (forget.obj H)).hom :=
  rfl

/-- The inclusion into `End(C)` preserves the left unit constraint. -/
theorem forget_map_leftUnitor (F : AutoequivCat C) :
    forget.map (λ_ F).hom = (λ_ (forget.obj F)).hom :=
  rfl

/-- The inclusion into `End(C)` preserves the right unit constraint. -/
theorem forget_map_rightUnitor (F : AutoequivCat C) :
    forget.map (ρ_ F).hom = (ρ_ (forget.obj F)).hom :=
  rfl

end End

/-- The comparison functor from `AutoequivCat C` to the category `Autoequivalences C`, the core of
the full subcategory of equivalences in the monoidal opposite of `C ⥤ C`. -/
def toAutoequivalences : AutoequivCat C ⥤ Autoequivalences C where
  obj F := ⟨⟨MonoidalOpposite.mop F.functor, F.isEquivalence⟩⟩
  map f := ⟨ObjectProperty.isoMk _ (Iso.mop f)⟩
  map_id F := by
    ext
    rfl
  map_comp f g := by
    ext
    rfl

/-- The comparison functor is an equivalence of categories: `AutoequivCat C` and
`Autoequivalences C` are two forms of the category of autoequivalences of `C`. -/
theorem toAutoequivalences_isEquivalence : (toAutoequivalences (C := C)).IsEquivalence where
  faithful := ⟨fun {F G} f g h => by
    have h' := congrArg (fun k : toAutoequivalences.obj F ⟶ toAutoequivalences.obj G =>
      k.iso.hom.hom.unmop) h
    exact Iso.ext h'⟩
  full := ⟨fun {F G} k => ⟨⟨k.iso.hom.hom.unmop, k.iso.inv.hom.unmop,
      congrArg (fun m => m.hom.unmop) k.iso.hom_inv_id,
      congrArg (fun m => m.hom.unmop) k.iso.inv_hom_id⟩, by ext; rfl⟩⟩
  essSurj := ⟨fun Y => ⟨AutoequivCat.mk (MonoidalOpposite.unmop Y.of.obj) Y.of.property,
    ⟨Iso.refl _⟩⟩⟩

/-- The comparison functor preserves the tensor product of objects. -/
theorem toAutoequivalences_obj_tensor (F G : AutoequivCat C) :
    toAutoequivalences.obj (F ⊗ G) = toAutoequivalences.obj F ⊗ toAutoequivalences.obj G :=
  rfl

/-- The comparison functor preserves the unit object. -/
theorem toAutoequivalences_obj_unit :
    toAutoequivalences.obj (𝟙_ (AutoequivCat C)) = 𝟙_ (Autoequivalences C) :=
  rfl

end General

section Discrete

variable {X : Type u}

/-- The autoequivalence of the discrete category on `X` that permutes the objects by `σ`. -/
def ofPerm (σ : Equiv.Perm X) : AutoequivCat (Discrete X) :=
  ofEquivalence (Discrete.equivalence σ)

/-- `ofPerm σ` sends the object `x` to `σ x`. -/
theorem ofPerm_obj (σ : Equiv.Perm X) (x : X) : ((ofPerm σ).functor.obj ⟨x⟩).as = σ x :=
  rfl

/-- The tensor product of two permutation autoequivalences applies the second factor first. -/
theorem ofPerm_tensor_obj (σ τ : Equiv.Perm X) (x : X) :
    ((ofPerm σ ⊗ ofPerm τ).functor.obj ⟨x⟩).as = σ (τ x) :=
  rfl

/-- The tensor product of permutation autoequivalences is the product of the permutations. -/
theorem ofPerm_mul (σ τ : Equiv.Perm X) : Nonempty (ofPerm σ ⊗ ofPerm τ ≅ ofPerm (σ * τ)) :=
  ⟨isoMk (Discrete.natIso fun _ => Iso.refl _)⟩

/-- The unit object of `Aut` of a discrete category is the identity permutation. -/
theorem ofPerm_one : Nonempty (𝟙_ (AutoequivCat (Discrete X)) ≅ ofPerm 1) :=
  ⟨isoMk (Discrete.natIso fun _ => Iso.refl _)⟩

/-- There is a morphism between two permutation autoequivalences only if the permutations are
equal. -/
theorem nonempty_hom_ofPerm_iff (σ τ : Equiv.Perm X) :
    Nonempty (ofPerm σ ⟶ ofPerm τ) ↔ σ = τ := by
  constructor
  · rintro ⟨f⟩
    ext x
    exact Discrete.eq_of_hom ((Iso.hom f).app ⟨x⟩)
  · rintro rfl
    exact ⟨𝟙 _⟩

/-- Every autoequivalence of a discrete category is isomorphic to a permutation
autoequivalence. -/
theorem exists_iso_ofPerm (F : AutoequivCat (Discrete X)) :
    ∃ σ : Equiv.Perm X, Nonempty (F ≅ ofPerm σ) := by
  have := F.isEquivalence
  have hinj : Function.Injective fun x : X => (F.functor.obj ⟨x⟩).as := by
    intro x y h
    have h' : F.functor.obj ⟨x⟩ = F.functor.obj ⟨y⟩ := Discrete.ext h
    exact Discrete.eq_of_hom (F.functor.preimage (eqToHom h'))
  have hsurj : Function.Surjective fun x : X => (F.functor.obj ⟨x⟩).as := by
    intro y
    obtain ⟨Z, ⟨e⟩⟩ := (inferInstance : F.functor.EssSurj).mem_essImage ⟨y⟩
    exact ⟨Z.as, Discrete.eq_of_hom e.hom⟩
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, ⟨isoMk (Discrete.natIso fun _ => Iso.refl _)⟩⟩

/-- A constant endofunctor of the discrete category on two objects is not an autoequivalence. -/
theorem not_exists_functor_eq_const :
    ¬ ∃ F : AutoequivCat (Discrete Bool),
      F.functor = (Functor.const (Discrete Bool)).obj (⟨true⟩ : Discrete Bool) := by
  rintro ⟨F, hF⟩
  have := F.isEquivalence
  obtain ⟨Z, ⟨e⟩⟩ := (inferInstance : F.functor.EssSurj).mem_essImage ⟨false⟩
  rw [hF] at e
  exact absurd (Discrete.eq_of_hom e.hom) (by simp)

end Discrete

section SingleObj

/-- Multiplication by two, a natural transformation from the identity functor of the one-object
category of the multiplicative monoid `ℕ` to itself. -/
def two : 𝟭 (SingleObj ℕ) ⟶ 𝟭 (SingleObj ℕ) where
  app _ := (2 : ℕ)
  naturality _ _ f := Nat.mul_comm 2 f

/-- A natural transformation that is not invertible is not a morphism of `Aut(C)`. -/
theorem not_exists_hom_two :
    ¬ ∃ f : 𝟙_ (AutoequivCat (SingleObj ℕ)) ⟶ 𝟙_ (AutoequivCat (SingleObj ℕ)), Iso.hom f = two := by
  rintro ⟨f, hf⟩
  have h : (Iso.hom f).app (SingleObj.star ℕ) ≫ (Iso.inv f).app (SingleObj.star ℕ) = 𝟙 _ :=
    Iso.hom_inv_id_app f _
  rw [hf] at h
  have h' : (show ℕ from (Iso.inv f).app (SingleObj.star ℕ)) * 2 = 1 := h
  omega

end SingleObj

end CategoryTheory.AutoequivCatSanity
