import Canon.CategoryTheory.Monoidal.RigCategory
import Mathlib.CategoryTheory.Distributive.Monoidal
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

/-!
# Distributive monoidal categories are rig categories

Let `C` be a monoidal category with finite coproducts whose product preserves binary coproducts
and the initial object in each variable.  Then `C` is a rig category: the additive structure is
the coproduct, the distributors are the inverses of the canonical maps
`(a ⊗ b) ⨿ (a ⊗ c) ⟶ a ⊗ (b ⨿ c)` and `(a ⊗ c) ⨿ (b ⊗ c) ⟶ (a ⨿ b) ⊗ c`, and the annihilators
are the unique isomorphisms `⊥ ⊗ a ≅ ⊥` and `a ⊗ ⊥ ≅ ⊥`.  If the product is symmetric, this is
a symmetric rig category.

Every coherence condition is an equation between isomorphisms.  Those whose target is the
initial object hold because their source is initial as well.  The others are checked on the
inverses, which are maps out of coproducts, summand by summand.

Conversely, in a rig category whose sum is the coproduct, the left distributor is the inverse
of the canonical map, so the product with a fixed object on the left preserves finite
coproducts.

## Main definitions and statements

* `CategoryTheory.RigCategory.ofIsMonoidalDistrib`: the rig category structure.
* `CategoryTheory.SymmetricRigCategory.ofIsMonoidalDistrib`: the symmetric rig category
  structure.
* `CategoryTheory.RigCategory.preservesFiniteCoproducts_tensorLeft_of_add_eq`: the converse.
-/

universe v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

namespace RigCategory

section Initial

variable {C : Type u} [Category.{v} C] [HasInitial C]

/-- Two morphisms out of an object isomorphic to the initial object are equal. -/
theorem hom_ext_of_iso_initial {x y : C} (e : x ≅ ⊥_ C) (f g : x ⟶ y) : f = g :=
  (IsInitial.ofIso initialIsInitial e.symm).hom_ext f g

end Initial

section Exchange

variable {C : Type u} [Category.{v} C] [HasFiniteCoproducts C]

attribute [local simp] coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc
  coprod.inr_desc_assoc

/-- For the monoidal structure given by coproducts, the exchange of the two middle summands of
`(w ⨿ x) ⨿ (y ⨿ z)` sends the four summands to the summands of `(w ⨿ y) ⨿ (x ⨿ z)` of the same
name. -/
theorem tensorμ_monoidalOfHasFiniteCoproducts (w x y z : C) :
    @MonoidalCategory.tensorμ C _ (monoidalOfHasFiniteCoproducts C)
        (symmetricOfHasFiniteCoproducts C).toBraidedCategory w x y z =
      coprod.desc (coprod.map coprod.inl coprod.inl) (coprod.map coprod.inr coprod.inr) := by
  let _ := monoidalOfHasFiniteCoproducts C
  let _ := symmetricOfHasFiniteCoproducts C
  unfold MonoidalCategory.tensorμ
  refine coprod.hom_ext (coprod.hom_ext ?_ ?_) (coprod.hom_ext ?_ ?_) <;>
    simp [monoidalOfHasFiniteCoproducts.associator_hom,
      monoidalOfHasFiniteCoproducts.associator_inv]

end Exchange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasFiniteCoproducts C]

section Distributors

variable [IsMonoidalDistrib C]

attribute [local simp] coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc
  coprod.inr_desc_assoc

/-- The left distributor `a ⊗ (b ⨿ c) ≅ (a ⊗ b) ⨿ (a ⊗ c)` of a distributive monoidal
category. -/
noncomputable abbrev coprodDistribLeft (a b c : C) : a ⊗ (b ⨿ c) ≅ (a ⊗ b) ⨿ (a ⊗ c) :=
  (leftDistrib a b c).symm

/-- The right distributor `(a ⨿ b) ⊗ c ≅ (a ⊗ c) ⨿ (b ⊗ c)` of a distributive monoidal
category. -/
noncomputable abbrev coprodDistribRight (a b c : C) : (a ⨿ b) ⊗ c ≅ (a ⊗ c) ⨿ (b ⊗ c) :=
  (rightDistrib c a b).symm

/-- The left distributor is natural in its three arguments. -/
theorem coprodDistribLeft_naturality {a a' b b' c c' : C} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') :
    (f ⊗ₘ coprod.map g h) ≫ (coprodDistribLeft a' b' c').hom =
      (coprodDistribLeft a b c).hom ≫ coprod.map (f ⊗ₘ g) (f ⊗ₘ h) := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  ext <;> simp <;>
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom] <;>
    simp

/-- The right distributor is natural in its three arguments. -/
theorem coprodDistribRight_naturality {a a' b b' c c' : C} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') :
    (coprod.map f g ⊗ₘ h) ≫ (coprodDistribRight a' b' c').hom =
      (coprodDistribRight a b c).hom ≫ coprod.map (f ⊗ₘ h) (g ⊗ₘ h) := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  ext <;> simp <;>
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom] <;>
    simp

/-- The left distributor and the symmetry of the coproduct. -/
theorem coprodDistribLeft_trans_braiding (a b c : C) :
    coprodDistribLeft a b c ≪≫ coprod.braiding (a ⊗ b) (a ⊗ c) =
      whiskerLeftIso a (coprod.braiding b c) ≪≫ coprodDistribLeft a c b := by
  apply Iso.ext_inv
  ext <;> simp [← MonoidalCategory.whiskerLeft_comp]

/-- The right distributor and the symmetry of the coproduct. -/
theorem coprodDistribRight_trans_braiding (a b c : C) :
    coprodDistribRight a b c ≪≫ coprod.braiding (a ⊗ c) (b ⊗ c) =
      whiskerRightIso (coprod.braiding a b) c ≪≫ coprodDistribRight b a c := by
  apply Iso.ext_inv
  ext <;> simp [← MonoidalCategory.comp_whiskerRight]

/-- The right distributor and the associator of the coproduct. -/
theorem coprodDistribRight_coprodAssociator (a b c d : C) :
    whiskerRightIso (coprod.associator a b c) d ≪≫ coprodDistribRight a (b ⨿ c) d ≪≫
        coprod.mapIso (Iso.refl _) (coprodDistribRight b c d) =
      coprodDistribRight (a ⨿ b) c d ≪≫ coprod.mapIso (coprodDistribRight a b d) (Iso.refl _) ≪≫
        coprod.associator (a ⊗ d) (b ⊗ d) (c ⊗ d) := by
  apply Iso.ext_inv
  ext <;> simp [← MonoidalCategory.comp_whiskerRight]

/-- The left distributor and the associator of the coproduct. -/
theorem coprodDistribLeft_coprodAssociator (a b c d : C) :
    whiskerLeftIso a (coprod.associator b c d) ≪≫ coprodDistribLeft a b (c ⨿ d) ≪≫
        coprod.mapIso (Iso.refl _) (coprodDistribLeft a c d) =
      coprodDistribLeft a (b ⨿ c) d ≪≫ coprod.mapIso (coprodDistribLeft a b c) (Iso.refl _) ≪≫
        coprod.associator (a ⊗ b) (a ⊗ c) (a ⊗ d) := by
  apply Iso.ext_inv
  ext <;> simp [← MonoidalCategory.whiskerLeft_comp]

/-- The left distributor and the associator of the product. -/
theorem coprodDistribLeft_associator (a b c d : C) :
    coprodDistribLeft (a ⊗ b) c d ≪≫ coprod.mapIso (α_ a b c) (α_ a b d) =
      α_ a b (c ⨿ d) ≪≫ whiskerLeftIso a (coprodDistribLeft b c d) ≪≫
        coprodDistribLeft a (b ⊗ c) (b ⊗ d) := by
  apply Iso.ext_inv
  ext <;> simp [← MonoidalCategory.whiskerLeft_comp_assoc]

/-- The right distributor and the associator of the product. -/
theorem coprodDistribRight_associator (a b c d : C) :
    α_ (a ⨿ b) c d ≪≫ coprodDistribRight a b (c ⊗ d) =
      whiskerRightIso (coprodDistribRight a b c) d ≪≫ coprodDistribRight (a ⊗ c) (b ⊗ c) d ≪≫
        coprod.mapIso (α_ a c d) (α_ b c d) := by
  apply Iso.ext_inv
  ext <;> simp [← MonoidalCategory.comp_whiskerRight]

/-- The two distributors and the associator of the product. -/
theorem coprodDistribLeft_coprodDistribRight_associator (a b c d : C) :
    α_ a (b ⨿ c) d ≪≫ whiskerLeftIso a (coprodDistribRight b c d) ≪≫
        coprodDistribLeft a (b ⊗ d) (c ⊗ d) =
      whiskerRightIso (coprodDistribLeft a b c) d ≪≫ coprodDistribRight (a ⊗ b) (a ⊗ c) d ≪≫
        coprod.mapIso (α_ a b d) (α_ a c d) := by
  apply Iso.ext_inv
  ext <;> simp [← MonoidalCategory.whiskerLeft_comp_assoc] <;>
    rw [← MonoidalCategory.comp_whiskerRight] <;> simp

/-- The two ways of expanding `(a ⨿ b) ⊗ (c ⨿ d)` differ by the exchange of the two middle
summands; the statement is on the inverses of the expansions. -/
theorem coprodDistribLeft_coprodDistribRight (a b c d : C) :
    coprod.desc (coprod.map coprod.inl coprod.inl) (coprod.map coprod.inr coprod.inr) ≫
        (coprodDistribRight a b (c ⨿ d) ≪≫
          coprod.mapIso (coprodDistribLeft a c d) (coprodDistribLeft b c d)).inv =
      (coprodDistribLeft (a ⨿ b) c d ≪≫
        coprod.mapIso (coprodDistribRight a b c) (coprodDistribRight a b d)).inv := by
  ext <;> simp [whisker_exchange]

/-- The left distributor on `𝟙 ⊗ (a ⨿ b)`. -/
theorem coprodDistribLeft_unit (a b : C) :
    coprodDistribLeft (𝟙_ C) a b ≪≫ coprod.mapIso (λ_ a) (λ_ b) = λ_ (a ⨿ b) := by
  apply Iso.ext_inv
  ext <;> simp

/-- The right distributor on `(a ⨿ b) ⊗ 𝟙`. -/
theorem coprodDistribRight_unit (a b : C) :
    coprodDistribRight a b (𝟙_ C) ≪≫ coprod.mapIso (ρ_ a) (ρ_ b) = ρ_ (a ⨿ b) := by
  apply Iso.ext_inv
  ext <;> simp

/-- With a symmetric product, the right distributor is the left one conjugated by the
symmetry. -/
theorem coprodDistribRight_trans_mapIso_braiding [SymmetricCategory C] (a b c : C) :
    coprodDistribRight a b c ≪≫ coprod.mapIso (β_ a c) (β_ b c) =
      β_ (a ⨿ b) c ≪≫ coprodDistribLeft c a b := by
  apply Iso.ext_inv
  ext <;> simp [SymmetricCategory.braiding_swap_eq_inv_braiding c]

end Distributors

section Annihilators

/-- The left annihilator `⊥ ⊗ a ≅ ⊥` when the product with `a` preserves the initial object. -/
noncomputable def coprodAnnihLeft (a : C) [PreservesColimit (Functor.empty.{0} C) (tensorRight a)] :
    (⊥_ C) ⊗ a ≅ ⊥_ C :=
  PreservesInitial.iso (tensorRight a)

/-- The right annihilator `a ⊗ ⊥ ≅ ⊥` when the product with `a` preserves the initial object. -/
noncomputable def coprodAnnihRight (a : C) [PreservesColimit (Functor.empty.{0} C) (tensorLeft a)] :
    a ⊗ (⊥_ C) ≅ ⊥_ C :=
  PreservesInitial.iso (tensorLeft a)

variable [IsMonoidalDistrib C]

/-- The left distributor on `a ⊗ (⊥ ⨿ b)`. -/
theorem coprodDistribLeft_initial_coprod (a b : C)
    [PreservesColimit (Functor.empty.{0} C) (tensorLeft a)] :
    coprodDistribLeft a (⊥_ C) b ≪≫ coprod.mapIso (coprodAnnihRight a) (Iso.refl _) ≪≫
        coprod.leftUnitor (a ⊗ b) =
      whiskerLeftIso a (coprod.leftUnitor b) := by
  apply Iso.ext_inv
  simp

/-- The right distributor on `(⊥ ⨿ b) ⊗ a`. -/
theorem coprodDistribRight_initial_coprod (a b : C)
    [PreservesColimit (Functor.empty.{0} C) (tensorRight a)] :
    coprodDistribRight (⊥_ C) b a ≪≫ coprod.mapIso (coprodAnnihLeft a) (Iso.refl _) ≪≫
        coprod.leftUnitor (b ⊗ a) =
      whiskerRightIso (coprod.leftUnitor b) a := by
  apply Iso.ext_inv
  simp

/-- The left distributor on `a ⊗ (b ⨿ ⊥)`. -/
theorem coprodDistribLeft_coprod_initial (a b : C)
    [PreservesColimit (Functor.empty.{0} C) (tensorLeft a)] :
    coprodDistribLeft a b (⊥_ C) ≪≫ coprod.mapIso (Iso.refl _) (coprodAnnihRight a) ≪≫
        coprod.rightUnitor (a ⊗ b) =
      whiskerLeftIso a (coprod.rightUnitor b) := by
  apply Iso.ext_inv
  simp

/-- The right distributor on `(a ⨿ ⊥) ⊗ b`. -/
theorem coprodDistribRight_coprod_initial (a b : C)
    [PreservesColimit (Functor.empty.{0} C) (tensorRight b)] :
    coprodDistribRight a (⊥_ C) b ≪≫ coprod.mapIso (Iso.refl _) (coprodAnnihLeft b) ≪≫
        coprod.rightUnitor (a ⊗ b) =
      whiskerRightIso (coprod.rightUnitor a) b := by
  apply Iso.ext_inv
  simp

end Annihilators

variable (C) [IsMonoidalDistrib C]
  [∀ a : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft a)]
  [∀ a : C, PreservesColimit (Functor.empty.{0} C) (tensorRight a)]

/-- A monoidal category with finite coproducts whose product preserves binary coproducts and
the initial object in each variable is a rig category: the sum is the coproduct, the
distributors are the inverses of the canonical comparison maps and the annihilators are the
isomorphisms with the initial object. -/
noncomputable def ofIsMonoidalDistrib : RigCategory C where
  add := monoidalOfHasFiniteCoproducts C
  addSymm := symmetricOfHasFiniteCoproducts C
  distribLeft a b c := coprodDistribLeft a b c
  distribRight a b c := coprodDistribRight a b c
  annihLeft a := coprodAnnihLeft a
  annihRight a := coprodAnnihRight a
  distribLeft_naturality f g h := coprodDistribLeft_naturality f g h
  distribRight_naturality f g h := coprodDistribRight_naturality f g h
  annihLeft_naturality _ := hom_ext_of_iso_initial (coprodAnnihLeft _) _ _
  annihRight_naturality _ := hom_ext_of_iso_initial (coprodAnnihRight _) _ _
  distribLeft_addBraiding a b c := congrArg Iso.hom (coprodDistribLeft_trans_braiding a b c)
  distribRight_addBraiding a b c := congrArg Iso.hom (coprodDistribRight_trans_braiding a b c)
  distribRight_addAssociator a b c d :=
    congrArg Iso.hom (coprodDistribRight_coprodAssociator a b c d)
  distribLeft_addAssociator a b c d :=
    congrArg Iso.hom (coprodDistribLeft_coprodAssociator a b c d)
  distribLeft_associator a b c d := congrArg Iso.hom (coprodDistribLeft_associator a b c d)
  distribRight_associator a b c d := congrArg Iso.hom (coprodDistribRight_associator a b c d)
  distribLeft_distribRight_associator a b c d :=
    congrArg Iso.hom (coprodDistribLeft_coprodDistribRight_associator a b c d)
  distribLeft_distribRight a b c d := by
    rw [tensorμ_monoidalOfHasFiniteCoproducts]
    exact (Category.assoc _ _ _).symm.trans
      ((Iso.eq_inv_comp (coprodDistribLeft (a ⨿ b) c d ≪≫
          coprod.mapIso (coprodDistribRight a b c) (coprodDistribRight a b d))).1
        ((Iso.comp_inv_eq (coprodDistribRight a b (c ⨿ d) ≪≫
            coprod.mapIso (coprodDistribLeft a c d) (coprodDistribLeft b c d))).1
          (coprodDistribLeft_coprodDistribRight a b c d)))
  annihLeft_zero := hom_ext_of_iso_initial (coprodAnnihLeft _) _ _
  annihLeft_add _ _ := hom_ext_of_iso_initial (coprodAnnihLeft _) _ _
  annihRight_add _ _ := hom_ext_of_iso_initial (coprodAnnihRight _) _ _
  annihLeft_one := hom_ext_of_iso_initial (coprodAnnihLeft _) _ _
  annihRight_one := hom_ext_of_iso_initial (coprodAnnihRight _) _ _
  annihLeft_tensor _ _ := hom_ext_of_iso_initial (coprodAnnihLeft _) _ _
  annihLeft_annihRight a b :=
    hom_ext_of_iso_initial (whiskerRightIso (coprodAnnihRight a) b ≪≫ coprodAnnihLeft b) _ _
  annihRight_tensor _ _ := hom_ext_of_iso_initial (coprodAnnihRight _) _ _
  distribLeft_zero_add a b := congrArg Iso.hom (coprodDistribLeft_initial_coprod a b)
  distribRight_zero_add a b := congrArg Iso.hom (coprodDistribRight_initial_coprod a b)
  distribLeft_add_zero a b := congrArg Iso.hom (coprodDistribLeft_coprod_initial a b)
  distribRight_add_zero a b := congrArg Iso.hom (coprodDistribRight_coprod_initial a b)
  distribLeft_one a b := congrArg Iso.hom (coprodDistribLeft_unit a b)
  distribRight_one a b := congrArg Iso.hom (coprodDistribRight_unit a b)

section Converse

variable {C}

omit [IsMonoidalDistrib C] [∀ a : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft a)]
  [∀ a : C, PreservesColimit (Functor.empty.{0} C) (tensorRight a)]

attribute [local simp] coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc
  coprod.inr_desc_assoc

/-- Natural isomorphisms `a ⊗ (b ⨿ c) ≅ (a ⊗ b) ⨿ (a ⊗ c)` that satisfy the unit condition on
`a ⊗ (b ⨿ ⊥)` restrict on the first summand to the first inclusion. -/
theorem whiskerLeft_coprod_inl_comp_hom
    (δ : ∀ a b c : C, a ⊗ (b ⨿ c) ≅ (a ⊗ b) ⨿ (a ⊗ c)) (ρ : ∀ a : C, a ⊗ (⊥_ C) ≅ ⊥_ C)
    (nat : ∀ {a a' b b' c c' : C} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
      (f ⊗ₘ coprod.map g h) ≫ (δ a' b' c').hom = (δ a b c).hom ≫ coprod.map (f ⊗ₘ g) (f ⊗ₘ h))
    (unit : ∀ a b : C, (δ a b (⊥_ C)).hom ≫ coprod.map (𝟙 (a ⊗ b)) (ρ a).hom ≫
      (coprod.rightUnitor (a ⊗ b)).hom = a ◁ (coprod.rightUnitor b).hom)
    (a b c : C) : a ◁ coprod.inl ≫ (δ a b c).hom = coprod.inl := by
  have h₁ : (coprod.inl : b ⟶ b ⨿ c) =
      (coprod.rightUnitor b).inv ≫ coprod.map (𝟙 b) (initial.to c) := by simp
  have h₂ : a ◁ (coprod.rightUnitor b).inv ≫ (δ a b (⊥_ C)).hom = coprod.inl := by
    rw [← cancel_mono (coprod.mapIso (Iso.refl (a ⊗ b)) (ρ a) ≪≫
      coprod.rightUnitor (a ⊗ b)).hom]
    simp only [Iso.trans_hom, coprod.mapIso_hom, Iso.refl_hom, Category.assoc]
    rw [unit a b, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id]
    simp
  have n := nat (𝟙 a) (𝟙 b) (initial.to c)
  rw [id_tensorHom] at n
  rw [h₁, MonoidalCategory.whiskerLeft_comp, Category.assoc, n, ← Category.assoc, h₂]
  simp

/-- Natural isomorphisms `a ⊗ (b ⨿ c) ≅ (a ⊗ b) ⨿ (a ⊗ c)` that satisfy the unit condition on
`a ⊗ (⊥ ⨿ c)` restrict on the second summand to the second inclusion. -/
theorem whiskerLeft_coprod_inr_comp_hom
    (δ : ∀ a b c : C, a ⊗ (b ⨿ c) ≅ (a ⊗ b) ⨿ (a ⊗ c)) (ρ : ∀ a : C, a ⊗ (⊥_ C) ≅ ⊥_ C)
    (nat : ∀ {a a' b b' c c' : C} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
      (f ⊗ₘ coprod.map g h) ≫ (δ a' b' c').hom = (δ a b c).hom ≫ coprod.map (f ⊗ₘ g) (f ⊗ₘ h))
    (unit : ∀ a b : C, (δ a (⊥_ C) b).hom ≫ coprod.map (ρ a).hom (𝟙 (a ⊗ b)) ≫
      (coprod.leftUnitor (a ⊗ b)).hom = a ◁ (coprod.leftUnitor b).hom)
    (a b c : C) : a ◁ coprod.inr ≫ (δ a b c).hom = coprod.inr := by
  have h₁ : (coprod.inr : c ⟶ b ⨿ c) =
      (coprod.leftUnitor c).inv ≫ coprod.map (initial.to b) (𝟙 c) := by simp
  have h₂ : a ◁ (coprod.leftUnitor c).inv ≫ (δ a (⊥_ C) c).hom = coprod.inr := by
    rw [← cancel_mono (coprod.mapIso (ρ a) (Iso.refl (a ⊗ c)) ≪≫
      coprod.leftUnitor (a ⊗ c)).hom]
    simp only [Iso.trans_hom, coprod.mapIso_hom, Iso.refl_hom, Category.assoc]
    rw [unit a c, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id]
    simp
  have n := nat (𝟙 a) (initial.to b) (𝟙 c)
  rw [id_tensorHom] at n
  rw [h₁, MonoidalCategory.whiskerLeft_comp, Category.assoc, n, ← Category.assoc, h₂]
  simp

/-- Natural isomorphisms `a ⊗ (b ⨿ c) ≅ (a ⊗ b) ⨿ (a ⊗ c)` and `a ⊗ ⊥ ≅ ⊥` that satisfy the two
unit conditions are inverse to the canonical comparison maps, so the product with `a` on the
left preserves finite coproducts. -/
theorem preservesFiniteCoproducts_tensorLeft_of_iso
    (δ : ∀ a b c : C, a ⊗ (b ⨿ c) ≅ (a ⊗ b) ⨿ (a ⊗ c)) (ρ : ∀ a : C, a ⊗ (⊥_ C) ≅ ⊥_ C)
    (nat : ∀ {a a' b b' c c' : C} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
      (f ⊗ₘ coprod.map g h) ≫ (δ a' b' c').hom = (δ a b c).hom ≫ coprod.map (f ⊗ₘ g) (f ⊗ₘ h))
    (unitL : ∀ a b : C, (δ a (⊥_ C) b).hom ≫ coprod.map (ρ a).hom (𝟙 (a ⊗ b)) ≫
      (coprod.leftUnitor (a ⊗ b)).hom = a ◁ (coprod.leftUnitor b).hom)
    (unitR : ∀ a b : C, (δ a b (⊥_ C)).hom ≫ coprod.map (𝟙 (a ⊗ b)) (ρ a).hom ≫
      (coprod.rightUnitor (a ⊗ b)).hom = a ◁ (coprod.rightUnitor b).hom)
    (a : C) : PreservesFiniteCoproducts (tensorLeft a) := by
  have key (b c : C) : coprodComparison (tensorLeft a) b c = (δ a b c).inv := by
    refine (Iso.comp_hom_eq_id _).1 ?_
    ext
    · rw [coprodComparison_inl_assoc, Category.comp_id]
      exact whiskerLeft_coprod_inl_comp_hom δ ρ nat unitR a b c
    · rw [coprodComparison_inr_assoc, Category.comp_id]
      exact whiskerLeft_coprod_inr_comp_hom δ ρ nat unitL a b c
  have : ∀ {b c : C}, IsIso (coprodComparison (tensorLeft a) b c) := fun {b c} => by
    rw [key]
    infer_instance
  have h₂ : PreservesColimitsOfShape (Discrete WalkingPair) (tensorLeft a) :=
    preservesBinaryCoproducts_of_isIso_coprodComparison (tensorLeft a)
  have h₀ : PreservesColimit (Functor.empty.{0} C) (tensorLeft a) :=
    preservesInitial_of_iso (tensorLeft a) (ρ a).symm
  have h₀' := preservesColimitsOfShape_pempty_of_preservesInitial (tensorLeft a)
  exact ⟨fun n => preservesShape_fin_of_preserves_binary_and_initial (tensorLeft a) n⟩

/-- In a rig category whose sum is the coproduct, the product with a fixed object on the left
preserves finite coproducts. -/
theorem preservesFiniteCoproducts_tensorLeft_of_add_eq (R : RigCategory C)
    (h : R.add = monoidalOfHasFiniteCoproducts C) (a : C) :
    PreservesFiniteCoproducts (tensorLeft a) := by
  obtain ⟨add, _, dL, _, _, aR, natL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    l19, _, l21, _, _, _⟩ := R
  change add = _ at h
  subst h
  exact preservesFiniteCoproducts_tensorLeft_of_iso dL aR natL l19 l21 a

end Converse

end RigCategory

namespace SymmetricRigCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasFiniteCoproducts C] [IsMonoidalDistrib C]
  [∀ a : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft a)]
  [∀ a : C, PreservesColimit (Functor.empty.{0} C) (tensorRight a)]

/-- A symmetric monoidal category with finite coproducts whose product preserves binary
coproducts and the initial object in each variable is a symmetric rig category. -/
noncomputable def ofIsMonoidalDistrib : SymmetricRigCategory C where
  toRigCategory := RigCategory.ofIsMonoidalDistrib C
  distribRight_braiding a b c :=
    congrArg Iso.hom (RigCategory.coprodDistribRight_trans_mapIso_braiding a b c)
  annihRight_braiding _ := RigCategory.hom_ext_of_iso_initial (RigCategory.coprodAnnihRight _) _ _

end SymmetricRigCategory

end CategoryTheory
