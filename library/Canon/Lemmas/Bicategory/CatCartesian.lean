/-
Tests of the monoidal bicategory axioms use the cartesian product of categories built here.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Products.Associator

/-!
# The cartesian product of categories as a tensor on the 2-category of categories

The 2-category `Cat` of categories, functors and natural transformations carries the product
`C × D` of categories as a tensor homomorphism. The reassociation functors
`(A × B) × C ⥤ A × (B × C)` and the projections `I × A ⥤ A`, `A × I ⥤ A`, for `I` the discrete
category with one object, are its associator and unitors. They commute with products of functors
on the nose, and the pentagon and the three triangles that they form commute on the nose, so
the naturality 2-cells, the pentagonator and the 2-unitors are identities up to these equalities
of functors.

Every coherence law then compares two natural transformations pasted from such identities, and
it holds because two such transformations between the same functors are equal. The class
`Cat.Hom₂.IsEqToHom` records that a 2-cell of `Cat` has identity components, and instance
resolution follows the pasting.

## Main definitions and results

* `Cat.Hom₂.IsEqToHom`, `Cat.Hom₂.eq_of_isEqToHom`: 2-cells with identity components, and their
  uniqueness.
* `Cat.Cartesian.tensor`: the product of categories, functors and natural transformations as a
  homomorphism `Cat × Cat ⥤ᵖ Cat`.
* `Cat.Cartesian.tensorAssociator`, `Cat.Cartesian.tensorUnit`: the tensor with its associator,
  and the unit `I` with its unitors.
* `Cat.Cartesian.pentagonator`, `Cat.Cartesian.twoUnitors`: the pentagonator and the 2-unitors.
* `Cat.Cartesian.associahedron`: the associahedron axiom.
-/

universe w₁ v₁ u₁ v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Cat

/-- A pair of identities up to equalities is an identity up to an equality, in a product of two
categories. -/
theorem eqToHom_prodMk {C : Type*} [Category C] {D : Type*} [Category D] {a a' : C} {b b' : D}
    (h : a = a') (h' : b = b') :
    (eqToHom h ×ₘ eqToHom h' : (a, b) ⟶ (a', b')) = eqToHom (congrArg₂ Prod.mk h h') := by
  cases h
  cases h'
  rfl

section IsEqToHom

variable {B C D E : Cat.{v, u}}

/-- A 2-cell of `Cat` whose components are identities, up to an equality between the source and
the target of each component. -/
class Hom₂.IsEqToHom {F G : C ⟶ D} (η : F ⟶ G) : Prop where
  exists_eq (X : C) : ∃ h : F.toFunctor.obj X = G.toFunctor.obj X, η.toNatTrans.app X = eqToHom h

namespace Hom₂

/-- Two parallel 2-cells of `Cat` with identity components are equal. -/
theorem eq_of_isEqToHom {F G : C ⟶ D} (η θ : F ⟶ G) [hη : η.IsEqToHom] [hθ : θ.IsEqToHom] :
    η = θ := by
  ext X
  obtain ⟨_, e⟩ := hη.exists_eq X
  obtain ⟨_, e'⟩ := hθ.exists_eq X
  rw [e, e']

namespace IsEqToHom

/-- An identity 2-cell has identity components. -/
instance id (F : C ⟶ D) : IsEqToHom (𝟙 F) :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The 2-cell of an equality of functors has identity components. -/
instance of_eq {F G : C ⟶ D} (h : F = G) : IsEqToHom (eqToHom h) := by
  cases h
  exact id F

/-- A vertical composite of 2-cells with identity components has identity components. -/
instance comp {F G H : C ⟶ D} (η : F ⟶ G) (θ : G ⟶ H) [hη : η.IsEqToHom] [hθ : θ.IsEqToHom] :
    (η ≫ θ).IsEqToHom :=
  ⟨fun X => by
    obtain ⟨h, e⟩ := hη.exists_eq X
    obtain ⟨h', e'⟩ := hθ.exists_eq X
    exact ⟨h.trans h', by rw [Hom₂.comp_app, e, e', eqToHom_trans]⟩⟩

/-- A left whiskering of a 2-cell with identity components has identity components. -/
instance whiskerLeft (F : C ⟶ D) {G H : D ⟶ E} (η : G ⟶ H) [hη : η.IsEqToHom] :
    (F ◁ η).IsEqToHom :=
  ⟨fun X => hη.exists_eq (F.toFunctor.obj X)⟩

/-- A right whiskering of a 2-cell with identity components has identity components. -/
instance whiskerRight {F G : C ⟶ D} (η : F ⟶ G) [hη : η.IsEqToHom] (H : D ⟶ E) :
    (η ▷ H).IsEqToHom :=
  ⟨fun X => by
    obtain ⟨h, e⟩ := hη.exists_eq X
    exact ⟨congrArg H.toFunctor.obj h, by rw [whiskerRight_app, e, eqToHom_map]⟩⟩

/-- The inverse of an invertible 2-cell with identity components has identity components. -/
instance inv {F G : C ⟶ D} (e : F ≅ G) [he : e.hom.IsEqToHom] : e.inv.IsEqToHom :=
  ⟨fun X => by
    obtain ⟨h, e'⟩ := he.exists_eq X
    refine ⟨h.symm, (cancel_mono (eqToHom h)).1 ?_⟩
    rw [← e', Hom.inv_hom_id_toNatTrans_app, e', eqToHom_trans, eqToHom_refl]⟩

/-- The associator of `Cat` has identity components. -/
instance associator_hom (F : B ⟶ C) (G : C ⟶ D) (H : D ⟶ E) : (α_ F G H).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The left unitor of `Cat` has identity components. -/
instance leftUnitor_hom (F : C ⟶ D) : (λ_ F).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The right unitor of `Cat` has identity components. -/
instance rightUnitor_hom (F : C ⟶ D) : (ρ_ F).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The invertible 2-cell of an equality of functors has identity components. -/
instance eqToIso_hom {F G : C ⟶ D} (h : F = G) : (eqToIso h).hom.IsEqToHom :=
  of_eq h

/-- The identity isomorphism has identity components. -/
instance refl_hom (F : C ⟶ D) : (Iso.refl F).hom.IsEqToHom :=
  id F

/-- A composite of invertible 2-cells with identity components has identity components. -/
instance trans_hom {F G H : C ⟶ D} (e : F ≅ G) (e' : G ≅ H) [e.hom.IsEqToHom]
    [e'.hom.IsEqToHom] : (e ≪≫ e').hom.IsEqToHom :=
  inferInstanceAs (e.hom ≫ e'.hom).IsEqToHom

/-- The inverse isomorphism of an invertible 2-cell with identity components has identity
components. -/
instance symm_hom {F G : C ⟶ D} (e : F ≅ G) [e.hom.IsEqToHom] : e.symm.hom.IsEqToHom :=
  inferInstanceAs e.inv.IsEqToHom

/-- A left whiskering of an invertible 2-cell with identity components has identity
components. -/
instance whiskerLeftIso_hom (F : C ⟶ D) {G H : D ⟶ E} (e : G ≅ H) [e.hom.IsEqToHom] :
    (whiskerLeftIso F e).hom.IsEqToHom :=
  inferInstanceAs (F ◁ e.hom).IsEqToHom

/-- A right whiskering of an invertible 2-cell with identity components has identity
components. -/
instance whiskerRightIso_hom {F G : C ⟶ D} (e : F ≅ G) [e.hom.IsEqToHom] (H : D ⟶ E) :
    (whiskerRightIso e H).hom.IsEqToHom :=
  inferInstanceAs (e.hom ▷ H).IsEqToHom

/-! The comparison 2-cells `⊗𝟙` between 1-cells that differ by associativity and unit laws have
identity components: one instance for each way in which Mathlib builds such a comparison. -/

/-- The comparison 2-cell of a 1-cell with itself has identity components. -/
instance coherence_refl (F : C ⟶ D) : (BicategoricalCoherence.refl F).iso.hom.IsEqToHom :=
  id F

/-- The comparison 2-cell from `F ≫ G` to `F ≫ H`, for a comparison from `G` to `H` with identity
components, has identity components. -/
instance coherence_whiskerLeft (F : C ⟶ D) (G H : D ⟶ E) [c : BicategoricalCoherence G H]
    [c.iso.hom.IsEqToHom] : (BicategoricalCoherence.whiskerLeft F G H).iso.hom.IsEqToHom :=
  inferInstanceAs (F ◁ c.iso.hom).IsEqToHom

/-- The comparison 2-cell from `F ≫ H` to `G ≫ H`, for a comparison from `F` to `G` with identity
components, has identity components. -/
instance coherence_whiskerRight (F G : C ⟶ D) (H : D ⟶ E) [c : BicategoricalCoherence F G]
    [c.iso.hom.IsEqToHom] : (BicategoricalCoherence.whiskerRight F G H).iso.hom.IsEqToHom :=
  inferInstanceAs (c.iso.hom ▷ H).IsEqToHom

/-- The comparison 2-cell from `F` to `F ≫ G`, for a comparison from `𝟙 D` to `G` with identity
components, has identity components. -/
instance coherence_tensorRight (F : C ⟶ D) (G : D ⟶ D) [c : BicategoricalCoherence (𝟙 D) G]
    [c.iso.hom.IsEqToHom] : (BicategoricalCoherence.tensorRight F G).iso.hom.IsEqToHom :=
  inferInstanceAs ((ρ_ F).inv ≫ F ◁ c.iso.hom).IsEqToHom

/-- The comparison 2-cell from `F ≫ G` to `F`, for a comparison from `G` to `𝟙 D` with identity
components, has identity components. -/
instance coherence_tensorRight' (F : C ⟶ D) (G : D ⟶ D) [c : BicategoricalCoherence G (𝟙 D)]
    [c.iso.hom.IsEqToHom] : (BicategoricalCoherence.tensorRight' F G).iso.hom.IsEqToHom :=
  inferInstanceAs (F ◁ c.iso.hom ≫ (ρ_ F).hom).IsEqToHom

/-- The comparison 2-cell from `𝟙 C ≫ F` to `G`, for a comparison from `F` to `G` with identity
components, has identity components. -/
instance coherence_left (F G : C ⟶ D) [c : BicategoricalCoherence F G] [c.iso.hom.IsEqToHom] :
    (BicategoricalCoherence.left F G).iso.hom.IsEqToHom :=
  inferInstanceAs ((λ_ F).hom ≫ c.iso.hom).IsEqToHom

/-- The comparison 2-cell from `F` to `𝟙 C ≫ G`, for a comparison from `F` to `G` with identity
components, has identity components. -/
instance coherence_left' (F G : C ⟶ D) [c : BicategoricalCoherence F G] [c.iso.hom.IsEqToHom] :
    (BicategoricalCoherence.left' F G).iso.hom.IsEqToHom :=
  inferInstanceAs (c.iso.hom ≫ (λ_ G).inv).IsEqToHom

/-- The comparison 2-cell from `F ≫ 𝟙 D` to `G`, for a comparison from `F` to `G` with identity
components, has identity components. -/
instance coherence_right (F G : C ⟶ D) [c : BicategoricalCoherence F G] [c.iso.hom.IsEqToHom] :
    (BicategoricalCoherence.right F G).iso.hom.IsEqToHom :=
  inferInstanceAs ((ρ_ F).hom ≫ c.iso.hom).IsEqToHom

/-- The comparison 2-cell from `F` to `G ≫ 𝟙 D`, for a comparison from `F` to `G` with identity
components, has identity components. -/
instance coherence_right' (F G : C ⟶ D) [c : BicategoricalCoherence F G] [c.iso.hom.IsEqToHom] :
    (BicategoricalCoherence.right' F G).iso.hom.IsEqToHom :=
  inferInstanceAs (c.iso.hom ≫ (ρ_ G).inv).IsEqToHom

/-- The comparison 2-cell from `(F ≫ G) ≫ H` to `K`, for a comparison from `F ≫ G ≫ H` to `K` with
identity components, has identity components. -/
instance coherence_assoc (F : B ⟶ C) (G : C ⟶ D) (H : D ⟶ E) (K : B ⟶ E)
    [c : BicategoricalCoherence (F ≫ G ≫ H) K] [c.iso.hom.IsEqToHom] :
    (BicategoricalCoherence.assoc F G H K).iso.hom.IsEqToHom :=
  inferInstanceAs ((α_ F G H).hom ≫ c.iso.hom).IsEqToHom

/-- The comparison 2-cell from `K` to `(F ≫ G) ≫ H`, for a comparison from `K` to `F ≫ G ≫ H` with
identity components, has identity components. -/
instance coherence_assoc' (F : B ⟶ C) (G : C ⟶ D) (H : D ⟶ E) (K : B ⟶ E)
    [c : BicategoricalCoherence K (F ≫ G ≫ H)] [c.iso.hom.IsEqToHom] :
    (BicategoricalCoherence.assoc' F G H K).iso.hom.IsEqToHom :=
  inferInstanceAs (c.iso.hom ≫ (α_ F G H).inv).IsEqToHom

/-- A composite `η ⊗≫ θ` of 2-cells with identity components has identity components. -/
instance bicategoricalComp {F G H K : C ⟶ D} [c : BicategoricalCoherence G H] (η : F ⟶ G)
    (θ : H ⟶ K) [η.IsEqToHom] [c.iso.hom.IsEqToHom] [θ.IsEqToHom] : (η ⊗≫ θ).IsEqToHom :=
  inferInstanceAs (η ≫ c.iso.hom ≫ θ).IsEqToHom

/-- A product of two 2-cells with identity components has identity components. -/
instance prod {A A' : Cat.{v, u}} {H K : A ⟶ A'} {F G : C ⟶ D} (η : F ⟶ G) (θ : H ⟶ K)
    [hη : η.IsEqToHom] [hθ : θ.IsEqToHom] :
    (NatTrans.prod η.toNatTrans θ.toNatTrans).toCatHom₂.IsEqToHom :=
  ⟨fun X => by
    obtain ⟨h, e⟩ := hη.exists_eq X.1
    obtain ⟨h', e'⟩ := hθ.exists_eq X.2
    exact ⟨congrArg₂ Prod.mk h h', (congrArg₂ Prod.mk e e').trans (eqToHom_prodMk h h')⟩⟩

end IsEqToHom

end Hom₂

section ProductBicategory

variable {p q r s : Cat.{v, u} × Cat.{v, u}}

/-! The components of the associator and of the unitors of the bicategory `Cat × Cat`. -/

/-- The first component of the associator of `Cat × Cat` has identity components. -/
instance (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) : Hom₂.IsEqToHom (α_ f g h).hom.1 :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The second component of the associator of `Cat × Cat` has identity components. -/
instance (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) : Hom₂.IsEqToHom (α_ f g h).hom.2 :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The first component of the left unitor of `Cat × Cat` has identity components. -/
instance (f : p ⟶ q) : Hom₂.IsEqToHom (λ_ f).hom.1 :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The second component of the left unitor of `Cat × Cat` has identity components. -/
instance (f : p ⟶ q) : Hom₂.IsEqToHom (λ_ f).hom.2 :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The first component of the right unitor of `Cat × Cat` has identity components. -/
instance (f : p ⟶ q) : Hom₂.IsEqToHom (ρ_ f).hom.1 :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The second component of the right unitor of `Cat × Cat` has identity components. -/
instance (f : p ⟶ q) : Hom₂.IsEqToHom (ρ_ f).hom.2 :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

end ProductBicategory

section Transformations

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G H : B ⥤ᵖ Cat.{v, u}}

/-- The naturality 2-cells of an identity transformation have identity components. -/
instance {a b : B} (f : a ⟶ b) : ((𝟙 F : F ⟶ F).naturality f).hom.IsEqToHom :=
  inferInstanceAs ((ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv).IsEqToHom

/-- The naturality 2-cells of a composite of two transformations have identity components when
those of the two transformations do. -/
instance (η : F ⟶ G) (θ : G ⟶ H) [∀ {a b : B} (f : a ⟶ b), (η.naturality f).hom.IsEqToHom]
    [∀ {a b : B} (f : a ⟶ b), (θ.naturality f).hom.IsEqToHom] {a b : B} (f : a ⟶ b) :
    ((η ≫ θ).naturality f).hom.IsEqToHom :=
  inferInstanceAs ((α_ _ _ _).inv ≫ (η.naturality f).hom ▷ θ.app b ≫ (α_ _ _ _).hom ≫
    η.app a ◁ (θ.naturality f).hom ≫ (α_ _ _ _).inv).IsEqToHom

end Transformations

end IsEqToHom

namespace Cartesian

section Tensor

variable {p q r : Cat.{u, u} × Cat.{u, u}}

/-- The product of two identity functors is the identity functor of the product category. -/
theorem prod_id_toCatHom (p : Cat.{u, u} × Cat.{u, u}) :
    ((𝟙 p : p ⟶ p).1.toFunctor.prod (𝟙 p : p ⟶ p).2.toFunctor).toCatHom =
      𝟙 (Cat.of (p.1 × p.2)) :=
  rfl

/-- The product of functors commutes with composition. -/
theorem prod_comp_toCatHom (f : p ⟶ q) (g : q ⟶ r) :
    ((f ≫ g).1.toFunctor.prod (f ≫ g).2.toFunctor).toCatHom =
      (f.1.toFunctor.prod f.2.toFunctor).toCatHom ≫ (g.1.toFunctor.prod g.2.toFunctor).toCatHom :=
  rfl

/-- The cartesian product as a tensor homomorphism `Cat × Cat ⥤ᵖ Cat`: the product of
categories, of functors and of natural transformations. It preserves identities and composition
on the nose. -/
def tensor : Cat.{u, u} × Cat.{u, u} ⥤ᵖ Cat.{u, u} where
  obj p := Cat.of (p.1 × p.2)
  map f := (f.1.toFunctor.prod f.2.toFunctor).toCatHom
  map₂ η := (NatTrans.prod η.1.toNatTrans η.2.toNatTrans).toCatHom₂
  mapId p := eqToIso (prod_id_toCatHom p)
  mapComp f g := eqToIso (prod_comp_toCatHom f g)
  map₂_id _ := by
    ext X; rfl
  map₂_comp _ _ := by
    ext X; rfl
  map₂_whisker_left _ _ _ _ := by
    ext X; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := by
    ext X; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator _ _ _ := Hom₂.eq_of_isEqToHom _ _
  map₂_left_unitor _ := Hom₂.eq_of_isEqToHom _ _
  map₂_right_unitor _ := Hom₂.eq_of_isEqToHom _ _

/-- The tensor of a pair of 2-cells with identity components has identity components. -/
instance {f g : p ⟶ q} (η : f ⟶ g) [Hom₂.IsEqToHom η.1] [Hom₂.IsEqToHom η.2] :
    (tensor.map₂ η).IsEqToHom :=
  Hom₂.IsEqToHom.prod η.1 η.2

/-- The identity constraint of the tensor homomorphism has identity components. -/
instance (p : Cat.{u, u} × Cat.{u, u}) : (tensor.mapId p).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (prod_id_toCatHom p)

/-- The composition constraint of the tensor homomorphism has identity components. -/
instance (f : p ⟶ q) (g : q ⟶ r) : (tensor.mapComp f g).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (prod_comp_toCatHom f g)

end Tensor

section Constraints

/-! The comparison 2-cells for identities and composition of the homomorphisms `A`,
`(A ⊗ B) ⊗ C` and `A ⊗ (B ⊗ C)` have identity components. -/

variable {X Y Z : Cat.{u, u}} {a b c : (Cat.{u, u} × Cat.{u, u}) × Cat.{u, u}}

/-- The identity constraint of the identity homomorphism of `Cat` has identity components. -/
instance (X : Cat.{u, u}) : ((Pseudofunctor.id Cat.{u, u}).mapId X).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The composition constraint of the identity homomorphism of `Cat` has identity components. -/
instance (f : X ⟶ Y) (g : Y ⟶ Z) : ((Pseudofunctor.id Cat.{u, u}).mapComp f g).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The identity constraint of the left-bracketed triple tensor has identity components. -/
instance (a : (Cat.{u, u} × Cat.{u, u}) × Cat.{u, u}) :
    ((tensorLeftAssoc tensor).mapId a).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, Category.id_comp _⟩⟩

/-- The composition constraint of the left-bracketed triple tensor has identity components. -/
instance (f : a ⟶ b) (g : b ⟶ c) : ((tensorLeftAssoc tensor).mapComp f g).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, Category.id_comp _⟩⟩

/-- The identity constraint of the right-bracketed triple tensor has identity components. -/
instance (a : (Cat.{u, u} × Cat.{u, u}) × Cat.{u, u}) :
    ((tensorRightAssoc tensor).mapId a).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, (Category.id_comp _).trans (Category.id_comp _)⟩⟩

/-- The composition constraint of the right-bracketed triple tensor has identity components. -/
instance (f : a ⟶ b) (g : b ⟶ c) : ((tensorRightAssoc tensor).mapComp f g).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, (Category.id_comp _).trans (Category.id_comp _)⟩⟩

end Constraints

section Associator

variable {a b : (Cat.{u, u} × Cat.{u, u}) × Cat.{u, u}}

/-- The reassociation functor `(A × B) × C ⥤ A × (B × C)`, as a 1-cell of `Cat`. -/
def associatorApp (X : (Cat.{u, u} × Cat.{u, u}) × Cat.{u, u}) :
    (tensorLeftAssoc tensor).obj X ⟶ (tensorRightAssoc tensor).obj X :=
  (prod.associator X.1.1 X.1.2 X.2).toCatHom

/-- The reassociation functor `A × (B × C) ⥤ (A × B) × C`, as a 1-cell of `Cat`. -/
def associatorInvApp (X : (Cat.{u, u} × Cat.{u, u}) × Cat.{u, u}) :
    (tensorRightAssoc tensor).obj X ⟶ (tensorLeftAssoc tensor).obj X :=
  (prod.inverseAssociator X.1.1 X.1.2 X.2).toCatHom

/-- The functors `(A × B) × C ⥤ A × (B × C)` commute with products of functors. -/
theorem associatorApp_naturality (f : a ⟶ b) :
    (tensorLeftAssoc tensor).map f ≫ associatorApp b =
      associatorApp a ≫ (tensorRightAssoc tensor).map f :=
  rfl

/-- The functors `A × (B × C) ⥤ (A × B) × C` commute with products of functors. -/
theorem associatorInvApp_naturality (f : a ⟶ b) :
    (tensorRightAssoc tensor).map f ≫ associatorInvApp b =
      associatorInvApp a ≫ (tensorLeftAssoc tensor).map f :=
  rfl

/-- The forward transformation of the associator, with components `associatorApp`. -/
def associatorHom : tensorLeftAssoc tensor.{u} ⟶ tensorRightAssoc tensor.{u} where
  app := associatorApp
  naturality f := eqToIso (associatorApp_naturality f)
  naturality_naturality _ := by
    ext X; exact (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_id _ := Hom₂.eq_of_isEqToHom _ _
  naturality_comp _ _ := Hom₂.eq_of_isEqToHom _ _

/-- The backward transformation of the associator, with components `associatorInvApp`. -/
def associatorInv : tensorRightAssoc tensor.{u} ⟶ tensorLeftAssoc tensor.{u} where
  app := associatorInvApp
  naturality f := eqToIso (associatorInvApp_naturality f)
  naturality_naturality _ := by
    ext X; exact (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_id _ := Hom₂.eq_of_isEqToHom _ _
  naturality_comp _ _ := Hom₂.eq_of_isEqToHom _ _

/-- The naturality 2-cell of the associator transformation has identity components. -/
instance (f : a ⟶ b) : (associatorHom.naturality f).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (associatorApp_naturality f)

/-- The naturality 2-cell of the inverse associator transformation has identity components. -/
instance (f : a ⟶ b) : (associatorInv.naturality f).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (associatorInvApp_naturality f)

/-- Reassociating forth and back is the identity functor of `(A × B) × C`. -/
theorem associatorHom_comp_associatorInv_app (X : (Cat.{u, u} × Cat.{u, u}) × Cat.{u, u}) :
    (𝟙 (tensorLeftAssoc tensor.{u}) : _ ⟶ _).app X = (associatorHom ≫ associatorInv).app X :=
  rfl

/-- Reassociating back and forth is the identity functor of `A × (B × C)`. -/
theorem associatorInv_comp_associatorHom_app (X : (Cat.{u, u} × Cat.{u, u}) × Cat.{u, u}) :
    (associatorInv ≫ associatorHom).app X = (𝟙 (tensorRightAssoc tensor.{u}) : _ ⟶ _).app X :=
  rfl

/-- The cartesian product of categories with its associator: the adjoint equivalence between
`(A × B) × C` and `A × (B × C)` given by the two reassociation functors. -/
def tensorAssociator : TensorAssociator Cat.{u, u} :=
  ⟨tensor, Bicategory.Equivalence.mkOfAdjointifyCounit (f := associatorHom) (g := associatorInv)
    (Pseudofunctor.StrongTrans.isoMk (fun X => eqToIso (associatorHom_comp_associatorInv_app X))
      fun _ => Hom₂.eq_of_isEqToHom _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun X => eqToIso (associatorInv_comp_associatorHom_app X))
      fun _ => Hom₂.eq_of_isEqToHom _ _)⟩

end Associator

section Unit

variable {X Y Z : Cat.{u, u}}

/-- The homomorphism `A ↦ I × A`, for `I` the discrete category with one object. -/
abbrev leftUnitTensor : Cat.{u, u} ⥤ᵖ Cat.{u, u} :=
  (Bicategory.Prod.sectR (Cat.of (Discrete PUnit.{u + 1})) Cat.{u, u}).toPseudofunctor.comp
    tensorAssociator.tensor

/-- The homomorphism `A ↦ A × I`, for `I` the discrete category with one object. -/
abbrev rightUnitTensor : Cat.{u, u} ⥤ᵖ Cat.{u, u} :=
  (Bicategory.Prod.sectL Cat.{u, u} (Cat.of (Discrete PUnit.{u + 1}))).toPseudofunctor.comp
    tensorAssociator.tensor

/-- The identity constraint of the homomorphism `A ↦ I × A` has identity components. -/
instance (X : Cat.{u, u}) : (leftUnitTensor.mapId X).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, Category.id_comp _⟩⟩

/-- The composition constraint of the homomorphism `A ↦ I × A` has identity components. -/
instance (f : X ⟶ Y) (g : Y ⟶ Z) : (leftUnitTensor.mapComp f g).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, Category.id_comp _⟩⟩

/-- The identity constraint of the homomorphism `A ↦ A × I` has identity components. -/
instance (X : Cat.{u, u}) : (rightUnitTensor.mapId X).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, Category.id_comp _⟩⟩

/-- The composition constraint of the homomorphism `A ↦ A × I` has identity components. -/
instance (f : X ⟶ Y) (g : Y ⟶ Z) : (rightUnitTensor.mapComp f g).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, Category.id_comp _⟩⟩

/-- The projection `I × A ⥤ A`, as a 1-cell of `Cat`. -/
def leftUnitorApp (X : Cat.{u, u}) :
    leftUnitTensor.obj X ⟶ (Pseudofunctor.id Cat.{u, u}).obj X :=
  (CategoryTheory.Prod.snd (Discrete PUnit.{u + 1}) X).toCatHom

/-- The inclusion `A ⥤ I × A`, as a 1-cell of `Cat`. -/
def leftUnitorInvApp (X : Cat.{u, u}) :
    (Pseudofunctor.id Cat.{u, u}).obj X ⟶ leftUnitTensor.obj X :=
  (CategoryTheory.Prod.sectR (Discrete.mk PUnit.unit) X).toCatHom

/-- The projection `A × I ⥤ A`, as a 1-cell of `Cat`. -/
def rightUnitorApp (X : Cat.{u, u}) :
    rightUnitTensor.obj X ⟶ (Pseudofunctor.id Cat.{u, u}).obj X :=
  (CategoryTheory.Prod.fst X (Discrete PUnit.{u + 1})).toCatHom

/-- The inclusion `A ⥤ A × I`, as a 1-cell of `Cat`. -/
def rightUnitorInvApp (X : Cat.{u, u}) :
    (Pseudofunctor.id Cat.{u, u}).obj X ⟶ rightUnitTensor.obj X :=
  (CategoryTheory.Prod.sectL X (Discrete.mk PUnit.unit)).toCatHom

/-- The projections `I × A ⥤ A` commute with functors. -/
theorem leftUnitorApp_naturality (f : X ⟶ Y) :
    leftUnitTensor.map f ≫ leftUnitorApp Y =
      leftUnitorApp X ≫ (Pseudofunctor.id Cat.{u, u}).map f :=
  rfl

/-- The inclusions `A ⥤ I × A` commute with functors. -/
theorem leftUnitorInvApp_naturality (f : X ⟶ Y) :
    (Pseudofunctor.id Cat.{u, u}).map f ≫ leftUnitorInvApp Y =
      leftUnitorInvApp X ≫ leftUnitTensor.map f :=
  rfl

/-- The projections `A × I ⥤ A` commute with functors. -/
theorem rightUnitorApp_naturality (f : X ⟶ Y) :
    rightUnitTensor.map f ≫ rightUnitorApp Y =
      rightUnitorApp X ≫ (Pseudofunctor.id Cat.{u, u}).map f :=
  rfl

/-- The inclusions `A ⥤ A × I` commute with functors. -/
theorem rightUnitorInvApp_naturality (f : X ⟶ Y) :
    (Pseudofunctor.id Cat.{u, u}).map f ≫ rightUnitorInvApp Y =
      rightUnitorInvApp X ≫ rightUnitTensor.map f :=
  rfl

/-- The forward transformation of the left unitor, with components `leftUnitorApp`. -/
def leftUnitorHom : leftUnitTensor.{u} ⟶ Pseudofunctor.id Cat.{u, u} where
  app := leftUnitorApp
  naturality f := eqToIso (leftUnitorApp_naturality f)
  naturality_naturality _ := by
    ext X; exact (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_id _ := Hom₂.eq_of_isEqToHom _ _
  naturality_comp _ _ := Hom₂.eq_of_isEqToHom _ _

/-- The backward transformation of the left unitor, with components `leftUnitorInvApp`. -/
def leftUnitorInv : Pseudofunctor.id Cat.{u, u} ⟶ leftUnitTensor.{u} where
  app := leftUnitorInvApp
  naturality f := eqToIso (leftUnitorInvApp_naturality f)
  naturality_naturality _ := by
    ext X; exact (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_id _ := Hom₂.eq_of_isEqToHom _ _
  naturality_comp _ _ := Hom₂.eq_of_isEqToHom _ _

/-- The forward transformation of the right unitor, with components `rightUnitorApp`. -/
def rightUnitorHom : rightUnitTensor.{u} ⟶ Pseudofunctor.id Cat.{u, u} where
  app := rightUnitorApp
  naturality f := eqToIso (rightUnitorApp_naturality f)
  naturality_naturality _ := by
    ext X; exact (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_id _ := Hom₂.eq_of_isEqToHom _ _
  naturality_comp _ _ := Hom₂.eq_of_isEqToHom _ _

/-- The backward transformation of the right unitor, with components `rightUnitorInvApp`. -/
def rightUnitorInv : Pseudofunctor.id Cat.{u, u} ⟶ rightUnitTensor.{u} where
  app := rightUnitorInvApp
  naturality f := eqToIso (rightUnitorInvApp_naturality f)
  naturality_naturality _ := by
    ext X; exact (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_id _ := Hom₂.eq_of_isEqToHom _ _
  naturality_comp _ _ := Hom₂.eq_of_isEqToHom _ _

/-- The naturality 2-cell of the left unitor transformation has identity components. -/
instance (f : X ⟶ Y) : (leftUnitorHom.naturality f).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (leftUnitorApp_naturality f)

/-- The naturality 2-cell of the inverse left unitor transformation has identity components. -/
instance (f : X ⟶ Y) : (leftUnitorInv.naturality f).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (leftUnitorInvApp_naturality f)

/-- The naturality 2-cell of the right unitor transformation has identity components. -/
instance (f : X ⟶ Y) : (rightUnitorHom.naturality f).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (rightUnitorApp_naturality f)

/-- The naturality 2-cell of the inverse right unitor transformation has identity components. -/
instance (f : X ⟶ Y) : (rightUnitorInv.naturality f).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (rightUnitorInvApp_naturality f)

/-- Projecting `I × A` to `A` and including it back is the identity functor: `I` has one object
and one morphism. -/
theorem leftUnitorHom_comp_leftUnitorInv_app (X : Cat.{u, u}) :
    (𝟙 leftUnitTensor.{u} : _ ⟶ _).app X = (leftUnitorHom ≫ leftUnitorInv).app X :=
  rfl

/-- Including `A` in `I × A` and projecting back is the identity functor. -/
theorem leftUnitorInv_comp_leftUnitorHom_app (X : Cat.{u, u}) :
    (leftUnitorInv ≫ leftUnitorHom).app X = (𝟙 (Pseudofunctor.id Cat.{u, u}) : _ ⟶ _).app X :=
  rfl

/-- Projecting `A × I` to `A` and including it back is the identity functor. -/
theorem rightUnitorHom_comp_rightUnitorInv_app (X : Cat.{u, u}) :
    (𝟙 rightUnitTensor.{u} : _ ⟶ _).app X = (rightUnitorHom ≫ rightUnitorInv).app X :=
  rfl

/-- Including `A` in `A × I` and projecting back is the identity functor. -/
theorem rightUnitorInv_comp_rightUnitorHom_app (X : Cat.{u, u}) :
    (rightUnitorInv ≫ rightUnitorHom).app X = (𝟙 (Pseudofunctor.id Cat.{u, u}) : _ ⟶ _).app X :=
  rfl

/-- The discrete category with one object as the unit of the cartesian product, with the
projections `I × A ⥤ A` and `A × I ⥤ A` as unitors. -/
def tensorUnit : TensorUnit tensorAssociator.{u} :=
  ⟨Cat.of (Discrete PUnit.{u + 1}),
    Bicategory.Equivalence.mkOfAdjointifyCounit (f := leftUnitorHom) (g := leftUnitorInv)
      (Pseudofunctor.StrongTrans.isoMk (fun X => eqToIso (leftUnitorHom_comp_leftUnitorInv_app X))
        fun _ => Hom₂.eq_of_isEqToHom _ _)
      (Pseudofunctor.StrongTrans.isoMk (fun X => eqToIso (leftUnitorInv_comp_leftUnitorHom_app X))
        fun _ => Hom₂.eq_of_isEqToHom _ _),
    Bicategory.Equivalence.mkOfAdjointifyCounit (f := rightUnitorHom) (g := rightUnitorInv)
      (Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (rightUnitorHom_comp_rightUnitorInv_app X))
        fun _ => Hom₂.eq_of_isEqToHom _ _)
      (Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (rightUnitorInv_comp_rightUnitorHom_app X))
        fun _ => Hom₂.eq_of_isEqToHom _ _)⟩

end Unit

section Cells

open TensorAssociator TensorUnit

variable {X X' X'' Y Y' Y'' Z Z' : Cat.{u, u}}

/-! The 2-cells from which the coherence axioms are pasted have identity components. -/

/-- The tensorator of the cartesian product has identity components. -/
instance (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (tensorator tensorAssociator.tensor f f' g g').hom.IsEqToHom :=
  inferInstanceAs (tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).inv.IsEqToHom

/-- The comparison of the tensor of two identity functors with the identity functor has identity
components. -/
instance (X Y : Cat.{u, u}) : (tensorAssociator.tensorIdIso X Y).hom.IsEqToHom :=
  inferInstanceAs (tensor.mapId (X, Y)).hom.IsEqToHom

/-- The tensor of two invertible 2-cells with identity components has identity components. -/
instance {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f') (e₂ : g ≅ g') [e₁.hom.IsEqToHom]
    [e₂.hom.IsEqToHom] : (tensorAssociator.tensorHomIso e₁ e₂).hom.IsEqToHom :=
  Hom₂.IsEqToHom.prod e₁.hom e₂.hom

/-- The naturality 2-cell of the associator at three functors has identity components. -/
instance (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (tensorAssociator.assocNat f g h).hom.IsEqToHom :=
  inferInstanceAs (associatorHom.naturality ((f ×ₘ g) ×ₘ h)).hom.IsEqToHom

/-- The naturality 2-cell of the left unitor at a functor has identity components. -/
instance (f : X ⟶ X') : (tensorUnit.lNat f).hom.IsEqToHom :=
  inferInstanceAs (leftUnitorHom.naturality f).hom.IsEqToHom

/-- The naturality 2-cell of the right unitor at a functor has identity components. -/
instance (f : X ⟶ X') : (tensorUnit.rNat f).hom.IsEqToHom :=
  inferInstanceAs (rightUnitorHom.naturality f).hom.IsEqToHom

/-- The pasting `pasteNat` of two naturality squares with identity components has identity
components. -/
instance {a b c a' b' c' : Cat.{u, u}} {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'} {x₁ : a ⟶ b}
    {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : p ≫ x₁' ≅ x₁ ≫ q)
    (n₂ : q ≫ x₂' ≅ x₂ ≫ r) [n₁.hom.IsEqToHom] [n₂.hom.IsEqToHom] :
    (pasteNat n₁ n₂).hom.IsEqToHom :=
  inferInstanceAs ((α_ p x₁' x₂').symm ≪≫ whiskerRightIso n₁ x₂' ≪≫ α_ x₁ q x₂' ≪≫
    whiskerLeftIso x₁ n₂ ≪≫ (α_ x₁ x₂ r).symm).hom.IsEqToHom

/-- The identity naturality square `idNat` of a functor has identity components. -/
instance {a b : Cat.{u, u}} (f : a ⟶ b) : (idNat f).hom.IsEqToHom :=
  inferInstanceAs (ρ_ f ≪≫ (λ_ f).symm).hom.IsEqToHom

/-- The tensor `tensorNat` of two naturality squares with identity components has identity
components. -/
instance {a b a' b' c d c' d' : Cat.{u, u}} {p : a ⟶ a'} {p' : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {q : c ⟶ c'} {q' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    (σ : p ≫ x' ≅ x ≫ p') (τ : q ≫ y' ≅ y ≫ q') [σ.hom.IsEqToHom] [τ.hom.IsEqToHom] :
    (tensorAssociator.tensorNat σ τ).hom.IsEqToHom :=
  inferInstanceAs (tensorator tensorAssociator.tensor p x' q y' ≪≫
    tensorAssociator.tensorHomIso σ τ ≪≫
    (tensorator tensorAssociator.tensor x p' y q').symm).hom.IsEqToHom

/-- The tensor `tensorIso3` of two invertible 2-cells with identity components has identity
components. -/
instance {a b c d b' a' e f g e' : Cat.{u, u}} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e} {z₂ : e ⟶ f} {z₃ : f ⟶ g} {w₁ : a' ⟶ e'}
    {w₂ : e' ⟶ g} (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂)
    [π₁.hom.IsEqToHom] [π₂.hom.IsEqToHom] :
    (tensorAssociator.tensorIso3 π₁ π₂).hom.IsEqToHom :=
  inferInstanceAs (whiskerLeftIso _ (tensorator tensorAssociator.tensor x₂ x₃ z₂ z₃) ≪≫
    tensorator tensorAssociator.tensor x₁ _ z₁ _ ≪≫ tensorAssociator.tensorHomIso π₁ π₂ ≪≫
    (tensorator tensorAssociator.tensor y₁ y₂ w₁ w₂).symm).hom.IsEqToHom

variable {A B C D A' B' C' D' : Cat.{u, u}}

/-- The naturality 2-cell of the source of the pentagon at four functors has identity components. -/
instance (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (k : D ⟶ D') :
    (tensorAssociator.pentagonSourceNat f g h k).hom.IsEqToHom :=
  inferInstanceAs (pasteNat (tensorAssociator.tensorNat (tensorAssociator.assocNat f g h)
    (idNat k)) (pasteNat (tensorAssociator.assocNat f (tensorAssociator.tensorHom g h) k)
    (tensorAssociator.tensorNat (idNat f) (tensorAssociator.assocNat g h k)))).hom.IsEqToHom

/-- The naturality 2-cell of the target of the pentagon at four functors has identity components. -/
instance (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (k : D ⟶ D') :
    (tensorAssociator.pentagonTargetNat f g h k).hom.IsEqToHom :=
  inferInstanceAs (pasteNat (tensorAssociator.assocNat (tensorAssociator.tensorHom f g) h k)
    (tensorAssociator.assocNat f g (tensorAssociator.tensorHom h k))).hom.IsEqToHom

/-- The pentagon of reassociation functors `((A × B) × C) × D ⥤ A × (B × (C × D))` commutes. -/
theorem pentagon (A B C D : Cat.{u, u}) :
    tensorAssociator.tensorHom (tensorAssociator.assocApp A B C) (𝟙 D) ≫
        tensorAssociator.assocApp A (tensorAssociator.tensorObj B C) D ≫
        tensorAssociator.tensorHom (𝟙 A) (tensorAssociator.assocApp B C D) =
      tensorAssociator.assocApp (tensorAssociator.tensorObj A B) C D ≫
        tensorAssociator.assocApp A B (tensorAssociator.tensorObj C D) :=
  rfl

/-- The pentagonator of the cartesian product: the invertible 2-cells of the equalities
`pentagon`. -/
def pentagonator : Pentagonator tensorAssociator.{u} where
  app A B C D := eqToIso (pentagon A B C D)
  naturality _ _ _ _ := Hom₂.eq_of_isEqToHom _ _

/-- The pentagonator of the cartesian product has identity components. -/
instance (A B C D : Cat.{u, u}) : (pentagonator.app A B C D).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (pentagon A B C D)

/-- The associahedron axiom holds for the cartesian product of categories. -/
theorem associahedron : pentagonator.{u}.Associahedron := fun _ _ _ _ _ =>
  Hom₂.eq_of_isEqToHom _ _

/-- Reassociating `(I × A) × B` and projecting `I × (A × B)` to `A × B` is the product of the
projection `I × A ⥤ A` with the identity functor of `B`. -/
theorem left_triangle (A B : Cat.{u, u}) :
    tensorAssociator.assocApp tensorUnit.unit A B ≫
        tensorUnit.lApp (tensorAssociator.tensorObj A B) =
      tensorAssociator.tensorHom (tensorUnit.lApp A) (𝟙 B) :=
  rfl

/-- Reassociating `(A × I) × B` and projecting `I × B` to `B` is the product of the projection
`A × I ⥤ A` with the identity functor of `B`. -/
theorem middle_triangle (A B : Cat.{u, u}) :
    tensorAssociator.assocApp A tensorUnit.unit B ≫
        tensorAssociator.tensorHom (𝟙 A) (tensorUnit.lApp B) =
      tensorAssociator.tensorHom (tensorUnit.rApp A) (𝟙 B) :=
  rfl

/-- Reassociating `(A × B) × I` and projecting `B × I` to `B` is the projection
`(A × B) × I ⥤ A × B`. -/
theorem right_triangle (A B : Cat.{u, u}) :
    tensorAssociator.assocApp A B tensorUnit.unit ≫
        tensorAssociator.tensorHom (𝟙 A) (tensorUnit.rApp B) =
      tensorUnit.rApp (tensorAssociator.tensorObj A B) :=
  rfl

/-- The 2-unitors of the cartesian product: the invertible 2-cells of the equalities
`left_triangle`, `middle_triangle` and `right_triangle`. -/
def twoUnitors : TwoUnitors tensorUnit.{u} :=
  TwoUnitors.ofInverse
    (leftApp := fun A B => eqToIso (left_triangle A B))
    (left_naturality := fun _ _ => Hom₂.eq_of_isEqToHom _ _)
    (middleApp := fun A B => eqToIso (middle_triangle A B))
    (middle_naturality := fun _ _ => Hom₂.eq_of_isEqToHom _ _)
    (rightApp := fun A B => eqToIso (right_triangle A B))
    (right_naturality := fun _ _ => Hom₂.eq_of_isEqToHom _ _)

/-- The left 2-unitor of the cartesian product has identity components. -/
instance (A B : Cat.{u, u}) : (twoUnitors.leftApp A B).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (left_triangle A B)

/-- The middle 2-unitor of the cartesian product has identity components. -/
instance (A B : Cat.{u, u}) : (twoUnitors.middleApp A B).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (middle_triangle A B)

/-- The right 2-unitor of the cartesian product has identity components. -/
instance (A B : Cat.{u, u}) : (twoUnitors.rightApp A B).hom.IsEqToHom :=
  Hom₂.IsEqToHom.of_eq (right_triangle A B)

end Cells

end Cartesian

end CategoryTheory.Cat
