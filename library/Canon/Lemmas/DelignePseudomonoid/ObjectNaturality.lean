/-
The isomorphisms on objects of cells of linear categories are natural.
-/
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.Lemmas.DelignePseudomonoid.Calculus

/-!
# Naturality of the isomorphisms on objects

For cells on an object `A` of `LinCat^ss_k` of the shapes of those of a braided pseudomonoid:

* the product `V.mulHom m f g` of morphisms is a functor of `f` and `g`;
* `V.assocObj`, `V.leftUnitObj`, `V.rightUnitObj` and `V.braidObj` are natural.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)
  {A : FinSemisimpleLinCat.{w, v, u} k}
  (m : V.monoidal.tensorObj A A ⟶ A) (e : V.monoidal.tensorUnit.unit ⟶ A)

/-- The product of morphisms `m (f ⊠ g)` is compatible with composition. -/
theorem mulHom_comp {x x' x'' y y' y'' : A} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y')
    (g' : y' ⟶ y'') :
    V.mulHom m (f ≫ f') (g ≫ g') = V.mulHom m f g ≫ V.mulHom m f' g' := by
  simp only [mulHom, ← Functor.map_comp]
  rfl

/-- The product of two identities is the identity. -/
theorem mulHom_id (x y : A) : V.mulHom m (𝟙 x) (𝟙 y) = 𝟙 _ := by
  simp only [mulHom]
  erw [Functor.map_id, Functor.map_id]

/-- The product with an identity on the left is compatible with composition. -/
@[reassoc]
theorem mulHom_id_comp (x : A) {y y' y'' : A} (g : y ⟶ y') (g' : y' ⟶ y'') :
    V.mulHom m (𝟙 x) (g ≫ g') = V.mulHom m (𝟙 x) g ≫ V.mulHom m (𝟙 x) g' := by
  rw [← mulHom_comp, Category.comp_id]

/-- The product with an identity on the right is compatible with composition. -/
@[reassoc]
theorem mulHom_comp_id {x x' x'' : A} (f : x ⟶ x') (f' : x' ⟶ x'') (y : A) :
    V.mulHom m (f ≫ f') (𝟙 y) = V.mulHom m f (𝟙 y) ≫ V.mulHom m f' (𝟙 y) := by
  rw [← mulHom_comp, Category.comp_id]

/-- The product `m (f ⊠ g)` of two isomorphisms. -/
@[simps]
def mulIso {x x' y y' : A} (f : x ≅ x') (g : y ≅ y') : V.mulObj m x y ≅ V.mulObj m x' y' where
  hom := V.mulHom m f.hom g.hom
  inv := V.mulHom m f.inv g.inv
  hom_inv_id := by rw [← mulHom_comp, f.hom_inv_id, g.hom_inv_id, mulHom_id]
  inv_hom_id := by rw [← mulHom_comp, f.inv_hom_id, g.inv_hom_id, mulHom_id]

/-- Two products of morphisms compose to the product of the composites, before a further
morphism. -/
theorem mulHom_comp' {x x' x'' y y' y'' : A} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y')
    (g' : y' ⟶ y'') {w : A} (k' : V.mulObj m x'' y'' ⟶ w) :
    V.mulHom m f g ≫ V.mulHom m f' g' ≫ k' = V.mulHom m (f ≫ f') (g ≫ g') ≫ k' := by
  rw [mulHom_comp, Category.assoc]

/-- A product with a composite in the second variable splits off its first factor. -/
theorem mulHom_split_right {x x' y y' y'' : A} (f : x ⟶ x') (g : y ⟶ y') (g' : y' ⟶ y'') :
    V.mulHom m f (g ≫ g') = V.mulHom m (𝟙 x) g ≫ V.mulHom m f g' := by
  rw [← mulHom_comp, Category.id_comp]

/-- A product with a composite in the first variable splits off its first factor. -/
theorem mulHom_split_left {x x' x'' y y' : A} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y') :
    V.mulHom m (f ≫ f') g = V.mulHom m f (𝟙 y) ≫ V.mulHom m f' g := by
  rw [← mulHom_comp, Category.id_comp]

/-- A product of two morphisms is the product with the first followed by the product with the
second. -/
theorem mulHom_eq_left_right {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
    V.mulHom m f g = V.mulHom m f (𝟙 y) ≫ V.mulHom m (𝟙 x') g := by
  rw [← mulHom_comp, Category.comp_id, Category.id_comp]

/-- A product of two morphisms is the product with the second followed by the product with the
first. -/
theorem mulHom_eq_right_left {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
    V.mulHom m f g = V.mulHom m (𝟙 x) g ≫ V.mulHom m f (𝟙 y') := by
  rw [← mulHom_comp, Category.comp_id, Category.id_comp]

/-- The braiding isomorphism is natural. -/
theorem braidObj_natural (c : m ≅ V.symmetric.braiding.bApp A A ≫ m) {x x' y y' : A}
    (f : x ⟶ x') (g : y ⟶ y') :
    V.mulHom m f g ≫ (V.braidObj m c x' y').hom =
      (V.braidObj m c x y).hom ≫ V.mulHom m g f := by
  have h1 := NatTrans.naturality c.hom (V.box.pureHom f g)
  have h2 := congrArg m.functor.map (V.braidPure_natural f g)
  simp only [Functor.map_comp] at h2
  simp only [braidObj, Iso.trans_hom, Functor.mapIso_hom, appIso, mulHom, Category.assoc]
  erw [reassoc_of% h1]
  erw [h2]

/-- The isomorphisms `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y` are natural in `x` and `y`. -/
theorem mapPure_inv_natural {C C' D D' : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ C')
    (G : D ⟶ D') {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y') :
    V.box.pureHom (F.functor.map f) (G.functor.map g) ≫ (V.box.mapPure F G x' y').inv =
      (V.box.mapPure F G x y).inv ≫
        (V.monoidal.tensorHom F G).functor.map (V.box.pureHom f g) :=
  (V.box.boxMap F G).inv.naturality (X := (x, y)) (Y := (x', y')) (f ×ₘ g)

/-- The left unit isomorphism is natural. -/
theorem leftUnitObj_natural (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
    {x x' : A} (f : x ⟶ x') :
    V.mulHom m (𝟙 (e.functor.obj V.unitObj)) f ≫ (V.leftUnitObj m e l x').hom =
      (V.leftUnitObj m e l x).hom ≫ f := by
  have h0 := congrArg m.functor.map (mapPure_inv_natural V e (𝟙 A) (𝟙 V.unitObj) f)
  have h1 := NatTrans.naturality l.hom (V.box.pureHom (𝟙 V.unitObj) f)
  have h2 := V.leftPure_natural f
  rw [Functor.map_id, Functor.map_comp, Functor.map_comp] at h0
  simp only [leftUnitObj, Iso.trans_hom, Functor.mapIso_hom, appIso, mulHom, Category.assoc,
    Iso.symm_hom]
  erw [reassoc_of% h0, reassoc_of% h1, h2]

/-- The right unit isomorphism is natural. -/
theorem rightUnitObj_natural
    (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A) {x x' : A}
    (f : x ⟶ x') :
    V.mulHom m f (𝟙 (e.functor.obj V.unitObj)) ≫ (V.rightUnitObj m e r x').hom =
      (V.rightUnitObj m e r x).hom ≫ f := by
  have h0 := congrArg m.functor.map (mapPure_inv_natural V (𝟙 A) e f (𝟙 V.unitObj))
  have h1 := NatTrans.naturality r.hom (V.box.pureHom f (𝟙 V.unitObj))
  have h2 := V.rightPure_natural f
  rw [Functor.map_id, Functor.map_comp, Functor.map_comp] at h0
  simp only [rightUnitObj, Iso.trans_hom, Functor.mapIso_hom, appIso, mulHom, Category.assoc,
    Iso.symm_hom]
  erw [reassoc_of% h0, reassoc_of% h1, h2]

/-- The associativity isomorphism is natural. -/
theorem assocObj_natural
    (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
    {x x' y y' z z' : A} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    V.mulHom m (V.mulHom m f g) h ≫ (V.assocObj m α x' y' z').hom =
      (V.assocObj m α x y z).hom ≫ V.mulHom m f (V.mulHom m g h) := by
  have h0 := congrArg m.functor.map (mapPure_inv_natural V m (𝟙 A) (V.box.pureHom f g) h)
  have h1 := NatTrans.naturality α.hom (V.box.pureHom (V.box.pureHom f g) h)
  have h2 : (V.monoidal.tensorHom (𝟙 A) m).functor.map
        ((V.monoidal.assocApp A A A).functor.map (V.box.pureHom (V.box.pureHom f g) h)) ≫
      (V.monoidal.tensorHom (𝟙 A) m).functor.map (V.assocPure x' y' z').hom ≫
        (V.box.mapPure (𝟙 A) m x' (V.box.pure y' z')).hom =
      (V.monoidal.tensorHom (𝟙 A) m).functor.map (V.assocPure x y z).hom ≫
        (V.box.mapPure (𝟙 A) m x (V.box.pure y z)).hom ≫
          V.box.pureHom f (m.functor.map (V.box.pureHom g h)) := by
    rw [← Functor.map_comp_assoc, V.assocPure_natural, Functor.map_comp_assoc,
      mapPure_natural]
    rfl
  have h2' := congrArg m.functor.map h2
  simp only [Functor.map_comp] at h0 h2'
  simp only [assocObj, Iso.trans_hom, Functor.mapIso_hom, appIso, mulHom, Category.assoc,
    Iso.symm_hom, Functor.map_comp]
  erw [reassoc_of% h0, reassoc_of% h1, h2']

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
