/-
The forgetful functor of a Drinfeld centre is full on the centralizer of the image of a functor
whose underlying objects generate the category under retracts.
-/
import Canon.Lemmas.TensorCat.CentralizerCharge

/-!
# The centralizer of a dominant central functor

Let `α : A ⥤ DrinfeldCenter F` be a functor to the Drinfeld centre of a monoidal category `F`
such that every object of `F` is a retract of the underlying object of some `α X`, and let
`K'` be the centralizer of the essential image of `α`.  The half-braiding of an object of `K'`
at the underlying object of `α X` is the inverse of the half-braiding of `α X` at it
(`TensorCat.DrinfeldCenter.centralizer_essImage_iff`), so it is determined by the underlying
object, and, half-braidings being natural, so is its half-braiding at every retract.  Hence:

* `TensorCat.DrinfeldCenter.whiskerRight_comp_halfBraiding_of_centralizer_essImage`: every
  morphism of `F` between the underlying objects of two objects of `K'` commutes with their
  half-braidings;
* `TensorCat.DrinfeldCenter.exists_map_eq_of_centralizer_essImage`,
  `TensorCat.DrinfeldCenter.exists_iso_of_centralizer_essImage`: it is the underlying morphism
  of a morphism of the centre, an isomorphism if it is one: the forgetful functor from `K'` to
  `F` is full.

This is the form, without modules, of the statement that the local modules of a commutative
algebra are a full subcategory of its modules.
-/

universe v v₁ u u₁

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

variable {F : Type u} [Category.{v} F] [MonoidalCategory F] {A : Type u₁} [Category.{v₁} A]
  (α : A ⥤ DrinfeldCenter F)

/-- Let every object of `F` be a retract of the underlying object of some `α X`.  A morphism of
`F` between the underlying objects of two objects of the Drinfeld centre that centralize the
image of `α` commutes with their half-braidings. -/
theorem whiskerRight_comp_halfBraiding_of_centralizer_essImage
    (hdom : ∀ U : F, ∃ X : A, Nonempty (Retract U ((forget F).obj (α.obj X))))
    {Y Y' : DrinfeldCenter F} (hY : centralizer α.essImage Y) (hY' : centralizer α.essImage Y')
    (g : (forget F).obj Y ⟶ (forget F).obj Y') (U : F) :
    g ▷ U ≫ (halfBraiding Y' U).hom = (halfBraiding Y U).hom ≫ U ◁ g := by
  obtain ⟨X, ⟨r⟩⟩ := hdom U
  -- at the underlying object of `α X`
  have h₀ : g ▷ (forget F).obj (α.obj X) ≫ (halfBraiding Y' ((forget F).obj (α.obj X))).hom =
      (halfBraiding Y ((forget F).obj (α.obj X))).hom ≫ (forget F).obj (α.obj X) ◁ g := by
    rw [(centralizer_essImage_iff α Y).1 hY X, (centralizer_essImage_iff α Y').1 hY' X,
      Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (halfBraiding_naturality (α.obj X) g).symm
  -- at a retract
  calc g ▷ U ≫ (halfBraiding Y' U).hom
      = g ▷ U ≫ (forget F).obj Y' ◁ r.i ≫ (forget F).obj Y' ◁ r.r ≫ (halfBraiding Y' U).hom := by
        rw [← whiskerLeft_comp_assoc, r.retract, whiskerLeft_id, Category.id_comp]
    _ = (forget F).obj Y ◁ r.i ≫ (g ▷ (forget F).obj (α.obj X) ≫
          (halfBraiding Y' ((forget F).obj (α.obj X))).hom) ≫ r.r ▷ (forget F).obj Y' := by
        rw [halfBraiding_naturality Y' r.r, ← whisker_exchange_assoc, Category.assoc]
    _ = (forget F).obj Y ◁ r.i ≫ (halfBraiding Y ((forget F).obj (α.obj X))).hom ≫
          r.r ▷ (forget F).obj Y ≫ U ◁ g := by
        rw [h₀, Category.assoc, whisker_exchange]
    _ = (halfBraiding Y U).hom ≫ U ◁ g := by
        rw [← halfBraiding_naturality_assoc Y r.r, ← whiskerLeft_comp_assoc, r.retract,
          whiskerLeft_id, Category.id_comp]

/-- Let every object of `F` be a retract of the underlying object of some `α X`.  A morphism of
`F` between the underlying objects of two objects of the Drinfeld centre that centralize the
image of `α` is the underlying morphism of a morphism of the centre. -/
theorem exists_map_eq_of_centralizer_essImage
    (hdom : ∀ U : F, ∃ X : A, Nonempty (Retract U ((forget F).obj (α.obj X))))
    {Y Y' : DrinfeldCenter F} (hY : centralizer α.essImage Y) (hY' : centralizer α.essImage Y')
    (g : (forget F).obj Y ⟶ (forget F).obj Y') : ∃ φ : Y ⟶ Y', (forget F).map φ = g :=
  ⟨homMk g (whiskerRight_comp_halfBraiding_of_centralizer_essImage α hdom hY hY' g), rfl⟩

/-- Let every object of `F` be a retract of the underlying object of some `α X`.  An
isomorphism of `F` between the underlying objects of two objects of the Drinfeld centre that
centralize the image of `α` is the underlying morphism of an isomorphism of the centre. -/
theorem exists_iso_of_centralizer_essImage
    (hdom : ∀ U : F, ∃ X : A, Nonempty (Retract U ((forget F).obj (α.obj X))))
    {Y Y' : DrinfeldCenter F} (hY : centralizer α.essImage Y) (hY' : centralizer α.essImage Y')
    (i : (forget F).obj Y ≅ (forget F).obj Y') : ∃ φ : Y ≅ Y', (forget F).map φ.hom = i.hom := by
  obtain ⟨a, ha⟩ := exists_map_eq_of_centralizer_essImage α hdom hY hY' i.hom
  obtain ⟨b, hb⟩ := exists_map_eq_of_centralizer_essImage α hdom hY' hY i.inv
  refine ⟨⟨a, b, hom_ext ?_, hom_ext ?_⟩, ha⟩
  · rw [Functor.map_comp, ha, hb, i.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp, ha, hb, i.inv_hom_id, CategoryTheory.Functor.map_id]

end DrinfeldCenter

end TensorCat
