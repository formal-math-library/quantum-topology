/-
The associator of the regular bimodule category.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.TensorCat.BimoduleAssociator

/-!
# The triple composite of a regular bimodule category

* `BraidedDualizability.isAssociator_regular`: for the presentations of a regular bimodule
  category as its own composite by the tensor product, the identity functor matches the two
  bracketings of the triple composite through the associator.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

/-- The identity functor of a regular bimodule category matches the two bracketings of its
triple composite with itself, presented by the tensor product, through the associator. -/
theorem isAssociator_regular (C : TensCat k) :
    TensorCat.IsAssociator (BimodCatB.Composite.ofLeftAction (BimodCatB.regular C)).functor
      (BimodCatB.Composite.ofLeftAction (BimodCatB.regular C)).functor
      (BimodCatB.Composite.ofLeftAction (BimodCatB.regular C)).functor
      (BimodCatB.Composite.ofLeftAction (BimodCatB.regular C)).functor
      (𝟙 (BimodCatB.regular C) :
        BimodCatB.regular C ⟶ BimodCatB.regular C).toBimoduleFunctor := by
  let c := BimodCatB.Composite.ofLeftAction (BimodCatB.regular C)
  refine ⟨c.bimoduleStructure.2, c.bimoduleStructure.2, c.bimoduleStructure.2,
    c.bimoduleStructure.2, fun x y z => α_ (x : C.carrier) y z, ?_, ?_, ?_, ?_, ?_⟩
  · intro (x : C.carrier) (x' : C.carrier) (y : C.carrier) (y' : C.carrier) (z : C.carrier)
      (z' : C.carrier) f g h
    change ((f ▷ y ≫ x' ◁ g) ▷ z ≫ (x' ⊗ y') ◁ h) ≫ (α_ x' y' z').hom =
      (α_ x y z).hom ≫ f ▷ (y ⊗ z) ≫ x' ◁ (g ▷ z ≫ y' ◁ h)
    simp
  · intro (x : C.carrier) (b : C.carrier) (y : C.carrier) (z : C.carrier)
    change (α_ x b y).hom ▷ z ≫ (α_ x (b ⊗ y) z).hom ≫ x ◁ (α_ b y z).hom =
      (α_ (x ⊗ b) y z).hom ≫ (α_ x b (y ⊗ z)).hom
    exact MonoidalCategory.pentagon _ _ _ _
  · intro (x : C.carrier) (y : C.carrier) (c' : C.carrier) (z : C.carrier)
    change ((α_ x y c').inv ▷ z ≫ (α_ (x ⊗ y) c' z).hom) ≫ (α_ x y (c' ⊗ z)).hom =
      (α_ x (y ⊗ c') z).hom ≫ x ◁ (α_ y c' z).hom
    simp
  · intro (a : C.carrier) (x : C.carrier) (y : C.carrier) (z : C.carrier)
    change ((α_ a x y).hom ▷ z ≫ (α_ a (x ⊗ y) z).hom) ≫ 𝟙 _ ≫ a ◁ (α_ x y z).hom =
      (α_ (a ⊗ x) y z).hom ≫ (α_ a x (y ⊗ z)).hom
    simp
  · intro (x : C.carrier) (y : C.carrier) (z : C.carrier) (d : C.carrier)
    change (α_ (x ⊗ y) z d).inv ≫ 𝟙 _ ≫ (α_ x y z).hom ▷ d =
      (α_ x y (z ⊗ d)).hom ≫ x ◁ (α_ y z d).inv ≫ (α_ x (y ⊗ z) d).inv
    simp

end BraidedDualizability
