/-
The structure 2-cells of the cartesian symmetric monoidal bicategory of categories have identity
components.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism
import Canon.Lemmas.Bicategory.CatCartesian
import Canon.Lemmas.Bicategory.CatShuffle

/-!
# Identity-like cells of the cartesian bicategory of categories

The class `Cat.Hom₂.IsEqToHom` records that the components of a natural transformation are
identities, up to equalities of objects.  Here the structure cells of the cartesian symmetric
monoidal bicategory `CatCartesian.symMonBicat`, and the pastings made from such cells, are seen to
be of this kind.  Two parallel cells of this kind are equal, so a coherence law between them holds
by instance resolution.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.CatHomomorphism

open CatCartesian

variable {X X' X'' Y Y' Y'' Z Z' : Cat.{v, u}}

/-! ### The structure cells -/

/-- The tensorator of the product of categories has identity components. -/
instance (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (tensorator tensorAssociator.tensor f f' g g').hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The comparison of a product of two identity functors with the identity functor has identity
components. -/
instance (X Y : Cat.{v, u}) : (tensorAssociator.tensorIdIso X Y).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The product of two invertible 2-cells with identity components has identity components. -/
instance {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f') (e₂ : g ≅ g') [e₁.hom.IsEqToHom]
    [e₂.hom.IsEqToHom] : (tensorAssociator.tensorHomIso e₁ e₂).hom.IsEqToHom :=
  Cat.Hom₂.IsEqToHom.prod e₁.hom e₂.hom

/-- The naturality cells of the associator have identity components. -/
instance (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (tensorAssociator.assocNat f g h).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The unit of the associator has identity components. -/
instance (X Y Z : Cat.{v, u}) : (tensorAssociator.assocUnitIso X Y Z).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The counit of the associator has identity components. -/
instance (X Y Z : Cat.{v, u}) : (tensorAssociator.assocCounitIso X Y Z).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The pentagonator has identity components. -/
instance (X Y Z W : Cat.{v, u}) : (CatCartesian.pentagonator.app X Y Z W).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The naturality cells of the left unitor have identity components. -/
instance (f : X ⟶ X') : (tensorUnit.lNat f).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The naturality cells of the right unitor have identity components. -/
instance (f : X ⟶ X') : (tensorUnit.rNat f).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The counit of the right unitor has identity components. -/
instance (X : Cat.{v, u}) : (tensorUnit.rCounitIso X).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The middle 2-unitor has identity components. -/
instance (X Y : Cat.{v, u}) : (CatCartesian.twoUnitors.middleApp X Y).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The middle 2-unitor closed up to an automorphism has identity components. -/
instance (X Y : Cat.{v, u}) : (CatCartesian.twoUnitors.μFig X Y).hom.IsEqToHom := by
  unfold TwoUnitors.μFig
  infer_instance

/-- The naturality cells of the braiding have identity components. -/
instance (f : X ⟶ X') (g : Y ⟶ Y') : (braiding.bNat f g).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The hexagonator `R` has identity components. -/
instance (X Y Z : Cat.{v, u}) : (hexagonators.hexR X Y Z).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The hexagonator `S` has identity components. -/
instance (X Y Z : Cat.{v, u}) : (hexagonators.hexS X Y Z).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The counit of the braiding has identity components. -/
instance (X Y : Cat.{v, u}) : (braiding.bCounitIso X Y).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The syllepsis has identity components. -/
instance (X Y : Cat.{v, u}) : (syllepsis.app X Y).hom.IsEqToHom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- The full twist of the syllepsis has identity components. -/
instance (X Y : Cat.{v, u}) : (syllepsis.fullTwistIso X Y).hom.IsEqToHom := by
  unfold Syllepsis.fullTwistIso
  infer_instance

/-! ### Pastings -/

section Pasting

variable {a b c d a' b' c' d' e f g e' f' : Cat.{v, u}}

/-- The pasting of two squares with identity components has identity components. -/
instance {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c}
    {x₂' : b' ⟶ c'} (n₁ : p ≫ x₁' ≅ x₁ ≫ q) (n₂ : q ≫ x₂' ≅ x₂ ≫ r) [n₁.hom.IsEqToHom]
    [n₂.hom.IsEqToHom] : (pasteNat n₁ n₂).hom.IsEqToHom := by
  unfold pasteNat
  infer_instance

/-- The identity square of a functor has identity components. -/
instance (f : a ⟶ b) : (idNat f).hom.IsEqToHom := by
  unfold idNat
  infer_instance

/-- The product of two squares with identity components has identity components. -/
instance {p : a ⟶ a'} {p' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} {q : c ⟶ c'} {q' : d ⟶ d'}
    {y : c ⟶ d} {y' : c' ⟶ d'} (σ : p ≫ x' ≅ x ≫ p') (τ : q ≫ y' ≅ y ≫ q') [σ.hom.IsEqToHom]
    [τ.hom.IsEqToHom] : (tensorAssociator.tensorNat σ τ).hom.IsEqToHom := by
  unfold TensorAssociator.tensorNat
  infer_instance

/-- The product of two 2-cells with identity components from composites of three 1-cells to
composites of two has identity components. -/
instance {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e}
    {z₂ : e ⟶ f} {z₃ : f ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ g} (e₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂)
    (e₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) [e₁.hom.IsEqToHom] [e₂.hom.IsEqToHom] :
    (tensorAssociator.tensorIso3 e₁ e₂).hom.IsEqToHom := by
  unfold TensorAssociator.tensorIso3
  infer_instance

/-- The product of two 2-cells with identity components between composites of three 1-cells has
identity components. -/
instance {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    {z₁ : a' ⟶ e} {z₂ : e ⟶ f} {z₃ : f ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ f'} {w₃ : f' ⟶ g}
    (e₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (e₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂ ≫ w₃)
    [e₁.hom.IsEqToHom] [e₂.hom.IsEqToHom] :
    (tensorAssociator.tensorIso33 e₁ e₂).hom.IsEqToHom := by
  unfold TensorAssociator.tensorIso33
  infer_instance

/-- The product of two 2-cells with identity components from 1-cells to composites of three
1-cells has identity components. -/
instance {x : a ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} {z : a' ⟶ g} {w₁ : a' ⟶ e'}
    {w₂ : e' ⟶ f'} {w₃ : f' ⟶ g} (e₁ : x ≅ y₁ ≫ y₂ ≫ y₃) (e₂ : z ≅ w₁ ≫ w₂ ≫ w₃)
    [e₁.hom.IsEqToHom] [e₂.hom.IsEqToHom] :
    (tensorAssociator.tensorIso13 e₁ e₂).hom.IsEqToHom := by
  unfold TensorAssociator.tensorIso13
  infer_instance

end Pasting

end ComplementaryLemmas.CatHomomorphism
