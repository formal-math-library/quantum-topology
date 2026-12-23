import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Cells of locally discrete bicategories

For a category `C`, the bicategory `LocallyDiscrete C` has the objects and morphisms of `C` and
only identity 2-cells, so that 2-cells, strong transformations, modifications and adjoint
equivalences into it are given by equations and natural families of `C`.

* `CategoryTheory.LocallyDiscrete.isoOfEq`, `transOfNat`, `modIsoOfEq`, `equivOfNatIso`,
  `equivOfIso`: the cells of `LocallyDiscrete C` and of the homomorphisms into it.
* `CategoryTheory.LocallyDiscrete.tensorPseudofunctor C`: for a monoidal category `C`, the
  tensor product of `C` as a homomorphism `LocallyDiscrete C × LocallyDiscrete C ⥤ᵖ
  LocallyDiscrete C`.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory MonoidalCategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.LocallyDiscrete

section Cells

variable {C : Type u} [Category.{v} C]

/-- The invertible 2-cell of `LocallyDiscrete C` between two 1-cells with equal underlying
morphisms. -/
def isoOfEq {a b : LocallyDiscrete C} {f g : a ⟶ b} (h : f.as = g.as) : f ≅ g :=
  eqToIso (Discrete.ext h)

variable {B : Type u₁} [Bicategory.{v₂, v₁} B] {F G : B ⥤ᵖ LocallyDiscrete C}

/-- A strong transformation between pseudofunctors into `LocallyDiscrete C`: components in `C`
whose naturality squares commute. -/
def transOfNat (app : ∀ a : B, (F.obj a).as ⟶ (G.obj a).as)
    (h : ∀ {a b : B} (f : a ⟶ b), (F.map f).as ≫ app b = app a ≫ (G.map f).as) : F ⟶ G where
  app a := ⟨app a⟩
  naturality f := isoOfEq (h f)
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- The components of `transOfNat app h` are the morphisms `app a`. -/
@[simp]
theorem transOfNat_app_as (app : ∀ a : B, (F.obj a).as ⟶ (G.obj a).as)
    (h : ∀ {a b : B} (f : a ⟶ b), (F.map f).as ≫ app b = app a ≫ (G.map f).as) (a : B) :
    ((transOfNat app h).app a).as = app a := rfl

/-- The invertible modification between two strong transformations into `LocallyDiscrete C`
with equal components. -/
def modIsoOfEq {η θ : F ⟶ G} (h : ∀ a : B, (η.app a).as = (θ.app a).as) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun a => isoOfEq (h a)) (fun _ => Subsingleton.elim _ _)

/-- An adjoint equivalence between pseudofunctors into `LocallyDiscrete C`: a family of
isomorphisms of `C` whose naturality squares commute. -/
def equivOfNatIso (e : ∀ a : B, (F.obj a).as ≅ (G.obj a).as)
    (h : ∀ {a b : B} (f : a ⟶ b), (F.map f).as ≫ (e b).hom = (e a).hom ≫ (G.map f).as) :
    F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := transOfNat (fun a => (e a).hom) h)
    (g := transOfNat (fun a => (e a).inv) (fun {a b} f => by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← h f, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]))
    (modIsoOfEq fun a => (e a).hom_inv_id.symm) (modIsoOfEq fun a => (e a).inv_hom_id)

/-- The adjoint equivalence of `LocallyDiscrete C` between two objects which are isomorphic in
`C`. -/
def equivOfIso {a b : LocallyDiscrete C} (e : a.as ≅ b.as) : a ≌ b :=
  Equivalence.mkOfAdjointifyCounit (f := ⟨e.hom⟩) (g := ⟨e.inv⟩)
    (isoOfEq e.hom_inv_id.symm) (isoOfEq e.inv_hom_id)

/-- The 1-cell of `equivOfIso e` is the morphism `e.hom`. -/
@[simp]
theorem equivOfIso_hom_as {a b : LocallyDiscrete C} (e : a.as ≅ b.as) :
    (equivOfIso e).hom.as = e.hom := rfl

end Cells

section Monoidal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The tensor homomorphism of `LocallyDiscrete C`: the tensor product of `C` on objects and
on morphisms. -/
def tensorPseudofunctor : LocallyDiscrete C × LocallyDiscrete C ⥤ᵖ LocallyDiscrete C where
  obj X := ⟨X.1.as ⊗ X.2.as⟩
  map f := ⟨f.1.as ⊗ₘ f.2.as⟩
  map₂ η := eqToHom (Discrete.ext (by rw [eq_of_hom η.1, eq_of_hom η.2]))
  map₂_id := by intros; exact Subsingleton.elim _ _
  map₂_comp := by intros; exact Subsingleton.elim _ _
  mapId X := isoOfEq (by simp)
  mapComp f g := isoOfEq (by simp)
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

end Monoidal

end CategoryTheory.LocallyDiscrete
