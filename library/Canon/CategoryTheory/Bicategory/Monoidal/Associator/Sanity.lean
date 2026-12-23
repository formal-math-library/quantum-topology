/-
Tests of the associators of a tensor product on a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Associator
import Canon.Lemmas.Bicategory.CatCartesian
import Canon.Lemmas.Bicategory.LocallyDiscreteCells
import Canon.Lemmas.Bicategory.OrdDeloopSkew
import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Tests of `Pseudofunctor.Associator`

* The link with `Bicategory.TensorAssociator`: a tensor product with an associator is a pair of
  a homomorphism and an associator for it (`tensorAssociatorEquiv`), and the components and
  naturality 2-cells of the two agree.
* The components: `a_{A,B,C}` is a 1-cell `(A ⊗ B) ⊗ C ⟶ A ⊗ (B ⊗ C)` and an equivalence of `M`
  (`appUnitIso`, `appCounitIso`), with naturality 2-cells `a_{f,g,h}`.
* Categories with their cartesian product: the reassociation functors (`catAssociator`).
* Monoidal categories: the associator of a monoidal category is one for the tensor product of
  its locally discrete bicategory (`discreteAssociator`), and every associator of that tensor
  product consists of isomorphisms of `C`, natural in the three objects.
* The free monoidal category: the components of an associator go from `(1 ⊗ 1) ⊗ 1` to
  `1 ⊗ (1 ⊗ 1)`, two different objects (`free_dom_cod`).
* A tensor product without associator: the sum `a + 2 * b` of natural numbers is associative
  only laxly; the comparison is a transformation and no equivalence (`isEmpty_associator_skew`).
-/

namespace CategoryTheory.Pseudofunctor.AssociatorSanity

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Link

variable {M : Type u} [Bicategory.{w, v} M]

/-- A tensor product with an associator, in the sense of `TensorAssociator`, is a homomorphism
`T : M × M ⥤ᵖ M` together with an associator for `T`. -/
def tensorAssociatorEquiv : TensorAssociator M ≃ Σ T : M × M ⥤ᵖ M, T.Associator where
  toFun S := ⟨S.tensor, ⟨S.associator⟩⟩
  invFun p := ⟨p.1, p.2.toEquivalence⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The associator of a tensor product with an associator is an associator for its tensor
product. -/
theorem tensorAssociatorEquiv_snd (S : TensorAssociator M) :
    (tensorAssociatorEquiv S).2.toEquivalence = S.associator := rfl

variable (T : M × M ⥤ᵖ M) (a : T.Associator)

/-- The component of an associator at `(A, B, C)` is a 1-cell from `(A ⊗ B) ⊗ C` to
`A ⊗ (B ⊗ C)`; it is the component `assocApp` of the tensor product with associator `(T, a)`. -/
theorem assocApp_mk (A B C : M) :
    (TensorAssociator.mk T a.toEquivalence).assocApp A B C =
      (a.hom.app ((A, B), C) : T.obj (T.obj (A, B), C) ⟶ T.obj (A, T.obj (B, C))) := rfl

/-- The naturality 2-cell of an associator at 1-cells `f`, `g`, `h` is an invertible 2-cell
`((f ⊗ g) ⊗ h) ≫ a ≅ a ≫ (f ⊗ (g ⊗ h))`; it is the 2-cell `assocNat` of `(T, a)`. -/
theorem assocNat_mk {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    (TensorAssociator.mk T a.toEquivalence).assocNat f g h =
      (a.hom.naturality ((f ×ₘ g) ×ₘ h) :
        T.map (T.map (f ×ₘ g) ×ₘ h) ≫ a.hom.app ((A', B'), C') ≅
          a.hom.app ((A, B), C) ≫ T.map (f ×ₘ T.map (g ×ₘ h))) := rfl

/-- The component at an object of an invertible modification. -/
def appIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ M} {η θ : F ⟶ G} (e : η ≅ θ) (X : B) :
    η.app X ≅ θ.app X where
  hom := e.hom.as.app X
  inv := e.inv.as.app X
  hom_inv_id := congrArg (fun m : η ⟶ η => m.as.app X) e.hom_inv_id
  inv_hom_id := congrArg (fun m : θ ⟶ θ => m.as.app X) e.inv_hom_id

/-- The components of an associator are equivalences of `M`: the component of `inv` is a right
inverse of `a_{A,B,C}` up to an invertible 2-cell. -/
def appUnitIso (A B C : M) :
    𝟙 (T.obj (T.obj (A, B), C)) ≅ a.hom.app ((A, B), C) ≫ a.inv.app ((A, B), C) :=
  appIso a.unit ((A, B), C)

/-- The components of an associator are equivalences of `M`: the component of `inv` is a left
inverse of `a_{A,B,C}` up to an invertible 2-cell. -/
def appCounitIso (A B C : M) :
    a.inv.app ((A, B), C) ≫ a.hom.app ((A, B), C) ≅ 𝟙 (T.obj (A, T.obj (B, C))) :=
  appIso a.counit ((A, B), C)

/-- The naturality 2-cells of an associator are natural in the three 1-cells: they intertwine
the 2-cells `(θ ⊗ φ) ⊗ ψ` and `θ ⊗ (φ ⊗ ψ)`. -/
theorem naturality_naturality {A B C A' B' C' : M} {f f' : A ⟶ A'} {g g' : B ⟶ B'}
    {h h' : C ⟶ C'} (θ : f ⟶ f') (φ : g ⟶ g') (ψ : h ⟶ h') :
    T.map₂ (T.map₂ (θ ×ₘ φ) ×ₘ ψ) ▷ a.hom.app ((A', B'), C') ≫
        (a.hom.naturality ((f' ×ₘ g') ×ₘ h')).hom =
      (a.hom.naturality ((f ×ₘ g) ×ₘ h)).hom ≫
        a.hom.app ((A, B), C) ◁ T.map₂ (θ ×ₘ T.map₂ (φ ×ₘ ψ)) :=
  a.hom.naturality_naturality (a := ((A, B), C)) (b := ((A', B'), C'))
    (f := (f ×ₘ g) ×ₘ h) (g := (f' ×ₘ g') ×ₘ h') ((θ ×ₘ φ) ×ₘ ψ)

end Link

section Cat

/-- The reassociation functors `(A × B) × C ⥤ A × (B × C)` form an associator for the cartesian
product of categories. -/
def catAssociator : (Cat.Cartesian.tensor.{u}).Associator :=
  ⟨Cat.Cartesian.tensorAssociator.associator⟩

/-- The component of the associator of the cartesian product of categories is the reassociation
functor `(A × B) × C ⥤ A × (B × C)`. -/
theorem catAssociator_hom_app (A B C : Cat.{u, u}) :
    catAssociator.hom.app ((A, B), C) = (prod.associator A B C).toCatHom := rfl

/-- The component of the inverse is the reassociation functor `A × (B × C) ⥤ (A × B) × C`. -/
theorem catAssociator_inv_app (A B C : Cat.{u, u}) :
    catAssociator.inv.app ((A, B), C) = (prod.inverseAssociator A B C).toCatHom := rfl

/-- The reassociation functor sends `((x, y), z)` to `(x, (y, z))`. -/
theorem catAssociator_hom_app_obj (A B C : Cat.{u, u}) (x : A) (y : B) (z : C) :
    (catAssociator.hom.app ((A, B), C)).toFunctor.obj ((x, y), z) = (x, (y, z)) := rfl

end Cat

section Discrete

open LocallyDiscrete MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The associator of a monoidal category `C` is an associator for the tensor product of the
locally discrete bicategory of `C`. -/
def discreteAssociator : (tensorPseudofunctor C).Associator :=
  ⟨equivOfNatIso (fun X => α_ X.1.1.as X.1.2.as X.2.as) (fun f => by
    exact associator_naturality f.1.1.as f.1.2.as f.2.as)⟩

/-- The component of `discreteAssociator C` is the associator of `C`. -/
theorem discreteAssociator_hom_app_as (X Y Z : LocallyDiscrete C) :
    ((discreteAssociator C).hom.app ((X, Y), Z)).as = (α_ X.as Y.as Z.as).hom := rfl

variable {C} (a : (tensorPseudofunctor C).Associator)

/-- Every associator for the tensor product of the locally discrete bicategory of `C` has
components that are natural in the three objects. -/
theorem discrete_naturality {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (a.hom.app ((⟨X'⟩, ⟨Y'⟩), ⟨Z'⟩)).as =
      (a.hom.app ((⟨X⟩, ⟨Y⟩), ⟨Z⟩)).as ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
  congrArg Discrete.as (eq_of_hom
    (a.hom.naturality (a := ((⟨X⟩, ⟨Y⟩), ⟨Z⟩)) (b := ((⟨X'⟩, ⟨Y'⟩), ⟨Z'⟩))
      ((⟨f⟩ ×ₘ ⟨g⟩) ×ₘ ⟨h⟩)).hom)

/-- Every associator for the tensor product of the locally discrete bicategory of `C` has
components that are isomorphisms of `C`. -/
theorem discrete_isIso (X Y Z : C) : IsIso (a.hom.app ((⟨X⟩, ⟨Y⟩), ⟨Z⟩)).as :=
  ⟨(a.inv.app ((⟨X⟩, ⟨Y⟩), ⟨Z⟩)).as,
    (congrArg Discrete.as (eq_of_hom (appUnitIso _ a ⟨X⟩ ⟨Y⟩ ⟨Z⟩).hom)).symm,
    congrArg Discrete.as (eq_of_hom (appCounitIso _ a ⟨X⟩ ⟨Y⟩ ⟨Z⟩).hom)⟩

end Discrete

section Free

open LocallyDiscrete MonoidalCategory FreeMonoidalCategory

/-- The source of a 1-cell. -/
def dom {B : Type*} [Bicategory B] {X Y : B} (_ : X ⟶ Y) : B := X

/-- The target of a 1-cell. -/
def cod {B : Type*} [Bicategory B] {X Y : B} (_ : X ⟶ Y) : B := Y

/-- In the free monoidal category on one generator the objects `(1 ⊗ 1) ⊗ 1` and `1 ⊗ (1 ⊗ 1)`
are different, and the component at `(1, 1, 1)` of every associator goes from the first to the
second. -/
theorem free_dom_cod (a : (tensorPseudofunctor (FreeMonoidalCategory Unit)).Associator) :
    dom (a.hom.app ((⟨unit⟩, ⟨unit⟩), ⟨unit⟩)) = ⟨(unit.tensor unit).tensor unit⟩ ∧
      cod (a.hom.app ((⟨unit⟩, ⟨unit⟩), ⟨unit⟩)) = ⟨unit.tensor (unit.tensor unit)⟩ ∧
        (unit.tensor unit).tensor unit ≠
          (unit.tensor (unit.tensor unit) : FreeMonoidalCategory Unit) :=
  ⟨rfl, rfl, fun h => by injection h with h₁ h₂; cases h₁⟩

/-- The free monoidal category on one generator has an associator although its tensor product
is not associative on objects. -/
theorem nonempty_associator_free :
    Nonempty (tensorPseudofunctor (FreeMonoidalCategory Unit)).Associator :=
  ⟨discreteAssociator _⟩

end Free

section Skew

open OrdDeloop

/-- The sum `a + 2 * b` of natural numbers, as a tensor product on `OrdDeloop SkewNat ℤ`, has no
associator: the object `0 ⊕ (0 ⊕ 1) = 4` has no 1-cell to `(0 ⊕ 0) ⊕ 1 = 2`, which the inverse of
an associator would provide. -/
theorem isEmpty_associator_skew : IsEmpty (OrdDeloop.tensor SkewNat ℤ).Associator :=
  ⟨fun a => not_skew_le ℤ (le_of_hom (a.inv.app ((⟨⟨0⟩⟩, ⟨⟨0⟩⟩), ⟨⟨1⟩⟩)))⟩

/-- That tensor product is associative laxly: there is a strong transformation from
`(a ⊕ b) ⊕ c` to `a ⊕ (b ⊕ c)`. So an associator is more than a pseudonatural transformation
between the two bracketings. -/
theorem nonempty_hom_skew :
    Nonempty (tensorLeftAssoc (OrdDeloop.tensor SkewNat ℤ) ⟶
      tensorRightAssoc (OrdDeloop.tensor SkewNat ℤ)) :=
  ⟨skewAssocTrans ℤ⟩

end Skew

end CategoryTheory.Pseudofunctor.AssociatorSanity
