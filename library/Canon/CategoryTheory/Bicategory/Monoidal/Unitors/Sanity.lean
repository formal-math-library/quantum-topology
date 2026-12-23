/-
Tests of the unitors of a tensor product with a unit object on a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Unitors
import Canon.Lemmas.Bicategory.CatCartesian
import Canon.Lemmas.Bicategory.LocallyDiscreteCells
import Canon.Lemmas.Bicategory.OrdDeloop
import Canon.Lemmas.Bicategory.OrdDeloopSkew

/-!
# Tests of `Pseudofunctor.Unitors`

* The link with `CategoryTheory.TensorUnit`: a unit with unitors for a tensor product with an
  associator is an object `I` with unitors for the tensor product (`tensorUnitEquiv`), and the
  components and naturality 2-cells of the two agree.
* The components: `l_A : I ⊗ A ⟶ A` and `r_A : A ⊗ I ⟶ A` are equivalences of `M`, with
  naturality 2-cells `l_f : (𝟙 I ⊗ f) ≫ l ≅ l ≫ f` and `r_f : (f ⊗ 𝟙 I) ≫ r ≅ r ≫ f`.
* Categories with their cartesian product and the one-object discrete category: the projections
  `I × A ⥤ A` and `A × I ⥤ A`.
* Monoidal categories: the unitors of a monoidal category `C` are unitors for the tensor product
  and the unit of its locally discrete bicategory, and all unitors there consist of natural
  isomorphisms of `C`.
* The natural numbers with their sum and order, `OrdDeloop ℕ ℤ`: `0` has unitors and no other
  object has.
* The sum `a + 2 * b`: `0` is a right unit and not a left unit. The sum `a / 2 + b`: `0` is a
  left unit and a right unit only laxly. Neither has unitors.
-/

namespace CategoryTheory.Pseudofunctor.UnitorsSanity

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Link

variable {M : Type u} [Bicategory.{w, v} M]

/-- A unit with unitors, in the sense of `TensorUnit`, for a tensor product with an associator
is an object `I` together with unitors for the tensor product and `I`. -/
def tensorUnitEquiv (S : TensorAssociator M) : TensorUnit S ≃ Σ I : M, S.tensor.Unitors I where
  toFun U := ⟨U.unit, ⟨U.leftUnitor, U.rightUnitor⟩⟩
  invFun p := ⟨p.1, p.2.left, p.2.right⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {T : M × M ⥤ᵖ M} {I : M} (u : T.Unitors I)

/-- The component of the left unitor at `A` is a 1-cell from `I ⊗ A` to `A`; it is the
component `lApp` of the unit `(I, l, r)`. -/
theorem lApp_mk (S : TensorAssociator M) {I : M} (u : S.tensor.Unitors I) (A : M) :
    (TensorUnit.mk I u.left u.right : TensorUnit S).lApp A =
      (u.left.hom.app A : S.tensor.obj (I, A) ⟶ A) := rfl

/-- The component of the right unitor at `A` is a 1-cell from `A ⊗ I` to `A`; it is the
component `rApp` of the unit `(I, l, r)`. -/
theorem rApp_mk (S : TensorAssociator M) {I : M} (u : S.tensor.Unitors I) (A : M) :
    (TensorUnit.mk I u.left u.right : TensorUnit S).rApp A =
      (u.right.hom.app A : S.tensor.obj (A, I) ⟶ A) := rfl

/-- The naturality 2-cell of the left unitor at a 1-cell `f : A ⟶ A'` is an invertible 2-cell
`(𝟙 I ⊗ f) ≫ l_{A'} ≅ l_A ≫ f`; it is the 2-cell `lNat` of the unit `(I, l, r)`. -/
theorem lNat_mk (S : TensorAssociator M) {I : M} (u : S.tensor.Unitors I) {A A' : M}
    (f : A ⟶ A') :
    (TensorUnit.mk I u.left u.right : TensorUnit S).lNat f =
      (u.left.hom.naturality f :
        S.tensor.map (𝟙 I ×ₘ f) ≫ u.left.hom.app A' ≅ u.left.hom.app A ≫ f) := rfl

/-- The naturality 2-cell of the right unitor at a 1-cell `f : A ⟶ A'` is an invertible 2-cell
`(f ⊗ 𝟙 I) ≫ r_{A'} ≅ r_A ≫ f`; it is the 2-cell `rNat` of the unit `(I, l, r)`. -/
theorem rNat_mk (S : TensorAssociator M) {I : M} (u : S.tensor.Unitors I) {A A' : M}
    (f : A ⟶ A') :
    (TensorUnit.mk I u.left u.right : TensorUnit S).rNat f =
      (u.right.hom.naturality f :
        S.tensor.map (f ×ₘ 𝟙 I) ≫ u.right.hom.app A' ≅ u.right.hom.app A ≫ f) := rfl

/-- The component at an object of an invertible modification. -/
def appIso {F G : M ⥤ᵖ M} {η θ : F ⟶ G} (e : η ≅ θ) (X : M) : η.app X ≅ θ.app X where
  hom := e.hom.as.app X
  inv := e.inv.as.app X
  hom_inv_id := congrArg (fun m : η ⟶ η => m.as.app X) e.hom_inv_id
  inv_hom_id := congrArg (fun m : θ ⟶ θ => m.as.app X) e.inv_hom_id

/-- The components of the left unitor are equivalences of `M`: `l_A` followed by the component
of the inverse is isomorphic to the identity of `I ⊗ A`. -/
def leftUnitIso (A : M) : 𝟙 (T.obj (I, A)) ≅ u.left.hom.app A ≫ u.left.inv.app A :=
  appIso u.left.unit A

/-- The components of the left unitor are equivalences of `M`: the component of the inverse
followed by `l_A` is isomorphic to the identity of `A`. -/
def leftCounitIso (A : M) : u.left.inv.app A ≫ u.left.hom.app A ≅ 𝟙 A :=
  appIso u.left.counit A

/-- The components of the right unitor are equivalences of `M`: `r_A` followed by the component
of the inverse is isomorphic to the identity of `A ⊗ I`. -/
def rightUnitIso (A : M) : 𝟙 (T.obj (A, I)) ≅ u.right.hom.app A ≫ u.right.inv.app A :=
  appIso u.right.unit A

/-- The components of the right unitor are equivalences of `M`: the component of the inverse
followed by `r_A` is isomorphic to the identity of `A`. -/
def rightCounitIso (A : M) : u.right.inv.app A ≫ u.right.hom.app A ≅ 𝟙 A :=
  appIso u.right.counit A

end Link

section Cat

/-- The unitors of the cartesian product of categories, for the discrete category with one
object as unit. -/
def catUnitors : (Cat.Cartesian.tensor.{u}).Unitors Cat.Cartesian.tensorUnit.unit :=
  ⟨Cat.Cartesian.tensorUnit.leftUnitor, Cat.Cartesian.tensorUnit.rightUnitor⟩

/-- The component of the left unitor of the cartesian product of categories is the projection
`I × A ⥤ A`. -/
theorem catUnitors_left_hom_app (A : Cat.{u, u}) :
    catUnitors.left.hom.app A = Cat.Cartesian.leftUnitorApp A := rfl

/-- The component of the right unitor of the cartesian product of categories is the projection
`A × I ⥤ A`. -/
theorem catUnitors_right_hom_app (A : Cat.{u, u}) :
    catUnitors.right.hom.app A = Cat.Cartesian.rightUnitorApp A := rfl

end Cat

section Discrete

open LocallyDiscrete MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The unitors of a monoidal category `C` are unitors for the tensor product and the unit of
the locally discrete bicategory of `C`. -/
def discreteUnitors : (tensorPseudofunctor C).Unitors ⟨𝟙_ C⟩ where
  left := equivOfNatIso (fun X => λ_ X.as) (fun {a b} f => by
    show (𝟙 (𝟙_ C) ⊗ₘ f.as) ≫ (λ_ b.as).hom = (λ_ a.as).hom ≫ f.as
    rw [id_tensorHom, MonoidalCategory.leftUnitor_naturality])
  right := equivOfNatIso (fun X => ρ_ X.as) (fun {a b} f => by
    show (f.as ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ b.as).hom = (ρ_ a.as).hom ≫ f.as
    rw [tensorHom_id, MonoidalCategory.rightUnitor_naturality])

/-- The component of the left unitor of `discreteUnitors C` is the left unitor of `C`. -/
theorem discreteUnitors_left_hom_app_as (X : LocallyDiscrete C) :
    ((discreteUnitors C).left.hom.app X).as = (λ_ X.as).hom := rfl

/-- The component of the right unitor of `discreteUnitors C` is the right unitor of `C`. -/
theorem discreteUnitors_right_hom_app_as (X : LocallyDiscrete C) :
    ((discreteUnitors C).right.hom.app X).as = (ρ_ X.as).hom := rfl

variable {C} {I : C} (u : (tensorPseudofunctor C).Unitors ⟨I⟩)

/-- The components of a left unitor for the tensor product of `C` and an object `I` are natural
in the object. -/
theorem discrete_left_naturality {X Y : C} (f : X ⟶ Y) :
    (𝟙 I ⊗ₘ f) ≫ (u.left.hom.app ⟨Y⟩).as = (u.left.hom.app ⟨X⟩).as ≫ f :=
  congrArg Discrete.as (eq_of_hom
    (u.left.hom.naturality (a := (⟨X⟩ : LocallyDiscrete C)) (b := ⟨Y⟩) ⟨f⟩).hom)

/-- The components of a right unitor for the tensor product of `C` and an object `I` are
natural in the object. -/
theorem discrete_right_naturality {X Y : C} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 I) ≫ (u.right.hom.app ⟨Y⟩).as = (u.right.hom.app ⟨X⟩).as ≫ f :=
  congrArg Discrete.as (eq_of_hom
    (u.right.hom.naturality (a := (⟨X⟩ : LocallyDiscrete C)) (b := ⟨Y⟩) ⟨f⟩).hom)

/-- The components of a left unitor for the tensor product of `C` and an object `I` are
isomorphisms `I ⊗ X ≅ X` of `C`. -/
theorem discrete_left_isIso (X : C) : IsIso (u.left.hom.app ⟨X⟩).as :=
  ⟨(u.left.inv.app ⟨X⟩).as,
    (congrArg Discrete.as (eq_of_hom (leftUnitIso u ⟨X⟩).hom)).symm,
    congrArg Discrete.as (eq_of_hom (leftCounitIso u ⟨X⟩).hom)⟩

/-- The components of a right unitor for the tensor product of `C` and an object `I` are
isomorphisms `X ⊗ I ≅ X` of `C`. -/
theorem discrete_right_isIso (X : C) : IsIso (u.right.hom.app ⟨X⟩).as :=
  ⟨(u.right.inv.app ⟨X⟩).as,
    (congrArg Discrete.as (eq_of_hom (rightUnitIso u ⟨X⟩).hom)).symm,
    congrArg Discrete.as (eq_of_hom (rightCounitIso u ⟨X⟩).hom)⟩

end Discrete

section Ordered

open OrdDeloop

/-- The object `0` of `OrdDeloop ℕ ℤ` has unitors for the sum: their components are the 1-cells
of the equations `0 + a = a` and `a + 0 = a`. -/
def natUnitors : (OrdDeloop.tensor ℕ ℤ).Unitors ⟨0⟩ :=
  ⟨(OrdDeloop.tensorUnit ℕ ℤ).leftUnitor, (OrdDeloop.tensorUnit ℕ ℤ).rightUnitor⟩

/-- Only the object `0` of `OrdDeloop ℕ ℤ` has unitors for the sum: the component of a left
unitor at `0` is a 1-cell from `i + 0` to `0`. -/
theorem eq_zero_of_unitors {i : ℕ} (u : (OrdDeloop.tensor ℕ ℤ).Unitors ⟨i⟩) : i = 0 :=
  Nat.le_zero.mp (le_of_hom (u.left.hom.app ⟨0⟩))

/-- The object `1` of `OrdDeloop ℕ ℤ` has no unitors for the sum. -/
theorem isEmpty_unitors_one : IsEmpty ((OrdDeloop.tensor ℕ ℤ).Unitors ⟨1⟩) :=
  ⟨fun u => absurd (eq_zero_of_unitors u) (by decide)⟩

/-- For the sum `a + 2 * b` the object `0` has no unitors: it is a right unit and not a left
unit, since `0 ⊕ 1 = 2` has no 1-cell to `1`. -/
theorem isEmpty_unitors_skew : IsEmpty ((OrdDeloop.tensor SkewNat ℤ).Unitors ⟨⟨0⟩⟩) :=
  ⟨fun u => not_skew_unit_le ℤ (le_of_hom (u.left.hom.app ⟨⟨1⟩⟩))⟩

/-- For the sum `a / 2 + b` the object `0` has no unitors: it is a left unit and a right unit
only laxly, since `1` has no 1-cell to `1 ⊕ 0 = 0`, which the inverse of a right unitor would
provide. -/
theorem isEmpty_unitors_half : IsEmpty ((OrdDeloop.tensor HalfNat ℤ).Unitors ⟨⟨0⟩⟩) :=
  ⟨fun u => not_half_unit_le ℤ (le_of_hom (u.right.inv.app ⟨⟨1⟩⟩))⟩

end Ordered

end CategoryTheory.Pseudofunctor.UnitorsSanity
