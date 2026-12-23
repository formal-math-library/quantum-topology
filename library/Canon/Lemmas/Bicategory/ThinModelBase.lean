/-
The thin monoidal bicategory of an ordered commutative monoid: objects the elements, one 1-cell
`a ⟶ b` exactly when `a ≤ b`, addition as tensor product.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Algebra.Order.Monoid.Defs

/-!
# The thin monoidal bicategory of an ordered commutative monoid

For an ordered additive commutative monoid `P`, `ThinModel.monoidal P` is the locally discrete
bicategory of the order of `P` with addition as tensor product. A 1-cell is an inequality, so
only the identities are equivalences (`ThinModel.eq_of_equivalence`).

This file does not depend on the definition of monoidal homomorphisms, so that the tests of that
definition can be run against its variants; the symmetric structure and the homomorphisms of
monotone additive maps are in `Canon.Lemmas.Bicategory.ThinSymmetric`.
-/

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ThinModel

section Preorder

variable {P : Type u} [Preorder P]

/-- The 1-cell `a ⟶ b` of `LocallyDiscrete P` given by an inequality `a ≤ b`. -/
def ofLE {a b : LocallyDiscrete P} (h : a.as ≤ b.as) : a ⟶ b :=
  ⟨homOfLE h⟩

/-- A 1-cell `a ⟶ b` of `LocallyDiscrete P` exists only when `a ≤ b`. -/
theorem le_of_hom {a b : LocallyDiscrete P} (f : a ⟶ b) : a.as ≤ b.as :=
  leOfHom f.as

/-- There is at most one 1-cell between two objects of `LocallyDiscrete P`. -/
instance subsingletonHom (a b : LocallyDiscrete P) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => Discrete.ext (Subsingleton.elim _ _)⟩

/-- The unique invertible 2-cell between two parallel 1-cells of `LocallyDiscrete P`. -/
def thinIso {a b : LocallyDiscrete P} (f g : a ⟶ b) : f ≅ g :=
  eqToIso (Subsingleton.elim f g)

/-- The strong transformation between homomorphisms into `LocallyDiscrete P` whose components
are given by inequalities. -/
def thinTrans {C : Type*} [Bicategory C] (F G : C ⥤ᵖ LocallyDiscrete P)
    (h : ∀ c, (F.obj c).as ≤ (G.obj c).as) : Pseudofunctor.StrongTrans F G where
  app c := ofLE (h c)
  naturality _ := thinIso _ _
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- The adjoint equivalence between homomorphisms into `LocallyDiscrete P` that agree on
objects. -/
def thinEquiv {C : Type*} [Bicategory C] (F G : C ⥤ᵖ LocallyDiscrete P)
    (h : ∀ c, (F.obj c).as = (G.obj c).as) : Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := thinTrans F G fun c => (h c).le)
    (g := thinTrans G F fun c => (h c).ge)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => thinIso _ _) fun _ => Subsingleton.elim _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => thinIso _ _) fun _ => Subsingleton.elim _ _)

/-- The adjoint equivalence between equal objects of `LocallyDiscrete P`. -/
def objEquiv {a b : LocallyDiscrete P} (h : a.as = b.as) : Bicategory.Equivalence a b where
  hom := ofLE h.le
  inv := ofLE h.ge
  unit := thinIso _ _
  counit := thinIso _ _
  left_triangle := Iso.ext (Subsingleton.elim _ _)

end Preorder

/-- An equivalence between two objects of `LocallyDiscrete P`, for a partial order `P`, forces
them to be equal. -/
theorem eq_of_equivalence {P : Type u} [PartialOrder P] {a b : LocallyDiscrete P}
    (e : Bicategory.Equivalence a b) : a.as = b.as :=
  le_antisymm (le_of_hom e.hom) (le_of_hom e.inv)

variable (P : Type u) [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- The tensor homomorphism of `LocallyDiscrete P`: addition. -/
def tensor : LocallyDiscrete P × LocallyDiscrete P ⥤ᵖ LocallyDiscrete P where
  obj x := ⟨x.1.as + x.2.as⟩
  map f := ofLE (add_le_add (le_of_hom f.1) (le_of_hom f.2))
  map₂ _ := eqToHom (Subsingleton.elim _ _)
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId _ := thinIso _ _
  mapComp _ _ := thinIso _ _
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

/-- Tensor and associator of `LocallyDiscrete P`: addition and its associativity. -/
def tensorAssociator : TensorAssociator (LocallyDiscrete P) :=
  ⟨tensor P, thinEquiv _ _ fun x => add_assoc x.1.1.as x.1.2.as x.2.as⟩

/-- The pentagonator of `LocallyDiscrete P`. -/
def pentagonator : Pentagonator (tensorAssociator P) :=
  ⟨fun _ _ _ _ => thinIso _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- The associahedron axiom holds in `LocallyDiscrete P`. -/
theorem associahedron : (pentagonator P).Associahedron :=
  fun _ _ _ _ _ => Subsingleton.elim _ _

/-- Unit and unitors of `LocallyDiscrete P`: the object `0`, with `0 + a = a` and
`a + 0 = a`. -/
def tensorUnit : TensorUnit (tensorAssociator P) :=
  ⟨⟨0⟩, thinEquiv _ _ fun x => zero_add x.as, thinEquiv _ _ fun x => add_zero x.as⟩

/-- The 2-unitors of `LocallyDiscrete P`. -/
def twoUnitors : TwoUnitors (tensorUnit P) :=
  ⟨fun _ _ => thinIso _ _, fun _ _ => Subsingleton.elim _ _, fun _ _ => thinIso _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ _ => thinIso _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- The monoidal bicategory structure of `LocallyDiscrete P`. -/
def monoidal : MonoidalBicategory (LocallyDiscrete P) where
  toTensorAssociator := tensorAssociator P
  pentagonator := pentagonator P
  associahedron := associahedron P
  tensorUnit := tensorUnit P
  twoUnitors := twoUnitors P
  unitPrism₂ _ _ _ := Subsingleton.elim _ _
  unitPrism₃ _ _ _ := Subsingleton.elim _ _

end CategoryTheory.Bicategory.ThinModel
