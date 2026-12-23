/-
The thin symmetric monoidal bicategory of an ordered commutative monoid, bundled, with the
symmetric monoidal homomorphisms of monotone additive maps and the transformations between them.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Lemmas.Bicategory.ThinSymmetric

/-!
# Symmetric monoidal cells between thin symmetric monoidal bicategories

For ordered additive commutative monoids `P`, `Q`: the bundle `ThinModel.symMonBicat P`, the
symmetric monoidal homomorphism `ThinModel.symHom f` of a monotone additive map `f : P → Q`,
and the symmetric monoidal transformation `ThinModel.symTrans f g h` of a pointwise inequality
`f ≤ g`. A transformation from `symHom f` to `symHom g` exists exactly when `f ≤ g` pointwise
(`ThinModel.nonempty_symTrans_iff`), so the direction of a transformation is visible: there is
one from the identity of `ℕ` to doubling and none back.
-/

universe u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.ThinModel

variable {P Q : Type u} [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

variable (P) in
/-- The symmetric monoidal bicategory of an ordered commutative monoid `P`: objects the
elements of `P`, a 1-cell `a ⟶ b` exactly when `a ≤ b`, only identity 2-cells, and addition as
tensor product. -/
abbrev symMonBicat : SymMonBicat.{u, u, u} where
  carrier := LocallyDiscrete P
  monoidal := monoidal P
  sylleptic := (symmetric P).toSyllepticMonoidalBicategory
  isSymmetric := (symmetric P).symmetric

/-- A monotone additive map `f : P → Q` as a symmetric monoidal homomorphism. -/
def symHom (f : P →+o Q) : SymmetricMonoidalHomomorphism (symMonBicat P) (symMonBicat Q) where
  __ := syllepticData f
  hta1 := hta1 f
  hta2 := hta2 f
  bha1 := bha1 f
  bha2 := bha2 f

/-- A pointwise inequality `f ≤ g` of monotone additive maps as a symmetric monoidal
transformation `symHom f → symHom g`. -/
def symTrans (f g : P →+o Q) (h : ∀ a, f a ≤ g a) :
    SymmetricMonoidalTransformation (symHom f) (symHom g) where
  __ := transData f g h
  mbta1 := (isMonoidalTransformation f g h).mbta1
  mbta2 := (isMonoidalTransformation f g h).mbta2
  mbta3 := (isMonoidalTransformation f g h).mbta3

/-- A symmetric monoidal transformation `symHom f → symHom g` exists exactly when `f ≤ g`
pointwise. -/
theorem nonempty_symTrans_iff (f g : P →+o Q) :
    Nonempty (SymmetricMonoidalTransformation (symHom f) (symHom g)) ↔ ∀ a, f a ≤ g a :=
  ⟨fun ⟨θ⟩ a => le_of_strongTrans θ.toStrongTrans a, fun h => ⟨symTrans f g h⟩⟩

/-- Doubling `n ↦ n + n` on `ℕ`, a monotone additive map. -/
def double : ℕ →+o ℕ where
  toFun n := n + n
  map_zero' := rfl
  map_add' a b := by omega
  monotone' a b h := by
    change a + a ≤ b + b
    omega

/-- There is no symmetric monoidal transformation from doubling to the identity of `ℕ`. -/
theorem not_nonempty_symTrans_double_id :
    ¬ Nonempty (SymmetricMonoidalTransformation (symHom double)
      (symHom (OrderAddMonoidHom.id ℕ))) := fun h => by
  have h1 : (1 : ℕ) + 1 ≤ 1 := (nonempty_symTrans_iff double (OrderAddMonoidHom.id ℕ)).1 h 1
  omega

end CategoryTheory.Bicategory.ThinModel
