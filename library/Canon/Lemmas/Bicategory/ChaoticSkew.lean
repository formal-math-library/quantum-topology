/-
A symmetric monoidal bicategory whose composition of 1-cells is neither commutative nor strictly
unital, with symmetric monoidal transformations of arbitrary component.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.ChaoticSymmetric

/-!
# The chaotic bicategory of a skew sum

In the chaotic bicategory of a type with a product and an element `1` the elements are the
1-cells and there is one 2-cell between any two of them, so every element is the component of a
symmetric monoidal transformation. For the natural numbers with `x ⋆ y = 2x + y + 1` and the
element `0` a composite 1-cell shows the order of its factors and every identity 1-cell in it.

* `ChaoticSymmetric.SkewNat`: the natural numbers with `x ⋆ y = 2x + y + 1` and the element `0`.
* `ChaoticSymmetric.skewSym`: its chaotic bicategory as a symmetric monoidal bicategory.
* `ChaoticSymmetric.skewTrans x`: the transformation of the identity homomorphism of
  component `x`.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.ChaoticSymmetric

/-- The natural numbers with the product `x ⋆ y = 2x + y + 1` and the element `0` in the place of
a unit. -/
structure SkewNat where
  /-- The underlying natural number. -/
  as : ℕ

instance : Mul SkewNat := ⟨fun x y => ⟨2 * x.as + y.as + 1⟩⟩

instance : One SkewNat := ⟨⟨0⟩⟩

/-- The chaotic bicategory of `SkewNat` as a symmetric monoidal bicategory, with the first
projection as tensor product of 1-cells and all structure 1-cells equal to `0`. -/
def skewSym : SymMonBicat.{0, 0, 0} where
  carrier := MonoidalSingleObj (ChaoticMonoid SkewNat)
  monoidal :=
    { toTensorAssociator := assoc (fun x _ => x) 1
      pentagonator := pentagonator _ _
      associahedron := associahedron _ _
      tensorUnit := unit _ _
      twoUnitors := twoUnitors _ _
      unitPrism₂ := fun _ _ _ => twoCell_eq _ _
      unitPrism₃ := fun _ _ _ => twoCell_eq _ _ }
  sylleptic := (sm _ _ 1).toSyllepticMonoidalBicategory
  isSymmetric := (sm _ _ 1).symmetric

/-- The symmetric monoidal transformation of the identity homomorphism of `skewSym` whose
component is the 1-cell `x`. -/
def skewTrans (x : SkewNat) :
    SymmetricMonoidalTransformation (SymMonBicat.idHom skewSym) (SymMonBicat.idHom skewSym) where
  toStrongTrans := trans _ _ fun _ => cell x
  tensorMod _ _ := twoCellIso _ _
  tensorMod_naturality _ _ := twoCell_eq _ _
  unitMod := twoCellIso _ _
  mbta1 _ _ _ := twoCell_eq _ _
  mbta2 _ := twoCell_eq _ _
  mbta3 _ := twoCell_eq _ _
  bta1 _ _ := twoCell_eq _ _

/-- The component of `skewTrans x` is `x`. -/
theorem skewTrans_app (x : SkewNat) (a : skewSym.carrier) : elt ((skewTrans x).app a) = x :=
  rfl

end CategoryTheory.Bicategory.ChaoticSymmetric
