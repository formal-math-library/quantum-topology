import Canon.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

universe u

open CategoryTheory MonoidalCategory

section Bilinear

/-- A map `b : M × N → P` of commutative monoids (written additively) is bilinear if
`b (x, 0) = 0 = b (0, y)`, `b (x + x', y) = b (x, y) + b (x', y)` and
`b (x, y + y') = b (x, y) + b (x, y')`; equivalently, `b` is the uncurrying of a bundled
map `M →+ N →+ P`, which is how it is defined here.
See more: Lurie, Elliptic Cohomology I, §3.6, unnumbered paragraph, p. 45.
Catalogue: ht-def-bilinear-map.

See more: lurie-ec1 p.45 -/
def IsBiadditive {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    (b : M × N → P) : Prop :=
  ∃ f : M →+ N →+ P, ∀ x y, f x y = b (x, y)

end Bilinear

namespace AddCommMonCat

variable (M N : AddCommMonCat.{u})

/-- The universal bilinear map `λ_u : M × M' → M ⊗ M'` of commutative monoids, `(x, y) ↦ x ⊗ₜ y`
into Mathlib's tensor product over `ℕ` (every commutative monoid is uniquely an `ℕ`-module).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
See more: Lurie, Elliptic Cohomology I, §3.6, unnumbered paragraph, p. 45.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
def tensorBilinear : M × N → TensorProduct ℕ M N :=
  fun p => p.1 ⊗ₜ[ℕ] p.2

/-- The tensor product `M ⊗ M'` of two commutative monoids, an object of `CMon` (in its additive
form `AddCommMonCat`): the commutative monoid `M ⊗[ℕ] M'`, receiving the universal bilinear map
`tensorBilinear M N`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
See more: Lurie, Elliptic Cohomology I, §3.6, unnumbered paragraph, p. 45.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
def tensorObj : AddCommMonCat.{u} :=
  AddCommMonCat.of (TensorProduct ℕ M N)

namespace MonoidalCategory

/-- The tensor product `f ⊗ g : M ⊗ M' ⟶ N ⊗ N'` of two maps of commutative monoids, the map
`x ⊗ y ↦ f x ⊗ g y` (`TensorProduct.map` of the underlying `ℕ`-linear maps).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
def tensorHom {M N M' N' : AddCommMonCat.{u}} (f : M ⟶ N) (g : M' ⟶ N') :
    tensorObj M M' ⟶ tensorObj N N' :=
  ofHom (TensorProduct.map f.hom.toNatLinearMap g.hom.toNatLinearMap).toAddMonoidHom

/-- Left whiskering `M ◁ f : M ⊗ N₁ ⟶ M ⊗ N₂` for commutative monoids, `x ⊗ y ↦ x ⊗ f y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
def whiskerLeft (M : AddCommMonCat.{u}) {N₁ N₂ : AddCommMonCat.{u}} (f : N₁ ⟶ N₂) :
    tensorObj M N₁ ⟶ tensorObj M N₂ :=
  ofHom (f.hom.toNatLinearMap.lTensor M).toAddMonoidHom

/-- Right whiskering `f ▷ N : M₁ ⊗ N ⟶ M₂ ⊗ N` for commutative monoids, `x ⊗ y ↦ f x ⊗ y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
def whiskerRight {M₁ M₂ : AddCommMonCat.{u}} (f : M₁ ⟶ M₂) (N : AddCommMonCat.{u}) :
    tensorObj M₁ N ⟶ tensorObj M₂ N :=
  ofHom (f.hom.toNatLinearMap.rTensor N).toAddMonoidHom

/-- The associator `(M ⊗ N) ⊗ K ≅ M ⊗ (N ⊗ K)` of commutative monoids, `TensorProduct.assoc`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
def associator (M N K : AddCommMonCat.{u}) :
    tensorObj (tensorObj M N) K ≅ tensorObj M (tensorObj N K) :=
  (TensorProduct.assoc ℕ M N K).toAddEquiv.toAddCommMonCatIso

/-- The left unitor `ℤ≥0 ⊗ M ≅ M` of commutative monoids, `n ⊗ x ↦ n • x`: `TensorProduct.lid`
after identifying the unit `ULift.{u} ℕ` with `ℕ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
def leftUnitor (M : AddCommMonCat.{u}) : tensorObj (of (ULift.{u} ℕ)) M ≅ M :=
  ((TensorProduct.congr ULift.moduleEquiv (LinearEquiv.refl ℕ M)).trans
    (TensorProduct.lid ℕ M)).toAddEquiv.toAddCommMonCatIso

/-- The right unitor `M ⊗ ℤ≥0 ≅ M` of commutative monoids, `x ⊗ n ↦ n • x`: `TensorProduct.rid`
after identifying the unit `ULift.{u} ℕ` with `ℕ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
def rightUnitor (M : AddCommMonCat.{u}) : tensorObj M (of (ULift.{u} ℕ)) ≅ M :=
  ((TensorProduct.congr (LinearEquiv.refl ℕ M) ULift.moduleEquiv).trans
    (TensorProduct.rid ℕ M)).toAddEquiv.toAddCommMonCatIso

/-- The data of the monoidal structure on `CMon`: tensor product `tensorObj`, unit
`ℤ≥0 = ULift.{u} ℕ`, and the tensor product of maps, associator and unitors above.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct AddCommMonCat.{u} where
  tensorObj := tensorObj
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  tensorHom := tensorHom
  tensorUnit := of (ULift.{u} ℕ)
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

end MonoidalCategory

open MonoidalCategory

/-- The monoidal structure on `CMon` given by the tensor product of commutative monoids, with
unit `ℤ≥0`; it mirrors Mathlib's `SemimoduleCat.monoidalCategory` over `ℕ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
instance monoidalCategory : MonoidalCategory AddCommMonCat.{u} := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun _ _ => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext'
    intro x y; rfl)
  (id_tensorHom := fun _ _ _ _ => rfl)
  (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := fun _ _ _ _ => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext'
    intro x y; rfl)
  (associator_naturality := fun _ _ _ => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext_threefold
    intro x y z; rfl)
  (leftUnitor_naturality := fun f => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext'
    rintro ⟨n⟩ x; exact (map_nsmul f.hom n x).symm)
  (rightUnitor_naturality := fun f => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext'
    rintro x ⟨n⟩; exact (map_nsmul f.hom n x).symm)
  (pentagon := fun _ _ _ _ => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext_fourfold
    intro w x y z; rfl)
  (triangle := fun _ _ => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext_threefold
    rintro x ⟨n⟩ y; exact TensorProduct.tmul_smul n x y)

/-- The symmetry `M ⊗ N ≅ N ⊗ M` of the tensor product of commutative monoids, `x ⊗ y ↦ y ⊗ x`
(`TensorProduct.comm`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
def braiding (M N : AddCommMonCat.{u}) : M ⊗ N ≅ N ⊗ M :=
  (TensorProduct.comm ℕ M N).toAddEquiv.toAddCommMonCatIso

/-- The symmetric monoidal structure on `CMon` given by the tensor product of commutative
monoids; it mirrors Mathlib's `SemimoduleCat.MonoidalCategory.symmetricCategory` over `ℕ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.1.14.
Catalogue: ht-con-tensor-product-of-commutative-monoids. -/
instance symmetricCategory : SymmetricCategory AddCommMonCat.{u} where
  braiding := braiding
  braiding_naturality_left := fun _ _ => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext'
    intro x y; rfl
  braiding_naturality_right := fun _ _ _ _ => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext'
    intro x y; rfl
  hexagon_forward := fun _ _ _ => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext_threefold
    intro x y z; rfl
  hexagon_reverse := fun _ _ _ => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext_threefold'
    intro x y z; rfl
  symmetry := fun _ _ => by
    ext : 1; apply AddMonoidHom.toNatLinearMap_injective; apply TensorProduct.ext'
    intro x y; rfl

end AddCommMonCat
