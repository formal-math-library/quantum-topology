/-
The identity homomorphism and transformation of the model of integers with multiplied values,
and the modifications of that transformation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA2
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.Bicategory.IdentityTransformation
import Canon.Lemmas.Bicategory.ProductModel

/-!
# Modifications in the model of integers with multiplied values

In the model `ProductModel.prodSym` the tensor and the unit equation of a monoidal modification
are equations between products of integers, and a factor that is the value of an invertible
2-cell cancels.

* `ProductModel.idHom`, `ProductModel.idTrans`: the identity symmetric monoidal homomorphism of
  the model and its identity transformation.
* `ProductModel.val_app_tensorObj_of_tensorComm`, `ProductModel.val_app_unit_of_unitComm`: a
  modification of one transformation into the model that satisfies the tensor equation has
  multiplicative values, and one that satisfies the unit equation has value `1` at the unit.
* `ProductModel.familyMod m`: the modification of `idTrans` with the values `m a`, for any
  family of integers `m`; it satisfies the tensor equation when `m` is multiplicative and the
  unit equation when `m 0 = 1`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ProductModel

/-- The identity symmetric monoidal homomorphism of the model. -/
def idHom : SymmetricMonoidalHomomorphism prodSym prodSym where
  __ := SymBicatId.symId prodSym.symmetric
  hta1 := SymBicatId.monoidalId_hta1 prodSym.monoidal
  hta2 := SymBicatId.monoidalId_hta2 prodSym.monoidal
  bha1 := SymBicatId.braidedId_bha1
  bha2 := SymBicatId.braidedId_bha2 prodSym.symmetric

/-- The identity symmetric monoidal transformation of the identity homomorphism of the
model. -/
def idTrans : SymmetricMonoidalTransformation idHom idHom where
  __ :=
    SymBicatGeneral.idData idHom.toSyllepticMonoidalHomomorphismData
  mbta1 := (SymBicatGeneral.isMonoidalTransformation_idMTD _).mbta1
  mbta2 := (SymBicatGeneral.isMonoidalTransformation_idMTD _).mbta2
  mbta3 := (SymBicatGeneral.isMonoidalTransformation_idMTD _).mbta3

section Values

variable {M : Type*} [Bicategory M] {S : TensorAssociator M} {U : TensorUnit S}
  {H₁ H₂ : MonoidalHomomorphismData U pU}

/-- A factor that is the value of an invertible 2-cell of the model cancels. -/
theorem eq_of_mul_val_eq {a b : PModel} {f g : a ⟶ b} (e : f ≅ g) {x y : ℤ}
    (h : x * val e.hom = val e.hom * y) : x = y := by
  have h₁ := val_hom_mul_val_inv e
  calc x = x * (val e.hom * val e.inv) := by rw [h₁, mul_one]
    _ = val e.hom * y * val e.inv := by rw [← mul_assoc, h]
    _ = y := by rw [mul_right_comm, h₁, one_mul]

/-- A modification of a transformation into the model that satisfies the tensor equation has
multiplicative values. -/
theorem val_app_tensorObj_of_tensorComm (θ : MonoidalTransformationData H₁ H₂)
    (x : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ.toStrongTrans)
    (h : SymBicatGeneral.TensorComm θ θ x) (A B : M) :
    val (x.app (S.tensorObj A B)) = val (x.app A) * val (x.app B) := by
  have h₁ : val (x.app A) * val (x.app B) * val (θ.tensorMod A B).hom =
      val (θ.tensorMod A B).hom * val (x.app (S.tensorObj A B)) := congrArg val (h A B)
  exact (eq_of_mul_val_eq _ h₁).symm

/-- A modification of a transformation into the model that satisfies the unit equation has
value `1` at the unit object. -/
theorem val_app_unit_of_unitComm (θ : MonoidalTransformationData H₁ H₂)
    (x : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ.toStrongTrans)
    (h : SymBicatGeneral.UnitComm θ θ x) : val (x.app U.unit) = 1 := by
  have h₁ : val (x.app U.unit) * val θ.unitMod.hom = val θ.unitMod.hom * 1 := by
    rw [mul_one]
    exact congrArg val h
  exact eq_of_mul_val_eq _ h₁

end Values

section Family

/-- The modification of the identity transformation `idTrans` whose component at the object
`a` has the value `m a`, for an arbitrary family of integers `m`. -/
def familyMod (m : ℤ → ℤ) :
    Pseudofunctor.StrongTrans.Modification idTrans.toStrongTrans idTrans.toStrongTrans where
  app a := cell rfl (m a.n)
  naturality {a b} f := by
    apply hom₂_ext
    have h : m b.n = m a.n := congrArg m (PCell₁.eq f).symm
    show m b.n * val (idTrans.toStrongTrans.naturality f).hom =
      val (idTrans.toStrongTrans.naturality f).hom * m a.n
    rw [h, mul_comm]

/-- The values of `familyMod m`. -/
theorem val_familyMod_app (m : ℤ → ℤ) (a : PModel) : val ((familyMod m).app a) = m a.n :=
  rfl

/-- `familyMod m` satisfies the tensor equation when `m` is multiplicative. -/
theorem tensorComm_familyMod (m : ℤ → ℤ) (hm : ∀ a b, m (a + b) = m a * m b) :
    SymBicatGeneral.TensorComm idTrans.toMonoidalTransformationData
      idTrans.toMonoidalTransformationData (familyMod m) := by
  intro A B
  apply hom₂_ext
  show m A.n * m B.n * val (idTrans.tensorMod A B).hom =
    val (idTrans.tensorMod A B).hom * m (A.n + B.n)
  rw [hm, mul_comm]

/-- `familyMod m` satisfies the unit equation when `m 0 = 1`. -/
theorem unitComm_familyMod (m : ℤ → ℤ) (hm : m 0 = 1) :
    SymBicatGeneral.UnitComm idTrans.toMonoidalTransformationData
      idTrans.toMonoidalTransformationData (familyMod m) := by
  apply hom₂_ext
  show m 0 * val idTrans.unitMod.hom = val idTrans.unitMod.hom
  rw [hm, one_mul]

end Family

end CategoryTheory.Bicategory.ProductModel
