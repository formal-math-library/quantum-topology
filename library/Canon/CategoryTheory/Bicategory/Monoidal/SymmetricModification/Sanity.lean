/-
Tests for symmetric monoidal modifications.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricModification
import Canon.Lemmas.Bicategory.DeloopFourSymmetric
import Canon.Lemmas.Bicategory.ModificationPostWhisker
import Canon.Lemmas.Bicategory.ModificationPreWhisker
import Canon.Lemmas.Bicategory.ProductModelCells
import Canon.Lemmas.Bicategory.SymBicatGeneral
import Canon.Models.LocallyDiscreteSymMon
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Tests for symmetric monoidal modifications

* In the double delooping of `ℤ/4` the transformations `DeloopFour.symTrans … q` have tensor
  constraint `q`. There is exactly one symmetric monoidal modification from `symTrans … q` to
  `symTrans … q'`, of value `q - q'`; the other three modifications of the underlying
  transformations are not monoidal; the value changes sign with the direction.
* In the model of integers with multiplied values, whose 2-cells need not be invertible, the
  values of a symmetric monoidal modification are multiplicative in the object and `1` at the
  unit. The identity transformation of the model has exactly two symmetric monoidal
  modifications to itself, the identity and the sign `(-1) ^ a`; the modification of value `0`
  satisfies the tensor equation only, the one that is `1` at the unit and `0` elsewhere the
  unit equation only, and neither is symmetric monoidal.
* For braided functors `F`, `G` between symmetric monoidal categories and monoidal natural
  transformations `τ`, `τ'` from `F` to `G`, there is a symmetric monoidal modification
  between the transformations of `τ` and `τ'` exactly when `τ = τ'`.
* Identities and vertical composites, taken componentwise, are symmetric monoidal
  modifications again, and a modification is determined by its components.
* Whiskering with a symmetric monoidal homomorphism `F` on the source side: the components
  `m_{F a}` satisfy the tensor and the unit equation for the constraints of the whiskered
  transformations.
* Whiskering with a symmetric monoidal homomorphism `K` on the target side: the components
  `K(m_a)` satisfy the tensor and the unit equation for the constraints of the whiskered
  transformations. The whiskering `K m F` by homomorphisms on both sides has the components
  `K(m_{F a})`; in `ℤ/4` its value is the value of `m` times the scale of `K`.
* The symmetric monoidal modifications between two transformations are the monoidal
  modifications between their data (`MonoidalModification`).
-/

namespace CategoryTheory.Bicategory.SymmetricModificationSanity

universe v₁ u₁ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

open CategoryTheory Bicategory MonoidalCategory DeloopFour
open scoped Pseudofunctor.StrongTrans

section Deloop

/-- The symmetric monoidal modification from `symTrans … q` to `symTrans … q'`. -/
def deloopModification (p m y p' m' y' k g g' q q' : ZMod 4) :
    (symTrans p m y p' m' y' k g g' q).Modification (symTrans p m y p' m' y' k g g' q') :=
  ⟨(symMod p m y p' m' y' k g g' q q').toModification,
    (symMod p m y p' m' y' k g g' q q').tensor_comm, (symMod p m y p' m' y' k g g' q q').unit_comm⟩

/-- The value of `deloopModification` is the difference `q - q'` of the tensor constraints. -/
theorem deloopModification_val (p m y p' m' y' k g g' q q' : ZMod 4) :
    val ((deloopModification p m y p' m' y' k g g' q q').app pt) = q - q' :=
  rfl

/-- Every symmetric monoidal modification from `symTrans … q` to `symTrans … q'` has the
value `q - q'`: source first. -/
theorem modification_symTrans_val (p m y p' m' y' k g g' q q' : ZMod 4)
    (μ : (symTrans p m y p' m' y' k g g' q).Modification (symTrans p m y p' m' y' k g g' q')) :
    val (μ.app pt) = q - q' :=
  monoidalModification_symTrans_val p m y p' m' y' k g g' q q'
    ⟨μ.toModification, μ.tensor_comm, μ.unit_comm⟩

/-- From the transformation with tensor constraint `1` to the one with tensor constraint `0`
the modification has value `1`, and not `3 = -1`. -/
theorem modification_symTrans_one_zero
    (μ : (symTrans 0 0 0 0 0 0 1 0 0 1).Modification (symTrans 0 0 0 0 0 0 1 0 0 0)) :
    val (μ.app pt) = 1 :=
  modification_symTrans_val 0 0 0 0 0 0 1 0 0 1 0 μ

/-- A symmetric monoidal modification is determined by its components. -/
theorem modification_ext {M : SymMonBicat.{w₃, v₃, u₃}} {M' : SymMonBicat.{w₄, v₄, u₄}}
    {H₁ H₂ : SymmetricMonoidalHomomorphism M M'} {θ θ' : SymmetricMonoidalTransformation H₁ H₂}
    (μ μ' : θ.Modification θ') (h : ∀ a, μ.app a = μ'.app a) : μ = μ' := by
  obtain ⟨μ, _, _⟩ := μ
  obtain ⟨μ', _, _⟩ := μ'
  obtain rfl : μ = μ' := Pseudofunctor.StrongTrans.Modification.ext (funext h)
  rfl

/-- There is exactly one symmetric monoidal modification from `symTrans … q` to
`symTrans … q'`. -/
theorem modification_symTrans_unique (p m y p' m' y' k g g' q q' : ZMod 4)
    (μ : (symTrans p m y p' m' y' k g g' q).Modification (symTrans p m y p' m' y' k g g' q')) :
    μ = deloopModification p m y p' m' y' k g g' q q' :=
  modification_ext _ _ fun a => by
    cases a
    exact modification_symTrans_val p m y p' m' y' k g g' q q' μ

/-- The modification `scaleMod k c` of the underlying transformations, of value `c`, underlies
a symmetric monoidal modification from `symTrans … q` to `symTrans … q'` only if
`c = q - q'`: the other modifications of the underlying transformations fail the tensor
equation. -/
theorem eq_sub_of_toModification_eq (p m y p' m' y' k g g' q q' c : ZMod 4)
    (μ : (symTrans p m y p' m' y' k g g' q).Modification (symTrans p m y p' m' y' k g g' q'))
    (h : μ.toModification = scaleMod k c) : c = q - q' := by
  rw [← modification_symTrans_val p m y p' m' y' k g g' q q' μ]
  exact (congrArg (fun ν => val (ν.app pt)) h).symm

/-- The modification of value `0` between the transformations with tensor constraints `1`
and `0` is not monoidal. -/
theorem not_exists_modification_toModification_eq_zero :
    ¬ ∃ μ : (symTrans 0 0 0 0 0 0 1 0 0 1).Modification (symTrans 0 0 0 0 0 0 1 0 0 0),
      μ.toModification = scaleMod 1 0 := by
  rintro ⟨μ, h⟩
  exact absurd (eq_sub_of_toModification_eq 0 0 0 0 0 0 1 0 0 1 0 0 μ h) (by decide)

end Deloop

section General

variable {M : SymMonBicat.{w₃, v₃, u₃}} {M' : SymMonBicat.{w₄, v₄, u₄}}
  {H₁ H₂ : SymmetricMonoidalHomomorphism M M'}

/-- The identity modification of a symmetric monoidal transformation, with components the
identity 2-cells, is symmetric monoidal. -/
def idModification (θ : SymmetricMonoidalTransformation H₁ H₂) : θ.Modification θ :=
  ⟨Pseudofunctor.StrongTrans.Modification.id θ.toStrongTrans,
    (SymBicatGeneral.idMod θ.toMonoidalTransformationData).tensor_comm,
    (SymBicatGeneral.idMod θ.toMonoidalTransformationData).unit_comm⟩

/-- The components of the identity modification. -/
theorem idModification_app (θ : SymmetricMonoidalTransformation H₁ H₂) (a : M.carrier) :
    (idModification θ).app a = 𝟙 (θ.app a) :=
  rfl

/-- The vertical composite of two symmetric monoidal modifications, taken componentwise, is
symmetric monoidal. -/
def vcompModification {θ θ' θ'' : SymmetricMonoidalTransformation H₁ H₂}
    (μ : θ.Modification θ') (μ' : θ'.Modification θ'') : θ.Modification θ'' :=
  ⟨μ.toModification.vcomp μ'.toModification,
    (SymBicatGeneral.vcompMod (θ := θ.toMonoidalTransformationData)
      (θ' := θ'.toMonoidalTransformationData) (θ'' := θ''.toMonoidalTransformationData) ⟨μ.toModification, μ.tensor_comm, μ.unit_comm⟩
      ⟨μ'.toModification, μ'.tensor_comm, μ'.unit_comm⟩).tensor_comm,
    (SymBicatGeneral.vcompMod (θ := θ.toMonoidalTransformationData)
      (θ' := θ'.toMonoidalTransformationData) (θ'' := θ''.toMonoidalTransformationData) ⟨μ.toModification, μ.tensor_comm, μ.unit_comm⟩
      ⟨μ'.toModification, μ'.tensor_comm, μ'.unit_comm⟩).unit_comm⟩

/-- The components of the vertical composite. -/
theorem vcompModification_app {θ θ' θ'' : SymmetricMonoidalTransformation H₁ H₂}
    (μ : θ.Modification θ') (μ' : θ'.Modification θ'') (a : M.carrier) :
    (vcompModification μ μ').app a = μ.app a ≫ μ'.app a :=
  rfl

/-- The tensor equation of a symmetric monoidal modification, for the identity modification:
both sides are the tensor constraint of `θ`. -/
theorem idModification_tensor_comm (θ : SymmetricMonoidalTransformation H₁ H₂)
    (a b : M.carrier) :
    M'.monoidal.tensor.map₂ (Prod.mkHom ((idModification θ).app a) ((idModification θ).app b)) ▷
        H₂.χ.hom.app (a, b) ≫ (θ.tensorMod a b).hom =
      (θ.tensorMod a b).hom ≫
        H₁.χ.hom.app (a, b) ◁ (idModification θ).app (M.monoidal.tensorObj a b) :=
  (idModification θ).tensor_comm a b

/-- The symmetric monoidal modifications between two symmetric monoidal transformations are
the symmetric monoidal modifications between their underlying data. -/
def modificationEquiv (θ θ' : SymmetricMonoidalTransformation H₁ H₂) :
    θ.Modification θ' ≃ MonoidalModification θ.toMonoidalTransformationData
      θ'.toMonoidalTransformationData where
  toFun μ := ⟨μ.toModification, μ.tensor_comm, μ.unit_comm⟩
  invFun m := ⟨m.toModification, m.tensor_comm, m.unit_comm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence `modificationEquiv` keeps the components. -/
theorem modificationEquiv_app {θ θ' : SymmetricMonoidalTransformation H₁ H₂}
    (μ : θ.Modification θ') (a : M.carrier) : (modificationEquiv θ θ' μ).app a = μ.app a :=
  rfl

end General

section Deloop

/-- In `ℤ/4` the values of vertically composed modifications add:
`(q - q') + (q' - q'') = q - q''`. -/
theorem vcompModification_deloop_val (p m y p' m' y' k g g' q q' q'' : ZMod 4) :
    val ((vcompModification (deloopModification p m y p' m' y' k g g' q q')
      (deloopModification p m y p' m' y' k g g' q' q'')).app pt) = q - q'' :=
  (modification_symTrans_val p m y p' m' y' k g g' q q'' _)

end Deloop

section Whiskering

variable {N₁ : SymMonBicat.{w₃, v₃, u₃}} {N₂ : SymMonBicat.{w₄, v₄, u₄}}
  {N₃ : SymMonBicat.{w₅, v₅, u₅}} (F : SymmetricMonoidalHomomorphism N₁ N₂)
  {G G' : SymmetricMonoidalHomomorphism N₂ N₃} {θ θ' : SymmetricMonoidalTransformation G G'}

/-- Whiskering with a homomorphism: for a symmetric monoidal modification `m : θ → θ'`
between transformations `G → G'` and a symmetric monoidal homomorphism `F` into the source of
`G`, the components `m_{F a}` of the whiskering `m F` satisfy the tensor equation for the
tensor constraints of the whiskered transformations `θ F` and `θ' F`, which are pasted from
`Π_{F a, F b}` and the naturality cell at `χ^F_{a,b}`. -/
theorem preWhisker_tensor_comm (μ : θ.Modification θ') (a b : N₁.carrier) :
    N₃.monoidal.tensor.map₂ (Prod.mkHom (μ.app (F.obj a)) (μ.app (F.obj b))) ▷
        F.toMonoidalHomomorphismData.compTensorApp G'.toMonoidalHomomorphismData a b ≫
          (MonoidalTransformationData.preWhiskerTensorMod F.toMonoidalHomomorphismData
            θ'.toMonoidalTransformationData a b).hom =
      (MonoidalTransformationData.preWhiskerTensorMod F.toMonoidalHomomorphismData
          θ.toMonoidalTransformationData a b).hom ≫
        F.toMonoidalHomomorphismData.compTensorApp G.toMonoidalHomomorphismData a b ◁
          μ.app (F.obj (N₁.monoidal.tensorObj a b)) :=
  SymBicatGeneral.tensorComm_preWhisker (θ := θ.toMonoidalTransformationData)
    (θ' := θ'.toMonoidalTransformationData) F.toMonoidalHomomorphismData μ.toModification
    μ.tensor_comm a b

/-- Whiskering with a homomorphism: the component of `m F` at the unit object satisfies the
unit equation for the unit constraints of the whiskered transformations `θ F` and `θ' F`,
which are pasted from the unit constraints of `θ`, `θ'` and the naturality cell at `ι^F`. -/
theorem preWhisker_unit_comm (μ : θ.Modification θ') :
    (G.ι.hom ≫ G.map F.ι.hom) ◁ μ.app (F.obj N₁.monoidal.tensorUnit.unit) ≫
        (MonoidalTransformationData.preWhiskerUnitMod F.toMonoidalHomomorphismData
          θ'.toMonoidalTransformationData).hom =
      (MonoidalTransformationData.preWhiskerUnitMod F.toMonoidalHomomorphismData
        θ.toMonoidalTransformationData).hom :=
  SymBicatGeneral.unitComm_preWhisker (θ := θ.toMonoidalTransformationData)
    (θ' := θ'.toMonoidalTransformationData) F.toMonoidalHomomorphismData μ.toModification
    μ.unit_comm

end Whiskering

section PostWhiskering

variable {N₀ : SymMonBicat.{w₃, v₃, u₃}} {N₁ : SymMonBicat.{w₃, v₃, u₃}}
  {N₂ : SymMonBicat.{w₄, v₄, u₄}} {N₃ : SymMonBicat.{w₅, v₅, u₅}}
  {G G' : SymmetricMonoidalHomomorphism N₁ N₂} {θ θ' : SymmetricMonoidalTransformation G G'}
  (K : SymmetricMonoidalHomomorphism N₂ N₃)

/-- Whiskering with a homomorphism on the target side: for a symmetric monoidal modification
`m : θ → θ'` between transformations `G → G'` and a symmetric monoidal homomorphism `K` out of
the target of `G`, the components `K(m_a)` of the whiskering `K m` satisfy the tensor equation
for the tensor constraints of the whiskered transformations `K θ` and `K θ'`, which are pasted
from the naturality cell of `χ^K` at `(θ_a, θ_b)` and the image under `K` of `Π_{a,b}`. -/
theorem postWhisker_tensor_comm (μ : θ.Modification θ') (a b : N₁.carrier) :
    N₃.monoidal.tensor.map₂ (Prod.mkHom (K.map₂ (μ.app a)) (K.map₂ (μ.app b))) ▷
        G'.toMonoidalHomomorphismData.compTensorApp K.toMonoidalHomomorphismData a b ≫
          (MonoidalTransformationData.postWhiskerTensorMod θ'.toMonoidalTransformationData
            K.toMonoidalHomomorphismData a b).hom =
      (MonoidalTransformationData.postWhiskerTensorMod θ.toMonoidalTransformationData
          K.toMonoidalHomomorphismData a b).hom ≫
        G.toMonoidalHomomorphismData.compTensorApp K.toMonoidalHomomorphismData a b ◁
          K.map₂ (μ.app (N₁.monoidal.tensorObj a b)) :=
  SymBicatGeneral.tensorComm_postWhisker (θ := θ.toMonoidalTransformationData)
    (θ' := θ'.toMonoidalTransformationData) μ.toModification μ.tensor_comm
    K.toMonoidalHomomorphismData a b

/-- Whiskering with a homomorphism on the target side: the image under `K` of the component
of `m` at the unit object satisfies the unit equation for the unit constraints of the
whiskered transformations `K θ` and `K θ'`, which are the images under `K` of the unit
constraints of `θ`, `θ'`. -/
theorem postWhisker_unit_comm (μ : θ.Modification θ') :
    (K.ι.hom ≫ K.map G.ι.hom) ◁ K.map₂ (μ.app N₁.monoidal.tensorUnit.unit) ≫
        (MonoidalTransformationData.postWhiskerUnitMod θ'.toMonoidalTransformationData
          K.toMonoidalHomomorphismData).hom =
      (MonoidalTransformationData.postWhiskerUnitMod θ.toMonoidalTransformationData
        K.toMonoidalHomomorphismData).hom :=
  SymBicatGeneral.unitComm_postWhisker (θ := θ.toMonoidalTransformationData)
    (θ' := θ'.toMonoidalTransformationData) μ.toModification μ.unit_comm
    K.toMonoidalHomomorphismData

/-- Whiskering by homomorphisms on both sides (Definition 2.13): the whiskering `K m F` of a
symmetric monoidal modification `m : θ → θ'` by symmetric monoidal homomorphisms `F` into the
source and `K` out of the target has the components `K(m_{F a})`. -/
theorem whisker_app (F : SymmetricMonoidalHomomorphism N₀ N₁) (μ : θ.Modification θ')
    (a : N₀.carrier) :
    (MonoidalModification.whisker F.toMonoidalHomomorphismData (modificationEquiv θ θ' μ)
      K.toMonoidalHomomorphismData).app a = K.map₂ (μ.app (F.obj a)) :=
  rfl

/-- In the double delooping of `ℤ/4`, the whiskering of the modification from `symTrans … q` to
`symTrans … q'` by the homomorphisms `symHom` of scales `k₀` and `k₂` has the value
`k₂ (q - q')`: the scale of the homomorphism on the target side multiplies the value, the one
on the source side does not change it. -/
theorem whisker_deloopModification_val (p₀ m₀ y₀ p m y p' m' y' p'' m'' y'' : ZMod 4)
    (k₀ g₀ k g g' q q' k₂ g₂ : ZMod 4) :
    val ((MonoidalModification.whisker (symHom p₀ m₀ y₀ p m y k₀ g₀).toMonoidalHomomorphismData
      (modificationEquiv _ _ (deloopModification p m y p' m' y' k g g' q q'))
      (symHom p' m' y' p'' m'' y'' k₂ g₂).toMonoidalHomomorphismData).app pt) =
        k₂ * (q - q') :=
  rfl

/-- Whiskering by the homomorphism of scale `-1` on the target side reverses the value: from
the transformation with tensor constraint `1` to the one with tensor constraint `0` it is `3`,
not `1`. -/
theorem whisker_deloopModification_neg :
    val ((MonoidalModification.whisker (symHom 0 0 0 0 0 0 1 0).toMonoidalHomomorphismData
      (modificationEquiv _ _ (deloopModification 0 0 0 0 0 0 1 0 0 1 0))
      (symHom 0 0 0 0 0 0 3 0).toMonoidalHomomorphismData).app pt) = 3 :=
  rfl

end PostWhiskering

section Product

open ProductModel

/-- In the model of integers with multiplied values the components of a symmetric monoidal
modification of a transformation into the model, from any symmetric monoidal bicategory, are
multiplicative in the object: the value at `a ⊗ b` is the product of the values at `a` and
`b`. -/
theorem val_app_tensorObj {N : SymMonBicat.{w₃, v₃, u₃}}
    {K₁ K₂ : SymmetricMonoidalHomomorphism N prodSym}
    {θ : SymmetricMonoidalTransformation K₁ K₂} (μ : θ.Modification θ) (a b : N.carrier) :
    val (μ.app (N.monoidal.tensorObj a b)) = val (μ.app a) * val (μ.app b) :=
  val_app_tensorObj_of_tensorComm θ.toMonoidalTransformationData μ.toModification
    μ.tensor_comm a b

/-- In the model of integers with multiplied values a symmetric monoidal modification of a
transformation into the model has the value `1` at the unit object. -/
theorem val_app_tensorUnit {N : SymMonBicat.{w₃, v₃, u₃}}
    {K₁ K₂ : SymmetricMonoidalHomomorphism N prodSym}
    {θ : SymmetricMonoidalTransformation K₁ K₂} (μ : θ.Modification θ) :
    val (μ.app N.monoidal.tensorUnit.unit) = 1 :=
  val_app_unit_of_unitComm θ.toMonoidalTransformationData μ.toModification μ.unit_comm

/-- A symmetric monoidal modification of the identity transformation of the model has the
value `1` at the object `0`, the unit. -/
theorem val_app_zero (μ : idTrans.Modification idTrans) : val (μ.app ⟨0⟩) = 1 :=
  val_app_tensorUnit μ

/-- The values of a symmetric monoidal modification of the identity transformation of the
model are multiplicative in the object. -/
theorem val_app_add (μ : idTrans.Modification idTrans) (a b : ℤ) :
    val (μ.app ⟨a + b⟩) = val (μ.app ⟨a⟩) * val (μ.app ⟨b⟩) :=
  val_app_tensorObj μ ⟨a⟩ ⟨b⟩

/-- The sign modification of the identity transformation of the model: its component at the
object `a` has the value `(-1) ^ a`. It is a symmetric monoidal modification. -/
def signModification : idTrans.Modification idTrans :=
  ⟨familyMod fun a => (a.negOnePow : ℤ),
    tensorComm_familyMod _ fun a b => by rw [Int.negOnePow_add, Units.val_mul],
    unitComm_familyMod _ (by rw [Int.negOnePow_zero, Units.val_one])⟩

/-- The values of the sign modification: `1` at the even objects and `-1` at the odd ones. -/
theorem val_signModification_app (a : ℤ) :
    val (signModification.app ⟨a⟩) = (a.negOnePow : ℤ) :=
  rfl

/-- The sign modification is not the identity modification: at the object `1` its value is
`-1`. -/
theorem signModification_ne_id : signModification ≠ idModification idTrans := fun h =>
  absurd (congrArg (fun μ : idTrans.Modification idTrans => val (μ.app ⟨1⟩)) h) (by decide)

/-- The identity transformation of the model has exactly two symmetric monoidal
modifications to itself: the identity and the sign. -/
theorem eq_id_or_eq_sign (μ : idTrans.Modification idTrans) :
    μ = idModification idTrans ∨ μ = signModification := by
  have h₀ := val_app_zero μ
  have hadd := val_app_add μ
  have h₁ : val (μ.app ⟨1⟩) * val (μ.app ⟨-1⟩) = 1 := by
    rw [← hadd, add_neg_cancel, h₀]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h₁ with h | h
  · left
    refine modification_ext _ _ fun a => hom₂_ext ?_
    obtain ⟨a⟩ := a
    show val (μ.app ⟨a⟩) = 1
    induction a using Int.induction_on with
    | zero => exact h₀
    | succ i ih => rw [hadd, ih, h, mul_one]
    | pred i ih =>
      have h₂ := hadd (-(i : ℤ) - 1) 1
      rw [sub_add_cancel, ih, h, mul_one] at h₂
      exact h₂.symm
  · right
    refine modification_ext _ _ fun a => hom₂_ext ?_
    obtain ⟨a⟩ := a
    show val (μ.app ⟨a⟩) = (a.negOnePow : ℤ)
    induction a using Int.induction_on with
    | zero => rw [h₀, Int.negOnePow_zero, Units.val_one]
    | succ i ih => rw [hadd, ih, h, Int.negOnePow_succ, Units.val_neg, mul_neg_one]
    | pred i ih =>
      have h₂ := hadd (-(i : ℤ) - 1) 1
      rw [sub_add_cancel, ih, h, mul_neg_one] at h₂
      rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
        mul_neg_one, h₂, neg_neg]

/-- The modification of the underlying transformations with the value `0` at every object
satisfies the tensor equation and not the unit equation: it is not symmetric monoidal. -/
theorem not_exists_modification_toModification_eq_familyMod_zero :
    ¬ ∃ μ : idTrans.Modification idTrans, μ.toModification = familyMod fun _ => 0 := by
  rintro ⟨μ, h⟩
  have h₁ := val_app_zero μ
  rw [h] at h₁
  exact absurd h₁ (by decide)

/-- The modification of the underlying transformations with the value `1` at the object `0`
and `0` at all others satisfies the unit equation and not the tensor equation: it is not
symmetric monoidal. -/
theorem not_exists_modification_toModification_eq_familyMod_ite :
    ¬ ∃ μ : idTrans.Modification idTrans,
      μ.toModification = familyMod fun a => if a = 0 then 1 else 0 := by
  rintro ⟨μ, h⟩
  have h₁ := val_app_add μ 1 (-1)
  rw [h] at h₁
  exact absurd h₁ (by decide)

end Product

section LocallyDiscrete

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {F G : C ⥤ D} [F.Braided] [G.Braided]

/-- Between the symmetric monoidal transformations of two monoidal natural transformations
`τ`, `τ'` of braided functors there is a symmetric monoidal modification exactly when
`τ = τ'`. -/
theorem nonempty_modification_iff (τ τ' : F ⟶ G) [NatTrans.IsMonoidal τ]
    [NatTrans.IsMonoidal τ'] :
    Nonempty ((LocallyDiscrete.symmetricMonoidalTransformation τ).Modification
      (LocallyDiscrete.symmetricMonoidalTransformation τ')) ↔ τ = τ' := by
  constructor
  · rintro ⟨μ⟩
    ext X
    have h := (μ.app ⟨X⟩).1.1
    rwa [LocallyDiscrete.symmetricMonoidalTransformation_app_as,
      LocallyDiscrete.symmetricMonoidalTransformation_app_as] at h
  · rintro rfl
    exact ⟨idModification _⟩

end LocallyDiscrete

end CategoryTheory.Bicategory.SymmetricModificationSanity
