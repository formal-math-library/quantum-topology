/-
Tensor constraints given by sign-valued two-variable functions in the model of integers with
multiplied values.
-/
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.Bicategory.IdentityTransformation
import Canon.Lemmas.Bicategory.ProductModel

/-!
# Cochains as tensor constraints

For `f : ℤ → ℤ → ℤ` with values `±1`, `ProductModel.cochainData f` is the monoidal transformation
data on the identity transformation of the identity homomorphism whose tensor constraint at
`a`, `b` has the value `f a b` and whose unit constraint has the value `1`.

* `ProductModel.mbta1_cochainData_iff`: (MBTA1) says that `f` is a 2-cocycle.
* `ProductModel.mbta2_cochainData_iff`, `ProductModel.mbta3_cochainData_iff`: (MBTA2) and
  (MBTA3) say that `f` is normalised on either side.
* `ProductModel.spike`: the function that is `-1` at `(1, 1)` only. It is normalised and
  satisfies the cocycle identity at every triple `(a, a, a)`, but is not a cocycle.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ProductModel

/-- The identity monoidal homomorphism of the model. -/
def modelHom : MonoidalHomomorphism prodSym.monoidal prodSym.monoidal where
  __ := SymBicatId.monoidalId pU
  hta1 := SymBicatId.monoidalId_hta1 prodSym.monoidal
  hta2 := SymBicatId.monoidalId_hta2 prodSym.monoidal

/-- An invertible 2-cell of the model whose value squares to `1`. -/
def involIso {a b : PModel} {f g : a ⟶ b} (h : deg f = deg g) (s : ℤ) (hs : s * s = 1) : f ≅ g :=
  ⟨cell h s, cell h.symm s, hom₂_ext hs, hom₂_ext hs⟩

/-- The monoidal transformation data on the identity transformation with tensor constraint `f`
and unit constraint `1`. -/
def cochainData (f : ℤ → ℤ → ℤ) (hf : ∀ a b, f a b * f a b = 1) :
    MonoidalTransformationData modelHom.toMonoidalHomomorphismData
      modelHom.toMonoidalHomomorphismData where
  toStrongTrans := Pseudofunctor.StrongTrans.id modelHom.toPseudofunctor
  tensorMod A B := involIso rfl (f A.n B.n) (hf _ _)
  tensorMod_naturality {A B A' B'} g h := by
    apply hom₂_ext
    show f A'.n B'.n * (1 * 1 * 1 * 1) = 1 * 1 * f A.n B.n
    rw [(PCell₁.eq g), (PCell₁.eq h)]
    simp
  unitMod := (SymBicatGeneral.idMTD modelHom.toMonoidalHomomorphismData).unitMod

/-- `⊗` multiplies the values of a pair of invertible 2-cells. -/
theorem val_map₂Iso {a b : PModel × PModel} {f g : a ⟶ b} (e : f ≅ g) :
    val (pS.tensor.map₂Iso e).hom = val e.hom.1 * val e.hom.2 ∧
      val (pS.tensor.map₂Iso e).inv = val e.inv.1 * val e.inv.2 :=
  ⟨rfl, rfl⟩

/-- The composition comparisons of `⊗` have value `1`. -/
theorem val_mapComp {a b c : PModel × PModel} (f : a ⟶ b) (g : b ⟶ c) :
    val (pS.tensor.mapComp f g).hom = 1 ∧ val (pS.tensor.mapComp f g).inv = 1 :=
  ⟨rfl, rfl⟩

/-- The identity comparisons of `⊗` have value `1`. -/
theorem val_mapId (a : PModel × PModel) :
    val (pS.tensor.mapId a).hom = 1 ∧ val (pS.tensor.mapId a).inv = 1 :=
  ⟨rfl, rfl⟩

/-- The naturality cells of the associator have value `1`. -/
theorem val_assoc_naturality {a b : (PModel × PModel) × PModel} (f : a ⟶ b) :
    val (pS.associator.hom.naturality f).hom = 1 ∧
      val (pS.associator.hom.naturality f).inv = 1 :=
  ⟨rfl, rfl⟩

/-- The unit of the associator has value `1`. -/
theorem val_assoc_unit (a : (PModel × PModel) × PModel) :
    val (pS.associator.unit.inv.as.app a) = 1 :=
  rfl

/-- The counit of the associator has value `1`. -/
theorem val_assoc_counit (A B C : PModel) : val (pS.assocCounitIso A B C).hom = 1 :=
  rfl

/-- The cell `ω` of the identity homomorphism has value `1`. -/
theorem val_modelHom_ω (A B C : PModel) :
    val (modelHom.ω A B C).hom = 1 ∧ val (modelHom.ω A B C).inv = 1 :=
  ⟨rfl, rfl⟩

/-- The cells `γ` and `δ` of the identity homomorphism have value `1`. -/
theorem val_modelHom_γ_δ (A : PModel) :
    (val (modelHom.γ A).hom = 1 ∧ val (modelHom.γ A).inv = 1) ∧
      (val (modelHom.δ A).hom = 1 ∧ val (modelHom.δ A).inv = 1) :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The naturality cells of the unitors have value `1`. -/
theorem val_unitor_naturality {a b : PModel} (f : a ⟶ b) :
    (val (pU.lNat f).hom = 1 ∧ val (pU.lNat f).inv = 1) ∧
      (val (pU.rNat f).hom = 1 ∧ val (pU.rNat f).inv = 1) :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

section Cochain

variable (f : ℤ → ℤ → ℤ) (hf : ∀ a b, f a b * f a b = 1)

/-- The tensor constraint of `cochainData f` has the values of `f`. -/
theorem val_cochainData_tensorMod (A B : PModel) :
    val ((cochainData f hf).tensorMod A B).hom = f A.n B.n :=
  rfl

/-- The unit constraint of `cochainData f` has value `1`. -/
theorem val_cochainData_unitMod : val (cochainData f hf).unitMod.hom = 1 :=
  rfl

/-- The naturality cells of `cochainData f` have value `1`. -/
theorem val_cochainData_naturality {A B : PModel} (g : A ⟶ B) :
    val ((cochainData f hf).naturality g).hom = 1 ∧
      val ((cochainData f hf).naturality g).inv = 1 :=
  ⟨rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- (MBTA1) for `cochainData f` at three objects is the cocycle identity of `f` at their
integers. -/
theorem mbta1_cochainData_at_iff (A B C : PModel) :
    ((cochainData f hf).mbta1a A B C).hom = ((cochainData f hf).mbta1b A B C).hom ↔
      f A.n B.n * f (A.n + B.n) C.n = f B.n C.n * f A.n (B.n + C.n) := by
  refine Iff.trans ⟨congrArg val, hom₂_ext⟩ (Iff.of_eq ?_)
  simp only [MonoidalTransformationData.mbta1a, MonoidalTransformationData.mbta1b,
    TensorComparison.mbta1a, TensorComparison.mbta1b, TensorComparison.splitTensorMod,
    MonoidalHomomorphism.toMonoidalHomomorphismData,
    MonoidalTransformationData.splitTensorMod, TensorAssociator.tensorIso3,
    TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, TensorAssociator.tensorIdIso,
    TensorAssociator.assocNat, TensorAssociator.assocUnitIso, idNat, tensorator,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.prod_hom, val_comp, val_whiskerLeft, val_whiskerRight, val_associator, val_leftUnitor,
    val_rightUnitor, val_map₂Iso, val_mapComp, val_mapId, val_assoc_naturality,
    val_assoc_unit, val_assoc_counit, val_modelHom_ω,
    val_cochainData_tensorMod, val_cochainData_naturality, prod_comp,
    one_mul, mul_one]
  rfl

/-- (MBTA1) for `cochainData f` says that `f` is a 2-cocycle. -/
theorem mbta1_cochainData_iff :
    (cochainData f hf).MBTA1 ↔ ∀ a b c, f a b * f (a + b) c = f b c * f a (b + c) :=
  ⟨fun h a b c => (mbta1_cochainData_at_iff f hf ⟨a⟩ ⟨b⟩ ⟨c⟩).1 (h ⟨a⟩ ⟨b⟩ ⟨c⟩),
    fun h A B C => (mbta1_cochainData_at_iff f hf A B C).2 (h _ _ _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- (MBTA2) for `cochainData f` says that `f` is `1` when its left argument is `0`. -/
theorem mbta2_cochainData_iff : (cochainData f hf).MBTA2 ↔ ∀ a, f 0 a = 1 := by
  have key : ∀ A : PModel,
      ((cochainData f hf).mbta2a A).hom = ((cochainData f hf).mbta2b A).hom ↔ f 0 A.n = 1 := by
    intro A
    refine Iff.trans ⟨congrArg val, hom₂_ext⟩ (Iff.of_eq ?_)
    simp only [MonoidalTransformationData.mbta2a, MonoidalTransformationData.mbta2b,
      TensorComparison.mbta2a, TensorComparison.mbta2b, TensorComparison.splitTensorMod,
      MonoidalHomomorphism.toMonoidalHomomorphismData,
      MonoidalTransformationData.splitTensorMod,
      TensorAssociator.tensorNat, TensorAssociator.tensorHomIso,
      idNat, tensorator,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.prod_hom, val_comp, val_whiskerLeft, val_whiskerRight, val_associator, val_leftUnitor,
      val_rightUnitor, val_map₂Iso, val_mapComp,
      val_modelHom_γ_δ, val_unitor_naturality,
      val_cochainData_tensorMod, val_cochainData_unitMod, val_cochainData_naturality, prod_comp,
      one_mul, mul_one]
    rfl
  exact ⟨fun h a => (key ⟨a⟩).1 (h ⟨a⟩), fun h A => (key A).2 (h _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- (MBTA3) for `cochainData f` says that `f` is `1` when its right argument is `0`. -/
theorem mbta3_cochainData_iff : (cochainData f hf).MBTA3 ↔ ∀ a, f a 0 = 1 := by
  have key : ∀ A : PModel,
      ((cochainData f hf).mbta3a A).hom = ((cochainData f hf).mbta3b A).hom ↔ f A.n 0 = 1 := by
    intro A
    refine Iff.trans ⟨congrArg val, hom₂_ext⟩ (Iff.of_eq ?_)
    simp only [MonoidalTransformationData.mbta3a, MonoidalTransformationData.mbta3b,
      TensorComparison.mbta3a, TensorComparison.mbta3b, TensorComparison.splitTensorMod,
      MonoidalHomomorphism.toMonoidalHomomorphismData,
      MonoidalTransformationData.splitTensorMod,
      TensorAssociator.tensorNat, TensorAssociator.tensorHomIso,
      idNat, tensorator,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.prod_hom, val_comp, val_whiskerLeft, val_whiskerRight, val_associator, val_leftUnitor,
      val_rightUnitor, val_map₂Iso, val_mapComp,
      val_modelHom_γ_δ, val_unitor_naturality,
      val_cochainData_tensorMod, val_cochainData_unitMod, val_cochainData_naturality, prod_comp,
      one_mul, mul_one]
    show (1 * f A.n 0 = 1) = (f A.n 0 = 1)
    rw [one_mul]
  exact ⟨fun h a => (key ⟨a⟩).1 (h ⟨a⟩), fun h A => (key A).2 (h _)⟩

/-- `cochainData f` is a monoidal transformation exactly when `f` is a normalised 2-cocycle. -/
theorem isMonoidalTransformation_cochainData_iff :
    (cochainData f hf).IsMonoidalTransformation ↔
      (∀ a b c, f a b * f (a + b) c = f b c * f a (b + c)) ∧
        (∀ a, f 0 a = 1) ∧ ∀ a, f a 0 = 1 :=
  ⟨fun h => ⟨(mbta1_cochainData_iff f hf).1 h.mbta1, (mbta2_cochainData_iff f hf).1 h.mbta2,
      (mbta3_cochainData_iff f hf).1 h.mbta3⟩,
    fun h => ⟨(mbta1_cochainData_iff f hf).2 h.1, (mbta2_cochainData_iff f hf).2 h.2.1,
      (mbta3_cochainData_iff f hf).2 h.2.2⟩⟩

end Cochain

section Spike

/-- The function that is `-1` at `(1, 1)` and `1` elsewhere. -/
def spike (a b : ℤ) : ℤ := if a = 1 ∧ b = 1 then -1 else 1

/-- The spike squares to `1`. -/
theorem spike_mul_self (a b : ℤ) : spike a b * spike a b = 1 := by
  unfold spike; split_ifs <;> norm_num

/-- The spike is normalised on the left. -/
theorem spike_zero_left (a : ℤ) : spike 0 a = 1 := by simp [spike]

/-- The spike is normalised on the right. -/
theorem spike_zero_right (a : ℤ) : spike a 0 = 1 := by simp [spike]

/-- The spike satisfies the cocycle identity at every triple of equal integers. -/
theorem spike_cocycle_diagonal (a : ℤ) :
    spike a a * spike (a + a) a = spike a a * spike a (a + a) := by
  have h₁ : a + a ≠ 1 := by omega
  simp [spike, h₁]

/-- The spike is not a cocycle: the identity fails at `(1, 1, 2)`. -/
theorem not_spike_cocycle : ¬ ∀ a b c, spike a b * spike (a + b) c = spike b c * spike a (b + c) :=
  fun h => absurd (h 1 1 2) (by decide)

/-- The transformation data of the spike satisfy (MBTA2) and (MBTA3) and violate (MBTA1). -/
theorem spike_mbta :
    ¬ (cochainData spike spike_mul_self).MBTA1 ∧ (cochainData spike spike_mul_self).MBTA2 ∧
      (cochainData spike spike_mul_self).MBTA3 :=
  ⟨fun h => not_spike_cocycle ((mbta1_cochainData_iff spike spike_mul_self).1 h),
    (mbta2_cochainData_iff spike spike_mul_self).2 spike_zero_left,
    (mbta3_cochainData_iff spike spike_mul_self).2 spike_zero_right⟩

end Spike

end CategoryTheory.Bicategory.ProductModel
