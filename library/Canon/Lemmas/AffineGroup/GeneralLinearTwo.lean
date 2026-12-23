import Canon.Lemmas.AffineGroup.InfinitesimalAction
import Canon.Lemmas.Hopf.GeneralLinearTwo
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# The exchange tensor of `GL₂`

The Lie algebra of `GL₂` contains the four forms `elementary i l`, the derivatives at the unit
matrix in the direction of the elementary matrices.  The sum of the `elementary i l ⊗ elementary
l i` is symmetric and fixed by the group, and on the square of the standard representation it
acts by exchanging the two factors.

That it is fixed is checked with invariant vector fields: a point derivation gives two
derivations of the coordinate ring, one for translation on each side, and two derivations of the
coordinate ring of `GL₂` agree once they agree on the matrix entries.

## Main definitions

* `AffineGroup.GLTwo.elementary i l`: the elementary element of the Lie algebra.
* `AffineGroup.GLTwo.exchange`: the symmetric fixed tensor.
* `AffineGroup.GLTwo.standardRep`: the standard representation.
-/

open Coalgebra WithConv
open scoped TensorProduct

universe u v

noncomputable section

namespace AffineGroup

section Fields

variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Bialgebra k O]

/-- The derivation `a ↦ ∑ a₁ D(a₂)` of the coordinate ring given by a point derivation `D`. -/
def leftField (D : lieAlgebra k O) : Derivation k O O :=
  Derivation.mk'
    (toConv (LinearMap.id : O →ₗ[k] O) * toConv (Algebra.linearMap k O ∘ₗ D.1.ofConv)).ofConv
    fun a b => by
      have hε : ∀ c : O, LinearMap.mul' k O (TensorProduct.map LinearMap.id
          (Algebra.linearMap k O ∘ₗ counit) (comul c)) = c := fun c =>
        LinearMap.congr_fun (congrArg WithConv.ofConv
          (mul_one (toConv (LinearMap.id : O →ₗ[k] O)))) c
      have key : ∀ z w : O ⊗[k] O,
          LinearMap.mul' k O (TensorProduct.map LinearMap.id
              (Algebra.linearMap k O ∘ₗ D.1.ofConv) (z * w)) =
            LinearMap.mul' k O (TensorProduct.map LinearMap.id
                (Algebra.linearMap k O ∘ₗ counit) z) *
              LinearMap.mul' k O (TensorProduct.map LinearMap.id
                (Algebra.linearMap k O ∘ₗ D.1.ofConv) w) +
            LinearMap.mul' k O (TensorProduct.map LinearMap.id
                (Algebra.linearMap k O ∘ₗ counit) w) *
              LinearMap.mul' k O (TensorProduct.map LinearMap.id
                (Algebra.linearMap k O ∘ₗ D.1.ofConv) z) := by
        intro z w
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z z' h h' => simp only [add_mul, map_add, mul_add, h, h']; ring
        | tmul p q =>
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add w w' h h' => simp only [add_mul, map_add, mul_add, h, h']; ring
          | tmul p' q' =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
              LinearMap.mul'_apply, LinearMap.comp_apply, LinearMap.id_apply,
              Algebra.linearMap_apply, D.2 q q', map_add, map_mul]
            ring
      have h := key (comul a) (comul b)
      rw [hε, hε, ← Bialgebra.comul_mul] at h
      exact h

/-- The derivation `a ↦ ∑ D(a₁) a₂` of the coordinate ring given by a point derivation `D`. -/
def rightField (D : lieAlgebra k O) : Derivation k O O :=
  Derivation.mk'
    (toConv (Algebra.linearMap k O ∘ₗ D.1.ofConv) * toConv (LinearMap.id : O →ₗ[k] O)).ofConv
    fun a b => by
      have hε : ∀ c : O, LinearMap.mul' k O (TensorProduct.map
          (Algebra.linearMap k O ∘ₗ counit) LinearMap.id (comul c)) = c := fun c =>
        LinearMap.congr_fun (congrArg WithConv.ofConv
          (one_mul (toConv (LinearMap.id : O →ₗ[k] O)))) c
      have key : ∀ z w : O ⊗[k] O,
          LinearMap.mul' k O (TensorProduct.map (Algebra.linearMap k O ∘ₗ D.1.ofConv)
              LinearMap.id (z * w)) =
            LinearMap.mul' k O (TensorProduct.map (Algebra.linearMap k O ∘ₗ counit)
                LinearMap.id z) *
              LinearMap.mul' k O (TensorProduct.map (Algebra.linearMap k O ∘ₗ D.1.ofConv)
                LinearMap.id w) +
            LinearMap.mul' k O (TensorProduct.map (Algebra.linearMap k O ∘ₗ counit)
                LinearMap.id w) *
              LinearMap.mul' k O (TensorProduct.map (Algebra.linearMap k O ∘ₗ D.1.ofConv)
                LinearMap.id z) := by
        intro z w
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z z' h h' => simp only [add_mul, map_add, mul_add, h, h']; ring
        | tmul p q =>
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add w w' h h' => simp only [add_mul, map_add, mul_add, h, h']; ring
          | tmul p' q' =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
              LinearMap.mul'_apply, LinearMap.comp_apply, LinearMap.id_apply,
              Algebra.linearMap_apply, D.2 p p', map_add, map_mul]
            ring
      have h := key (comul a) (comul b)
      rw [hε, hε, ← Bialgebra.comul_mul] at h
      exact h

theorem leftField_apply (D : lieAlgebra k O) (a : O) :
    leftField D a = LinearMap.mul' k O
      (TensorProduct.map LinearMap.id (Algebra.linearMap k O ∘ₗ D.1.ofConv) (comul a)) :=
  rfl

theorem rightField_apply (D : lieAlgebra k O) (a : O) :
    rightField D a = LinearMap.mul' k O
      (TensorProduct.map (Algebra.linearMap k O ∘ₗ D.1.ofConv) LinearMap.id (comul a)) :=
  rfl

/-- The form of `D ⊗ E` times the multiplication is the product of the two right fields. -/
theorem pairForm_mul_mul'_apply (D E : lieAlgebra k O) (a b : O) :
    (toConv (Algebra.linearMap k O ∘ₗ (pairForm (D ⊗ₜ E)).ofConv) *
        toConv (LinearMap.mul' k O)).ofConv (a ⊗ₜ b) = rightField D a * rightField E b := by
  have key : ∀ x y : O ⊗[k] O,
      LinearMap.mul' k O (TensorProduct.map (Algebra.linearMap k O ∘ₗ (pairForm (D ⊗ₜ E)).ofConv)
        (LinearMap.mul' k O) (TensorProduct.tensorTensorTensorComm k O O O O (x ⊗ₜ y))) =
      LinearMap.mul' k O (TensorProduct.map (Algebra.linearMap k O ∘ₗ D.1.ofConv)
          LinearMap.id x) *
        LinearMap.mul' k O (TensorProduct.map (Algebra.linearMap k O ∘ₗ E.1.ofConv)
          LinearMap.id y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' h h' => simp only [TensorProduct.add_tmul, map_add, h, h', add_mul]
    | tmul p q =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h', mul_add]
      | tmul p' q' =>
        simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, LinearMap.comp_apply, LinearMap.id_apply,
          Algebra.linearMap_apply]
        rw [pairForm_tmul_tmul, map_mul]
        ring
  exact key (comul a) (comul b)

/-- The multiplication times the form of `D ⊗ E` is the product of the two left fields. -/
theorem mul'_mul_pairForm_apply (D E : lieAlgebra k O) (a b : O) :
    (toConv (LinearMap.mul' k O) *
        toConv (Algebra.linearMap k O ∘ₗ (pairForm (D ⊗ₜ E)).ofConv)).ofConv (a ⊗ₜ b) =
      leftField D a * leftField E b := by
  have key : ∀ x y : O ⊗[k] O,
      LinearMap.mul' k O (TensorProduct.map (LinearMap.mul' k O)
        (Algebra.linearMap k O ∘ₗ (pairForm (D ⊗ₜ E)).ofConv)
        (TensorProduct.tensorTensorTensorComm k O O O O (x ⊗ₜ y))) =
      LinearMap.mul' k O (TensorProduct.map LinearMap.id
          (Algebra.linearMap k O ∘ₗ D.1.ofConv) x) *
        LinearMap.mul' k O (TensorProduct.map LinearMap.id
          (Algebra.linearMap k O ∘ₗ E.1.ofConv) y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' h h' => simp only [TensorProduct.add_tmul, map_add, h, h', add_mul]
    | tmul p q =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h', mul_add]
      | tmul p' q' =>
        simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, LinearMap.comp_apply, LinearMap.id_apply,
          Algebra.linearMap_apply]
        rw [pairForm_tmul_tmul, map_mul]
        ring
  exact key (comul a) (comul b)

end Fields

namespace GLTwo

open HopfPoint (GLTwo)
open HopfPoint.GLTwo

variable (k : Type u) [Field k]

/-- The point `1 + ε Eᵢₗ` of `GL₂` over the dual numbers. -/
def tangentPoint (i l : Fin 2) : GLTwo k →ₐ[k] DualNumber k :=
  lift (fun a b => TrivSqZeroExt.inl (if a = b then 1 else 0) +
      TrivSqZeroExt.inr (if a = i ∧ b = l then 1 else 0))
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by
      simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr]
      simp))

theorem fst_tangentPoint (i l : Fin 2) (a : GLTwo k) :
    (tangentPoint k i l a).fst = counit (R := k) a := by
  have h : (TrivSqZeroExt.fstHom k k k).comp (tangentPoint k i l) =
      Bialgebra.counitAlgHom k (GLTwo k) :=
    algHom_ext fun a b => by
      rw [AlgHom.comp_apply, tangentPoint, lift_x, Bialgebra.counitAlgHom_apply, counit_x]
      simp only [TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
  exact AlgHom.congr_fun h a

/-- The element of the Lie algebra of `GL₂` of the elementary matrix `Eᵢₗ`. -/
def elementary (i l : Fin 2) : lieAlgebra k (GLTwo k) :=
  ⟨toConv ((TrivSqZeroExt.sndHom k k) ∘ₗ (tangentPoint k i l).toLinearMap), fun a b => by
    change (tangentPoint k i l (a * b)).snd = _
    rw [map_mul, TrivSqZeroExt.snd_mul]
    simp only [fst_tangentPoint]
    simp [mul_comm]⟩

theorem elementary_x (i l a b : Fin 2) :
    (elementary k i l).1.ofConv (x a b) = if a = i ∧ b = l then 1 else 0 := by
  change (tangentPoint k i l (x a b)).snd = _
  rw [tangentPoint, lift_x]
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

/-- The tensor `∑ Eᵢₗ ⊗ Eₗᵢ`. -/
def exchange : lieAlgebra k (GLTwo k) ⊗[k] lieAlgebra k (GLTwo k) :=
  ∑ i, ∑ l, elementary k i l ⊗ₜ elementary k l i

theorem comm_exchange :
    TensorProduct.comm k (lieAlgebra k (GLTwo k)) (lieAlgebra k (GLTwo k)) (exchange k) =
      exchange k := by
  simp only [exchange, map_sum, TensorProduct.comm_tmul]
  exact Finset.sum_comm

theorem rightField_elementary_x (i l a b : Fin 2) :
    rightField (elementary k i l) (x a b) = if a = i then x l b else 0 := by
  rw [rightField_apply, comul_x, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    Algebra.linearMap_apply, elementary_x, LinearMap.id_apply]
  fin_cases i <;> fin_cases l <;> fin_cases a <;> simp

theorem leftField_elementary_x (i l a b : Fin 2) :
    leftField (elementary k i l) (x a b) = if b = l then x a i else 0 := by
  rw [leftField_apply, comul_x, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    Algebra.linearMap_apply, elementary_x, LinearMap.id_apply]
  fin_cases i <;> fin_cases l <;> fin_cases b <;> simp

variable {k} in
/-- Derivations of the coordinate ring of `GL₂` that agree on the matrix entries are equal. -/
theorem derivation_ext {D D' : Derivation k (GLTwo k) (GLTwo k)}
    (h : ∀ a b, D (x a b) = D' (x a b)) : D = D' := by
  have hp : D.compAlgebraMap (MvPolynomial (Fin 2 × Fin 2) k) =
      D'.compAlgebraMap (MvPolynomial (Fin 2 × Fin 2) k) :=
    MvPolynomial.derivation_ext fun p => h p.1 p.2
  refine Derivation.ext fun z => ?_
  obtain ⟨⟨p, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (det k)) z
  have h1 : D (z * algebraMap _ (GLTwo k) (s : MvPolynomial (Fin 2 × Fin 2) k)) =
      D' (z * algebraMap _ (GLTwo k) (s : MvPolynomial (Fin 2 × Fin 2) k)) := by
    rw [hz]
    exact DFunLike.congr_fun hp p
  rw [Derivation.leibniz, Derivation.leibniz] at h1
  have hs : D (algebraMap _ (GLTwo k) (s : MvPolynomial (Fin 2 × Fin 2) k)) =
      D' (algebraMap _ (GLTwo k) (s : MvPolynomial (Fin 2 × Fin 2) k)) :=
    DFunLike.congr_fun hp (s : MvPolynomial (Fin 2 × Fin 2) k)
  rw [hs, add_right_inj, smul_eq_mul, smul_eq_mul] at h1
  exact (IsLocalization.map_units (GLTwo k) s).mul_left_cancel h1

theorem sum_fields (a b : GLTwo k) :
    (∑ i, ∑ l, rightField (elementary k i l) a * rightField (elementary k l i) b) =
      ∑ i, ∑ l, leftField (elementary k i l) a * leftField (elementary k l i) b := by
  have step : ∀ (c d : Fin 2) (b : GLTwo k),
      (∑ i, ∑ l, rightField (elementary k i l) (x c d) * rightField (elementary k l i) b) =
        ∑ i, ∑ l, leftField (elementary k i l) (x c d) * leftField (elementary k l i) b := by
    intro c d b
    have h : (∑ i, ∑ l, rightField (elementary k i l) (x c d) • rightField (elementary k l i)) =
        ∑ i, ∑ l, leftField (elementary k i l) (x c d) • leftField (elementary k l i) :=
      derivation_ext fun e f => by
        simp only [Fin.sum_univ_two, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
          rightField_elementary_x, leftField_elementary_x]
        fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> simp [mul_comm]
    simpa [Fin.sum_univ_two] using DFunLike.congr_fun h b
  have h : (∑ i, ∑ l, rightField (elementary k l i) b • rightField (elementary k i l)) =
      ∑ i, ∑ l, leftField (elementary k l i) b • leftField (elementary k i l) :=
    derivation_ext fun c d => by
      simpa [Fin.sum_univ_two, mul_comm] using step c d b
  simpa [Fin.sum_univ_two, mul_comm] using DFunLike.congr_fun h a

theorem isFixedTensor_exchange : IsFixedTensor (exchange k) := by
  have h : toConv (Algebra.linearMap k (GLTwo k) ∘ₗ (pairForm (exchange k)).ofConv) =
      ∑ i, ∑ l, toConv (Algebra.linearMap k (GLTwo k) ∘ₗ
        (pairForm (elementary k i l ⊗ₜ elementary k l i)).ofConv) := by
    refine WithConv.ofConv_injective (LinearMap.ext fun z => ?_)
    simp [exchange]
  refine WithConv.ofConv_injective (TensorProduct.ext' fun a b => ?_)
  rw [h]
  simp only [Finset.sum_mul, Finset.mul_sum, WithConv.ofConv_sum, LinearMap.sum_apply,
    pairForm_mul_mul'_apply, mul'_mul_pairForm_apply]
  exact sum_fields k a b

/-- The standard representation of `GL₂`, with `eⱼ ↦ ∑ eᵢ ⊗ xᵢⱼ`. -/
def standardRep : FDComod k (GLTwo k) where
  carrier := Fin 2 → k
  coact := (Pi.basisFun k (Fin 2)).constr k fun j =>
    ∑ i, Pi.basisFun k (Fin 2) i ⊗ₜ[k] x i j
  coassoc := (Pi.basisFun k (Fin 2)).ext fun j => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.constr_basis, map_sum,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, comul_x, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, TensorProduct.assoc_tmul]
    exact Finset.sum_comm
  counit := (Pi.basisFun k (Fin 2)).ext fun j => by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, Module.Basis.constr_basis, map_sum,
      LinearMap.lTensor_tmul, counit_x, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp

theorem infinitesimalAction_standardRep (i l j : Fin 2) :
    infinitesimalAction (standardRep k) (elementary k i l) (Pi.basisFun k (Fin 2) j) =
      if j = l then Pi.basisFun k (Fin 2) i else 0 := by
  change TensorProduct.rid k (Fin 2 → k) ((elementary k i l).1.ofConv.lTensor (Fin 2 → k)
    ((Pi.basisFun k (Fin 2)).constr k _ (Pi.basisFun k (Fin 2) j))) = _
  simp only [Module.Basis.constr_basis, map_sum, LinearMap.lTensor_tmul, elementary_x,
    TensorProduct.rid_tmul]
  fin_cases i <;> fin_cases l <;> fin_cases j <;> simp

/-- The exchange tensor acts on the square of the standard representation by the flip. -/
theorem pairAction_exchange (a b : Fin 2) :
    pairAction (GLTwo k) (standardRep k) (standardRep k) (exchange k)
        (Pi.basisFun k (Fin 2) a ⊗ₜ Pi.basisFun k (Fin 2) b) =
      Pi.basisFun k (Fin 2) b ⊗ₜ Pi.basisFun k (Fin 2) a := by
  have hmap : ∀ i l, TensorProduct.map (infinitesimalAction (standardRep k) (elementary k i l))
      (infinitesimalAction (standardRep k) (elementary k l i))
        (Pi.basisFun k (Fin 2) a ⊗ₜ Pi.basisFun k (Fin 2) b) =
      (infinitesimalAction (standardRep k) (elementary k i l) (Pi.basisFun k (Fin 2) a)) ⊗ₜ[k]
        (infinitesimalAction (standardRep k) (elementary k l i) (Pi.basisFun k (Fin 2) b)) :=
    fun _ _ => rfl
  simp only [exchange, map_sum, LinearMap.sum_apply, pairAction_tmul]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => (hmap i l).trans
    (congrArg₂ (· ⊗ₜ[k] ·) (infinitesimalAction_standardRep k i l a)
      (infinitesimalAction_standardRep k l i b))).trans ?_
  change (∑ i : Fin 2, ∑ l : Fin 2,
      (if a = l then Pi.basisFun k (Fin 2) i else 0 : Fin 2 → k) ⊗ₜ[k]
        (if b = i then Pi.basisFun k (Fin 2) l else 0 : Fin 2 → k)) =
    (Pi.basisFun k (Fin 2) b ⊗ₜ[k] Pi.basisFun k (Fin 2) a : (Fin 2 → k) ⊗[k] (Fin 2 → k))
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]

end GLTwo

end AffineGroup
