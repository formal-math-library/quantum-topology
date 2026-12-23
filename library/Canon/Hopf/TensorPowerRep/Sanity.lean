/-
Tests for tensor powers of a representation.
-/
import Canon.Hopf.TensorPowerRep
import Canon.BraidRep.Homological.GenericVerma
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.TensorAction
import Canon.QuantumGroup.GlVector
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for tensor powers of a representation

The zeroth power is the counit and the first is the representation; a group-like element acts
diagonally; a skew-primitive element of the square acts through its coproduct, and an example in
`U_q(gl_2)` shows the order of the factors.
-/

namespace Hopf.TensorPowerRepSanity

open scoped TensorProduct
open PiTensorProduct Coalgebra

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V] (ρ : A →ₐ[R] Module.End R V)

/-- The empty tensor is scaled by the counit. -/
theorem zero_tprod (a : A) (f : Fin 0 → V) :
    tensorPowerRep ρ 0 a (tprod R f) = Coalgebra.counit (R := R) a • tprod R f := by
  simp [tensorPowerRep, LinearEquiv.conjAlgEquiv_apply, trivialRep, isEmptyEquiv,
    Subsingleton.elim (fun a : Fin 0 => (isEmptyElim a : V)) f]

/-- One step of the recursion on pure tensors: `a` acts on `f ⊗ w` as the image of `Δ a`. -/
theorem succ_tprod (n : ℕ) (a : A) (f : Fin n → V) (w : V) :
    tensorPowerRep ρ (n + 1) a (tprod R (Fin.snoc f w)) =
      ((TensorProduct.congr (LinearEquiv.refl R _) (subsingletonEquiv (0 : Fin 1)).symm).trans
          TensorPower.mulEquiv)
        (tensorRep (tensorPowerRep ρ n) ρ a (tprod R f ⊗ₜ[R] w)) := by
  have h : ((TensorProduct.congr (LinearEquiv.refl R _) (subsingletonEquiv (0 : Fin 1)).symm).trans
      (TensorPower.mulEquiv (R := R) (M := V))) (tprod R f ⊗ₜ[R] w) =
        tprod R (Fin.snoc f w) := by
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      subsingletonEquiv_symm_apply', ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
    exact congrArg _ (Fin.append_right_eq_snoc f fun _ => w)
  rw [tensorPowerRep, AlgHom.comp_apply, ← h]
  simp [LinearEquiv.conjAlgEquiv_apply]

/-- A group-like element acts on every factor. -/
theorem groupLike_tprod {g : A} (hg : IsGroupLikeElem R g) :
    ∀ (n : ℕ) (f : Fin n → V),
      tensorPowerRep ρ n g (tprod R f) = tprod R fun i => ρ g (f i)
  | 0, f => by
    rw [zero_tprod, hg.counit_eq_one, one_smul]
    exact congrArg _ (Subsingleton.elim _ _)
  | n + 1, f => by
    conv_lhs => rw [← Fin.snoc_init_self f]
    rw [succ_tprod, tensorRep_of_isGroupLikeElem _ _ hg, TensorProduct.map_tmul,
      groupLike_tprod hg n, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, subsingletonEquiv_symm_apply', ← TensorPower.gMul_def,
      TensorPower.tprod_mul_tprod]
    refine congrArg _ ((Fin.append_right_eq_snoc _ _).trans (funext fun i => ?_))
    cases i using Fin.lastCases <;> simp [Fin.init]

/-- The first power is the representation. -/
theorem one_tprod (a : A) (v : V) :
    tensorPowerRep ρ 1 a (tprod R ![v]) = tprod R ![ρ a v] := by
  have hv : ∀ u : V, (![u] : Fin 1 → V) = Fin.snoc (Fin.elim0) u := fun u => by
    funext i
    fin_cases i
    rfl
  rw [hv, succ_tprod, tensorRep_eq_sum]
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul, zero_tprod, TensorProduct.smul_tmul,
    ← TensorProduct.tmul_sum]
  have hs : ∑ i ∈ (ℛ R a).index,
      Coalgebra.counit (R := R) ((ℛ R a).left i) •
        ρ ((ℛ R a).right i) v = ρ a v := by
    have h := congrArg (fun x => ρ x v)
      (Coalgebra.sum_counit_smul (ℛ R a))
    simpa [map_sum, LinearMap.sum_apply] using h
  rw [hs, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    subsingletonEquiv_symm_apply', ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod,
    Fin.append_right_eq_snoc, hv]

/-- On the square, an element with `Δ x = x ⊗ g + 1 ⊗ x` acts as `ρ x ⊗ ρ g + 1 ⊗ ρ x`. -/
theorem two_tprod_skewPrimitive {g x : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) (v w : V) :
    tensorPowerRep ρ 2 x (tprod R ![v, w]) =
      tprod R ![ρ x v, ρ g w] + tprod R ![v, ρ x w] := by
  have hv : ∀ a b : V, (![a, b] : Fin 2 → V) = Fin.snoc ![a] b := fun a b => by
    funext i
    fin_cases i <;> rfl
  rw [hv, succ_tprod, tensorRep_of_comul_eq _ _ hx, LinearMap.add_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul, one_tprod, map_add]
  simp only [LinearMap.id_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, subsingletonEquiv_symm_apply', ← TensorPower.gMul_def,
    TensorPower.tprod_mul_tprod, Fin.append_right_eq_snoc, hv]

open QuantumGroup in
/-- In `U_q(gl_2)` at `q = 2`, `E` sends `v_2 ⊗ v_2` to `q⁻¹ v_1 ⊗ v_2 + v_2 ⊗ v_1`: the factor
on the right of the one on which `E` acts is scaled by `K_1 K_2⁻¹`. -/
theorem gl_two_square (hq : (Units.mk0 (2 : ℚ) two_ne_zero) ^ 2 ≠ 1) :
    tensorPowerRep (glVectorRep (Units.mk0 (2 : ℚ) two_ne_zero) 2 hq) 2
        (Uq.E ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (glLattice 2) 0)
        (tprod ℚ ![Pi.single 1 1, Pi.single 1 1]) =
      (2 : ℚ)⁻¹ • tprod ℚ ![Pi.single 0 1, Pi.single 1 1] +
        tprod ℚ ![Pi.single 1 1, Pi.single 0 1] := by
  have hE : glVectorRep (Units.mk0 (2 : ℚ) two_ne_zero) 2 hq
      (Uq.E ℚ _ (glLattice 2) 0) (Pi.single 1 1) = Pi.single 0 1 := by
    ext a
    fin_cases a <;> simp [glVectorRep, Matrix.mulVec_single]
  have hK : glVectorRep (Units.mk0 (2 : ℚ) two_ne_zero) 2 hq
      (Uq.K ℚ _ (glLattice 2) ((glLattice 2).root 0)) (Pi.single 1 1) =
        (2 : ℚ)⁻¹ • Pi.single 1 1 := by
    ext a
    have hr : (glLattice 2).root 0 = ![1, -1] := by decide
    rw [hr]
    fin_cases a <;> simp [glVectorRep, Matrix.mulVec_single]
  rw [two_tprod_skewPrimitive _ (g := Uq.K ℚ _ (glLattice 2) ((glLattice 2).root 0))
    (by rw [Uq.comul_apply, Uq.comul_E]), hE, hK]
  have hu : ![Pi.single 0 1, (2 : ℚ)⁻¹ • (Pi.single 1 1 : Fin 2 → ℚ)] =
      Function.update ![Pi.single 0 1, (Pi.single 1 1 : Fin 2 → ℚ)] 1
        ((2 : ℚ)⁻¹ • Pi.single 1 1) := by
    funext i
    fin_cases i <;> simp
  rw [hu, MultilinearMap.map_update_smul]
  congr 3
  funext i
  fin_cases i <;> simp

open QuantumGroup in
/-- The tensor powers of the generic Verma module of quantum `sl₂` are the tensor powers of its
representation. -/
theorem genericVerma_powRep_eq {k : Type*} [Field k] (q s : kˣ) :
    ∀ n : ℕ, GenericVerma.powRep q s n = tensorPowerRep (GenericVerma.rep q s) n :=
  fun _ => rfl

end Hopf.TensorPowerRepSanity
