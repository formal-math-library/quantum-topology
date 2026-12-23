import Canon.ClassicalLanglands.LieRinehartDeRham
import Mathlib.Algebra.Lie.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Cartan's formulas for the cochains of a Lie algebra

Let `L` be a Lie algebra over a field `k` and `V` an `L`-module. The alternating maps from `L` to
`V` carry the differential of Chevalley and Eilenberg, the contractions by the elements of `L` and
the Lie derivatives. A group `K` that acts on `L` and `V` compatibly acts on these forms too.

For the functions `V` on a group with Lie algebra `L` these are the differential forms on the group,
written in the frame of invariant vector fields.
-/

noncomputable section

open AlternatingMap ClassicalLanglands

namespace ComplementaryLemmas.EquivariantForms

variable {k : Type*} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]

variable (k L) in
/-- The Lie algebra annihilates the constants. -/
@[reducible]
def constantAction : LieRingModule L k where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

attribute [local instance] constantAction

/-- A Lie algebra over a field, with the trivial action on the field, is a Lie–Rinehart ring. -/
theorem lieRinehartRing_constantAction : LieRinehartRing k L where
  lie_smul_eq_mul' _ _ _ := (mul_zero _).symm
  leibniz_mul_right' _ _ _ := by simp [Bracket.bracket]
  leibniz_smul_right' x y a := by simp [Bracket.bracket]

attribute [local instance] lieRinehartRing_constantAction

variable {V : Type*} [AddCommGroup V] [Module k V]

variable (k V) in
/-- The contraction of forms with an element of `L`. -/
def contraction (p : ℕ) : L →ₗ[k] (L [⋀^Fin (p + 1)]→ₗ[k] V) →ₗ[k] L [⋀^Fin p]→ₗ[k] V :=
  curryLeftLinearMap.flip

/-- Two contractions anticommute. -/
theorem contraction_contraction (p : ℕ) (x y : L) (θ : L [⋀^Fin (p + 2)]→ₗ[k] V) :
    contraction k V p x (contraction k V (p + 1) y θ) +
      contraction k V p y (contraction k V (p + 1) x θ) = 0 := by
  have h := θ.curryLeft_same (x + y)
  rw [map_add θ.curryLeft, curryLeft_add, LinearMap.add_apply, map_add, map_add, curryLeft_same,
    curryLeft_same, zero_add, add_zero, add_comm] at h
  exact h

variable [LieRingModule L V] [LieModule k L V]

/-- A module over a Lie algebra is a flat connection. -/
theorem isFlatConnection_lieModule : IsFlatConnection k L V where
  smul_lie a x v := smul_lie a x v
  lie_smul x a v := by
    change ⁅x, a • v⁆ = (0 : k) • v + a • ⁅x, v⁆
    rw [lie_smul, zero_smul, zero_add]

attribute [local instance] isFlatConnection_lieModule

variable (V) in
/-- The Lie derivative of forms with values in `V`. -/
def lieDerivative (p : ℕ) (x : L) : Module.End k (L [⋀^Fin p]→ₗ[k] V) where
  toFun := DeRhamForm.lieDeriv p x
  map_add' := map_add _
  map_smul' a θ := by
    refine (DeRhamForm.lieDeriv_smul p x a θ).trans ?_
    change (0 : k) • θ + _ = _
    rw [zero_smul, zero_add]
    rfl

/-- In degree zero the Lie derivative is the action. -/
theorem lieDerivative_zero_apply (x : L) (θ : L [⋀^Fin 0]→ₗ[k] V) :
    lieDerivative V 0 x θ ![] = ⁅x, θ ![]⁆ :=
  DeRhamForm.lieDeriv_zero_apply x θ

variable (k L V) in
/-- The differential of forms with values in `V`. -/
def differential (p : ℕ) : (L [⋀^Fin p]→ₗ[k] V) →ₗ[k] L [⋀^Fin (p + 1)]→ₗ[k] V where
  toFun := DeRhamForm.diff p
  map_add' := map_add _
  map_smul' a θ := by
    induction p with
    | zero =>
      refine ext_curryLeft fun x => ?_
      rw [DeRhamForm.curryLeft_diff_zero, curryLeft_smul, LinearMap.smul_apply,
        RingHom.id_apply, DeRhamForm.curryLeft_diff_zero]
      exact (lieDerivative V 0 x).map_smul a θ
    | succ p ih =>
      refine ext_curryLeft fun x => ?_
      rw [DeRhamForm.curryLeft_diff, curryLeft_smul, curryLeft_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, RingHom.id_apply, DeRhamForm.curryLeft_diff, ih, smul_sub]
      exact congrArg (· - _) ((lieDerivative V (p + 1) x).map_smul a θ)

/-- The differential of a differential is zero. -/
theorem differential_differential (p : ℕ) (θ : L [⋀^Fin p]→ₗ[k] V) :
    differential k L V (p + 1) (differential k L V p θ) = 0 :=
  DeRhamForm.diff_diff p θ

/-- Cartan's formula in degree zero. -/
theorem contraction_differential_zero (x : L) (θ : L [⋀^Fin 0]→ₗ[k] V) :
    contraction k V 0 x (differential k L V 0 θ) = lieDerivative V 0 x θ :=
  DeRhamForm.curryLeft_diff_zero x θ

/-- Cartan's formula: the Lie derivative is the commutator of the differential and the
contraction. -/
theorem contraction_differential (p : ℕ) (x : L) (θ : L [⋀^Fin (p + 1)]→ₗ[k] V) :
    contraction k V (p + 1) x (differential k L V (p + 1) θ) +
      differential k L V p (contraction k V p x θ) = lieDerivative V (p + 1) x θ := by
  exact (congrArg (· + _) (DeRhamForm.curryLeft_diff p x θ)).trans (sub_add_cancel _ _)

/-- The commutator of a Lie derivative and a contraction. -/
theorem lieDerivative_contraction (p : ℕ) (x y : L) (θ : L [⋀^Fin (p + 1)]→ₗ[k] V) :
    lieDerivative V p x (contraction k V p y θ) -
      contraction k V p y (lieDerivative V (p + 1) x θ) = contraction k V p ⁅x, y⁆ θ :=
  (congrArg (_ - ·) (DeRhamForm.curryLeft_lieDeriv p x y θ)).trans (sub_sub_cancel _ _)

end ComplementaryLemmas.EquivariantForms
