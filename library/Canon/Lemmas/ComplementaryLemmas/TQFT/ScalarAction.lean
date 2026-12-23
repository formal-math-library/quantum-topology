/-
Actions of the integers on the modules of a topological field theory by scalars.
-/
import Canon.Lemmas.Bordism.Colouring
import Mathlib.RepresentationTheory.Basic

/-!
# Actions by scalars on the modules of a theory

A unit `c` of a commutative ring gives an action of the group of the integers on every module, in
which the integer `n` multiplies by `c ^ n`.  So a family of units, one for every closed manifold,
gives a family of actions on the modules of a topological field theory.  Two such families are used
as test cases for symmetries of theories: the constant ones, which respect every linear map, and
the number of colourings of a manifold with two colours, which is multiplicative for disjoint
unions and is `1` on the empty manifold and `2` on a connected one.

## Main definitions

* `ComplementaryLemmas.scalarAction c V`: the action of the integers on `V` by the powers of `c`.
* `ComplementaryLemmas.colouringNumber S`: the number of colourings of `S` with two colours, a unit of the
  rational numbers.
-/

open BordismB CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas

section

variable {k : Type*} [CommRing k]

/-- The action of the group of the integers, written multiplicatively, on a module by the powers of
a unit `c`: the integer `n` multiplies by `c ^ n`. -/
def scalarAction (c : kˣ) (V : Type*) [AddCommGroup V] [Module k V] :
    Representation k (Multiplicative ℤ) V :=
  ((algebraMap k (Module.End k V)).toMonoidHom.comp (Units.coeHom k)).comp (zpowersHom kˣ c)

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The values of the action by the powers of a unit. -/
theorem scalarAction_apply (c : kˣ) (n : Multiplicative ℤ) (v : V) :
    scalarAction c V n v = ((c ^ n.toAdd : kˣ) : k) • v :=
  rfl

/-- The generator multiplies by the unit. -/
theorem scalarAction_ofAdd_one (c : kˣ) (v : V) :
    scalarAction c V (Multiplicative.ofAdd 1) v = (c : k) • v := by
  rw [scalarAction_apply, toAdd_ofAdd, zpow_one]

/-- Every linear map commutes with the multiplications by the powers of a unit. -/
theorem apply_scalarAction {W : Type*} [AddCommGroup W] [Module k W] (c : kˣ) (f : V →ₗ[k] W)
    (n : Multiplicative ℤ) (v : V) : f (scalarAction c V n v) = scalarAction c W n (f v) :=
  map_smul f _ v

/-- A linear map on a tensor product takes the powers of two units, acting on the two factors, to
the powers of their product. -/
theorem scalarAction_mul_apply_tmul {V' U : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup U]
    [Module k U] (c c' : kˣ) (f : V ⊗[k] V' →ₗ[k] U) (n : Multiplicative ℤ) (v : V) (w : V') :
    scalarAction (c * c') U n (f (v ⊗ₜ[k] w)) =
      f (scalarAction c V n v ⊗ₜ[k] scalarAction c' V' n w) := by
  rw [scalarAction_apply, scalarAction_apply, scalarAction_apply, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', map_smul, map_smul, smul_smul, mul_zpow, Units.val_mul, mul_comm]

end

variable {m : ℕ}

/-- The number of colourings of a closed manifold with two colours, as a unit of the rational
numbers: two to the power of the number of connected components. -/
def colouringNumber (S : ClosedOrientedManifold m) : ℚˣ :=
  Units.mk0 (Nat.card (LocallyConstant S.carrier (Fin 2)) : ℚ) (by
    have : Nonempty (LocallyConstant S.carrier (Fin 2)) := ⟨LocallyConstant.const _ 0⟩
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- The number of colourings is multiplicative for disjoint unions. -/
theorem colouringNumber_tensor (S T : ClosedOrientedManifold m) :
    colouringNumber (S ⊗ T) = colouringNumber S * colouringNumber T := by
  refine Units.ext ?_
  change (Nat.card (LocallyConstant (S.sum T).carrier (Fin 2)) : ℚ) = Nat.card _ * Nat.card _
  rw [Nat.card_congr (Colouring.sumEquiv (Fin 2) S T), Nat.card_prod, Nat.cast_mul]

/-- The empty manifold has one colouring. -/
theorem colouringNumber_empty : colouringNumber (ClosedOrientedManifold.empty m) = 1 := by
  obtain ⟨c, hc⟩ := Colouring.exists_forall_eq_empty m (Fin 2)
  refine Units.ext ?_
  change (Nat.card (LocallyConstant (ClosedOrientedManifold.empty m).carrier (Fin 2)) : ℚ) = 1
  rw [Nat.card_eq_one_iff_exists.2 ⟨c, hc⟩, Nat.cast_one]

/-- A connected manifold has two colourings. -/
theorem colouringNumber_of_connectedSpace (S : ClosedOrientedManifold m)
    [ConnectedSpace S.carrier] : (colouringNumber S : ℚ) = 2 := by
  have e : Fin 2 ≃ LocallyConstant S.carrier (Fin 2) :=
    { toFun := LocallyConstant.const S.carrier
      invFun := fun c => c (Classical.arbitrary S.carrier)
      left_inv := fun _ => rfl
      right_inv := fun c => (c.eq_const _).symm }
  change (Nat.card (LocallyConstant S.carrier (Fin 2)) : ℚ) = 2
  rw [← Nat.card_congr e, Nat.card_fin, Nat.cast_ofNat]

end ComplementaryLemmas
