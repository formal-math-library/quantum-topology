/-
The alternating sum over the vertices of a cube.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Ring.Parity
import Mathlib.Logic.Equiv.Bool
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Signs of the vertices of a cube

The vertices of the cube `{true, false}^k` carry the sign `+` or `-` according as the number of
coordinates `false` is even or odd.  For `k ≥ 1` the signs add up to zero, so a signed sum of
basis elements of a free abelian group indexed by the vertices has coefficient sum zero.  A signed
sum over a cube is the difference of the signed sums over two opposite faces.
-/

namespace Clasper

/-- The signs of the vertices of a cube of positive dimension add up to zero. -/
theorem sum_prod_sign_eq_zero (k : ℕ) :
    ∑ ε : Fin (k + 1) → Bool, ∏ l, (if ε l then (1 : ℤ) else -1) = 0 := by
  have h := Finset.prod_univ_sum (fun _ : Fin (k + 1) => (Finset.univ : Finset Bool))
    (fun _ b => if b then (1 : ℤ) else -1)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp

/-- The sum of the coefficients of a signed sum of basis elements over the vertices of a cube of
positive dimension is zero. -/
theorem lift_one_sum_sign {X : Type*} (k : ℕ) (q : (Fin (k + 1) → Bool) → X) :
    FreeAbelianGroup.lift (fun _ : X => (1 : ℤ))
      (∑ ε : Fin (k + 1) → Bool, (∏ l, if ε l then (1 : ℤ) else -1) • FreeAbelianGroup.of (q ε)) =
      0 := by
  rw [map_sum]
  simp only [map_zsmul, FreeAbelianGroup.lift_apply_of, smul_eq_mul, mul_one]
  exact sum_prod_sign_eq_zero k

/-- The signed sum over the vertices of a cube splits, along the last coordinate, into the signed
sum over the face where it is `true` minus the signed sum over the face where it is `false`. -/
theorem sum_sign_snoc {G : Type*} [AddCommGroup G] (k : ℕ) (g : (Fin (k + 1) → Bool) → G) :
    ∑ ε : Fin (k + 1) → Bool, (∏ l, if ε l then (1 : ℤ) else -1) • g ε =
      ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else -1) •
          g (Fin.snoc (α := fun _ => Bool) ε true) -
        ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else -1) •
          g (Fin.snoc (α := fun _ => Bool) ε false) := by
  rw [← (Fin.snocEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun ε _ => ?_
    simp [Fin.snocEquiv, Fin.prod_univ_castSucc]
  · refine Finset.sum_congr rfl fun ε _ => ?_
    simp [Fin.snocEquiv, Fin.prod_univ_castSucc]

/-- Replacing every vertex of a cube by the opposite vertex multiplies a signed sum over the cube
by `(-1) ^ k`. -/
theorem sum_sign_comp_not {G : Type*} [AddCommGroup G] (k : ℕ) (g : (Fin k → Bool) → G) :
    ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else -1) • g (fun l => !ε l) =
      (-1 : ℤ) ^ k • ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else -1) • g ε := by
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.boolNot) _ _ fun ε => ?_
  have h : (∏ l, if (Equiv.piCongrRight (fun _ : Fin k => Equiv.boolNot) ε) l then (1 : ℤ)
      else -1) = (-1) ^ k * ∏ l, if ε l then (1 : ℤ) else -1 := by
    have h1 : ∀ l : Fin k, (if (Equiv.piCongrRight (fun _ : Fin k => Equiv.boolNot) ε) l
        then (1 : ℤ) else -1) = -1 * if ε l then (1 : ℤ) else -1 := by
      intro l
      cases hε : ε l <;> simp [hε]
    rw [Finset.prod_congr rfl fun l _ => h1 l, Finset.prod_mul_distrib]
    simp
  rw [h, smul_smul, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul]
  rfl

end Clasper
