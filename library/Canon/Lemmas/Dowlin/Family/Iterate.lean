/-
The resolution of a family of matrix factorisations at all blocks.
-/
import Canon.Lemmas.Dowlin.Family.Res
import Mathlib.Algebra.BigOperators.Fin

/-!
# Resolution at all blocks

`Dowlin.Family.resUpTo` resolves the blocks `0, 1, …, k - 1` in this order, on the index type of
the choices of a slot for each of them; at all blocks the constant terms of the polynomials give
one matrix, `Dowlin.Family.total`, whose square is the scalar `Dowlin.Family.totalOmega`.

## Main declarations

* `Dowlin.Family.reindex`, `Dowlin.Family.resUpTo`, `Dowlin.Family.total`.
* `Dowlin.Family.total_mul_self`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] (F : Family R m ι) (κ : R)

/-- A family with its index type renamed. -/
noncomputable def reindex (e : ι ≃ ι') : Family R m ι' where
  mat c := (F.mat c).submatrix e.symm e.symm
  omega := F.omega
  slope := F.slope
  gauge i := F.gauge i ∘ e.symm
  sq c := by
    rw [submatrix_mul_equiv, F.sq]
    refine Matrix.ext fun x y => ?_
    simp [Matrix.one_apply]
  intertwine c i := by
    refine Matrix.ext fun x y => ?_
    simpa [diagonal_mul, mul_diagonal] using F.intertwine_apply i c (e.symm x) (e.symm y)

/-- The slots chosen at the first `k + 1` blocks, the last one apart. -/
def slotsEquiv (k : ℕ) (ι : Type) :
    Fin 3 × ((Fin k → Fin 3) × ι) ≃ (Fin (k + 1) → Fin 3) × ι :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (Fin.snocEquiv fun _ => Fin 3) (Equiv.refl ι))

/-- The resolution of the first `k` blocks, `crossing j` being the choice at the crossing `j`. -/
noncomputable def resUpTo (crossing : Fin m → Bool) :
    ∀ k, k ≤ m → Family R m ((Fin k → Fin 3) × ι)
  | 0, _ => F.reindex (Equiv.uniqueProd ι (Fin 0 → Fin 3)).symm
  | k + 1, h =>
    ((resUpTo crossing k (Nat.le_of_succ_le h)).res κ ⟨k, h⟩ (crossing ⟨k, h⟩)).reindex
      (slotsEquiv k ι)

/-- The slopes of the blocks not yet resolved are kept, the others are zero. -/
theorem slope_resUpTo (crossing : Fin m → Bool) :
    ∀ k (h : k ≤ m) (i : Fin m),
      (F.resUpTo κ crossing k h).slope i = if (i : ℕ) < k then 0 else F.slope i
  | 0, _, i => by simp [resUpTo, reindex]
  | k + 1, h, i => by
    show update (F.resUpTo κ crossing k _).slope ⟨k, h⟩ 0 i = _
    rcases eq_or_ne i ⟨k, h⟩ with rfl | hne
    · rw [update_self, if_pos (Nat.lt_succ_self k)]
    · have hne' : (i : ℕ) ≠ k := fun e => hne (Fin.ext e)
      rw [update_of_ne hne, slope_resUpTo crossing k]
      split_ifs <;> first | rfl | omega

/-- The square at the value zero after the resolution of the first blocks. -/
theorem omega_resUpTo (crossing : Fin m → Bool) :
    ∀ k (h : k ≤ m), (F.resUpTo κ crossing k h).omega =
      F.omega + ∑ j : Fin k,
        κ * F.slope (Fin.castLE h j) true * F.slope (Fin.castLE h j) false
  | 0, _ => by simp [resUpTo, reindex]
  | k + 1, h => by
    show (F.resUpTo κ crossing k _).omega +
      κ * (F.resUpTo κ crossing k _).slope ⟨k, h⟩ true *
        (F.resUpTo κ crossing k _).slope ⟨k, h⟩ false = _
    rw [slope_resUpTo, if_neg (lt_irrefl k), omega_resUpTo crossing k, Fin.sum_univ_castSucc,
      add_assoc]
    rfl

/-- The matrix of the resolution at all blocks. -/
noncomputable def total (crossing : Fin m → Bool) :
    Matrix ((Fin m → Fin 3) × ι) ((Fin m → Fin 3) × ι) R :=
  ((F.resUpTo κ crossing m le_rfl).mat crossing).map constantCoeff

/-- The square of the resolution at all blocks. -/
def totalOmega : R := F.omega + ∑ j, κ * F.slope j true * F.slope j false

/-- **The resolution at all blocks squares to a scalar.** -/
theorem total_mul_self (crossing : Fin m → Bool) :
    F.total κ crossing * F.total κ crossing = F.totalOmega κ • 1 := by
  rw [total, ← Matrix.map_mul, (F.resUpTo κ crossing m le_rfl).sq, totalOmega,
    omega_resUpTo]
  refine Matrix.ext fun x y => ?_
  by_cases h : x = y <;> simp [h]

end Family

end Dowlin
