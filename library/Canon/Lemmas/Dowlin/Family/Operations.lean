/-
Operations on families of matrix factorisations.
-/
import Canon.Lemmas.Dowlin.Family.Res
import Mathlib.Data.Matrix.Block

/-!
# Operations on families

Negation, change of signs of the basis, evaluation at one choice of a block, the cone of the map
between the two choices of a block, and the extension by a pair of scalars.
Evaluation and cone are the two pieces into which the resolution of a block falls.

## Main declarations

* `Dowlin.Family.negFamily`, `Dowlin.Family.twist`.
* `Dowlin.Family.evalAt`, `Dowlin.Family.cone`, `Dowlin.Family.pair`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

section Substitution

variable {σ R S : Type*} [CommRing R] [CommRing S] [DecidableEq σ] (φ : R →+* S)

end Substitution

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : Family R m ι) (κ : R) (j : Fin m)

/-- The family with all matrices negated. -/
noncomputable def negFamily : Family R m ι where
  mat c := -F.mat c
  omega := F.omega
  slope := F.slope
  gauge := F.gauge
  sq c := by rw [neg_mul, mul_neg, neg_neg, F.sq]
  intertwine c i := by
    refine Matrix.ext fun x y => ?_
    simpa [diagonal_mul, mul_diagonal] using F.intertwine_apply i c x y

/-- The family with the signs of its basis changed. -/
noncomputable def twist (u : ι → R) (hu : ∀ x, u x * u x = 1) : Family R m ι where
  mat c := diagonal (fun x => C (u x)) * F.mat c * diagonal (fun x => C (u x))
  omega := F.omega
  slope := F.slope
  gauge := F.gauge
  sq c := by
    have hd : diagonal (fun x => (C (u x) : MvPolynomial (Fin m) R)) *
        diagonal (fun x => C (u x)) = 1 := by
      simp [← C_mul, hu]
    calc _ = diagonal (fun x => C (u x)) * (F.mat c * F.mat c) * diagonal (fun x => C (u x)) := by
          simp only [mul_assoc]
          rw [← mul_assoc (diagonal _) (diagonal fun x => C (u x)), hd, one_mul]
      _ = _ := by rw [F.sq, mul_smul_comm, mul_one, smul_mul_assoc, hd]
  intertwine c i := by
    refine Matrix.ext fun x y => ?_
    have h := F.intertwine_apply i c x y
    simp only [diagonal_mul, mul_diagonal, Matrix.map_apply, map_mul, substVar_C]
    linear_combination (C (u x) * C (u y)) * h

/-- The constant of the square after one block is left out. -/
theorem potentialExcept_add (c : Fin m → Bool) :
    F.potentialExcept j c + C (κ * F.slope j true * F.slope j false) =
      C (F.omega + κ * F.slope j true * F.slope j false) +
        ∑ i, X i * C (update F.slope j 0 i (c i)) := by
  rw [potentialExcept, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self, C_add,
    Finset.sum_congr rfl (s₂ := Finset.univ.erase j)
      (f := fun i => X i * C (update F.slope j 0 i (c i)))
      (g := fun i => X i * C (F.slope i (c i)))
      fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]]
  simp only [Pi.zero_apply, map_zero, mul_zero, zero_add]
  ring

/-- The value at the choice `b` of the block `j`, a family in the other blocks. -/
noncomputable def evalAt (b : Bool) : Family R m ι where
  mat c := F.evalMat κ j c b
  omega := F.omega + κ * F.slope j true * F.slope j false
  slope := update F.slope j 0
  gauge i := if i = j then fun _ => 1 else F.gauge i
  sq c := by rw [F.evalMat_mul_self, F.potentialExcept_add κ j c]
  intertwine c i := by
    by_cases hi : i = j
    · subst hi
      simp [evalMat_update]
    · simp only [if_neg hi]
      exact F.intertwines_evalMat κ j c hi b

/-- The cone of the map between the two choices of the block `j`, with matrix
`[[-d_f, F], [0, d_t]]`: a family in the other blocks. -/
noncomputable def cone : Family R m (ι ⊕ ι) where
  mat c :=
    fromBlocks (-F.evalMat κ j c false) (F.edgeMap κ j c) 0 (F.evalMat κ j c true)
  omega := F.omega + κ * F.slope j true * F.slope j false
  slope := update F.slope j 0
  gauge i := Sum.elim (if i = j then fun _ => 1 else F.gauge i)
    (if i = j then fun _ => 1 else F.gauge i)
  sq c := by
    have hf := F.evalMat_mul_self κ j c false
    have ht := F.evalMat_mul_self κ j c true
    rw [F.potentialExcept_add κ j c] at hf ht
    rw [fromBlocks_multiply]
    simp only [neg_mul, mul_neg, neg_neg, mul_zero, zero_mul, add_zero, zero_add,
      F.evalMat_mul_edgeMap κ j c, neg_add_cancel, neg_zero, hf, ht]
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
  intertwine c i := by
    by_cases hi : i = j
    · subst hi
      simp [evalMat_update, edgeMap_update]
    · have he := fun b => F.intertwines_evalMat κ j c hi b
      have hF := F.intertwines_edgeMap κ j c hi
      refine Matrix.ext fun x y => ?_
      simp only [if_neg hi]
      rcases x with x | x <;> rcases y with y | y
      · have h := congrFun (congrFun (he false) x) y
        simpa [diagonal_mul, mul_diagonal] using h
      · have h := congrFun (congrFun hF x) y
        simpa [diagonal_mul, mul_diagonal] using h
      · simp [diagonal_mul, mul_diagonal]
      · have h := congrFun (congrFun (he true) x) y
        simpa [diagonal_mul, mul_diagonal] using h

/-- The extension by a pair of scalars, `[[M, f], [g, -M]]`. -/
noncomputable def pair (f g : R) : Family R m (ι ⊕ ι) where
  mat c := fromBlocks (F.mat c) ((C f : MvPolynomial (Fin m) R) • 1)
    ((C g : MvPolynomial (Fin m) R) • 1) (-F.mat c)
  omega := F.omega + f * g
  slope := F.slope
  gauge i := Sum.elim (F.gauge i) (F.gauge i)
  sq c := by
    rw [fromBlocks_multiply]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, neg_mul, mul_neg, neg_neg,
      smul_neg, smul_smul, add_neg_cancel, F.sq, ← C_mul]
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero, C_add, ← add_smul, ← add_smul,
      mul_comm g f]
    congr 1 <;> module
  intertwine c i := by
    refine Matrix.ext fun x y => ?_
    have h := fun a b => F.intertwine_apply i c a b
    rcases x with x | x <;> rcases y with y | y
    · simpa [diagonal_mul, mul_diagonal] using h x y
    · by_cases hxy : x = y
      · subst hxy
        simp [diagonal_mul, mul_diagonal, mul_comm]
      · simp [diagonal_mul, mul_diagonal, hxy]
    · by_cases hxy : x = y
      · subst hxy
        simp [diagonal_mul, mul_diagonal, mul_comm]
      · simp [diagonal_mul, mul_diagonal, hxy]
    · simpa [diagonal_mul, mul_diagonal] using h x y

end Family

end Dowlin
