/-
Families read along an injection of their blocks.
-/
import Canon.Lemmas.Dowlin.Family.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Families read along an injection of blocks

A family over `k` blocks gives, along an injection `e : Fin k → Fin m`, a family over `m` blocks
that does not depend on the blocks outside the range: their variables do not occur, their slopes
are zero and their intertwiners one.

## Main declarations

* `Dowlin.Family.push`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

variable {R : Type*} [CommRing R] {k m : ℕ} {e : Fin k → Fin m}

/-- Renaming commutes with the substitution of zero at a renamed variable. -/
theorem substVar_rename_apply (he : Injective e) (t : Fin k) (p : MvPolynomial (Fin k) R) :
    substVar (e t) 0 (rename e p) = rename e (substVar t 0 p) := by
  suffices h : (substVar (e t) 0).comp (rename e) = (rename (R := R) e).comp (substVar t 0) from
    AlgHom.congr_fun h p
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [AlgHom.comp_apply, rename_X]
  rcases eq_or_ne i t with rfl | hi
  · simp
  · rw [substVar_X_of_ne hi, substVar_X_of_ne (he.ne hi), rename_X]

/-- The substitution at a variable outside the range fixes the renamed polynomials. -/
theorem substVar_rename_of_notMem {i : Fin m} (hi : ∀ t, e t ≠ i) (p : MvPolynomial (Fin k) R) :
    substVar i 0 (rename e p) = rename e p := by
  suffices h : (substVar i 0).comp (rename e) = rename (R := R) e from AlgHom.congr_fun h p
  refine MvPolynomial.algHom_ext fun t => ?_
  simp only [AlgHom.comp_apply, rename_X, substVar_X_of_ne (hi t)]

namespace Family

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A family read along an injection of its blocks.** -/
noncomputable def push (F : Family R k ι) (e : Fin k → Fin m) (he : Injective e) :
    Family R m ι where
  mat c := (F.mat (c ∘ e)).map (rename e)
  omega := F.omega
  slope := extend e F.slope 0
  gauge := extend e F.gauge fun _ _ => 1
  sq c := by
    rw [← Matrix.map_mul, F.sq]
    refine Matrix.ext fun x y => ?_
    have hsum : ∑ t, rename e (X t * C (F.slope t (c (e t)))) =
        ∑ i, (X i * C (extend e F.slope 0 i (c i)) : MvPolynomial (Fin m) R) :=
      Fintype.sum_of_injective e he _ _ (fun i hi => by
          rw [extend_apply' _ _ _ fun ⟨t, ht⟩ => hi ⟨t, ht⟩, Pi.zero_apply, Pi.zero_apply,
            map_zero, mul_zero])
        fun t => by rw [map_mul, rename_X, rename_C, he.extend_apply]
    by_cases h : x = y
    · subst h
      simp [← hsum]
    · simp [h]
  intertwine c i := by
    refine Matrix.ext fun x y => ?_
    simp only [diagonal_mul, mul_diagonal, Matrix.map_apply]
    by_cases hi : ∃ t, e t = i
    · obtain ⟨t, rfl⟩ := hi
      have hc : ∀ b, update c (e t) b ∘ e = update (c ∘ e) t b := fun b =>
        update_comp_eq_of_injective c he t b
      rw [hc, hc, substVar_rename_apply he, substVar_rename_apply he, he.extend_apply]
      have h := congrArg (rename e) (congrFun (congrFun (F.intertwine (c ∘ e) t) x) y)
      simpa [diagonal_mul, mul_diagonal] using h
    · push Not at hi
      have hc : ∀ b, update c i b ∘ e = c ∘ e := fun b =>
        update_comp_eq_of_forall_ne c b hi
      rw [hc, hc, substVar_rename_of_notMem hi, extend_apply' _ _ _ (by simpa using hi)]
      simp

/-- The values of a pushed family. -/
theorem push_mat (F : Family R k ι) (he : Injective e) (c : Fin m → Bool) :
    (F.push e he).mat c = (F.mat (c ∘ e)).map (rename e) :=
  rfl

end Family

end Dowlin
