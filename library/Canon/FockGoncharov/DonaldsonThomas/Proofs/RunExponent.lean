import Canon.FockGoncharov.DonaldsonThomas.Proofs.SignCoherence
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.OriginUnit
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PositiveRun
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The exponents of a run of mutations at the origin

The coordinates after any run of mutations of a skew-symmetric seed are monomials times units at
the origin, and the exponents are the tropical runs of the basic points.  By sign coherence every
step adds one to a monomial of one sign, and none of these is constant.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_tropicalXRun_ne_zero`: no exponent vector is zero.
* `GarsideBaxter.DonaldsonThomas.hasExponent_run`: the exponents of a run.
-/

open Cluster Matrix

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- No coordinate is zero on the runs of all basic points. -/
theorem exists_tropicalXRun_ne_zero {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i) (ks : List I)
    (k : I) : ∃ l, tropicalXRun ε ks (Pi.single l 1) k ≠ 0 := by
  by_contra! hrow
  set A : Matrix I I ℤ := Matrix.of fun i l => tropicalXRun ε ks (Pi.single l 1) i with hA
  obtain ⟨u, hu, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (Matrix.det_eq_zero_of_row_eq_zero k hrow : A.det = 0)
  refine hu (funext fun i => ?_)
  have happly : ∀ p : I → ℤ, 0 ≤ p → tropicalXRun ε ks p = A *ᵥ p := fun p hp => by
    rw [tropicalXRun_eq_sum hε ks p hp]
    funext j
    simp [hA, Matrix.mulVec, dotProduct, mul_comm]
  have hsub : u = (fun j => max (u j) 0) - fun j => max (-u j) 0 := by
    funext j
    simp only [Pi.sub_apply]
    omega
  have heq : tropicalXRun ε ks (fun j => max (u j) 0) =
      tropicalXRun ε ks (fun j => max (-u j) 0) := by
    rw [happly (fun j => max (u j) 0) fun j => le_max_right _ _,
      happly (fun j => max (-u j) 0) fun j => le_max_right _ _, ← sub_eq_zero,
      ← Matrix.mulVec_sub, ← hsub, hAu]
  have := congrArg (tropicalXRun (ks.foldl (matrixMutation id) ε) ks.reverse) heq
  rw [tropicalXRun_reverse, tropicalXRun_reverse] at this
  have hi := congrFun this i
  simp only [Pi.zero_apply]
  omega

/-- The exponents at every index have one sign and are not all zero. -/
theorem tropicalXRun_single_pos_or_neg {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i)
    (ks : List I) (k : I) :
    0 < (fun l => tropicalXRun ε ks (Pi.single l 1) k) ∨
      (fun l => tropicalXRun ε ks (Pi.single l 1) k) < 0 := by
  obtain ⟨l, hl⟩ := exists_tropicalXRun_ne_zero hε ks k
  obtain ⟨s, rfl | rfl, hs⟩ := exists_sign_tropicalXRun hε ks k
  · refine .inl (Pi.lt_def.2 ⟨fun j => by simpa using hs j, l, ?_⟩)
    have := hs l
    simp only [Pi.zero_apply]
    omega
  · refine .inr (Pi.lt_def.2 ⟨fun j => by simpa using hs j, l, ?_⟩)
    have := hs l
    simp only [Pi.zero_apply]
    omega

/-- **The coordinates after a run are monomials times units at the origin**, with the exponents of
the tropical runs of the basic points. -/
theorem hasExponent_run {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i) (ks : List I) (i : I) :
    HasExponent (fun l => tropicalXRun ε ks (Pi.single l 1) i)
      fun _ _ _ x => xMutationRun ε ks x i := by
  induction ks using List.reverseRecOn generalizing i with
  | nil =>
    convert HasExponent.coord i using 1
    · funext l
      simp [tropicalXRun, Pi.single_comm]
    · rfl
  | append_singleton ks k ih =>
    set η := ks.foldl (matrixMutation id) ε with hη
    set c : I → I → ℤ := fun j l => tropicalXRun ε ks (Pi.single l 1) j with hc
    simp only [xMutationRun_append, xMutationRun, tropicalXRun_append, ← hη, tropicalXRun]
    by_cases hi : i = k
    · subst hi
      convert (ih i).inv using 1
      · funext l
        simp [tropicalXMutation]
      · funext K _ _ x
        simp [xMutationValue]
    simp only [xMutationValue, hi, if_false]
    obtain ⟨s, hs, hsl⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ l, 0 ≤ s * c k l :=
      exists_sign_tropicalXRun hε ks k
    have hval : ∀ l, tropicalXMutation η k (tropicalXRun ε ks (Pi.single l 1)) i =
        c i l + max (s * η i k) 0 * c k l := fun l =>
      tropicalXMutation_eq η k _ hi hs (hsl l)
    simp only [hval]
    rcases eq_or_ne (η i k) 0 with he | he
    · simp only [he, mul_zero, max_self, zero_mul, add_zero, neg_zero, zpow_zero, mul_one]
      exact ih i
    have hpow := (ih k).zpow (-(η i k).sign)
    have hσ : (η i k).sign = 1 ∨ (η i k).sign = -1 :=
      (lt_or_gt_of_ne he).elim (fun h => .inr (Int.sign_eq_neg_one_of_neg h))
        fun h => .inl (Int.sign_eq_one_of_pos h)
    rcases tropicalXRun_single_pos_or_neg hε ks k with hk | hk
    all_goals rcases hσ with hσ | hσ
    all_goals rw [hσ] at hpow
    case' inl.inl => have h := (ih i).mul ((hpow.oneAdd_of_neg (by simpa using hk)).zpow (-η i k))
    case' inl.inr => have h := (ih i).mul ((hpow.oneAdd (by simpa using hk)).zpow (-η i k))
    case' inr.inl => have h := (ih i).mul ((hpow.oneAdd (by simpa using hk)).zpow (-η i k))
    case' inr.inr => have h := (ih i).mul ((hpow.oneAdd_of_neg (by simpa using hk)).zpow (-η i k))
    all_goals
      convert h using 1
      · funext l
        obtain ⟨hk0, l', hl'⟩ := Pi.lt_def.1 hk
        have hs' := hsl l'
        simp only [Pi.zero_apply] at hl'
        have hsign : (0 < η i k) ↔ (η i k).sign = 1 := Int.sign_eq_one_iff_pos.symm
        rcases hs with rfl | rfl <;> simp only [hc, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul, one_mul, neg_mul] at hs' ⊢ <;>
          first
          | omega
          | (rw [max_eq_left (by omega)]; ring)
          | (rw [max_eq_right (by omega)]; ring)
      · funext K _ _ x
        rw [hσ]

end GarsideBaxter.DonaldsonThomas
