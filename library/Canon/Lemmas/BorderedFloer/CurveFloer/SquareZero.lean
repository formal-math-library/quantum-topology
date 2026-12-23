/-
The square of a meander differential vanishes.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.PerturbationIdentity
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.OrderDual
import Mathlib.Tactic.Linarith

/-!
# The square of a meander differential vanishes

Let `D` be a matrix on finitely many points of a line whose parts above and below the diagonal are
both determined by the other one through the chains of a noncrossing matching, the second one for
the reversed order.  Suppose that a potential rises along each entry of `D` at least by the distance
on the line and along each arc exactly by it.  Then the perturbation identity writes each entry of
`D * D` through entries with a smaller rise of the potential, so `D * D` vanishes and the chains
contract `D` to the unmatched points.

## Main results

* `BorderedFloer.CurveFloer.mul_self_eq_zero_of_matchings`
-/

open Matrix OrderDual

namespace BorderedFloer.CurveFloer

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Along each entry the potential `φ` rises at least by as much as `v`. -/
def Rises {ι : Type*} (v φ : ι → ℝ) (M : Matrix ι ι (ZMod 2)) : Prop :=
  ∀ x y, M x y ≠ 0 → v y - v x ≤ φ y - φ x

namespace Rises

variable {v φ : ι → ℝ} {M N : Matrix ι ι (ZMod 2)}

omit [Fintype ι] [LinearOrder ι] in
/-- The bound passes to sums. -/
theorem add (hM : Rises v φ M) (hN : Rises v φ N) : Rises v φ (M + N) := fun x y h => by
  by_cases h0 : M x y = 0
  · exact hN x y (by simpa [h0] using h)
  · exact hM x y h0

omit [LinearOrder ι] in
/-- The bound passes to products. -/
theorem mul (hM : Rises v φ M) (hN : Rises v φ N) : Rises v φ (M * N) := fun x y h => by
  rw [Matrix.mul_apply] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  linarith [hM x z (left_ne_zero_of_mul hz), hN z y (right_ne_zero_of_mul hz)]

omit [Fintype ι] in
/-- The identity satisfies the bound. -/
theorem one : Rises v φ (1 : Matrix ι ι (ZMod 2)) := fun x y h => by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact absurd (Matrix.one_apply_ne hxy) h

/-- The chains satisfy the bound. -/
theorem chainSum (hM : Rises v φ M) (hN : Rises v φ N) :
    Rises v φ (CurveFloer.chainSum M N) := by
  unfold CurveFloer.chainSum
  refine Rises.mul ?_ hM
  refine Finset.sum_induction _ (Rises v φ) (fun _ _ => Rises.add) (fun x y h => absurd rfl h)
    fun n hn => ?_
  clear hn
  induction n with
  | zero => simpa using Rises.one
  | succ n ih => rw [pow_succ]; exact ih.mul (hM.mul hN)

/-- The side matrix satisfies the bound. -/
theorem sideMatrix {R X : Matrix ι ι (ZMod 2)} (hR : Rises v φ R) (hRt : Rises v φ Rᵀ)
    (hX : Rises v φ X) : Rises v φ (CurveFloer.sideMatrix R X) :=
  ((Rises.one.add ((hRt.chainSum hX).mul hX)).mul hR).mul
    (Rises.one.add (hX.mul (hRt.chainSum hX)))

end Rises

/-- The matrix for the reversed order. -/
def dualMatrix {ι : Type*} (M : Matrix ι ι (ZMod 2)) : Matrix ιᵒᵈ ιᵒᵈ (ZMod 2) :=
  Matrix.of fun a b => M (ofDual a) (ofDual b)

omit [LinearOrder ι] in
/-- Reversing the order commutes with products. -/
theorem dualMatrix_mul (M N : Matrix ι ι (ZMod 2)) :
    dualMatrix (M * N) = dualMatrix M * dualMatrix N := by
  ext a b
  simp only [dualMatrix, Matrix.of_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv toDual _ _ fun _ => rfl

omit [Fintype ι] in
/-- A matrix without diagonal is the sum of its two parts. -/
theorem upperPart_add_lowerPart {M : Matrix ι ι (ZMod 2)} (h : ∀ x, M x x = 0) :
    upperPart M + lowerPart M = M := by
  ext x y
  rcases lt_trichotomy x y with hxy | rfl | hxy <;>
    simp [upperPart, lowerPart, *, not_lt_of_gt]

/-- One step of the induction: above the diagonal the square vanishes where it vanishes below for
all smaller rises of the potential. -/
theorem mul_self_apply_eq_zero {a b u : Finset ι} {R D : Matrix ι ι (ZMod 2)}
    (hR : IsMatching a b u R) (hs : a ∪ b ∪ u = Finset.univ) (hdiag : ∀ x, D x x = 0)
    (hD : upperPart D = upperPart (sideMatrix R (lowerPart D))) {v φ : ι → ℝ} (hv : StrictMono v)
    (hφ : ∀ x y, D x y ≠ 0 → |v y - v x| ≤ φ y - φ x)
    (hφR : ∀ x y, R x y ≠ 0 → φ y - φ x = v y - v x) {x z : ι} (hxz : x < z)
    (ih : ∀ y y', φ y' - φ y < φ z - φ x → (D * D) y y' = 0) : (D * D) x z = 0 := by
  set X := lowerPart D
  have hd : meanderMatrix R X = D := by
    rw [meanderMatrix, ← hD, upperPart_add_lowerPart hdiag]
  have hs1 : (proj (a ∪ b ∪ u) : Matrix ι ι (ZMod 2)) = 1 := by
    rw [hs]; ext i j; simp [proj, Matrix.diagonal, Matrix.one_apply]
  have hp := (hR.perturbation X (isLower_lowerPart D) (by rw [hs1, one_mul])
    (by rw [hs1, mul_one])).1
  rw [hd] at hp
  have hup := congrFun (congrFun hp x) z
  simp only [upperPart, Matrix.of_apply, if_pos hxz] at hup
  rw [hup]
  set W := lowerPart (D * D) with hW
  have hXr : Rises v φ X := fun p q h => by
    have h' : q < p ∧ D p q ≠ 0 := by
      by_cases hqp : q < p <;> simp [X, lowerPart, hqp] at h ⊢
      exact h
    exact le_trans (le_abs_self _) (hφ p q h'.2)
  have hRr : Rises v φ R := fun p q h => (hφR p q h).ge
  have hRt : Rises v φ Rᵀ := fun p q h => by have := hφR q p h; linarith
  have hK := hRt.chainSum hXr
  have hG := hRr.sideMatrix hRt hXr
  have key : ∀ (M N : Matrix ι ι (ZMod 2)), Rises v φ M → Rises v φ N → (M * W * N) x z = 0 := by
    intro M N hM hN
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y' _ => ?_
    by_contra h
    have h1 := left_ne_zero_of_mul h
    rw [Matrix.mul_apply] at h1
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hWy := right_ne_zero_of_mul hy
    have hlt : y' < y := by
      by_contra hle
      exact hWy (by simp [hW, lowerPart, hle])
    refine hWy ?_
    have := ih y y' (by
      linarith [hM x y (left_ne_zero_of_mul hy), hN y' z (right_ne_zero_of_mul h), hv hxz, hv hlt])
    simp [hW, lowerPart, hlt, this]
  rw [Matrix.add_apply, key _ _ hK hG, key _ _ hG hK, add_zero]

/-- If each part of `D` is determined by the other one through the chains of a matching, one for
either order, and a potential rises along `D` at least by the distance and along the arcs exactly
by it, then `D * D = 0`. -/
theorem mul_self_eq_zero_of_matchings {a b u : Finset ι} {R D : Matrix ι ι (ZMod 2)}
    (hR : IsMatching a b u R) (hs : a ∪ b ∪ u = Finset.univ)
    {a' b' u' : Finset ιᵒᵈ} {R' : Matrix ιᵒᵈ ιᵒᵈ (ZMod 2)} (hR' : IsMatching a' b' u' R')
    (hs' : a' ∪ b' ∪ u' = Finset.univ) (hdiag : ∀ x, D x x = 0)
    (hD : upperPart D = upperPart (sideMatrix R (lowerPart D)))
    (hD' : upperPart (dualMatrix D) = upperPart (sideMatrix R' (lowerPart (dualMatrix D))))
    {v φ : ι → ℝ} (hv : StrictMono v) (hφ : ∀ x y, D x y ≠ 0 → |v y - v x| ≤ φ y - φ x)
    (hφR : ∀ x y, R x y ≠ 0 → φ y - φ x = v y - v x)
    (hφR' : ∀ x y, R' x y ≠ 0 →
      φ (ofDual y) - φ (ofDual x) = v (ofDual x) - v (ofDual y)) :
    D * D = 0 := by
  classical
  ext x z
  rw [Matrix.zero_apply]
  induction hc : (Finset.univ.filter fun p : ι × ι => φ p.2 - φ p.1 < φ z - φ x).card
    using Nat.strong_induction_on generalizing x z with
  | _ n IH =>
  subst hc
  have ih : ∀ y y', φ y' - φ y < φ z - φ x → (D * D) y y' = 0 := fun y y' hlt =>
    IH _ (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.trans hlt).2 ⟨(y, y'), by simp [hlt], by simp⟩)) y y' rfl
  rcases lt_trichotomy x z with hxz | rfl | hxz
  · exact mul_self_apply_eq_zero hR hs hdiag hD hv hφ hφR hxz ih
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_contra h
    have h1 := hφ x y (left_ne_zero_of_mul h)
    have h2 := hφ y x (right_ne_zero_of_mul h)
    have hne : x ≠ y := fun e => left_ne_zero_of_mul h (by rw [← e, hdiag x])
    have := abs_pos.2 (sub_ne_zero.2 (hv.injective.ne hne.symm))
    linarith [abs_nonneg (v x - v y)]
  · have := mul_self_apply_eq_zero (D := dualMatrix D) hR' hs' (fun y => hdiag _) hD'
      (v := fun y => -v (ofDual y)) (φ := fun y => φ (ofDual y))
      (fun p q hpq => neg_lt_neg (hv hpq))
      (fun p q h => by rw [neg_sub_neg, abs_sub_comm]; exact hφ _ _ h)
      (fun p q h => by rw [neg_sub_neg]; exact hφR' p q h)
      (x := toDual x) (z := toDual z) hxz
      (fun y y' hlt => by rw [← dualMatrix_mul]; exact ih _ _ hlt)
    rwa [← dualMatrix_mul] at this

end BorderedFloer.CurveFloer
