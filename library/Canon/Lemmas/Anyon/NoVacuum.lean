/-
Unitary F-symbols that satisfy the pentagon equation for fusion rules without a vacuum.
-/
import Canon.Anyon.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Fusion rules without a vacuum

On the group of order two, let every two labels fuse to every label. The F-move that carries the
tree `(a b) c` with inner label `e` and total charge `u` to the tree `a (b c)` with inner label
`b * e * u` is unitary and satisfies the pentagon equation, and for every label `b` the amplitude
`F b b b b 1 1` is `1`. These are the associativity relations of the product `V ⊗ W ⊗ (1 ⊕ x)` of
vector spaces graded by the group of order two, which exchange the two copies of `1 ⊕ x`. No
label is a vacuum: every label fuses with `1` to `-1`.
-/

namespace Anyon

/-- F-symbols for the fusion rules on the group of order two in which every two labels fuse to
every label: the tree `(a b) c` with inner label `e` and total charge `u` is the tree `a (b c)`
with inner label `b * e * u`. -/
def fullF (_a b _c u e f : ℤˣ) : ℂ :=
  if f = b * e * u then 1 else 0

/-- The F-symbols `fullF` satisfy the pentagon equation. -/
theorem pentagon_fullF : Pentagon (fun _ _ _ : ℤˣ => True) fullF := by
  intro x y z w u p q s t _ _ _ _ _ _
  simp only [fullF, and_self, if_true]
  rw [Finset.sum_eq_single (y * p * q) (fun r _ hr => by rw [if_neg hr, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]
  rcases Int.units_eq_one_or y with rfl | rfl <;> rcases Int.units_eq_one_or p with rfl | rfl <;>
    rcases Int.units_eq_one_or q with rfl | rfl <;>
    rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or z with rfl | rfl <;>
    rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp +decide

/-- The F-symbols `fullF` are unitary: every F-move is a permutation matrix. -/
theorem unitary_fullF :
    (∀ a b c u e : ℤˣ, True → True →
      (∑ f, if True ∧ True then fullF a b c u e f * star (fullF a b c u e f) else 0) = 1) ∧
    (∀ a b c u e e' : ℤˣ, e ≠ e' → True → True → True → True →
      (∑ f, if True ∧ True then fullF a b c u e f * star (fullF a b c u e' f) else 0) = 0) ∧
    (∀ a b c u f : ℤˣ, True → True →
      (∑ e, if True ∧ True then star (fullF a b c u e f) * fullF a b c u e f else 0) = 1) ∧
    (∀ a b c u f f' : ℤˣ, f ≠ f' → True → True → True → True →
      (∑ e, if True ∧ True then star (fullF a b c u e f) * fullF a b c u e f' else 0) = 0) := by
  refine ⟨fun a b c u e _ _ => ?_, fun a b c u e e' hne _ _ _ _ => ?_, fun a b c u f _ _ => ?_,
    fun a b c u f f' hne _ _ _ _ => ?_⟩
  · rw [Finset.sum_eq_single (b * e * u) (fun f _ hf => by simp [fullF, hf])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [fullF]
  · refine Finset.sum_eq_zero fun f _ => ?_
    by_cases h1 : f = b * e * u
    · have h2 : f ≠ b * e' * u := fun h2 =>
        hne (mul_left_cancel (mul_right_cancel (h1.symm.trans h2)))
      simp [fullF, h2]
    · simp [fullF, h1]
  · have hf : f = b * (b⁻¹ * f * u⁻¹) * u := by group
    rw [Finset.sum_eq_single (b⁻¹ * f * u⁻¹) (fun e _ he => ?_)
      (fun h => absurd (Finset.mem_univ _) h)]
    · simp [fullF, ← hf]
    · have h1 : f ≠ b * e * u := fun h1 => he (by rw [h1]; group)
      simp [fullF, h1]
  · refine Finset.sum_eq_zero fun e _ => ?_
    by_cases h1 : f = b * e * u
    · have h2 : f' ≠ b * e * u := fun h2 => hne (h1.trans h2.symm)
      simp [fullF, h2]
    · simp [fullF, h1]

/-- For every label `b` the amplitude `F b b b b 1 1` of the F-symbols `fullF` is `1`. -/
theorem fullF_amplitude (b : ℤˣ) : fullF b b b b 1 1 = 1 := by
  rcases Int.units_eq_one_or b with rfl | rfl <;> simp [fullF]

end Anyon
