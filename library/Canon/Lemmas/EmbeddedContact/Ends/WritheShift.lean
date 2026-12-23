/-
The bound for the windings of the ends at a closed orbit in different frames.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Winding

/-!
# The bound for the windings in another frame

If the frame of the planes across a closed orbit turns then the rotation number of the orbit changes
by an integer `d`, and the windings of `n` strands and their bound by `d n (n - 1)`.

## Main result

* `EmbeddedContact.Ends.writheBound_add_intCast`: the bound.
-/

open Finset

noncomputable section

namespace EmbeddedContact.Ends

/-- **The bound for the windings** if the rotation number changes by an integer. -/
theorem writheBound_add_intCast {l : ℕ} (θ : ℝ) (d : ℤ) (b : Fin l → ℕ) :
    writheBound (θ + d) b = writheBound θ b + d * ((∑ i, b i : ℕ) * ((∑ i, b i : ℕ) - 1)) := by
  classical
  have h1 (i : Fin l) : ⌊b i * (θ + d)⌋ = ⌊b i * θ⌋ + b i * d := by
    rw [mul_add, ← Int.floor_add_intCast]
    push_cast
    rfl
  have h2 (i j : Fin l) : max (b j * (⌊b i * θ⌋ + b i * d)) (b i * (⌊b j * θ⌋ + b j * d)) =
      max (b j * ⌊b i * θ⌋) (b i * ⌊b j * θ⌋) + b i * b j * d := by
    rw [← max_add_add_right]
    congr 1 <;> ring
  have h3 : d * ((∑ i, b i : ℕ) * ((∑ i, b i : ℕ) - 1) : ℤ) =
      ∑ i, ((b i : ℤ) - 1) * (b i * d) + ∑ i, ∑ j with j ≠ i, (b i : ℤ) * b j * d := by
    have h3 (i : Fin l) : ∑ j, (b i : ℤ) * b j = b i * b i + ∑ j with j ≠ i, (b i : ℤ) * b j := by
      rw [← sum_filter_add_sum_filter_not univ (fun j => j ≠ i), add_comm]
      simp [sum_filter]
    push_cast
    rw [mul_sub, sum_mul_sum, ← sum_add_distrib, mul_one, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h3, ← sum_mul]
    ring
  rw [h3]
  simp only [writheBound, h1, h2]
  simp only [sum_add_distrib, mul_add]
  rw [add_add_add_comm]
  congr!

end EmbeddedContact.Ends
