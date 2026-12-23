import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Alternating words in a finite family of group elements

For a finite family `g` of elements of a group the alternating words are the products
`g (s 0) * (g (s 1))⁻¹ * g (s 2) * ⋯`. They label the paths in the principal graph of the diagonal
inclusion of a factor that is given by a family of automorphisms.

## Main definition

* `ComparisonTheorems.StronglyAmenable.DiagonalTower.word g k s`: the alternating word with `k` factors.
-/

namespace ComparisonTheorems.StronglyAmenable

namespace DiagonalTower

variable {n : ℕ} {G : Type*} [Group G]

/-- The alternating word `g (s 0) * (g (s 1))⁻¹ * g (s 2) * ⋯` with `k` factors. -/
def word (g : Fin n → G) : ℕ → (ℕ → Fin n) → G
  | 0, _ => 1
  | k + 1, s => word g k s * if Even k then g (s k) else (g (s k))⁻¹

/-- A word with `k` factors depends on the first `k` indices alone. -/
theorem word_congr (g : Fin n → G) {k : ℕ} {s t : ℕ → Fin n} (h : ∀ a < k, s a = t a) :
    word g k s = word g k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change word g k s * _ = word g k t * _
    rw [ih fun a ha => h a (Nat.lt_succ_of_lt ha), h k (Nat.lt_succ_self k)]

/-- A homomorphism maps words to words. -/
theorem map_word {K : Type*} [Group K] (u : G →* K) (g : Fin n → G) (k : ℕ) (s : ℕ → Fin n) :
    u (word g k s) = word (fun p => u (g p)) k s := by
  induction k with
  | zero => exact map_one u
  | succ k ih =>
    change u (word g k s * _) = word (fun p => u (g p)) k s * _
    rw [map_mul, ih]
    split_ifs
    · rfl
    · rw [map_inv]

end DiagonalTower

end ComparisonTheorems.StronglyAmenable
