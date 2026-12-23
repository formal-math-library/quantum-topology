/-
The signs of renumberings that move a block of crossings last.
-/
import Canon.Other.Proofs.LinkHomology.Khovanov.MorseMoves
import Mathlib.Algebra.Ring.Parity

/-!
# Moving a block of crossings last

The crossings in a hole come first in a composite and last in the standard position of a move.
The renumbering reverses each pair of one crossing in the block and one outside, and besides only
pairs within one of the two.  Within the block its reversed pairs are those of the permutation by
which the block is moved.

## Main results

* `Canon.LinkHomology.inversionsOn_union_of_crossing`: the reversed pairs;
* `Canon.LinkHomology.inversionsOn_image_of_strictMono`: those within the block;
* `Canon.LinkHomology.neg_one_pow_inversionsOn_add`: the sign of two such renumberings that agree
  outside.
-/

namespace Canon.LinkHomology

variable {k k' m n : ℕ}

/-- A map that carries a first block past the rest reverses the pairs across and those within the
two. -/
theorem inversionsOn_union_of_crossing {f : Fin m → Fin n} {H O : Finset (Fin m)}
    (hlt : ∀ h ∈ H, ∀ o ∈ O, h < o) (hgt : ∀ h ∈ H, ∀ o ∈ O, f o < f h) :
    inversionsOn f (H ∪ O) = H.card * O.card + inversionsOn f H + inversionsOn f O := by
  have hdis : Disjoint H O :=
    Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hlt x hx x hx')
  unfold inversionsOn
  simp only [Finset.sum_union hdis, Finset.sum_add_distrib]
  have h₁ : (∑ x ∈ H, ∑ y ∈ O, if x < y ∧ f y < f x then 1 else 0 : ℕ) = H.card * O.card := by
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
      if_pos ⟨hlt x hx y hy, hgt x hx y hy⟩]
    simp
  have h₂ : (∑ x ∈ O, ∑ y ∈ H, if x < y ∧ f y < f x then 1 else 0 : ℕ) = 0 :=
    Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
      if_neg fun h => (hlt y hy x hx).asymm h.1
  omega

/-- A map that is, on the image of an increasing map, a map of a smaller set followed by an
increasing map reverses there the pairs that the smaller map reverses. -/
theorem inversionsOn_image_of_strictMono {f : Fin m → Fin n} {ι : Fin k → Fin m}
    (hι : StrictMono ι) {ψ : Fin k' → Fin n} (hψ : StrictMono ψ) {κ : Fin k → Fin k'}
    (hf : ∀ x, f (ι x) = ψ (κ x)) (S : Finset (Fin k)) :
    inversionsOn f (S.image ι) = inversionsOn κ S := by
  unfold inversionsOn
  simp only [Finset.sum_image fun x _ y _ h => hι.injective h, hf, hι.lt_iff_lt, hψ.lt_iff_lt]

/-- Two renumberings that move blocks of as many crossings last and reverse as many pairs outside
have together the sign of their reversed pairs within the blocks. -/
theorem neg_one_pow_inversionsOn_add {m' n' : ℕ} {f : Fin m → Fin n} {g : Fin m' → Fin n'}
    {H O : Finset (Fin m)} {H' O' : Finset (Fin m')}
    (hlt : ∀ h ∈ H, ∀ o ∈ O, h < o) (hgt : ∀ h ∈ H, ∀ o ∈ O, f o < f h)
    (hlt' : ∀ h ∈ H', ∀ o ∈ O', h < o) (hgt' : ∀ h ∈ H', ∀ o ∈ O', g o < g h)
    (hH : H.card = H'.card) (hO : O.card = O'.card)
    (hout : inversionsOn f O = inversionsOn g O') :
    (-1 : ℤ) ^ (inversionsOn f (H ∪ O) + inversionsOn g (H' ∪ O')) =
      (-1) ^ (inversionsOn f H + inversionsOn g H') := by
  rw [inversionsOn_union_of_crossing hlt hgt, inversionsOn_union_of_crossing hlt' hgt', ← hH,
    ← hO, ← hout, show H.card * O.card + inversionsOn f H + inversionsOn f O +
      (H.card * O.card + inversionsOn g H' + inversionsOn f O) =
      2 * (H.card * O.card + inversionsOn f O) + (inversionsOn f H + inversionsOn g H') by ring,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

end Canon.LinkHomology
