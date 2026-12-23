import Canon.Braid.Band

/-!
# Left cancellation in the monoid of positive band words

If two positive words in the band generators that begin with the letters `a t s` and `a r q`
represent the same element of the band monoid, then the two remainders are related in a way
that depends only on the relative position of the strands `t`, `s`, `r` and `q`.
-/

namespace Braid

/-- **Left cancellation for band generators** (Birman, Ko and Lee, Theorem 2.4). Let `n ≥ 2`,
let `s < t` and `q < r` be strands and let `X` and `Y` be elements of the monoid of positive
band words with `a t s * X = a r q * Y`.

* (I) If `t = r` and `s = q`, then `X = Y`.
* (II) If exactly three of the strands are distinct, there is `Z` with:
  `X = a s q * Z` and `Y = a t s * Z` when `t = r` and `q < s`;
  `X = a t q * Z` and `Y = a q s * Z` when `t = r` and `s < q`;
  `X = a r s * Z` and `Y = a t s * Z` when `t = q`;
  `X = a s q * Z` and `Y = a t q * Z` when `s = r`;
  `X = a t r * Z` and `Y = a t s * Z` when `s = q` and `r < t`;
  `X = a r s * Z` and `Y = a r t * Z` when `s = q` and `t < r`.
* (III) If the four strands are distinct and `(t - r) * (t - q) * (s - r) * (s - q) > 0`, there
  is `Z` with `X = a r q * Z` and `Y = a t s * Z`.
* (IV) There is `Z` with `X = a t r * a s q * Z` and `Y = a t q * a r s * Z` when
  `q < s < r < t`, and with `X = a t q * a r s * Z` and `Y = a r t * a q s * Z` when
  `s < q < t < r`.

Catalogue: qt-thm-cancellation-law-in-the-dual-garside-monoid
First proved or stated (we believe): Birman, Ko, Lee (1998), A new approach to the word and conjugacy problems in the braid groups. -/
theorem BandMonoid.left_cancellation (n : ℕ) (hn : 2 ≤ n) (t s r q : Fin n) (hst : s < t)
    (hqr : q < r) (X Y : BandMonoid n)
    (h : BandMonoid.a t s * X = BandMonoid.a r q * Y) :
    (t = r → s = q → X = Y) ∧
      (t = r → q < s → ∃ Z : BandMonoid n,
        X = BandMonoid.a s q * Z ∧ Y = BandMonoid.a t s * Z) ∧
      (t = r → s < q → ∃ Z : BandMonoid n,
        X = BandMonoid.a t q * Z ∧ Y = BandMonoid.a q s * Z) ∧
      (t = q → ∃ Z : BandMonoid n,
        X = BandMonoid.a r s * Z ∧ Y = BandMonoid.a t s * Z) ∧
      (s = r → ∃ Z : BandMonoid n,
        X = BandMonoid.a s q * Z ∧ Y = BandMonoid.a t q * Z) ∧
      (s = q → r < t → ∃ Z : BandMonoid n,
        X = BandMonoid.a t r * Z ∧ Y = BandMonoid.a t s * Z) ∧
      (s = q → t < r → ∃ Z : BandMonoid n,
        X = BandMonoid.a r s * Z ∧ Y = BandMonoid.a r t * Z) ∧
      (t ≠ r → t ≠ q → s ≠ r → s ≠ q →
        0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
          ∃ Z : BandMonoid n, X = BandMonoid.a r q * Z ∧ Y = BandMonoid.a t s * Z) ∧
      (q < s → s < r → r < t → ∃ Z : BandMonoid n,
        X = BandMonoid.a t r * BandMonoid.a s q * Z ∧
          Y = BandMonoid.a t q * BandMonoid.a r s * Z) ∧
      (s < q → q < t → t < r → ∃ Z : BandMonoid n,
        X = BandMonoid.a t q * BandMonoid.a r s * Z ∧
          Y = BandMonoid.a r t * BandMonoid.a q s * Z) := sorry

end Braid
