import Canon.Lemmas.Burau.StateSum
import Canon.Lemmas.ColoredJones.Closure

/-!
# The symmetry of the Alexander polynomial of a closed braid

The Alexander polynomial `Burau.alexander β` of a braid on `m` strands whose exponent sum has
the parity of `m - 1` is fixed by the substitution of `t⁻¹` for `t`; this holds in particular
for a braid whose closure is a knot. When the parities differ, the substitution multiplies it
by `-t`.

The proof rests on the behaviour of the Alexander determinant `Burau.alex t 1` under this
substitution, `Burau.invert_alex`, which is proved in `Canon.Lemmas.Burau.Mirror` and
`Canon.Lemmas.Burau.Laurent`.

## Main statements

* `Burau.invert_alexander`: the symmetry of the Alexander polynomial of a braid.
* `Burau.invert_alexander_of_odd`: the substitution for the other parity.
* `Burau.invert_alexander_of_isClosure`: the symmetry for a braid word whose closure is a
  knot.
-/

open scoped Manifold

namespace Burau

/-- The Alexander polynomial of a braid on `m` strands whose exponent sum has the parity of
`m - 1` is symmetric: it is fixed by the substitution of `t⁻¹` for `t`. -/
theorem invert_alexander {m : ℕ} (β : Braid.BraidGroup m)
    (he : Even (((m - 1 : ℕ) : ℤ) -
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β))) :
    LaurentPolynomial.invert (alexander β) = alexander β := by
  obtain ⟨k, hk⟩ := he
  have h4 : (k + k) / 2 = k := by omega
  rw [alexander_eq, map_mul, LaurentPolynomial.invert_T, invert_alex, hk, h4,
    (Even.add_self k).neg_zpow, tUnit_zpow_val, ← mul_assoc, ← LaurentPolynomial.T_add]
  congr 2
  ring

/-- The Alexander polynomial of a braid on `m` strands whose exponent sum has the parity of
`m`, as for a braid whose closure has two components, is multiplied by `-t` under the
substitution of `t⁻¹` for `t`. -/
theorem invert_alexander_of_odd {m : ℕ} (β : Braid.BraidGroup m)
    (ho : Odd (((m - 1 : ℕ) : ℤ) -
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β))) :
    LaurentPolynomial.invert (alexander β) = -(LaurentPolynomial.T 1 * alexander β) := by
  obtain ⟨k, hk⟩ := ho
  have h4 : (2 * k + 1) / 2 = k := by omega
  have h5 : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [alexander_eq, map_mul, LaurentPolynomial.invert_T, invert_alex, hk, h4, h5.neg_zpow,
    Units.val_neg, tUnit_zpow_val, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc,
    ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  congr 3
  ring

/-- The Alexander polynomial of a braid word whose closure is a knot is symmetric: it is
fixed by the substitution of `t⁻¹` for `t`. -/
theorem invert_alexander_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    LaurentPolynomial.invert (alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) =
      alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) := by
  obtain ⟨hm, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w K h
  apply invert_alexander
  rw [toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred hm]
  exact ColoredJones.even_of_isCycleOn hm w hcyc

end Burau
