import Canon.Lemmas.Checks.LinkPoly.Jones
import Canon.Lemmas.LinkPoly.ColoredJones

/-!
# The coloured Jones polynomials of a knot from the rules of the Kauffman bracket

The source defines the coloured Jones polynomial `J_K(n)` of a knot by its blackboard cables: the
Kauffman bracket is extended linearly to the combination of cables that the polynomial `S_{n-1}`
prescribes, where `S_0 = 1`, `S_1 = x`, `S_{n+2} = x S_{n+1} - S_n`.  This file states this
definition for any function with the rules of the Kauffman bracket and any sequence of polynomials
with this recursion, and proves that it gives the library's polynomial.

* `coloredJones_eq_sum`: the formula of the source, for a diagram of a knot.
-/

open Diagram LaurentPolynomial LinkPoly

namespace Checks.LinkPoly

/-- **The coloured Jones polynomial of a knot diagram.**  Let `br` obey the three rules of the
Kauffman bracket, and let the polynomials `S n` satisfy `S 0 = 1`, `S 1 = x` and
`S (n + 2) = x S (n + 1) - S n`.  For a diagram `D` of a knot with writhe `w`, the polynomial of the
colour `n + 1` is `((-1) ^ n * v ^ (((n + 1) ^ 2 - 1) / 4)) ^ w * (-1) ^ n` times the combination
of the brackets of the cables of `D` with `m` parallel copies whose coefficients are those of
`x ^ m` in `S n`; here `v ^ (-1 / 4)` is the variable of the bracket. -/
theorem coloredJones_eq_sum (br : PD → ℤ[T;T⁻¹])
    (hres : ∀ (D : PD) (c : D.Crossing),
      br D = T 1 * br (D.resolve c false) + T (-1) * br (D.resolve c true))
    (hloop : ∀ D : PD, br D.addLoop = (-T 2 - T (-2)) * br D)
    (hempty : ∀ D : PD, D.numCrossings = 0 → D.loops = 0 → br D = 1)
    (S : ℕ → Polynomial ℤ) (h0 : S 0 = 1) (h1 : S 1 = Polynomial.X)
    (hS : ∀ n, S (n + 2) = Polynomial.X * S (n + 1) - S n)
    (D : PD) (o : D.Orientation) (hD : D.numComponentsB = 1) (n : ℕ) :
    coloredJones D o (n + 1) =
      ((((-1) ^ n * (isUnit_T (R := ℤ) (-((n + 1 : ℤ) ^ 2 - 1))).unit) ^ D.writhe o :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (-1) ^ n *
        (S n).sum fun m c => (c : ℤ[T;T⁻¹]) * br (D.cable fun _ => m) := by
  set A : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit with hA
  have e1 : (A : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have e2 : ((A⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [e1, ← T_add]
    simp
  have e3 : (-T 1 ^ 2 - T (-1) ^ 2 : ℤ[T;T⁻¹]) = -T 2 - T (-2) := by
    rw [T_pow, T_pow]
    norm_num
  have hbr : ∀ E : PD, br E = bracketAt A E := by
    refine eq_bracketAt_of_rules A br ?_ ?_ hempty
    · rw [e1, e2]
      exact hres
    · rw [e1, e2, e3]
      exact hloop
  -- the recursion determines the polynomials
  have hcheb : ∀ n, S n = Polynomial.Chebyshev.S ℤ (n : ℤ) ∧
      S (n + 1) = Polynomial.Chebyshev.S ℤ ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ n ih =>
      refine ⟨by rw [ih.2]; push_cast; rfl, ?_⟩
      rw [hS, ih.1, ih.2]
      push_cast
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, Polynomial.Chebyshev.S_add_two]
  have hmap : Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n : ℤ) =
      (S n).map (Int.castRingHom ℤ[T;T⁻¹]) := by
    rw [(hcheb n).1, Polynomial.Chebyshev.map_S]
  have hcard : Fintype.card D.Component = 1 := by rw [PD.card_component, hD]
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hcard
  have hinj : Function.Injective (Int.castRingHom ℤ[T;T⁻¹]) := fun a b h => by
    have h' := congrArg (eval₂ (RingHom.id ℤ) 1) h
    simpa using h'
  have hunit : (isUnit_T (R := ℤ) (-((n + 1 : ℤ) ^ 2 - 1))).unit = A⁻¹ ^ ((n + 1) ^ 2 - 1) := by
    ext
    have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ n.succ_pos
    rw [IsUnit.unit_spec, Units.val_pow_eq_pow_val, e2, T_pow, Nat.cast_sub h1]
    push_cast
    rw [mul_neg_one]
  have hm : multiBracket D (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) =
      (S n).sum fun m c => (c : ℤ[T;T⁻¹]) * br (D.cable fun _ => m) := by
    unfold multiBracket
    rw [multiBracketAt_of_unique, hmap, Polynomial.support_map_of_injective _ hinj,
      Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbr, Polynomial.coeff_map]
    rfl
  have hn : ((n + 1 : ℕ) : ℤ) - 1 = n := by
    push_cast
    ring
  rw [coloredJones_eq_multiBracket, hcard, hunit, ← hm, hn, Nat.add_sub_cancel, mul_one]

end Checks.LinkPoly
