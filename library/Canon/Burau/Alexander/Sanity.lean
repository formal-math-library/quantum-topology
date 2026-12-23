import Canon.Alexander.Normalized
import Canon.Alexander.NormalizedPolynomial
import Canon.Burau.Alexander
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Braid.Generators
import Canon.Lemmas.Burau.Markov
import Canon.Lemmas.Burau.Reduced
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Burau.Skein
import Canon.Lemmas.Burau.Symmetry
import Canon.Lemmas.Burau.Values
import Mathlib.Tactic

/-!
# Tests for the Alexander polynomial of a closed braid

For the Alexander quotient: the equation that defines it and the uniqueness of its solution,
the formula through a minor of the unreduced Burau matrix, the values for the unknot in
several braid presentations, the torus knots and links of type `(2, k)`, the figure-eight
knot and the unlink of two components, the invariance under conjugation, and the units by
which the two stabilisations change it.

For the normalised Alexander polynomial: it differs from the quotient by a unit; for a braid
whose permutation is one cycle, so that its closure is a knot, it is symmetric with the value
`1` at `t = 1`, it is the only such multiple of the quotient, and no such multiple exists for
other braids; its values for the same knots and links; its invariance under conjugation,
under the two stabilisations and so under Markov equivalence; the Conway skein relation at a
crossing, the value `0` when a strand without crossings is added, and the closed formula in
terms of the quotient and of the reduced Burau matrix.

For a braid that closes to a knot of the 3-sphere: the quotient is an Alexander polynomial of
the knot, an order of the Alexander module of its complement; the Alexander polynomials of the
knot are the multiples of the normalised polynomial by the units `± t^j`; and the normalised
polynomial is the one among them that is symmetric with the value `1` at `t = 1`, that is the
normalised Alexander polynomial of the complement of the knot.
-/

namespace Burau

open LaurentPolynomial Braid.BraidGroup

/-- The braid on one strand closes to the unknot, with Alexander polynomial `1`. -/
theorem alexander_one_strand : alexander (1 : Braid.BraidGroup 1) = 1 := by
  rw [alexander_eq, alex_one_strand, map_one]
  simp

/-- The generator on two strands closes to the unknot, with Alexander polynomial `1`. -/
theorem alexander_two_σ : alexander (σ 0 : Braid.BraidGroup 2) = 1 := by
  have h := alex_two_σ_pow tUnit 1 1
  rw [pow_one] at h
  rw [alexander_eq, h, toAdd_exponentSum_σ]
  simp

/-- The inverse of the generator on two strands closes to the unknot, with Alexander
polynomial `1`. -/
theorem alexander_two_σ_inv : alexander ((σ 0)⁻¹ : Braid.BraidGroup 2) = 1 := by
  rw [alexander_eq, alex_two_σ_inv, toAdd_exponentSum_σ_inv, tUnit_inv_val, inv_one,
    Units.val_one, mul_one, ← T_add]
  simp

/-- The braid `σ 0 * σ 1` on three strands closes to the unknot, with Alexander
polynomial `1`. -/
theorem alexander_three_σ_mul_σ : alexander (σ 0 * σ 1 : Braid.BraidGroup 3) = 1 := by
  rw [alexander_eq, alex_three_σ_mul_σ, toAdd_exponentSum_mul, toAdd_exponentSum_σ,
    toAdd_exponentSum_σ]
  simp

/-- The closure of `σ 0 ^ (2 j + 1)` on two strands is the torus knot of type `(2, 2 j + 1)`;
its Alexander polynomial is `t^(-j) (1 - t + t² - ⋯ + t^(2 j))`. -/
theorem alexander_torus_two (j : ℕ) :
    alexander ((σ 0 : Braid.BraidGroup 2) ^ (2 * j + 1)) =
      T (-(j : ℤ)) * ∑ i ∈ Finset.range (2 * j + 1), (-(T 1 : LaurentPolynomial ℤ)) ^ i := by
  rw [alexander_eq, alex_two_σ_pow, toAdd_exponentSum_σ_pow, tUnit_val, Units.val_one, mul_one]
  congr 2
  push_cast
  omega

/-- The closure of `σ 0 ^ 3` on two strands is the trefoil knot, with Alexander polynomial
`t⁻¹ - 1 + t`. -/
theorem alexander_trefoil :
    alexander ((σ 0 : Braid.BraidGroup 2) ^ 3) = T (-1) - 1 + T 1 := by
  have h := alexander_torus_two 1
  have h1 : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by
    rw [← T_add]
    simp
  rw [show 2 * 1 + 1 = 3 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one]
  linear_combination (T 1 - 1 : LaurentPolynomial ℤ) * h1

/-- The closure of `σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹` on three strands is the figure-eight knot,
with Alexander polynomial `-t⁻¹ + 3 - t`. -/
theorem alexander_figureEight :
    alexander (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3) = -T (-1) + 3 - T 1 := by
  have h1 : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by
    rw [← T_add]
    simp
  rw [alexander_eq, alex_figureEight, tUnit_inv_val]
  simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ, toAdd_exponentSum_σ_inv]
  rw [show (((3 - 1 : ℕ) : ℤ) - (1 + -1 + 1 + -1)) / 2 = 1 from by norm_num]
  linear_combination (3 - T (-1) : LaurentPolynomial ℤ) * h1

/-- The closure of `σ 0 ^ 2` on two strands is the Hopf link. It has two components, the
exponent of the normalising power of `t` is rounded down, and the value is `t⁻¹ - 1`. -/
theorem alexander_hopf : alexander ((σ 0 : Braid.BraidGroup 2) ^ 2) = T (-1) - 1 := by
  have h1 : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by
    rw [← T_add]
    simp
  rw [alexander_eq, alex_two_σ_pow, toAdd_exponentSum_σ_pow, tUnit_val, Units.val_one, mul_one]
  rw [show (((2 - 1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) / 2 = -1 from by norm_num]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linear_combination (-1 : LaurentPolynomial ℤ) * h1

/-- Non-example: the trivial braid on two strands closes to the unlink of two components, a
split link, whose Alexander polynomial vanishes. -/
theorem alexander_two_one : alexander (1 : Braid.BraidGroup 2) = 0 := by
  have h := alex_two_σ_pow tUnit 1 0
  rw [pow_zero] at h
  rw [alexander_eq, h]
  simp

/-- The Alexander polynomial is invariant under conjugation of braids. -/
theorem alexander_conj {m : ℕ} (α β : Braid.BraidGroup m) :
    alexander (α * β * α⁻¹) = alexander β := by
  rw [alexander_eq, alexander_eq, alex_conj, exponentSum_conj]

/-- For a braid on `m` strands whose permutation is one cycle through all strands, the number
`m - 1` has the parity of the exponent sum. -/
theorem even_sub_exponentSum_of_isCycleOn {m : ℕ} (β : Braid.BraidGroup m)
    (h : (toPerm m β).IsCycleOn Set.univ) :
    Even ((((m - 1 : ℕ) : ℤ)) - Multiplicative.toAdd (exponentSum m β)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : Subsingleton (Braid.BraidGroup 0) :=
      Braid.BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    rw [Subsingleton.elim β 1]
    simp
  obtain ⟨g, rfl⟩ := Braid.BraidGroup.mk_surjective m β
  obtain ⟨w, rfl⟩ : ∃ w : List (Fin (m - 1) × Bool), FreeGroup.mk w = g := Quot.exists_rep g
  have hw : (Braid.strandPerm w).IsCycleOn Set.univ := by
    rw [Braid.strandPerm_eq_toPerm_inv]
    exact h.inv
  have h2 := ColoredJones.even_of_isCycleOn hm w hw
  rw [toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred hm]
  exact h2

/-- The Alexander polynomial of a braid on `m` strands whose exponent sum has the parity of
`m - 1` is symmetric under `t ↦ t⁻¹`. -/
theorem invert_alexander_of_even {m : ℕ} (β : Braid.BraidGroup m)
    (he : Even ((((m - 1 : ℕ) : ℤ)) - Multiplicative.toAdd (exponentSum m β))) :
    LaurentPolynomial.invert (alexander β) = alexander β :=
  invert_alexander β he

/-- For a braid whose permutation is one cycle through all strands, so that its closure is a
knot, the Alexander polynomial is normalised as the sources normalise the Alexander polynomial
of a knot: it is symmetric under `t ↦ t⁻¹` and takes the value `1` at `t = 1`. -/
theorem isConwayNormalized_alexander {m : ℕ} (β : Braid.BraidGroup m)
    (h : (toPerm m β).IsCycleOn Set.univ) :
    Alexander.IsConwayNormalized (alexander β) :=
  ⟨invert_alexander β (even_sub_exponentSum_of_isCycleOn β h),
    eval₂_one_alexander_of_isCycleOn β h⟩

/-- A positive stabilisation, which adds a strand and a positive crossing of the two last
strands, does not change the Alexander polynomial. -/
theorem alexander_inclSucc_mul_σ {n : ℕ} (γ : Braid.BraidGroup (n + 1)) :
    alexander (inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n)) = alexander γ := by
  rw [alexander_eq, alexander_eq, alex_inclSucc_mul_σ, toAdd_exponentSum_inclSucc_mul_σ]
  congr 2
  push_cast
  omega

/-- A negative stabilisation, which adds a strand and a negative crossing of the two last
strands, does not change the Alexander polynomial. -/
theorem alexander_inclSucc_mul_σ_inv {n : ℕ} (γ : Braid.BraidGroup (n + 1)) :
    alexander (inclSucc (n + 1) γ * (σ (n := n + 2) (Fin.last n))⁻¹) = alexander γ := by
  rw [alexander_eq, alexander_eq, alex_inclSucc_mul_σ_inv, toAdd_exponentSum_inclSucc_mul_σ_inv,
    tUnit_inv_val, inv_one, Units.val_one, mul_one, ← mul_assoc, ← T_add]
  congr 2
  push_cast
  omega

/-- The Alexander polynomial is an invariant of Markov equivalence: two braids, on any numbers
of strands, that are related by conjugations, stabilisations and destabilisations have the
same Alexander polynomial. -/
theorem alexander_eq_of_markovEquiv {x y : Σ n, Braid.BraidGroup n}
    (h : Braid.MarkovEquiv x y) : alexander x.2 = alexander y.2 := by
  refine Braid.MarkovEquiv.eq_of_invariant (fun n β => alexander β) ?_ ?_ ?_ h
  · intro n α γ
    have h1 := alexander_conj α⁻¹ γ
    rwa [inv_inv] at h1
  · intro n γ
    exact alexander_inclSucc_mul_σ γ
  · intro n γ
    exact alexander_inclSucc_mul_σ_inv γ

/-- The Conway skein relation at a crossing of a closed braid, when `m - 1 - e` is even for
the exponent sum `e` of the braid `α γ` without the crossing, as it is when the closure of
`α γ` is a knot: the Alexander polynomials of `α σᵢ γ`, `α σᵢ⁻¹ γ` and `α γ` satisfy
`Δ₊ - Δ₋ = (t⁻¹ - 1) Δ₀`. Here `Δ₊` and `Δ₋` belong to closures with an even number of
components, for which the power of `t` in the Alexander polynomial is rounded down; with
`-t^(1/2) Δ±` in their place the relation reads `Δ₊ - Δ₋ = (t^(1/2) - t^(-1/2)) Δ₀`. -/
theorem skein_alexander_of_even {m : ℕ} (α γ : Braid.BraidGroup m) (i : Fin (m - 1))
    (h : Even ((((m - 1 : ℕ) : ℤ)) - Multiplicative.toAdd (exponentSum m (α * γ)))) :
    alexander (α * σ i * γ) - alexander (α * (σ i)⁻¹ * γ) = (T (-1) - 1) * alexander (α * γ) :=
  alexander_skein_of_even α γ i h

/-- The Conway skein relation at a crossing of a closed braid, when `m - 1 - e` is odd for the
exponent sum `e` of the braid `α γ` without the crossing, as it is when the closures of
`α σᵢ γ` and `α σᵢ⁻¹ γ` are knots: the Alexander polynomials of `α σᵢ γ`, `α σᵢ⁻¹ γ` and
`α γ` satisfy `Δ₊ - Δ₋ = (1 - t) Δ₀`. Here `Δ₀` belongs to a closure with an even number of
components, for which the power of `t` in the Alexander polynomial is rounded down; with
`-t^(1/2) Δ₀` in its place the relation reads `Δ₊ - Δ₋ = (t^(1/2) - t^(-1/2)) Δ₀`. -/
theorem skein_alexander_of_odd {m : ℕ} (α γ : Braid.BraidGroup m) (i : Fin (m - 1))
    (h : Odd ((((m - 1 : ℕ) : ℤ)) - Multiplicative.toAdd (exponentSum m (α * γ)))) :
    alexander (α * σ i * γ) - alexander (α * (σ i)⁻¹ * γ) = (1 - T 1) * alexander (α * γ) :=
  alexander_skein_of_odd α γ i h

/-- Adding a strand without crossings to a braid on at least one strand, which adds to the
closure an unknotted component that is split from the rest, makes the Alexander polynomial
zero. -/
theorem alexander_inclSucc {n : ℕ} (γ : Braid.BraidGroup (n + 1)) :
    alexander (inclSucc (n + 1) γ) = 0 := by
  have h1 := alexander_inclSucc_mul_σ γ
  have h2 := alexander_inclSucc_mul_σ_inv γ
  have hev : ∀ p : LaurentPolynomial ℤ, p = 0 →
      LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) p = 0 :=
    fun p hp => by rw [hp, map_zero]
  rcases Int.even_or_odd ((((n + 2 - 1 : ℕ) : ℤ)) -
    Multiplicative.toAdd (exponentSum (n + 2) (inclSucc (n + 1) γ * 1))) with he | ho
  · have h3 := alexander_skein_of_even (inclSucc (n + 1) γ) 1 (Fin.last n) he
    rw [mul_one, mul_one, mul_one, h1, h2, sub_self] at h3
    refine (mul_eq_zero.mp h3.symm).resolve_left fun h0 => ?_
    have h4 := hev _ h0
    rw [map_sub, map_one, LaurentPolynomial.eval₂_T] at h4
    norm_num at h4
  · have h3 := alexander_skein_of_odd (inclSucc (n + 1) γ) 1 (Fin.last n) ho
    rw [mul_one, mul_one, mul_one, h1, h2, sub_self] at h3
    refine (mul_eq_zero.mp h3.symm).resolve_left fun h0 => ?_
    have h4 := hev _ h0
    rw [map_sub, map_one, LaurentPolynomial.eval₂_T] at h4
    norm_num at h4

/-- The Alexander quotient of a braid `β` on `m ≥ 1` strands satisfies the equation that
defines it: its product with `1 + t + ⋯ + t^(m-1)` is the determinant of `ρ̄(β) - 1` for the
reduced Burau matrix `ρ̄(β)`. -/
theorem sum_mul_alexanderQuotient {m : ℕ} (hm : 0 < m) (β : Braid.BraidGroup m) :
    (∑ j ∈ Finset.range m, (T (j : ℤ) : LaurentPolynomial ℤ)) * alexanderQuotient β =
      Matrix.det (((reducedBurau m β : GL (Fin (m - 1)) (LaurentPolynomial ℤ)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) - 1) :=
  sum_range_T_mul_alexanderQuotient hm β

/-- The equation that defines the Alexander quotient of a braid on `m ≥ 1` strands has no
other solution: the division by `1 + t + ⋯ + t^(m-1)` involves no choice. -/
theorem alexanderQuotient_unique {m : ℕ} (hm : 0 < m) (β : Braid.BraidGroup m)
    (Δ : LaurentPolynomial ℤ)
    (h : (∑ j ∈ Finset.range m, (T (j : ℤ) : LaurentPolynomial ℤ)) * Δ =
      Matrix.det (((reducedBurau m β : GL (Fin (m - 1)) (LaurentPolynomial ℤ)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) - 1)) :
    Δ = alexanderQuotient β :=
  mul_left_cancel₀ (sum_range_T_ne_zero hm)
    (h.trans (sum_range_T_mul_alexanderQuotient hm β).symm)

/-- The Alexander quotient is a rescaling of the characteristic polynomial of the reduced
Burau matrix: on `m ≥ 1` strands its product with `1 + t + ⋯ + t^(m-1)` is `(-1)^(m-1)` times
the value at `1` of the characteristic polynomial of `ρ̄(β)`. -/
theorem sum_mul_alexanderQuotient_eq_eval_charpoly {m : ℕ} (hm : 0 < m)
    (β : Braid.BraidGroup m) :
    (∑ j ∈ Finset.range m, (T (j : ℤ) : LaurentPolynomial ℤ)) * alexanderQuotient β =
      (-1) ^ (m - 1) * Polynomial.eval 1
        (Matrix.charpoly ((reducedBurau m β : GL (Fin (m - 1)) (LaurentPolynomial ℤ)) :
          Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ))) := by
  rw [sum_range_T_mul_alexanderQuotient hm, Matrix.eval_charpoly, map_one, ← neg_sub,
    Matrix.det_neg, Fintype.card_fin]

/-- The Alexander quotient through the unreduced Burau matrix `B` of the braid: it is
`(-1)^(m-1)` times the determinant of `1 - B` without its first row and its first column. -/
theorem alexanderQuotient_eq_det_minor {m : ℕ} (β : Braid.BraidGroup m) :
    alexanderQuotient β = (-1) ^ (m - 1) *
      Matrix.det (Matrix.of fun k l : Fin (m - 1) =>
        (1 - (burau m β : Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)))
          ⟨k.val + 1, by omega⟩ ⟨l.val + 1, by omega⟩) := by
  rw [alexanderQuotient_eq, burau_eq_rep]
  rfl

/-- The braid on one strand closes to the unknot; its Alexander quotient is `1`. -/
theorem alexanderQuotient_one_strand : alexanderQuotient (1 : Braid.BraidGroup 1) = 1 := by
  rw [alexanderQuotient_eq, alex_one_strand]
  simp

/-- The generator on two strands closes to the unknot; its Alexander quotient
`(-t - 1) / (1 + t)` is the unit `-1`. -/
theorem alexanderQuotient_two_σ : alexanderQuotient (σ 0 : Braid.BraidGroup 2) = -1 := by
  have h := alex_two_σ_pow tUnit 1 1
  rw [pow_one] at h
  rw [alexanderQuotient_eq, h]
  simp

/-- The inverse of the generator on two strands closes to the unknot; its Alexander quotient
`(-t⁻¹ - 1) / (1 + t)` is the unit `-t⁻¹`. -/
theorem alexanderQuotient_two_σ_inv :
    alexanderQuotient ((σ 0)⁻¹ : Braid.BraidGroup 2) = -T (-1) := by
  rw [alexanderQuotient_eq, alex_two_σ_inv, tUnit_inv_val, inv_one, Units.val_one, mul_one]
  simp

/-- The Alexander quotient of the braid `σ 0 ^ k` on two strands, whose closure is the torus
knot or link of type `(2, k)`, is `((-t)^k - 1) / (1 + t) = -(1 - t + t² - ⋯ ± t^(k-1))`. -/
theorem alexanderQuotient_two_σ_pow (k : ℕ) :
    alexanderQuotient ((σ 0 : Braid.BraidGroup 2) ^ k) =
      -∑ j ∈ Finset.range k, (-(T 1 : LaurentPolynomial ℤ)) ^ j := by
  rw [alexanderQuotient_eq, alex_two_σ_pow, tUnit_val, Units.val_one, mul_one]
  simp

/-- The closure of `σ 0 ^ 3` on two strands is the trefoil knot; its Alexander quotient is
`-1 + t - t²`. -/
theorem alexanderQuotient_trefoil :
    alexanderQuotient ((σ 0 : Braid.BraidGroup 2) ^ 3) = -1 + T 1 - T 2 := by
  rw [alexanderQuotient_two_σ_pow]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show (T 2 : LaurentPolynomial ℤ) = T 1 * T 1 from by rw [← T_add]; rfl]
  ring

/-- The closure of `σ 0 ^ 2` on two strands is the Hopf link; its Alexander quotient is
`t - 1`. -/
theorem alexanderQuotient_hopf :
    alexanderQuotient ((σ 0 : Braid.BraidGroup 2) ^ 2) = T 1 - 1 := by
  rw [alexanderQuotient_two_σ_pow]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- The closure of `σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹` on three strands is the figure-eight knot;
its Alexander quotient is `-t⁻² + 3 t⁻¹ - 1`. -/
theorem alexanderQuotient_figureEight :
    alexanderQuotient (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3) =
      -T (-2) + 3 * T (-1) - 1 := by
  rw [alexanderQuotient_eq, alex_figureEight, tUnit_inv_val]
  rw [show (T (-2) : LaurentPolynomial ℤ) = T (-1) * T (-1) from by rw [← T_add]; rfl,
    show (3 - 1 : ℕ) = 2 from rfl]
  ring

/-- Non-example: the trivial braid on two strands closes to the unlink of two components, a
split link, and its Alexander quotient vanishes. -/
theorem alexanderQuotient_two_one : alexanderQuotient (1 : Braid.BraidGroup 2) = 0 := by
  have h := alex_two_σ_pow tUnit 1 0
  rw [pow_zero] at h
  rw [alexanderQuotient_eq, h]
  simp

/-- The braid on no strands, for which the sum `1 + t + ⋯ + t^(m-1)` is empty, has the
Alexander quotient `1`. -/
theorem alexanderQuotient_zero_strands : alexanderQuotient (1 : Braid.BraidGroup 0) = 1 := by
  have : IsEmpty (Fin (0 - 1)) := Fin.isEmpty
  rw [alexanderQuotient_eq, alex, Matrix.det_isEmpty]
  simp

/-- The Alexander quotient is invariant under conjugation of braids. -/
theorem alexanderQuotient_conj {m : ℕ} (α β : Braid.BraidGroup m) :
    alexanderQuotient (α * β * α⁻¹) = alexanderQuotient β := by
  rw [alexanderQuotient_eq, alexanderQuotient_eq, alex_conj]

/-- A positive stabilisation changes the sign of the Alexander quotient: the quotient is an
invariant of the closure only up to units. -/
theorem alexanderQuotient_inclSucc_mul_σ {n : ℕ} (γ : Braid.BraidGroup (n + 1)) :
    alexanderQuotient (inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n)) =
      -alexanderQuotient γ := by
  rw [alexanderQuotient_eq, alexanderQuotient_eq, alex_inclSucc_mul_σ]
  simp only [Nat.add_sub_cancel]
  ring

/-- A negative stabilisation multiplies the Alexander quotient by the unit `-t⁻¹`. -/
theorem alexanderQuotient_inclSucc_mul_σ_inv {n : ℕ} (γ : Braid.BraidGroup (n + 1)) :
    alexanderQuotient (inclSucc (n + 1) γ * (σ (n := n + 2) (Fin.last n))⁻¹) =
      -T (-1) * alexanderQuotient γ := by
  rw [alexanderQuotient_eq, alexanderQuotient_eq, alex_inclSucc_mul_σ_inv, tUnit_inv_val,
    inv_one, Units.val_one, mul_one]
  simp only [Nat.add_sub_cancel]
  ring

/-- Two integral Laurent polynomials are associated, that is they differ by a unit of the
ring, exactly when one is the other times `t^k` or `-t^k` for an integer `k`. -/
theorem associated_iff_exists_T (p q : LaurentPolynomial ℤ) :
    Associated p q ↔ ∃ k : ℤ, q = T k * p ∨ q = -(T k * p) := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨k, hk | hk⟩ := LaurentPolynomial.int_isUnit_iff.mp w.isUnit
    · exact ⟨k, Or.inl (by rw [hk, mul_comm])⟩
    · exact ⟨k, Or.inr (by rw [hk, mul_neg, mul_comm])⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨(isUnit_T (R := ℤ) k).unit, by rw [IsUnit.unit_spec, mul_comm]⟩
    · exact ⟨((isUnit_T (R := ℤ) k).neg).unit,
        by rw [IsUnit.unit_spec, mul_neg, mul_comm]⟩

/-- The normalised Alexander polynomial differs from the Alexander quotient by a unit of the
ring of integral Laurent polynomials. -/
theorem associated_alexander {m : ℕ} (β : Braid.BraidGroup m) :
    Associated (alexander β) (alexanderQuotient β) := by
  have h1 : IsUnit ((-1 : LaurentPolynomial ℤ) ^ (m - 1) *
      T (-((((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) / 2))) :=
    (isUnit_one.neg.pow _).mul (isUnit_T _)
  refine ⟨h1.unit, ?_⟩
  rw [IsUnit.unit_spec, alexander_eq, alexanderQuotient_eq]
  have h2 : (T ((((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) / 2) :
      LaurentPolynomial ℤ) *
      T (-((((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) / 2)) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  linear_combination ((-1 : LaurentPolynomial ℤ) ^ (m - 1) * alex tUnit 1 β) * h2

/-- The normalised Alexander polynomial in closed form, for every braid `β` on `m` strands
with exponent sum `e`: it is `(-1)^(m-1) t^((m-1-e)/2)` times the Alexander quotient, the
exponent being rounded down. -/
theorem alexander_eq_mul_alexanderQuotient {m : ℕ} (β : Braid.BraidGroup m) :
    alexander β = (-1) ^ (m - 1) *
      T ((((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) / 2) *
        alexanderQuotient β := by
  have h2 : ((-1 : LaurentPolynomial ℤ) ^ (m - 1)) * (-1) ^ (m - 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [alexander_eq, alexanderQuotient_eq]
  linear_combination (-(T ((((m - 1 : ℕ) : ℤ) -
    Multiplicative.toAdd (exponentSum m β)) / 2) * alex tUnit 1 β)) * h2

/-- The normalisation involves no choice: a Laurent polynomial that differs from the
Alexander quotient of a braid by a unit, is symmetric under `t ↦ t⁻¹` and takes the value `1`
at `t = 1` is the normalised Alexander polynomial of the braid. -/
theorem alexander_unique {m : ℕ} (β : Braid.BraidGroup m) (Δ : LaurentPolynomial ℤ)
    (h : Associated Δ (alexanderQuotient β)) (hn : Alexander.IsConwayNormalized Δ) :
    Δ = alexander β := by
  rw [alexanderQuotient_eq] at h
  rw [alexander_eq]
  exact eq_T_mul_alex_of_normalized β h hn.1 hn.2

/-- The Alexander quotient of a braid has a normalised multiple by a unit exactly when the
permutation of the braid is one cycle through all strands, that is when its closure is a
knot. -/
theorem exists_isConwayNormalized_iff {m : ℕ} (β : Braid.BraidGroup m) :
    (∃ Δ : LaurentPolynomial ℤ, Associated Δ (alexanderQuotient β) ∧
      Alexander.IsConwayNormalized Δ) ↔ (toPerm m β).IsCycleOn Set.univ := by
  constructor
  · rintro ⟨Δ, ⟨w, hw⟩, -, h1⟩
    by_contra hcyc
    have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) hw
    rw [alexanderQuotient_eq, map_mul, map_mul, h1, one_mul, eval₂_one_alex,
      alex_one_one_of_not_isCycleOn β hcyc, mul_zero] at h2
    have h3 := (w.isUnit.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1)).ne_zero
    exact h3 h2
  · intro h
    exact ⟨alexander β, associated_alexander β, isConwayNormalized_alexander β h⟩

/-- The condition in the definition of the normalised Alexander polynomial: exactly one
multiple of the Alexander quotient by a unit is symmetric with the value `1` at `t = 1` if and
only if the permutation of the braid is one cycle through all strands, that is if its closure
is a knot. So the other branch of the definition is met only by closures with several
components. -/
theorem existsUnique_normalized_iff {m : ℕ} (β : Braid.BraidGroup m) :
    (∃! Δ : LaurentPolynomial ℤ, Associated Δ (alexanderQuotient β) ∧
      LaurentPolynomial.invert Δ = Δ ∧ LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1) ↔
      (toPerm m β).IsCycleOn Set.univ := by
  constructor
  · rintro ⟨Δ, ⟨h1, h2, h3⟩, -⟩
    exact (exists_isConwayNormalized_iff β).mp ⟨Δ, h1, h2, h3⟩
  · intro h
    have hn := isConwayNormalized_alexander β h
    exact ⟨alexander β, ⟨associated_alexander β, hn.1, hn.2⟩,
      fun Δ hΔ => alexander_unique β Δ hΔ.1 ⟨hΔ.2.1, hΔ.2.2⟩⟩

/-- Non-example: the Alexander quotient `t - 1` of the braid `σ 0 ^ 2`, whose closure is the
Hopf link, has no normalised multiple by a unit, since it vanishes at `t = 1`. -/
theorem not_exists_isConwayNormalized_hopf :
    ¬ ∃ Δ : LaurentPolynomial ℤ,
      Associated Δ (alexanderQuotient ((σ 0 : Braid.BraidGroup 2) ^ 2)) ∧
        Alexander.IsConwayNormalized Δ := by
  rintro ⟨Δ, ⟨w, hw⟩, -, h1⟩
  have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) hw
  rw [alexanderQuotient_hopf, map_mul, h1, one_mul, map_sub, map_one,
    LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, sub_self] at h2
  exact (w.isUnit.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1)).ne_zero h2

/-- The braid on no strands has the normalised Alexander polynomial `1`. -/
theorem alexander_zero_strands : alexander (1 : Braid.BraidGroup 0) = 1 := by
  have : IsEmpty (Fin (0 - 1)) := Fin.isEmpty
  rw [alexander_eq, alex, Matrix.det_isEmpty]
  simp

/-- The closure of `σ 0 ^ 4` on two strands is the torus link of type `(2, 4)`, with two
components; the value is `t⁻² - t⁻¹ + 1 - t`. -/
theorem alexander_torus_two_four :
    alexander ((σ 0 : Braid.BraidGroup 2) ^ 4) = T (-2) - T (-1) + 1 - T 1 := by
  have h1 : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by
    rw [← T_add]
    simp
  rw [alexander_eq, alex_two_σ_pow, toAdd_exponentSum_σ_pow, tUnit_val, Units.val_one, mul_one]
  rw [show (((2 - 1 : ℕ) : ℤ) - ((4 : ℕ) : ℤ)) / 2 = -2 from by norm_num]
  rw [show (T (-2) : LaurentPolynomial ℤ) = T (-1) * T (-1) from by rw [← T_add]; rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linear_combination (-T (-1) + T (-1) * T 1 + 1 - T (-1) * T 1 * T 1 - T 1 :
    LaurentPolynomial ℤ) * h1

/-- The formula of the source with the normalising factor: for a braid `β` on `m ≥ 1` strands
with exponent sum `e` and reduced Burau matrix `ρ̄(β)`, the product of `1 + t + ⋯ + t^(m-1)`
and the normalised Alexander polynomial of `β` is `(-1)^(m-1) t^((m-1-e)/2)` times the
determinant of `ρ̄(β) - 1`. -/
theorem sum_mul_alexander {m : ℕ} (hm : 0 < m) (β : Braid.BraidGroup m) :
    (∑ j ∈ Finset.range m, (T (j : ℤ) : LaurentPolynomial ℤ)) * alexander β =
      (-1) ^ (m - 1) *
        T ((((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) / 2) *
        Matrix.det (((reducedBurau m β : GL (Fin (m - 1)) (LaurentPolynomial ℤ)) :
          Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) - 1) := by
  rw [← sum_range_T_mul_alexanderQuotient hm, alexander_eq_mul_alexanderQuotient]
  ring

section Knot

open scoped Manifold

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {m : ℕ} {β : Braid.BraidGroup m}

/-- The formula of the source computes the Alexander polynomial of the closed braid. Let the
knot `K` of the 3-sphere be isotopic to the image in the sphere of a knot `k` of `ℝ³` that is a
closure of the braid `β`. Then the Alexander polynomials of `K`, the orders of the Alexander
module of the complement of `K`, are exactly the products of the normalised Alexander
polynomial of `β` with the units `± t^j`. -/
theorem isAlexanderPolynomial_complement_iff_alexander (hK : K.IsotopicB k.toSphere)
    (hβ : Braid.IsClosure β k) (Δ : LaurentPolynomial ℤ) :
    Alexander.IsAlexanderPolynomial ↥K.complement Δ ↔
      ∃ j : ℤ, Δ = T j * alexander β ∨ Δ = -(T j * alexander β) :=
  Alexander.isAlexanderPolynomial_iff_of_isClosure hK hβ Δ

/-- For a knot `K` of the 3-sphere that is isotopic to the image of a closure of the braid `β`,
the quotient of the determinant of `ρ̄(β) - 1` by `1 + t + ⋯ + t^(m-1)` is an Alexander
polynomial of `K`: an order of the Alexander module of the complement of `K`. -/
theorem isAlexanderPolynomial_complement_alexanderQuotient (hK : K.IsotopicB k.toSphere)
    (hβ : Braid.IsClosure β k) :
    Alexander.IsAlexanderPolynomial ↥K.complement (alexanderQuotient β) :=
  (Alexander.isAlexanderPolynomial_iff_of_isClosure hK hβ _).2
    ((associated_iff_exists_T _ _).mp (associated_alexander β))

/-- The normalised Alexander polynomial of a knot: for a knot `K` of the 3-sphere that is
isotopic to the image of a closure of the braid `β`, an Alexander polynomial of `K` that is
symmetric under `t ↦ t⁻¹` with the value `1` at `t = 1` is the normalised Alexander polynomial
of `β`. -/
theorem eq_alexander_of_isAlexanderPolynomial_complement {Δ : LaurentPolynomial ℤ}
    (hK : K.IsotopicB k.toSphere) (hβ : Braid.IsClosure β k)
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ)
    (hn : Alexander.IsConwayNormalized Δ) : Δ = alexander β :=
  hn.eq_alexander_of_isClosure hΔ hK hβ

/-- The normalised Alexander polynomial of a braid is that of the complement of the closed braid:
for a knot `K` of the 3-sphere that is isotopic to the image of a closure of the braid `β`, the
normalised Alexander polynomial of the complement of `K` is the one of `β` and no other. -/
theorem isNormalizedAlexanderPolynomial_complement_iff (hK : K.IsotopicB k.toSphere)
    (hβ : Braid.IsClosure β k) (Δ : LaurentPolynomial ℤ) :
    Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ↔ Δ = alexander β := by
  refine ⟨fun h => eq_alexander_of_isAlexanderPolynomial_complement hK hβ h.1 h.2, ?_⟩
  rintro rfl
  exact ⟨(isAlexanderPolynomial_complement_iff_alexander hK hβ _).2 ⟨0, .inl (by simp)⟩,
    Alexander.invert_alexander_of_isClosure hβ, Alexander.eval₂_one_alexander_of_isClosure hβ⟩

end Knot

end Burau
