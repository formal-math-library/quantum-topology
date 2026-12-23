import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Perm.CycleCount
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.List

/-!
# Tests for the exponent sum of a braid

Values of `Braid.BraidGroup.exponentSum` on generators, on words, on small braids and on the
Garside element; invariance under conjugation, and the generators are all conjugate; the
exponent sum as the abelianisation of the braid group (every homomorphism to a commutative
group factors through it, its kernel is the commutator subgroup, its image is all of `ℤ` from
two strands on, and it induces an isomorphism from the abelianisation onto `ℤ`); the parity of
the exponent sum in terms of the number of cycles of the permutation of the braid; the braid
group on two strands is infinite cyclic; braids that the exponent sum does not tell apart.
The exponent sum of a power of the Garside element times a positive word, and the finiteness
it gives: a conjugacy class has only finitely many members from which a given power of the
Garside element can be split off.
-/

namespace Braid

namespace BraidGroup

section Values

/-- Value. A generator has exponent sum `1`. -/
theorem exponentSum_σ_eq_one {n : ℕ} (i : Fin (n - 1)) :
    Multiplicative.toAdd (exponentSum n (σ i)) = 1 :=
  toAdd_exponentSum_σ i

/-- Value. The inverse of a generator has exponent sum `-1`. -/
theorem exponentSum_σ_inv_eq_neg_one {n : ℕ} (i : Fin (n - 1)) :
    Multiplicative.toAdd (exponentSum n (σ i)⁻¹) = -1 :=
  toAdd_exponentSum_σ_inv i

/-- Value. The power `σ i ^ k` has exponent sum `k`, for every integer `k`. -/
theorem exponentSum_σ_zpow_eq {n : ℕ} (i : Fin (n - 1)) (k : ℤ) :
    Multiplicative.toAdd (exponentSum n (σ i ^ k)) = k :=
  toAdd_exponentSum_σ_zpow i k

/-- Value. The exponent sum of the braid of a word is the number of its letters that are
generators minus the number of its letters that are inverses of generators. -/
theorem exponentSum_mk_eq_count {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk w))) =
      (w.countP fun x => x.2 = true) - (w.countP fun x => x.2 = false) :=
  toAdd_exponentSum_mk w

/-- Value. On two strands the braid `σ 0 ^ 3`, whose closure is a trefoil, has exponent sum
`3`. -/
theorem exponentSum_two_σ_zero_cube :
    Multiplicative.toAdd (exponentSum 2 (σ 0 * σ 0 * σ 0)) = 3 := by
  simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ]
  rfl

/-- Value. On three strands the braid `σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹`, whose closure is the
figure-eight knot, has exponent sum `0`. -/
theorem exponentSum_three_figure_eight :
    Multiplicative.toAdd (exponentSum 3 (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹)) = 0 := by
  simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ, toAdd_exponentSum_σ_inv]
  rfl

/-- Value. On four strands the braid `σ 0 * σ 1 * σ 2 * σ 1 * (σ 0)⁻¹` has exponent sum `3`. -/
theorem exponentSum_four_mixed :
    Multiplicative.toAdd (exponentSum 4 (σ 0 * σ 1 * σ 2 * σ 1 * (σ 0)⁻¹)) = 3 := by
  simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ, toAdd_exponentSum_σ_inv]
  rfl

/-- Value. The Garside element of the braid group on `n` strands has exponent sum
`n * (n - 1) / 2`. -/
theorem exponentSum_garside_eq (n : ℕ) :
    Multiplicative.toAdd (exponentSum n (garside n)) = ((n * (n - 1) / 2 : ℕ) : ℤ) :=
  toAdd_exponentSum_garside n

/-- Value. The Garside element on four strands has exponent sum `6`. -/
theorem exponentSum_garside_four : Multiplicative.toAdd (exponentSum 4 (garside 4)) = 6 := by
  rw [toAdd_exponentSum_garside]
  rfl

end Values

section Properties

/-- Property. The exponent sum is a class function: conjugate braids have the same exponent
sum. -/
theorem exponentSum_conj_eq {n : ℕ} (a b : BraidGroup n) :
    exponentSum n (a * b * a⁻¹) = exponentSum n b :=
  exponentSum_conj a b

/-- Property. All the generators of the braid group are conjugate to each other. -/
theorem σ_conj_σ {n : ℕ} (i j : Fin (n - 1)) : IsConj (σ i : BraidGroup n) (σ j) :=
  isConj_σ i j

/-- Property. With at least two strands every integer is an exponent sum: the image is
infinite cyclic. -/
theorem exponentSum_onto {n : ℕ} (hn : 2 ≤ n) : Function.Surjective (exponentSum n) :=
  exponentSum_surjective hn

/-- Property. The exponent sum is the abelianisation: a homomorphism from the braid group to a
commutative group sends every generator to one element `a`, and sends a braid to the power of
`a` by its exponent sum. -/
theorem map_eq_zpow_toAdd_exponentSum {n : ℕ} {A : Type*} [CommGroup A] (φ : BraidGroup n →* A)
    (i : Fin (n - 1)) (b : BraidGroup n) :
    φ b = φ (σ i) ^ Multiplicative.toAdd (exponentSum n b) :=
  map_eq_zpow_exponentSum φ (φ (σ i)) (fun j => map_σ_eq φ j i) b

/-- Property. With at least two strands, every homomorphism from the braid group to a
commutative group factors through the exponent sum, in exactly one way. -/
theorem existsUnique_factor_exponentSum {n : ℕ} (hn : 2 ≤ n) {A : Type*} [CommGroup A]
    (φ : BraidGroup n →* A) :
    ∃! ψ : Multiplicative ℤ →* A, φ = ψ.comp (exponentSum n) := by
  refine ⟨zpowersHom A (φ (σ (⟨0, by omega⟩ : Fin (n - 1)))), ?_, ?_⟩
  · refine MonoidHom.ext fun b => ?_
    rw [MonoidHom.comp_apply, zpowersHom_apply]
    exact map_eq_zpow_toAdd_exponentSum φ _ b
  · intro ψ hψ
    refine MonoidHom.ext fun k => ?_
    rw [hψ, MonoidHom.comp_apply, exponentSum_σ, zpowersHom_apply, ← map_zpow, ← ofAdd_zsmul]
    simp

/-- Property. The kernel of the exponent sum is the commutator subgroup of the braid group. -/
theorem ker_exponentSum_eq_commutator (n : ℕ) :
    (exponentSum n).ker = commutator (BraidGroup n) :=
  ker_exponentSum n

/-- Property. With at least two strands the abelianisation of the braid group is infinite
cyclic: the exponent sum induces an isomorphism from the abelianisation onto the integers. -/
theorem exists_abelianization_mulEquiv {n : ℕ} (hn : 2 ≤ n) :
    ∃ e : Abelianization (BraidGroup n) ≃* Multiplicative ℤ,
      ∀ b : BraidGroup n, e (Abelianization.of b) = exponentSum n b := by
  refine ⟨MulEquiv.ofBijective (Abelianization.lift (exponentSum n)) ⟨?_, ?_⟩, fun b => ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
    have hb : b ∈ commutator (BraidGroup n) := by
      rw [← ker_exponentSum]
      exact hx
    exact (QuotientGroup.eq_one_iff b).2 hb
  · intro k
    obtain ⟨b, rfl⟩ := exponentSum_surjective hn k
    exact ⟨Abelianization.of b, Abelianization.lift_apply_of (exponentSum n) b⟩
  · exact Abelianization.lift_apply_of (exponentSum n) b

/-- Property. The sign of a permutation of `n` points with `c` cycles, fixed points included,
is `(-1) ^ (n + c)`. -/
theorem sign_eq_neg_one_pow_add_card_cycles {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign π =
      (-1 : ℤˣ) ^ (n + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π))) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    rw [map_one, Equiv.Perm.card_cycles_one, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (Even.neg_one_pow ⟨n, rfl⟩).symm
  | swap_mul f x y hxy ih =>
    rw [map_mul, Equiv.Perm.sign_swap hxy, ih]
    by_cases h : f.SameCycle x y
    · rw [Equiv.Perm.card_cycles_swap_mul_of_sameCycle f h hxy, ← add_assoc, pow_succ]
      simp
    · rw [← Equiv.Perm.card_cycles_swap_mul_of_not_sameCycle f h, ← add_assoc, pow_succ]
      simp

/-- Property. For a braid on `n` strands with exponent sum `e` whose permutation has `c` cycles,
fixed points included (`c` is the number of components of the closure of the braid), the integer
`e - n + c` is even. -/
theorem even_exponentSum_sub_add_card_cycles {n : ℕ} (b : BraidGroup n) :
    Even (Multiplicative.toAdd (exponentSum n b) - n +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm n b)))) := by
  have h : Equiv.Perm.sign.comp (toPerm n) = (zpowersHom ℤˣ (-1)).comp (exponentSum n) := by
    ext1 i
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, toPerm_σ_eq_swap, exponentSum_σ,
      Equiv.Perm.sign_swap (by rw [Ne, Fin.ext_iff]; simp)]
    simp
  have h1 : Equiv.Perm.sign (toPerm n b) =
      (-1 : ℤˣ) ^ Multiplicative.toAdd (exponentSum n b) :=
    congrArg (fun f : BraidGroup n →* ℤˣ => f b) h
  rw [sign_eq_neg_one_pow_add_card_cycles, ← zpow_natCast] at h1
  have h2 : (-1 : ℤˣ) ^ (Multiplicative.toAdd (exponentSum n b) - n +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm n b)))) = 1 := by
    have h3 : Multiplicative.toAdd (exponentSum n b) - n +
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm n b))) =
        Multiplicative.toAdd (exponentSum n b) +
          ((n + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm n b))) : ℕ) : ℤ) -
          2 * n := by
      push_cast
      ring
    rw [h3, zpow_sub, zpow_add, ← h1, ← zpow_add, ← two_mul, zpow_mul, zpow_mul]
    simp
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  rw [Odd.neg_one_zpow hodd] at h2
  exact absurd h2 (by decide)

/-- Property. The braid group on two strands is infinite cyclic, generated by `σ 0`: every
braid on two strands is the power of `σ 0` by its exponent sum. -/
theorem eq_σ_zero_zpow_of_two (b : BraidGroup 2) :
    b = σ 0 ^ Multiplicative.toAdd (exponentSum 2 b) := by
  have h : MonoidHom.id (BraidGroup 2) =
      (zpowersHom (BraidGroup 2) (σ 0)).comp (exponentSum 2) := by
    ext1 i
    rw [MonoidHom.comp_apply, exponentSum_σ, zpowersHom_apply, MonoidHom.id_apply]
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [hi]
    simp
  exact congrArg (fun f : BraidGroup 2 →* BraidGroup 2 => f b) h

/-- Property. On two strands the exponent sum is a bijection from the braid group onto the
integers. -/
theorem exponentSum_two_bijective : Function.Bijective (exponentSum 2) := by
  refine ⟨fun a b h => ?_, exponentSum_surjective (le_refl 2)⟩
  rw [eq_σ_zero_zpow_of_two a, eq_σ_zero_zpow_of_two b, h]

/-- Property. The generators of the braid group have infinite order. -/
theorem orderOf_σ_eq_zero {n : ℕ} (i : Fin (n - 1)) : orderOf (σ i) = 0 :=
  orderOf_σ i

/-- Degenerate case. With at most one strand every braid has exponent sum `0`. -/
theorem exponentSum_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (b : BraidGroup n) :
    Multiplicative.toAdd (exponentSum n b) = 0 := by
  have := subsingleton_of_le_one hn
  rw [Subsingleton.elim b 1, map_one]
  rfl

end Properties

section NonExamples

/-- Non-example. A generator is not conjugate to its inverse, since their exponent sums `1` and
`-1` differ. -/
theorem σ_not_conj_σ_inv {n : ℕ} (i : Fin (n - 1)) : ¬ IsConj (σ i) (σ i)⁻¹ :=
  σ_not_isConj_inv i

/-- Non-example. From three strands on the exponent sum does not tell braids apart: the two
generators on three strands are different braids with the same exponent sum. -/
theorem exponentSum_three_not_injective : ¬ Function.Injective (exponentSum 3) := by
  intro h
  have h1 : exponentSum 3 (σ 0) = exponentSum 3 (σ 1) := by
    rw [exponentSum_σ, exponentSum_σ]
  have h2 := congrArg (fun b => toPerm 3 b 0) (h h1)
  simp only [toPerm_σ_eq_swap] at h2
  revert h2
  decide

/-- Non-example. No braid on three strands that is a product of two generators has exponent sum
`3`: the exponent sum of `σ i * σ j` is `2`. -/
theorem exponentSum_σ_mul_σ_ne_three {n : ℕ} (i j : Fin (n - 1)) :
    Multiplicative.toAdd (exponentSum n (σ i * σ j)) ≠ 3 := by
  rw [toAdd_exponentSum_mul, toAdd_exponentSum_σ, toAdd_exponentSum_σ]
  decide

end NonExamples

section Conjugates

/-- Value. Splitting a power of the Garside element off a braid costs word length: the braid
`garside n ^ k * (σ i₁ * ⋯ * σ iₗ)` has exponent sum `k * (n * (n - 1) / 2) + l`. -/
theorem exponentSum_garside_zpow_mul_prod (n : ℕ) (k : ℤ) (w : List (Fin (n - 1))) :
    Multiplicative.toAdd (exponentSum n (garside n ^ k * (w.map σ).prod)) =
      k * ((n * (n - 1) / 2 : ℕ) : ℤ) + w.length := by
  rw [toAdd_exponentSum_mul, map_zpow, toAdd_zpow, toAdd_exponentSum_garside,
    toAdd_exponentSum_prod_map_σ, smul_eq_mul]

/-- Property. For integers `e` and `m`, only finitely many braids of exponent sum `e` are of the
form `garside n ^ k * p` with `m ≤ k` and `p` a positive braid: from two strands on the Garside
element has positive exponent sum, so that `e` bounds the power `k` from above and then the
length of a positive word for `p`. -/
theorem finite_setOf_exponentSum_eq_garside_zpow_mul (n : ℕ) (e m : ℤ) :
    {c : BraidGroup n | Multiplicative.toAdd (exponentSum n c) = e ∧
      ∃ k : ℤ, m ≤ k ∧ ∃ p ∈ positiveSubmonoid n, c = garside n ^ k * p}.Finite := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := subsingleton_of_le_one (n := n) (by omega)
    exact Set.toFinite _
  · set N : ℤ := ((n * (n - 1) / 2 : ℕ) : ℤ) with hN
    have hNpos : 1 ≤ N := by
      have h1 : 1 ≤ n * (n - 1) / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        nlinarith [Nat.sub_add_cancel (show 1 ≤ n by omega)]
      rw [hN]
      exact_mod_cast h1
    have hfin : ((Set.Icc m |e|) ×ˢ
        {w : List (Fin (n - 1)) | w.length ≤ (e - m * N).toNat}).Finite :=
      (Set.finite_Icc m |e|).prod (List.finite_length_le _ _)
    refine (hfin.image fun x : ℤ × List (Fin (n - 1)) =>
      garside n ^ x.1 * (x.2.map σ).prod).subset ?_
    rintro c ⟨hc, k, hk, p, hp, rfl⟩
    obtain ⟨w, rfl⟩ := mem_positiveSubmonoid_iff_exists_list.1 hp
    rw [exponentSum_garside_zpow_mul_prod, ← hN] at hc
    have hw : (0 : ℤ) ≤ w.length := Int.natCast_nonneg _
    refine ⟨(k, w), ⟨⟨hk, ?_⟩, ?_⟩, rfl⟩
    · by_contra hcon
      rw [not_le] at hcon
      have hk0 : 0 ≤ k := le_trans (abs_nonneg e) hcon.le
      have h2 : k ≤ k * N := le_mul_of_one_le_right hk0 hNpos
      have h3 := le_abs_self e
      linarith
    · have h2 : m * N ≤ k * N := mul_le_mul_of_nonneg_right hk (by linarith)
      show w.length ≤ (e - m * N).toNat
      rw [Int.le_toNat (by linarith)]
      linarith

/-- Property. A conjugacy class contains only finitely many braids from which a given power of
the Garside element can be split off: for a braid `b` and an integer `m`, only finitely many
conjugates of `b` are of the form `garside n ^ k * p` with `m ≤ k` and `p` a positive braid,
because conjugate braids have the same exponent sum. -/
theorem finite_setOf_isConj_garside_zpow_mul (n : ℕ) (b : BraidGroup n) (m : ℤ) :
    {c : BraidGroup n | IsConj b c ∧
      ∃ k : ℤ, m ≤ k ∧ ∃ p ∈ positiveSubmonoid n, c = garside n ^ k * p}.Finite := by
  refine (finite_setOf_exponentSum_eq_garside_zpow_mul n
    (Multiplicative.toAdd (exponentSum n b)) m).subset fun c hc => ⟨?_, hc.2⟩
  obtain ⟨g, hg⟩ := isConj_iff.1 hc.1
  rw [← hg, exponentSum_conj]

end Conjugates

end BraidGroup

end Braid
