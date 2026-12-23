import Canon.KazhdanWenzl.BoxRule.Sanity
import Canon.KazhdanWenzl.FusionParameters
import Canon.Lemmas.FurtherTheory.AssociatedFusionSets
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the parameters of the fusion categories of orthogonal and symplectic type

* A parameter pair `(q, r)` has `q` a root of unity different from `1` and `-1`, and the pair
  `(-q, -r)`, which belongs to the opposite braiding, is again a parameter pair of the same
  label set.
* In a parameter pair `r` is a power of `q` or the negative of one, and a set of Young
  diagrams has only finitely many parameter pairs.
* For the orthogonal label set with bounds `N` and `M` the pairs `(q, q ^ (N - 1))` with `q` of
  order `2 * (N + M - 2)` are parameter pairs, and so are, for `N` odd and `M` even, the pairs
  `(q, -q ^ (N - 1))` with `q` of order `N + M - 2`; for the ortho-symplectic label set with
  `N` odd the pairs `(q, q ^ (N - 1))` with `q` of order `N + 2 * M`.
* The pair `(i, 1)` is not a parameter pair of any label set, and neither are `(q, -q)` and
  `(q, q⁻¹)`. Nothing but `d(X) ≠ 0` excludes `(q, -q)`: it satisfies the relations of both kinds.
* The label set gives the relation back: a parameter pair of the orthogonal label set with
  bounds `N` and `M`, both at least `2`, has `r = q ^ (N - 1)`, or `r = -q ^ (N - 1)` with `N`
  odd, and the sign is excluded for `N` even; a parameter pair of the symplectic label set
  with bounds `N` positive and `M` at least `2` has `r = -q ^ (2 * N + 1)`.
* For the mirror image of an ortho-symplectic label set with `M` odd the pairs
  `(q, -q ^ (2 * N + 1))` with `q` of order `2 * N + M` are parameter pairs, and altogether the
  parameter pairs are those of the source's 7.7 (b), with all combinations of signs.
* The parameter pairs of the orthogonal label set with bounds `N` and `M`, both at least `3`, are
  those with both relations of orthogonal type, for these `N` and `M`. With one diagram more, outside
  the bounds, the set has no parameter pair.
* Exchanging rows and columns sends the parameter pairs `(q, r)` of a label set to the parameter
  pairs `(q, -r⁻¹)` of the transposed label set.
* For the symplectic label set with positive bounds `N` and `M` the pairs `(q, -q ^ (2 * N + 1))`
  with `q ^ 2` a primitive root of unity of order `2 * N + 2 * M + 2` are parameter pairs, and such
  numbers `q` exist. For `N` and `M` at least `2` there are no other parameter pairs.
* In a parameter pair `r` is a root of unity as well. The pairs `(q, q)` and `(q, -q⁻¹)` of `O(2)`
  and the pairs `(q, -q ^ 3)` and `(q, q ^ (-3))` of `Sp(1)` are parameter pairs.
* The simple objects of the fusion category of a parameter pair are labelled by its label set, where
  `completedLabels N M` stands for `orthogonalLabels N M`: for `N` and `M` at least `3` this category
  exists and `orthogonalLabels N M` does not label its simple objects.
-/

namespace TubaWenzl.FusionParametersSanity

/-- The relation of orthogonal type is kept when `q` and `r` are both replaced by their
negatives. -/
theorem orthogonalBound_neg {l N : ℕ} {q r : ℂ} (h : OrthogonalBound l N q r) :
    OrthogonalBound l N (-q) (-r) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rcases Nat.even_or_odd N with hN | hN
  · have hodd : Odd (N - 1) := Nat.Even.sub_odd (by omega) hN odd_one
    rcases h3 with h3 | ⟨h4, -⟩
    · left
      rw [hodd.neg_pow, h3]
    · exact absurd hN (Nat.not_even_iff_odd.2 h4)
  · have heven : Even (N - 1) := Nat.Odd.sub_odd hN odd_one
    rcases h3 with h3 | ⟨-, h3⟩
    · right
      exact ⟨hN, by rw [heven.neg_pow, h3]⟩
    · left
      rw [heven.neg_pow, h3, neg_neg]

/-- The relation of symplectic type is kept when `q` and `r` are both replaced by their
negatives. -/
theorem symplecticBound_neg {l N : ℕ} {q r : ℂ} (h : SymplecticBound l N q r) :
    SymplecticBound l N (-q) (-r) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  have hodd : Odd (2 * N + 1) := odd_two_mul_add_one N
  rw [hodd.neg_pow, h2]

/-- Property. Negating the braiding: if `(q, r)` is a parameter pair of a label set, so is
`(-q, -r)`. -/
theorem isFusionParameter_neg {S : Set YoungDiagram} {q r : ℂ} (h : IsFusionParameter S q r) :
    IsFusionParameter S (-q) (-r) := by
  obtain ⟨l, N, M, hl, hd, h⟩ := h
  have e : -(-r)⁻¹ = -(-r⁻¹) := by rw [inv_neg]
  have ed : (-r - (-r)⁻¹) / (-q - (-q)⁻¹) = (r - r⁻¹) / (q - q⁻¹) := by
    simp only [inv_neg, sub_neg_eq_add]
    rw [show -r + r⁻¹ = -(r - r⁻¹) by ring, show -q + q⁻¹ = -(q - q⁻¹) by ring, neg_div_neg_eq]
  refine ⟨l, N, M, by rwa [neg_sq], by rwa [ed], ?_⟩
  rcases h with ⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩
  · exact Or.inl ⟨hS, orthogonalBound_neg h1, e ▸ orthogonalBound_neg h2⟩
  · exact Or.inr (Or.inl ⟨hS, orthogonalBound_neg h1, e ▸ symplecticBound_neg h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hS, symplecticBound_neg h1, e ▸ orthogonalBound_neg h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hS, symplecticBound_neg h1, e ▸ symplecticBound_neg h2⟩))

/-- Property. In a parameter pair `q` is a root of unity. -/
theorem isOfFinOrder_of_isFusionParameter {S : Set YoungDiagram} {q r : ℂ}
    (h : IsFusionParameter S q r) : IsOfFinOrder q := by
  obtain ⟨l, N, M, hl, -, h⟩ := h
  have hpos : 0 < l := by
    rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact lt_of_lt_of_le (lt_trans Nat.zero_lt_one h1.1) h1.2.1
    · exact lt_of_lt_of_le (lt_trans Nat.zero_lt_one h1.1) h1.2.1
    · exact lt_of_le_of_lt (Nat.zero_le _) h1.1
    · exact lt_of_le_of_lt (Nat.zero_le _) h1.1
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * l, by omega, ?_⟩
  rw [pow_mul]
  exact hl.pow_eq_one

/-- Non-example. No pair with `q = 1` is a parameter pair, for any label set. -/
theorem not_isFusionParameter_one (S : Set YoungDiagram) (r : ℂ) :
    ¬ IsFusionParameter S 1 r := by
  rintro ⟨l, N, M, hl, -, h⟩
  rw [one_pow] at hl
  have hl1 : l = 1 := hl.unique IsPrimitiveRoot.one
  subst hl1
  rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
  · exact absurd h1.2.1 (by have := h1.1; omega)
  · exact absurd h1.2.1 (by have := h1.1; omega)
  · exact absurd h1.1 (by omega)
  · exact absurd h1.1 (by omega)

/-- Non-example. No pair with `q = -1` is a parameter pair either. -/
theorem not_isFusionParameter_neg_one (S : Set YoungDiagram) (r : ℂ) :
    ¬ IsFusionParameter S (-1) r := fun h => by
  have h1 := isFusionParameter_neg h
  rw [neg_neg] at h1
  exact not_isFusionParameter_one S _ h1

/-- When `q ^ 2` has order `l`, a number `r` satisfies the orthogonal or the symplectic relation
for some positive bound exactly when it is `q ^ n` or `-q ^ n` with `0 < n < l` and is not `-q`:
the signs and the parities of the exponents that occur are all of them. -/
theorem exists_bound_iff {l : ℕ} {q r : ℂ} (hl : IsPrimitiveRoot (q ^ 2) l) :
    (∃ N, OrthogonalBound l N q r ∨ 0 < N ∧ SymplecticBound l N q r) ↔
      ∃ n, 0 < n ∧ n < l ∧ (r = q ^ n ∨ r = -q ^ n) ∧ r ≠ -q := by
  have key : ∀ n, 1 < n → n ≤ l → q ^ n ≠ q ∧ q ^ n ≠ -q := by
    intro n hn hnl
    have hq : q ≠ 0 := fun hq => by
      have h1 := hl.pow_eq_one
      rw [hq, zero_pow two_ne_zero, zero_pow (by omega)] at h1
      exact zero_ne_one h1
    have h : ∀ s : ℂ, s ^ 2 = 1 → q ^ n ≠ s * q := by
      intro s hs he
      have h1 : q ^ (n - 1) = s := by
        rw [show n = n - 1 + 1 by omega, pow_succ] at he
        exact mul_right_cancel₀ hq he
      have h2 : (q ^ 2) ^ (n - 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, h1, hs]
      exact hl.pow_ne_one_of_pos_of_lt (by omega) (by omega) h2
    exact ⟨by simpa using h 1 (one_pow 2), by simpa using h (-1) (by norm_num)⟩
  constructor
  · rintro ⟨N, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · refine ⟨N - 1, by omega, by omega, h3.imp id And.right, ?_⟩
      rcases h3 with h3 | ⟨⟨j, hj⟩, h3⟩ <;> rw [h3]
      · rcases Nat.eq_or_lt_of_le (show 2 ≤ N from h1) with hN | hN
        · subst hN
          intro h
          rw [show 2 - 1 = 1 from rfl, pow_one, eq_neg_iff_add_eq_zero, ← two_mul] at h
          have hq0 : q = 0 := (mul_eq_zero.1 h).resolve_left two_ne_zero
          have h1 := hl.pow_eq_one
          rw [hq0, zero_pow two_ne_zero, zero_pow (by omega)] at h1
          exact zero_ne_one h1
        · exact (key (N - 1) (by omega) (by omega)).2
      · exact fun h => (key (N - 1) (by omega) (by omega)).1 (neg_injective h)
    · exact ⟨2 * N + 1, by omega, h2, Or.inr h3,
        fun h => (key (2 * N + 1) (by omega) (by omega)).1 (neg_injective (h3 ▸ h))⟩
  · rintro ⟨n, hn0, hnl, h | h, hne⟩
    · exact ⟨n + 1, Or.inl ⟨by omega, by omega, Or.inl (by simpa using h)⟩⟩
    · rcases Nat.even_or_odd n with hev | ⟨j, hj⟩
      · exact ⟨n + 1, Or.inl ⟨by omega, by omega,
          Or.inr ⟨hev.add_one, by simpa using h⟩⟩⟩
      · subst hj
        have hj0 : j ≠ 0 := fun hj => hne (by rw [h, hj]; simp)
        exact ⟨j, Or.inr ⟨by omega, hnl, h⟩⟩

/-- Lemma 6.3 (b) of the source: the number `d(X)` factors, so it vanishes exactly for `r = -q`
and for `r = q⁻¹`. -/
theorem dimension_ne_zero_iff {q r : ℂ} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (hr : r ≠ 0) :
    (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0 ↔ r ≠ -q ∧ r⁻¹ ≠ q := by
  have hd : q - q⁻¹ ≠ 0 := fun h => hq2 (by
    rw [sub_eq_zero] at h
    rw [sq]
    nth_rw 2 [h]
    exact mul_inv_cancel₀ hq)
  have e : (r - r⁻¹) / (q - q⁻¹) + 1 = q⁻¹ * (r + q) * (q - r⁻¹) / (q - q⁻¹) := by
    field_simp
    ring
  rw [e, div_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff]
  constructor
  · rintro ⟨⟨⟨-, h1⟩, h2⟩, -⟩
    exact ⟨fun h => h1 (by rw [h, neg_add_cancel]), fun h => h2 (by rw [h, sub_self])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨inv_ne_zero hq, fun h => h1 (eq_neg_of_add_eq_zero_left h)⟩,
      fun h => h2 (sub_eq_zero.1 h).symm⟩, hd⟩

/-- A relation with a positive bound on the columns and one on the rows: then `d(X)` is not
zero. -/
theorem dimension_ne_zero_of_bounds {l N M : ℕ} {q r : ℂ} (hl : IsPrimitiveRoot (q ^ 2) l)
    (hc : OrthogonalBound l N q r ∨ 0 < N ∧ SymplecticBound l N q r)
    (hr : OrthogonalBound l M q (-r⁻¹) ∨ 0 < M ∧ SymplecticBound l M q (-r⁻¹)) :
    (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0 := by
  obtain ⟨n, hn, hnl, hrn, h1⟩ := (exists_bound_iff hl).1 ⟨N, hc⟩
  obtain ⟨m, -, -, -, h2⟩ := (exists_bound_iff hl).1 ⟨M, hr⟩
  have hq2 : q ^ 2 ≠ 1 := hl.ne_one (by omega)
  have hq : q ≠ 0 := fun h => by
    have h' := hl.pow_eq_one
    rw [h, zero_pow two_ne_zero, zero_pow (by omega)] at h'
    exact zero_ne_one h'
  have hr0 : r ≠ 0 := by
    rcases hrn with h | h <;> rw [h] <;> simp [hq]
  exact (dimension_ne_zero_iff hq hq2 hr0).2 ⟨h1, fun h => h2 (by rw [h])⟩

/-- In a parameter pair `r` is neither `-q` nor `q⁻¹`, so a symplectic relation on the columns
has a positive rank, and one on the rows too. -/
theorem pos_of_dimension_ne_zero {l : ℕ} {q r : ℂ} (hl : IsPrimitiveRoot (q ^ 2) l)
    (hd : (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0) :
    (∀ {N}, SymplecticBound l N q r → 0 < N) ∧
      ∀ {M}, SymplecticBound l M q (-r⁻¹) → 0 < M := by
  have main : 1 < l → ∀ {s : ℂ}, s = -q → r = s ∨ -r⁻¹ = s → False := by
    intro h1 s hs h
    have hq2 : q ^ 2 ≠ 1 := hl.ne_one h1
    have hq : q ≠ 0 := fun h => by
      have h' := hl.pow_eq_one
      rw [h, zero_pow two_ne_zero, zero_pow (by omega)] at h'
      exact zero_ne_one h'
    subst hs
    rcases h with h | h
    · exact ((dimension_ne_zero_iff hq hq2 (by simp [h, hq])).1 hd).1 h
    · have hr : r ≠ 0 := fun h0 => by simp [h0, hq] at h
      exact ((dimension_ne_zero_iff hq hq2 hr).1 hd).2 (neg_injective h)
  constructor
  · rintro N ⟨h1, h2⟩
    by_contra h0
    obtain rfl : N = 0 := by omega
    exact main (by omega) (by simpa using h2) (Or.inl rfl)
  · rintro M ⟨h1, h2⟩
    by_contra h0
    obtain rfl : M = 0 := by omega
    exact main (by omega) (by simpa using h2) (Or.inr rfl)

/-- Example. For the symplectic label set with positive bounds `N` and `M`, every `q` whose
square is a primitive root of unity of order `2 * N + 2 * M + 2` gives the parameter pair
`(q, -q ^ (2 * N + 1))`. -/
theorem isFusionParameter_symplecticLabels {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {q : ℂ}
    (hq : IsPrimitiveRoot (q ^ 2) (2 * N + 2 * M + 2)) :
    IsFusionParameter (symplecticLabels N M) q (-q ^ (2 * N + 1)) := by
  have h2 : IsPrimitiveRoot ((q ^ 2) ^ (N + M + 1)) 2 :=
    hq.pow (by omega) (by ring)
  have h1 : q ^ (2 * N + 2 * M + 2) = -1 := by
    have h3 := h2.eq_neg_one_of_two_right
    rw [← pow_mul] at h3
    rw [← h3]
    congr 1
    ring
  suffices hb : SymplecticBound (2 * N + 2 * M + 2) M q (-(-q ^ (2 * N + 1))⁻¹) by
    have ha : SymplecticBound (2 * N + 2 * M + 2) N q (-q ^ (2 * N + 1)) := ⟨by omega, rfl⟩
    exact ⟨_, N, M, hq, dimension_ne_zero_of_bounds hq (Or.inr ⟨hN, ha⟩) (Or.inr ⟨hM, hb⟩),
      Or.inr (Or.inr (Or.inr ⟨rfl, ha, hb⟩))⟩
  refine ⟨by omega, ?_⟩
  rw [neg_inv, neg_neg]
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg, ← pow_add]
  have e : 2 * N + 1 + (2 * M + 1) = 2 * N + 2 * M + 2 := by ring
  rw [e, h1, neg_neg]

/-- Example. For the orthogonal label set with bounds `N` and `M`, both at least `2`, every
primitive root of unity `q` of order `2 * (N + M - 2)` gives the parameter pair
`(q, q ^ (N - 1))`. -/
theorem isFusionParameter_orthogonalLabels {N M l : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hl : l + 2 = N + M) {q : ℂ} (hq : IsPrimitiveRoot q (2 * l)) :
    IsFusionParameter (orthogonalLabels N M) q (q ^ (N - 1)) := by
  have h2 : IsPrimitiveRoot (q ^ 2) l := hq.pow (by omega) rfl
  have h1 : q ^ l = -1 :=
    (hq.pow (by omega) (mul_comm 2 l)).eq_neg_one_of_two_right
  suffices hb : OrthogonalBound l M q (-(q ^ (N - 1))⁻¹) by
    have ha : OrthogonalBound l N q (q ^ (N - 1)) := ⟨by omega, by omega, Or.inl rfl⟩
    exact ⟨l, N, M, h2, dimension_ne_zero_of_bounds h2 (Or.inl ha) (Or.inl hb),
      Or.inl ⟨rfl, ha, hb⟩⟩
  refine ⟨by omega, by omega, Or.inl ?_⟩
  rw [neg_eq_iff_eq_neg]
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg, ← pow_add]
  have e : N - 1 + (M - 1) = l := by omega
  rw [e, h1, neg_neg]

/-- Example. The sign in the orthogonal relation: for the orthogonal label set with bounds `N`
odd and `M` even, both at least `2`, every primitive root of unity `q` of the odd order
`N + M - 2` gives the parameter pair `(q, -q ^ (N - 1))`. -/
theorem isFusionParameter_orthogonalLabels_of_odd {N M l : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hodd : Odd N) (hl : l + 2 = N + M) (hlodd : Odd l) {q : ℂ} (hq : IsPrimitiveRoot q l) :
    IsFusionParameter (orthogonalLabels N M) q (-q ^ (N - 1)) := by
  have h2 : IsPrimitiveRoot (q ^ 2) l :=
    hq.pow_of_coprime 2 (Nat.coprime_two_left.2 hlodd)
  suffices hb : OrthogonalBound l M q (-(-q ^ (N - 1))⁻¹) by
    have ha : OrthogonalBound l N q (-q ^ (N - 1)) := ⟨by omega, by omega, Or.inr ⟨hodd, rfl⟩⟩
    exact ⟨l, N, M, h2, dimension_ne_zero_of_bounds h2 (Or.inl ha) (Or.inl hb),
      Or.inl ⟨rfl, ha, hb⟩⟩
  refine ⟨by omega, by omega, Or.inl ?_⟩
  rw [neg_inv, neg_neg]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add]
  have e : N - 1 + (M - 1) = l := by omega
  rw [e, hq.pow_eq_one]

/-- Example. For the ortho-symplectic label set with bounds `N` odd, at least `3`, and `M`
positive, every primitive root of unity `q` of the odd order `N + 2 * M` gives the parameter
pair `(q, q ^ (N - 1))`. -/
theorem isFusionParameter_orthoSymplecticLabels {N M : ℕ} (hN : 3 ≤ N) (hodd : Odd N)
    (hM : 0 < M) {q : ℂ} (hq : IsPrimitiveRoot q (N + 2 * M)) :
    IsFusionParameter (orthoSymplecticLabels N M) q (q ^ (N - 1)) := by
  have hlodd : Odd (N + 2 * M) := hodd.add_even (even_two_mul M)
  have h2 : IsPrimitiveRoot (q ^ 2) (N + 2 * M) :=
    hq.pow_of_coprime 2 (Nat.coprime_two_left.2 hlodd)
  suffices hb : SymplecticBound (N + 2 * M) M q (-(q ^ (N - 1))⁻¹) by
    have ha : OrthogonalBound (N + 2 * M) N q (q ^ (N - 1)) := ⟨by omega, by omega, Or.inl rfl⟩
    exact ⟨_, N, M, h2, dimension_ne_zero_of_bounds h2 (Or.inl ha) (Or.inr ⟨hM, hb⟩),
      Or.inr (Or.inl ⟨rfl, ha, hb⟩)⟩
  refine ⟨by omega, ?_⟩
  rw [neg_inj]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add]
  have e : N - 1 + (2 * M + 1) = N + 2 * M := by omega
  rw [e, hq.pow_eq_one]

/-- Example. For the mirror image of the ortho-symplectic label set, `N` boxes allowed in the
first column and an odd number `M ≥ 3` in the first two rows: every primitive root of unity `q`
of order `2 * N + M` gives the parameter pair `(q, -q ^ (2 * N + 1))`. -/
theorem isFusionParameter_transposedLabels {N M : ℕ} (hN : 0 < N) (hM : 3 ≤ M) (hodd : Odd M)
    {q : ℂ} (hq : IsPrimitiveRoot q (2 * N + M)) :
    IsFusionParameter (YoungDiagram.transpose '' orthoSymplecticLabels M N) q
      (-q ^ (2 * N + 1)) := by
  have hco : Nat.Coprime 2 (2 * N + M) :=
    Nat.coprime_two_left.2 ((even_two_mul N).add_odd hodd)
  suffices hb : OrthogonalBound (2 * N + M) M q (-(-q ^ (2 * N + 1))⁻¹) by
    have ha : SymplecticBound (2 * N + M) N q (-q ^ (2 * N + 1)) := ⟨by omega, rfl⟩
    have h2 := hq.pow_of_coprime 2 hco
    exact ⟨_, N, M, h2, dimension_ne_zero_of_bounds h2 (Or.inr ⟨hN, ha⟩) (Or.inl hb),
      Or.inr (Or.inr (Or.inl ⟨rfl, ha, hb⟩))⟩
  refine ⟨by omega, by omega, Or.inl ?_⟩
  rw [inv_neg, neg_neg]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, show 2 * N + 1 + (M - 1) = 2 * N + M by omega, hq.pow_eq_one]

/-- Example. The mirror image with bounds `3` and `3`: every primitive root of unity of order
`9` gives the parameter pair `(q, -q ^ 7)`. -/
theorem isFusionParameter_transposedLabels_three_three {q : ℂ} (hq : IsPrimitiveRoot q 9) :
    IsFusionParameter (YoungDiagram.transpose '' orthoSymplecticLabels 3 3) q (-q ^ 7) :=
  isFusionParameter_transposedLabels (N := 3) (M := 3) (by norm_num) le_rfl (by decide) hq

/-- Property. The pairs of the source's 7.7 (b): `(q, r)` is a parameter pair of some label set
exactly when `q ^ 2` has some finite order `l` and `r` is, with signs that may or may not
match, `±q ^ n` and `±q ^ (-m)` for positive `n, m < l`, leaving out only `r = -q` and
`r = q⁻¹`, where the dimension of the vector object vanishes. -/
theorem exists_isFusionParameter_iff {q r : ℂ} :
    (∃ S, IsFusionParameter S q r) ↔ ∃ l, IsPrimitiveRoot (q ^ 2) l ∧
      (∃ n, 0 < n ∧ n < l ∧ (r = q ^ n ∨ r = -q ^ n) ∧ r ≠ -q) ∧
      ∃ m, 0 < m ∧ m < l ∧ (r⁻¹ = q ^ m ∨ r⁻¹ = -q ^ m) ∧ r⁻¹ ≠ q := by
  have flip : ∀ m : ℕ, ((-r⁻¹ = q ^ m ∨ -r⁻¹ = -q ^ m) ∧ -r⁻¹ ≠ -q) ↔
      ((r⁻¹ = q ^ m ∨ r⁻¹ = -q ^ m) ∧ r⁻¹ ≠ q) := fun m => by
    rw [neg_inj, neg_eq_iff_eq_neg, or_comm, Ne, neg_inj]
  constructor
  · rintro ⟨S, l, N, M, hl, hd, h⟩
    obtain ⟨pN, pM⟩ := pos_of_dimension_ne_zero hl hd
    have hc : ∃ N', OrthogonalBound l N' q r ∨ 0 < N' ∧ SymplecticBound l N' q r := by
      rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
      exacts [⟨N, Or.inl h⟩, ⟨N, Or.inl h⟩, ⟨N, Or.inr ⟨pN h, h⟩⟩, ⟨N, Or.inr ⟨pN h, h⟩⟩]
    have hr : ∃ M', OrthogonalBound l M' q (-r⁻¹) ∨ 0 < M' ∧ SymplecticBound l M' q (-r⁻¹) := by
      rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
      exacts [⟨M, Or.inl h⟩, ⟨M, Or.inr ⟨pM h, h⟩⟩, ⟨M, Or.inl h⟩, ⟨M, Or.inr ⟨pM h, h⟩⟩]
    obtain ⟨m, h0, hm, h'⟩ := (exists_bound_iff hl).1 hr
    exact ⟨l, hl, (exists_bound_iff hl).1 hc, m, h0, hm, (flip m).1 h'⟩
  · rintro ⟨l, hl, hc, m, h0, hm, h'⟩
    obtain ⟨N, hN⟩ := (exists_bound_iff hl).2 hc
    obtain ⟨M, hM⟩ := (exists_bound_iff hl).2 ⟨m, h0, hm, (flip m).2 h'⟩
    have hd := dimension_ne_zero_of_bounds hl hN hM
    rcases hN with hN | ⟨-, hN⟩ <;> rcases hM with hM | ⟨-, hM⟩
    exacts [⟨_, l, N, M, hl, hd, Or.inl ⟨rfl, hN, hM⟩⟩,
      ⟨_, l, N, M, hl, hd, Or.inr (Or.inl ⟨rfl, hN, hM⟩)⟩,
      ⟨_, l, N, M, hl, hd, Or.inr (Or.inr (Or.inl ⟨rfl, hN, hM⟩))⟩,
      ⟨_, l, N, M, hl, hd, Or.inr (Or.inr (Or.inr ⟨rfl, hN, hM⟩))⟩]

/-- Non-example. The excluded pairs: `(q, -q)`, where the dimension of the vector object
vanishes, is a parameter pair of no label set. -/
theorem not_isFusionParameter_neg_self (S : Set YoungDiagram) (q : ℂ) :
    ¬ IsFusionParameter S q (-q) := fun h => by
  obtain ⟨l, -, ⟨n, -, -, -, hne⟩, -⟩ := exists_isFusionParameter_iff.1 ⟨S, h⟩
  exact hne rfl

/-- Non-example. The source's 9.1 (b): the pair `(q, -q)` satisfies a relation on the columns, that
of rank `0`, and one on the rows. It is excluded only because `d(X)` is zero, so that the trace of
the source's section 7.6 does not exist. -/
theorem bounds_neg_self {l : ℕ} (hl : 1 < l) {q : ℂ} (hq : IsPrimitiveRoot (q ^ 2) l) :
    SymplecticBound l 0 q (-q) ∧
      (∃ M, OrthogonalBound l M q (-(-q)⁻¹) ∨ SymplecticBound l M q (-(-q)⁻¹)) ∧
      (-q - (-q)⁻¹) / (q - q⁻¹) + 1 = 0 := by
  have hq0 : q ≠ 0 := fun h => by
    have h' := hq.pow_eq_one
    rw [h, zero_pow two_ne_zero, zero_pow (by omega)] at h'
    exact zero_ne_one h'
  refine ⟨⟨by omega, by simp⟩, ?_, not_not.1 fun h =>
    ((dimension_ne_zero_iff hq0 (hq.ne_one hl) (neg_ne_zero.2 hq0)).1 h).1 rfl⟩
  rw [inv_neg, neg_neg]
  have h1 : q⁻¹ = q ^ l * q ^ (l - 1) ∧ q ^ l * q ^ l = 1 := by
    have h2 : q ^ l * q ^ l = 1 := by rw [← mul_pow, ← sq, hq.pow_eq_one]
    refine ⟨inv_eq_of_mul_eq_one_right ?_, h2⟩
    rw [← h2, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hl.le]
  obtain ⟨h1, h2⟩ := h1
  rcases mul_self_eq_one_iff.1 h2 with h | h <;> rw [h] at h1
  · exact ⟨l, .inl ⟨hl, le_rfl, .inl (by rw [h1, one_mul])⟩⟩
  · rcases Nat.even_or_odd' l with ⟨k, hk | hk⟩
    · exact ⟨k - 1, .inr ⟨by omega, by rw [h1, neg_one_mul]; congr 2; omega⟩⟩
    · exact ⟨l, .inl ⟨hl, le_rfl, .inr ⟨⟨k, hk⟩, by rw [h1, neg_one_mul]⟩⟩⟩

/-- Non-example. The mirror image of the excluded pair: `(q, q⁻¹)` is a parameter pair of no
label set. -/
theorem not_isFusionParameter_inv_self (S : Set YoungDiagram) (q : ℂ) :
    ¬ IsFusionParameter S q q⁻¹ := fun h => by
  obtain ⟨l, -, -, m, -, -, -, hne⟩ := exists_isFusionParameter_iff.1 ⟨S, h⟩
  exact hne (inv_inv q)

/-- Non-example. Section 9.1 (c) of the source: for no label set is `(q, r)` a parameter pair with
`r = 1` or `r = -1`, as `q ^ 2` would then have an order below `l`. -/
theorem sq_ne_one_of_isFusionParameter {S : Set YoungDiagram} {q r : ℂ}
    (h : IsFusionParameter S q r) : r ^ 2 ≠ 1 := fun h1 => by
  obtain ⟨l, hl, ⟨n, hn, hnl, hr, -⟩, -⟩ := exists_isFusionParameter_iff.1 ⟨S, h⟩
  refine hl.pow_ne_one_of_pos_of_lt hn.ne' hnl ?_
  rw [← h1]
  rcases hr with rfl | rfl <;> ring

/-- Example. The pair `(q, q)` with `q` of order `2 * l`: the source's 7.7 (b) gives it the
orthogonal label set with bounds `2` and `l`, although by 9.1 (d) it belongs to `O(2)` and not to a
fusion category. -/
theorem isFusionParameter_orthogonalLabels_two {l : ℕ} (hl : 2 ≤ l) {q : ℂ}
    (hq : IsPrimitiveRoot q (2 * l)) : IsFusionParameter (orthogonalLabels 2 l) q q := by
  simpa using isFusionParameter_orthogonalLabels (N := 2) (M := l) le_rfl hl (by omega) hq

/-- The two relations are kept when `q` and `r` are both replaced by their inverses. -/
theorem bound_inv {l N : ℕ} {q r : ℂ} :
    (OrthogonalBound l N q r → OrthogonalBound l N q⁻¹ r⁻¹) ∧
      (SymplecticBound l N q r → SymplecticBound l N q⁻¹ r⁻¹) := by
  constructor
  · rintro ⟨h1, h2, rfl | ⟨h3, rfl⟩⟩
    · exact ⟨h1, h2, Or.inl (inv_pow q _).symm⟩
    · exact ⟨h1, h2, Or.inr ⟨h3, by rw [inv_neg, inv_pow]⟩⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, by rw [inv_neg, inv_pow]⟩

/-- Property. The inverse braiding, as in the source's 7.8 (a): if `(q, r)` is a parameter pair of a
label set, so is `(q⁻¹, r⁻¹)`. -/
theorem isFusionParameter_inv {S : Set YoungDiagram} {q r : ℂ} (h : IsFusionParameter S q r) :
    IsFusionParameter S q⁻¹ r⁻¹ := by
  obtain ⟨l, N, M, hl, hd, h⟩ := h
  have e : -(r⁻¹)⁻¹ = (-r⁻¹)⁻¹ := by rw [inv_neg]
  have ed : (r⁻¹ - (r⁻¹)⁻¹) / (q⁻¹ - (q⁻¹)⁻¹) = (r - r⁻¹) / (q - q⁻¹) := by
    rw [inv_inv, inv_inv, ← neg_div_neg_eq, neg_sub, neg_sub]
  refine ⟨l, N, M, by rw [inv_pow]; exact hl.inv, by rwa [ed], ?_⟩
  rw [e]
  rcases h with ⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩
  · exact Or.inl ⟨hS, bound_inv.1 h1, bound_inv.1 h2⟩
  · exact Or.inr (Or.inl ⟨hS, bound_inv.1 h1, bound_inv.2 h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hS, bound_inv.2 h1, bound_inv.1 h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hS, bound_inv.2 h1, bound_inv.2 h2⟩))

/-- Property. In a parameter pair `r` is a power of `q` or the negative of one. -/
theorem exists_pow_of_isFusionParameter {S : Set YoungDiagram} {q r : ℂ}
    (h : IsFusionParameter S q r) : ∃ n : ℕ, r = q ^ n ∨ r = -q ^ n := by
  obtain ⟨l, N, M, -, -, h⟩ := h
  rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
  · rcases h1.2.2 with h3 | ⟨-, h3⟩
    · exact ⟨N - 1, Or.inl h3⟩
    · exact ⟨N - 1, Or.inr h3⟩
  · rcases h1.2.2 with h3 | ⟨-, h3⟩
    · exact ⟨N - 1, Or.inl h3⟩
    · exact ⟨N - 1, Or.inr h3⟩
  · exact ⟨2 * N + 1, Or.inr h1.2⟩
  · exact ⟨2 * N + 1, Or.inr h1.2⟩

/-- Example. The symplectic label set with bounds `3` and `1`: every `q` whose square is a
primitive root of unity of order `10` gives the parameter pair `(q, -q ^ 7)`. -/
theorem isFusionParameter_symplecticLabels_three_one {q : ℂ}
    (hq : IsPrimitiveRoot (q ^ 2) 10) : IsFusionParameter (symplecticLabels 3 1) q (-q ^ 7) :=
  isFusionParameter_symplecticLabels (N := 3) (M := 1) (by norm_num) (by norm_num) hq

/-- Non-example. The pair `(i, 1)` is not a parameter pair of any label set: here `q ^ 2 = -1`
has order `2`, which leaves only the orthogonal relation with `N = 2`, that is `r = q`. -/
theorem not_isFusionParameter_I_one (S : Set YoungDiagram) :
    ¬ IsFusionParameter S Complex.I 1 := by
  rintro ⟨l, N, M, hl, -, h⟩
  have h2 : IsPrimitiveRoot (Complex.I ^ 2) 2 := by
    rw [Complex.I_sq]
    exact IsPrimitiveRoot.neg_one 0 (by norm_num)
  have hl2 : l = 2 := hl.unique h2
  subst hl2
  have key : ∀ N : ℕ, ¬ OrthogonalBound 2 N Complex.I 1 := by
    rintro N ⟨h1, h2, h3⟩
    have hN : N = 2 := by omega
    subst hN
    rcases h3 with h3 | ⟨h4, -⟩
    · have h5 := congrArg Complex.re h3
      simp at h5
    · exact absurd h4 (by decide)
  rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
  · exact key N h1
  · exact key N h1
  all_goals
    obtain ⟨h0, h1⟩ := h1
    obtain rfl : N = 0 := by omega
    have h2 := congrArg Complex.im h1
    simp at h2

/-- The column of `k` boxes has `k` boxes. -/
theorem card_col (k : ℕ) :
    (YoungDiagram.ofRowLens [k] (YoungDiagram.sortedGE_singleton _)).transpose.card = k := by
  rw [YoungDiagram.card_transpose, YoungDiagram.ofRowLens_singleton, YoungDiagram.card_hrow]

/-- The row of `k` boxes has `k` boxes. -/
theorem card_row (k : ℕ) :
    (YoungDiagram.ofRowLens [k] (YoungDiagram.sortedGE_singleton _)).card = k := by
  rw [YoungDiagram.ofRowLens_singleton, YoungDiagram.card_hrow]

/-- In a parameter pair of a label set whose diagrams have at most `K` boxes, `q` is a root of
unity of order at most `8 * K + 4` and `r` is, up to sign, a power of `q` with exponent at most
`2 * K + 1`: the two bounds are the numbers of boxes of a column and of a row of the label
set, and the two relations multiply to a relation for `q` alone. -/
theorem exists_pow_eq_one_of_isFusionParameter {S : Set YoungDiagram} {K : ℕ}
    (hK : ∀ μ ∈ S, μ.card ≤ K) {q r : ℂ} (h : IsFusionParameter S q r) :
    ∃ a ≤ 2 * K + 1, ∃ n, 0 < n ∧ n ≤ 8 * K + 4 ∧ q ^ n = 1 ∧ (r = q ^ a ∨ r = -q ^ a) := by
  obtain ⟨l, N, M, hl, hd, h⟩ := h
  obtain ⟨pN, pM⟩ := pos_of_dimension_ne_zero hl hd
  have hO : ∀ {N : ℕ} {r : ℂ}, OrthogonalBound l N q r →
      0 < l ∧ ∃ a, 0 < a ∧ a ≤ 2 * N + 1 ∧ (r = q ^ a ∨ r = -q ^ a) := by
    rintro N r ⟨h1, h2, h3⟩
    refine ⟨by omega, N - 1, by omega, by omega, ?_⟩
    rcases h3 with h3 | ⟨-, h3⟩
    · exact Or.inl h3
    · exact Or.inr h3
  have hSp : ∀ {N : ℕ} {r : ℂ}, SymplecticBound l N q r →
      0 < l ∧ ∃ a, 0 < a ∧ a ≤ 2 * N + 1 ∧ (r = q ^ a ∨ r = -q ^ a) := by
    rintro N r ⟨h1, h3⟩
    exact ⟨by omega, 2 * N + 1, by omega, le_rfl, Or.inr h3⟩
  have key : N ≤ K → M ≤ K →
      (0 < l ∧ ∃ a, 0 < a ∧ a ≤ 2 * N + 1 ∧ (r = q ^ a ∨ r = -q ^ a)) →
      (0 < l ∧ ∃ b, 0 < b ∧ b ≤ 2 * M + 1 ∧ (-r⁻¹ = q ^ b ∨ -r⁻¹ = -q ^ b)) →
      ∃ a ≤ 2 * K + 1, ∃ n, 0 < n ∧ n ≤ 8 * K + 4 ∧ q ^ n = 1 ∧ (r = q ^ a ∨ r = -q ^ a) := by
    rintro hNK hMK ⟨hl0, a, ha0, ha, hra⟩ ⟨-, b, hb0, hb, hrb⟩
    have hq0 : q ≠ 0 := by
      rintro rfl
      have h0 := hl.pow_eq_one
      rw [zero_pow two_ne_zero, zero_pow hl0.ne'] at h0
      exact zero_ne_one h0
    have hr0 : r ≠ 0 := by
      rcases hra with h | h
      · rw [h]
        exact pow_ne_zero _ hq0
      · rw [h]
        exact neg_ne_zero.2 (pow_ne_zero _ hq0)
    have h1 : r ^ 2 = q ^ (2 * a) := by
      rcases hra with h | h <;> rw [h] <;> ring
    have h2 : r⁻¹ ^ 2 = q ^ (2 * b) := by
      have h3 : (-r⁻¹) ^ 2 = q ^ (2 * b) := by
        rcases hrb with h | h <;> rw [h] <;> ring
      rwa [neg_sq] at h3
    refine ⟨a, by omega, 2 * a + 2 * b, by omega, by omega, ?_, hra⟩
    rw [pow_add, ← h1, ← h2, ← mul_pow, mul_inv_cancel₀ hr0, one_pow]
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have hN := hK _ (col_mem_orthogonalLabels (N := N) (M := M) (k := N) le_rfl h2.1)
    have hM := hK _ ((transpose_mem_orthogonalLabels_iff N M _).2
      (col_mem_orthogonalLabels (N := M) (M := N) (k := M) le_rfl h1.1))
    rw [card_col] at hN
    rw [YoungDiagram.card_transpose, card_col] at hM
    exact key hN hM (hO h1) (hO h2)
  · have hN := hK _ (col_mem_orthoSymplecticLabels (N := N) (M := M) (k := N) le_rfl (pM h2))
    have hM := hK (YoungDiagram.ofRowLens [M] (YoungDiagram.sortedGE_singleton _))
      ⟨by
        have c0 := YoungDiagram.colLen_zero_ofRowLens_singleton_le M
          (YoungDiagram.sortedGE_singleton _)
        have c1 := YoungDiagram.colLen_one_ofRowLens_singleton_le M
          (YoungDiagram.sortedGE_singleton _)
        have := h1.1
        omega,
      (YoungDiagram.rowLen_zero_ofRowLens_singleton M _).le⟩
    rw [card_col] at hN
    rw [card_row] at hM
    exact key hN hM (hO h1) (hSp h2)
  · have hN := hK (YoungDiagram.ofRowLens [N] (YoungDiagram.sortedGE_singleton _)).transpose
      ⟨_, ⟨by
        have c0 := YoungDiagram.colLen_zero_ofRowLens_singleton_le N
          (YoungDiagram.sortedGE_singleton _)
        have c1 := YoungDiagram.colLen_one_ofRowLens_singleton_le N
          (YoungDiagram.sortedGE_singleton _)
        have := h2.1
        omega,
      (YoungDiagram.rowLen_zero_ofRowLens_singleton N _).le⟩, rfl⟩
    have hM := hK _ (Set.mem_image_of_mem YoungDiagram.transpose
      (col_mem_orthoSymplecticLabels (N := M) (M := N) (k := M) le_rfl (pN h1)))
    rw [card_col] at hN
    rw [YoungDiagram.card_transpose, card_col] at hM
    exact key hN hM (hSp h1) (hO h2)
  · have hN := hK _ (col_mem_symplecticLabels (N := N) (M := M) (k := N) le_rfl (pM h2))
    have hM := hK _ ((transpose_mem_symplecticLabels_iff N M _).2
      (col_mem_symplecticLabels (N := M) (M := N) (k := M) le_rfl (pN h1)))
    rw [card_col] at hN
    rw [YoungDiagram.card_transpose, card_col] at hM
    exact key hN hM (hSp h1) (hSp h2)

/-- Property. A set of Young diagrams has only finitely many parameter pairs. -/
theorem finite_setOf_isFusionParameter (S : Set YoungDiagram) :
    {p : ℂ × ℂ | IsFusionParameter S p.1 p.2}.Finite := by
  by_cases hS : S.Finite
  swap
  · convert Set.finite_empty
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨l, N, M, -, -, h⟩
    rcases h with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
    · exact hS (finite_orthogonalLabels N M)
    · exact hS (finite_orthoSymplecticLabels N M)
    · exact hS ((finite_orthoSymplecticLabels M N).image _)
    · exact hS (finite_symplecticLabels N M)
  obtain ⟨K, hK⟩ : ∃ K, ∀ μ ∈ S, μ.card ≤ K := by
    obtain ⟨K, hK⟩ := (hS.image YoungDiagram.card).bddAbove
    exact ⟨K, fun μ hμ => hK ⟨μ, hμ, rfl⟩⟩
  have hQ : (⋃ n ∈ Finset.Icc 1 (8 * K + 4), {x : ℂ | x ^ n = 1}).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun n hn => ?_
    have hn0 : 0 < n := (Finset.mem_Icc.1 hn).1
    exact (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset fun x hx =>
      (Polynomial.mem_nthRootsFinset hn0 (1 : ℂ)).2 hx
  have hT : (⋃ a ∈ Finset.range (2 * K + 2),
      ((fun x : ℂ => (x, x ^ a)) '' (⋃ n ∈ Finset.Icc 1 (8 * K + 4), {x : ℂ | x ^ n = 1}) ∪
        (fun x : ℂ => (x, -x ^ a)) ''
          (⋃ n ∈ Finset.Icc 1 (8 * K + 4), {x : ℂ | x ^ n = 1}))).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun a _ => (hQ.image _).union (hQ.image _)
  refine hT.subset ?_
  rintro ⟨q, r⟩ h
  obtain ⟨a, ha, n, hn0, hn, hqn, hr⟩ := exists_pow_eq_one_of_isFusionParameter hK h
  have hq : q ∈ ⋃ n ∈ Finset.Icc 1 (8 * K + 4), {x : ℂ | x ^ n = 1} :=
    Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hn0, hn⟩)) hqn
  refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega : a < 2 * K + 2))) ?_
  rcases hr with hr | hr
  · exact Or.inl ⟨q, hq, Prod.ext rfl hr.symm⟩
  · exact Or.inr ⟨q, hq, Prod.ext rfl hr.symm⟩

/-- Example. Parameter pairs of the symplectic label sets with positive bounds exist: with `q`
the standard primitive root of unity of order `4 * (N + M + 1)`. -/
theorem exists_isFusionParameter_symplecticLabels {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    ∃ q r : ℂ, IsFusionParameter (symplecticLabels N M) q r := by
  have h := Complex.isPrimitiveRoot_exp (2 * (2 * N + 2 * M + 2)) (by omega)
  exact ⟨_, _, isFusionParameter_symplecticLabels hN hM (h.pow (by omega) rfl)⟩

/-! ### The mirror image of an ortho-symplectic label set -/

/-- A diagram lies in the mirror image of an ortho-symplectic label set exactly when its
transpose is an ortho-symplectic label: at most `N` boxes in the first column and at most `M`
in the first two rows. -/
theorem mem_transposedLabels_iff (N M : ℕ) (μ : YoungDiagram) :
    μ ∈ YoungDiagram.transpose '' orthoSymplecticLabels M N ↔
      μ.transpose ∈ orthoSymplecticLabels M N :=
  ⟨fun ⟨ν, hν, e⟩ => by rw [← e, YoungDiagram.transpose_transpose]; exact hν,
    fun h => ⟨μ.transpose, h, μ.transpose_transpose⟩⟩

/-- The mirror image of an ortho-symplectic label set is cut out by the first column and the
first two rows. -/
theorem mem_transposedLabels_iff_bounds (N M : ℕ) (μ : YoungDiagram) :
    μ ∈ YoungDiagram.transpose '' orthoSymplecticLabels M N ↔
      μ.colLen 0 ≤ N ∧ μ.rowLen 0 + μ.rowLen 1 ≤ M := by
  rw [mem_transposedLabels_iff]
  show _ + _ ≤ _ ∧ _ ≤ _ ↔ _
  rw [YoungDiagram.colLen_transpose, YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose,
    and_comm]

/-- A column with at most `N` boxes lies in the mirror image with bounds `N` and `M ≥ 2`. -/
theorem col_mem_transposedLabels {N M k : ℕ} (hk : k ≤ N) (hM : 1 < M) :
    (YoungDiagram.ofRowLens [k] (YoungDiagram.sortedGE_singleton _)).transpose ∈
      YoungDiagram.transpose '' orthoSymplecticLabels M N := by
  have e := YoungDiagram.rowLen_zero_ofRowLens_singleton k (YoungDiagram.sortedGE_singleton _)
  have c := YoungDiagram.colLen_zero_ofRowLens_singleton_le k (YoungDiagram.sortedGE_singleton _)
  have d := YoungDiagram.colLen_one_ofRowLens_singleton_le k (YoungDiagram.sortedGE_singleton _)
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> omega

/-- A column in the mirror image with bounds `N` and `M` has at most `N` boxes. -/
theorem col_mem_transposedLabels_le {N M k : ℕ}
    (h : (YoungDiagram.ofRowLens [k] (YoungDiagram.sortedGE_singleton _)).transpose ∈
      YoungDiagram.transpose '' orthoSymplecticLabels M N) : k ≤ N := by
  rw [mem_transposedLabels_iff_bounds, YoungDiagram.colLen_transpose,
    YoungDiagram.rowLen_zero_ofRowLens_singleton] at h
  exact h.1

/-- The diagram `[2, 1^m]` lies in the mirror image when `m + 1 ≤ N` and three boxes are
allowed in the first two rows. -/
theorem hook_col_mem_transposedLabels {N M m : ℕ} (hm : m + 1 ≤ N) (hM : 3 ≤ M) :
    (YoungDiagram.ofRowLens [m + 1, 1]
      (YoungDiagram.sortedGE_pair (Nat.le_add_left 1 m))).transpose ∈
      YoungDiagram.transpose '' orthoSymplecticLabels M N := by
  have e := YoungDiagram.rowLen_zero_ofRowLens_pair (m + 1) 1
    (YoungDiagram.sortedGE_pair (Nat.le_add_left 1 m))
  have r := YoungDiagram.rowLen_one_ofRowLens_pair (m + 1) 1
    (YoungDiagram.sortedGE_pair (Nat.le_add_left 1 m))
  have c := YoungDiagram.colLen_zero_ofRowLens_pair_one m
    (YoungDiagram.sortedGE_pair (Nat.le_add_left 1 m))
  have d : (YoungDiagram.ofRowLens [m + 1, 1]
      (YoungDiagram.sortedGE_pair (Nat.le_add_left 1 m))).colLen 1 ≤ 1 := by
    by_contra hd
    have h1 := YoungDiagram.mem_iff_lt_rowLen.1
      (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hd))
    rw [r] at h1
    omega
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> omega

/-! ### The label set gives the relation back -/

/-- Property. The orthogonal label set gives the relation of the orthogonal group back: in a
parameter pair of the orthogonal label set with bounds `N` and `M`, both at least `2`, `r` is
`q ^ (N - 1)`, or `-q ^ (N - 1)` with `N` odd. The longest column of the label set has `N`
boxes, and the diagram `[2, 1^(N-1)]` tells the set from the symplectic label sets. -/
theorem eq_pow_of_isFusionParameter_orthogonalLabels {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {q r : ℂ} (h : IsFusionParameter (orthogonalLabels N M) q r) :
    r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1) := by
  obtain ⟨l, N', M', hl, hd, h⟩ := h
  have pM : SymplecticBound l M' q (-r⁻¹) → 0 < M' := (pos_of_dimension_ne_zero hl hd).2
  have hcol := col_mem_orthogonalLabels (N := N) (M := M) (k := N) le_rfl hM
  rcases h with ⟨hS, hc, hr⟩ | ⟨hS, hc, hr⟩ | ⟨hS, hc, hr⟩ | ⟨hS, hc, hr⟩
  · have hcol' := col_mem_orthogonalLabels (N := N') (M := M') (k := N') le_rfl hr.1
    rw [hS] at hcol
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm
      (not_lt.1 fun hlt => col_notMem_orthogonalLabels hlt hcol)
      (not_lt.1 fun hlt => col_notMem_orthogonalLabels hlt hcol')
    subst hN'
    exact hc.2.2
  · have hcol' := col_mem_orthoSymplecticLabels (N := N') (M := M') (k := N') le_rfl (pM hr)
    rw [hS] at hcol
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm
      (not_lt.1 fun hlt => col_notMem_orthoSymplecticLabels hlt hcol)
      (not_lt.1 fun hlt => col_notMem_orthogonalLabels hlt hcol')
    subst hN'
    exact hc.2.2
  · exfalso
    have hcol' := col_mem_transposedLabels (N := N') (M := M') (k := N') le_rfl hr.1
    rw [hS] at hcol
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm (col_mem_transposedLabels_le hcol)
      (not_lt.1 fun hlt => col_notMem_orthogonalLabels hlt hcol')
    subst hN'
    by_cases hM' : 3 ≤ M'
    · have hhook := hook_col_mem_transposedLabels (N := N) (M := M') (m := N - 1) (by omega) hM'
      rw [← hS] at hhook
      exact hook_col_notMem_orthogonalLabels (by omega) hhook
    · have hM2 : M' = 2 := by have := hr.1; omega
      subst hM2
      have hrq : -r⁻¹ = q := by
        rcases hr.2.2 with h3 | ⟨h4, -⟩
        · simpa using h3
        · exact absurd h4 (by decide)
      obtain ⟨hlt, hrN⟩ := hc
      have hq : q ≠ 0 := fun hq => by
        have h1 := hl.pow_eq_one
        rw [hq, zero_pow two_ne_zero, zero_pow (by omega)] at h1
        exact zero_ne_one h1
      have h1 : (q ^ 2) ^ (N + 1) = 1 := by
        rw [hrN, inv_neg, neg_neg] at hrq
        have h5 := (inv_eq_iff_eq_inv.1 hrq)
        rw [← pow_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by ring, pow_succ, h5, inv_mul_cancel₀ hq]
      have h2 := Nat.le_of_dvd (by omega) (hl.dvd_of_pow_eq_one _ h1)
      omega
  · have hcol' := col_mem_symplecticLabels (N := N') (M := M') (k := N') le_rfl (pM hr)
    have hrow := (row_mem_orthogonalLabels_iff N M 0).2 ⟨hN, hM⟩
    rw [hS] at hcol hrow
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm
      (not_lt.1 fun hlt => col_notMem_symplecticLabels hlt hcol)
      (not_lt.1 fun hlt => col_notMem_orthogonalLabels hlt hcol')
    subst hN'
    have hM' : 2 ≤ M' := ((row_mem_symplecticLabels_iff N M' 1).1 hrow).2
    have hhook := hook_col_mem_symplecticLabels (N := N) (M := M') (m := N - 1) (by omega) hM'
    rw [← hS] at hhook
    exact absurd hhook (hook_col_notMem_orthogonalLabels (by omega))

/-- A set that has the diagrams within the bounds `N` and `M`, both at least `3`, and at most the
diagram `[M - 1, 2, 1, …, 1]` with `N - 1` rows besides: if it has a parameter pair, it has no
diagram besides, and both relations are of orthogonal type, for these `N` and `M`. -/
theorem eq_orthogonalLabels_of_isFusionParameter {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {S : Set YoungDiagram} (hsub : orthogonalLabels N M ⊆ S) (hsup : S ⊆ completedLabels N M)
    {q r : ℂ} (h : IsFusionParameter S q r) :
    S = orthogonalLabels N M ∧
      ∃ l, IsPrimitiveRoot (q ^ 2) l ∧ (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0 ∧
        OrthogonalBound l N q r ∧ OrthogonalBound l M q (-r⁻¹) := by
  obtain ⟨l, N', M', hl, hd, h⟩ := h
  -- the longest column and row, and two diagrams that are too large
  have hcol := hsub (col_mem_orthogonalLabels (N := N) (M := M) (k := N) le_rfl (by omega))
  have hrow := hsub ((transpose_mem_orthogonalLabels_iff M N _).1
    (col_mem_orthogonalLabels (N := M) (M := N) (k := M) le_rfl (by omega)))
  have hno := fun h => hook_col_notMem_completedLabels (N := N) (M := M) (m := N - 1) (by omega)
    (hsup h)
  have hno' := fun h => hook_col_notMem_completedLabels (N := M) (M := N) (m := M - 1) (by omega)
    ((transpose_mem_completedLabels_iff M N _).2 (hsup h))
  have hlen := YoungDiagram.rowLen_zero_ofRowLens_singleton M (YoungDiagram.sortedGE_singleton _)
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain rfl : N = N' := le_antisymm
      (not_lt.1 fun hlt => col_notMem_orthogonalLabels hlt hcol)
      (not_lt.1 fun hlt => col_notMem_completedLabels hlt (hsup
        (col_mem_orthogonalLabels (N := N') (M := M') le_rfl h.2.1)))
    obtain rfl : M = M' := le_antisymm
      (not_lt.1 fun hlt => col_notMem_orthogonalLabels hlt
        ((transpose_mem_orthogonalLabels_iff M' N _).2 hrow))
      (not_lt.1 fun hlt => col_notMem_completedLabels hlt
        ((transpose_mem_completedLabels_iff M N _).2 (hsup
          ((transpose_mem_orthogonalLabels_iff M' N _).1
            (col_mem_orthogonalLabels (N := M') (M := N) le_rfl h.1.1)))))
    exact ⟨rfl, l, hl, hd, h⟩
  · have h1 := not_lt.1 fun hlt => col_notMem_orthoSymplecticLabels hlt hcol
    have h2 := hrow.2
    refine absurd ⟨?_, ?_⟩ hno'
    · have e := YoungDiagram.colLen_zero_ofRowLens_pair_le (M - 1 + 1) 1
        (YoungDiagram.sortedGE_pair (Nat.le_add_left 1 (M - 1)))
      have e' := YoungDiagram.colLen_one_ofRowLens_pair_one_le (M - 1 + 1)
        (YoungDiagram.sortedGE_pair (Nat.le_add_left 1 (M - 1)))
      omega
    · rw [YoungDiagram.rowLen_zero_ofRowLens_pair]
      omega
  · have h1 := ((mem_transposedLabels_iff_bounds N' M' _).1 hrow).2
    exact absurd (hook_col_mem_transposedLabels
      (by have := col_mem_transposedLabels_le hcol; omega) (by omega)) hno
  · have h1 := not_lt.1 fun hlt => col_notMem_symplecticLabels hlt hcol
    have h2 := hrow.2
    exact absurd (hook_col_mem_symplecticLabels (by omega) (by omega)) hno

/-- Property. For `N` and `M` at least `3` the parameter pairs of the orthogonal label set are the
pairs with both relations of orthogonal type, for these `N` and `M`. -/
theorem isFusionParameter_orthogonalLabels_iff {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) {q r : ℂ} :
    IsFusionParameter (orthogonalLabels N M) q r ↔
      ∃ l, IsPrimitiveRoot (q ^ 2) l ∧ (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0 ∧
        OrthogonalBound l N q r ∧ OrthogonalBound l M q (-r⁻¹) :=
  ⟨fun h => (eq_orthogonalLabels_of_isFusionParameter hN hM subset_rfl Set.subset_union_left h).2,
    fun ⟨l, hl, hd, h⟩ => ⟨l, N, M, hl, hd, Or.inl ⟨rfl, h⟩⟩⟩

/-- Non-example. One diagram too many: with `[M - 1, 2, 1, …, 1]` of `N - 1` rows, which has
`N + 1` boxes in the first two columns and `M + 1` in the first two rows, the diagrams within the
bounds `N` and `M`, both at least `3`, have no parameter pair. -/
theorem not_isFusionParameter_completedLabels {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) (q r : ℂ) :
    ¬ IsFusionParameter (completedLabels N M) q r := fun h => by
  have e := (eq_orthogonalLabels_of_isFusionParameter hN hM Set.subset_union_left subset_rfl h).1.le
    (completedLabels_eq_insert_sup hN hM ▸ Set.mem_insert _ _)
  exact row_sup_col_sup_square_notMem_orthogonalLabels hN e

/-- Non-example. The sign in the orthogonal relation needs `N` odd: for `N` even the pair
`(q, -q ^ (N - 1))` is not a parameter pair of the orthogonal label set with bounds `N` and
`M`, both at least `2`. -/
theorem not_isFusionParameter_orthogonalLabels_of_even {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (heven : Even N) (q : ℂ) :
    ¬ IsFusionParameter (orthogonalLabels N M) q (-q ^ (N - 1)) := by
  intro h
  have hq : q ≠ 0 := fun h0 => by
    obtain ⟨n, hn, hqn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_isFusionParameter h)
    rw [h0, zero_pow hn.ne'] at hqn
    exact zero_ne_one hqn
  rcases eq_pow_of_isFusionParameter_orthogonalLabels hN hM h with h1 | ⟨h1, -⟩
  · have h2 : (2 : ℂ) * q ^ (N - 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact two_ne_zero h3
    · exact hq (pow_eq_zero_iff (by omega) |>.1 h3)
  · exact Nat.not_even_iff_odd.2 h1 heven

/-- When only one column is allowed, all labels are columns, and the symplectic and the
ortho-symplectic label sets with the same bound `N` are the same set of diagrams. -/
theorem symplecticLabels_one_eq_orthoSymplecticLabels_one (N : ℕ) :
    symplecticLabels N 1 = orthoSymplecticLabels N 1 := by
  ext μ
  have key : μ.rowLen 0 ≤ 1 → μ.colLen 1 = 0 := fun h => by
    by_contra h0
    have h1 := YoungDiagram.mem_iff_lt_rowLen.1
      (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero h0))
    omega
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [key h2]; exact h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [key h2] at h1; exact h1, h2⟩

/-- The longest column of the symplectic label set with bounds `N` positive and `M` at least `2` has
`N` boxes, and the diagram `[2, 1^(N-1)]` is neither an orthogonal nor an ortho-symplectic label for
the bound `N`. So in a parameter pair of this label set the relation on the columns is that of the
symplectic group, for this `N`. -/
theorem exists_symplecticBound {N M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M) {q r : ℂ}
    (h : IsFusionParameter (symplecticLabels N M) q r) :
    ∃ l, IsPrimitiveRoot (q ^ 2) l ∧ SymplecticBound l N q r := by
  obtain ⟨l, N', M', hl, hd, h⟩ := h
  have pM : SymplecticBound l M' q (-r⁻¹) → 0 < M' := (pos_of_dimension_ne_zero hl hd).2
  have hcol := col_mem_symplecticLabels (N := N) (M := M) (k := N) le_rfl (by omega)
  have hhook := hook_col_mem_symplecticLabels (N := N) (M := M) (m := N - 1) (by omega) hM
  rcases h with ⟨hS, hc, hr⟩ | ⟨hS, hc, hr⟩ | ⟨hS, hc, hr⟩ | ⟨hS, hc, hr⟩
  · have hcol' := col_mem_orthogonalLabels (N := N') (M := M') (k := N') le_rfl hr.1
    rw [hS] at hcol hhook
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm
      (not_lt.1 fun hlt => col_notMem_orthogonalLabels hlt hcol)
      (not_lt.1 fun hlt => col_notMem_symplecticLabels hlt hcol')
    subst hN'
    exact absurd hhook (hook_col_notMem_orthogonalLabels (by omega))
  · have hcol' := col_mem_orthoSymplecticLabels (N := N') (M := M') (k := N') le_rfl (pM hr)
    rw [hS] at hcol hhook
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm
      (not_lt.1 fun hlt => col_notMem_orthoSymplecticLabels hlt hcol)
      (not_lt.1 fun hlt => col_notMem_symplecticLabels hlt hcol')
    subst hN'
    have h2 := ((hook_col_mem_orthoSymplecticLabels_iff N M' (N - 1)).1 hhook).1
    omega
  · have hcol' := col_mem_transposedLabels (N := N') (M := M') (k := N') le_rfl hr.1
    rw [hS] at hcol
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm (col_mem_transposedLabels_le hcol)
      (not_lt.1 fun hlt => col_notMem_symplecticLabels hlt hcol')
    subst hN'
    exact ⟨l, hl, hc⟩
  · have hcol' := col_mem_symplecticLabels (N := N') (M := M') (k := N') le_rfl (pM hr)
    rw [hS] at hcol
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm
      (not_lt.1 fun hlt => col_notMem_symplecticLabels hlt hcol)
      (not_lt.1 fun hlt => col_notMem_symplecticLabels hlt hcol')
    subst hN'
    exact ⟨l, hl, hc⟩

/-- Property. The symplectic label set gives the relation of the symplectic group back: in a
parameter pair of the symplectic label set with bounds `N` positive and `M` at least `2`, `r`
is `-q ^ (2 * N + 1)`. The diagram `[2, 1^(N-1)]` is a symplectic label and neither an
orthogonal nor an ortho-symplectic one for the bound `N`. The bound on `M` is needed: by
`symplecticLabels_one_eq_orthoSymplecticLabels_one` the symplectic label set with `M = 1` is
an ortho-symplectic label set as well. -/
theorem eq_neg_pow_of_isFusionParameter_symplecticLabels {N M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M)
    {q r : ℂ} (h : IsFusionParameter (symplecticLabels N M) q r) : r = -q ^ (2 * N + 1) :=
  let ⟨_, _, h⟩ := exists_symplecticBound hN hM h
  h.2

/-- Property. The ortho-symplectic label set gives the relation of the orthogonal group back: in
a parameter pair of the ortho-symplectic label set with bounds `N` and `M`, both at least `2`, `r`
is `q ^ (N - 1)`, or `-q ^ (N - 1)` with `N` odd. -/
theorem eq_pow_of_isFusionParameter_orthoSymplecticLabels {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {q r : ℂ} (h : IsFusionParameter (orthoSymplecticLabels N M) q r) :
    r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1) := by
  obtain ⟨l, N', M', hl, hd, h⟩ := h
  have pM : SymplecticBound l M' q (-r⁻¹) → 0 < M' := (pos_of_dimension_ne_zero hl hd).2
  have hcol := col_mem_orthoSymplecticLabels (N := N) (M := M) (k := N) le_rfl (by omega)
  rcases h with ⟨hS, hc, hr⟩ | ⟨hS, hc, hr⟩ | ⟨hS, hc, hr⟩ | ⟨hS, hc, hr⟩
  · have hcol' := col_mem_orthogonalLabels (N := N') (M := M') (k := N') le_rfl hr.1
    rw [hS] at hcol
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm
      (not_lt.1 fun hlt => col_notMem_orthogonalLabels hlt hcol)
      (not_lt.1 fun hlt => col_notMem_orthoSymplecticLabels hlt hcol')
    subst hN'
    exact hc.2.2
  · have hcol' := col_mem_orthoSymplecticLabels (N := N') (M := M') (k := N') le_rfl (pM hr)
    rw [hS] at hcol
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm
      (not_lt.1 fun hlt => col_notMem_orthoSymplecticLabels hlt hcol)
      (not_lt.1 fun hlt => col_notMem_orthoSymplecticLabels hlt hcol')
    subst hN'
    exact hc.2.2
  · exfalso
    have hcol' := col_mem_transposedLabels (N := N') (M := M') (k := N') le_rfl hr.1
    rw [hS] at hcol
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm (col_mem_transposedLabels_le hcol)
      (not_lt.1 fun hlt => col_notMem_orthoSymplecticLabels hlt hcol')
    subst hN'
    by_cases hM' : 3 ≤ M'
    · have hhook := hook_col_mem_transposedLabels (N := N) (M := M') (m := N - 1) (by omega) hM'
      rw [← hS] at hhook
      have h2 := ((hook_col_mem_orthoSymplecticLabels_iff N M (N - 1)).1 hhook).1
      omega
    · have hM2 : M' = 2 := by have := hr.1; omega
      subst hM2
      have hrq : -r⁻¹ = q := by
        rcases hr.2.2 with h3 | ⟨h4, -⟩
        · simpa using h3
        · exact absurd h4 (by decide)
      have h1 : (q ^ 2) ^ (N + 1) = 1 := by
        rw [hc.2, inv_neg, neg_neg] at hrq
        have hq : q ≠ 0 := fun hq => by
          have h1 := hl.pow_eq_one
          rw [hq, zero_pow two_ne_zero, zero_pow (by have := hr.2.1; omega)] at h1
          exact zero_ne_one h1
        rw [← pow_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by ring, pow_succ,
          inv_eq_iff_eq_inv.1 hrq, inv_mul_cancel₀ hq]
      have h2 := Nat.le_of_dvd (by omega) (hl.dvd_of_pow_eq_one _ h1)
      have := hc.1
      omega
  · have hcol' := col_mem_symplecticLabels (N := N') (M := M') (k := N') le_rfl (pM hr)
    rw [hS] at hcol
    rw [← hS] at hcol'
    have hN' : N = N' := le_antisymm
      (not_lt.1 fun hlt => col_notMem_symplecticLabels hlt hcol)
      (not_lt.1 fun hlt => col_notMem_orthoSymplecticLabels hlt hcol')
    subst hN'
    by_cases hM' : 2 ≤ M'
    · have hhook := hook_col_mem_symplecticLabels (N := N) (M := M') (m := N - 1) (by omega) hM'
      rw [← hS] at hhook
      have h2 := ((hook_col_mem_orthoSymplecticLabels_iff N M (N - 1)).1 hhook).1
      omega
    · exfalso
      obtain rfl : M' = 1 := by have := pM hr; omega
      rw [symplecticLabels_one_eq_orthoSymplecticLabels_one] at hS
      have hrow := (row_mem_orthoSymplecticLabels_iff N M 0).2 ⟨hN, hM⟩
      rw [hS, row_mem_orthoSymplecticLabels_iff] at hrow
      omega

/-- Property. Rows and columns change places: if `(q, r)` is a parameter pair of a label set, then
`(q, -r⁻¹)` is a parameter pair of the transposed label set. -/
theorem isFusionParameter_transpose {S : Set YoungDiagram} {q r : ℂ}
    (h : IsFusionParameter S q r) :
    IsFusionParameter (YoungDiagram.transpose '' S) q (-r⁻¹) := by
  have hT : Function.Involutive YoungDiagram.transpose := YoungDiagram.transpose_transpose
  obtain ⟨l, N, M, hl, hd, h⟩ := h
  have e : -(-r⁻¹)⁻¹ = r := by rw [inv_neg, inv_inv, neg_neg]
  refine ⟨l, M, N, hl, by rwa [sub_eq_add_neg, e, neg_add_eq_sub], ?_⟩
  rw [e]
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · refine Or.inl ⟨?_, h2, h1⟩
    rw [Set.image_eq_preimage_of_inverse hT.leftInverse hT.rightInverse]
    exact Set.ext (transpose_mem_orthogonalLabels_iff N M)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h2, h1⟩))
  · refine Or.inr (Or.inl ⟨?_, h2, h1⟩)
    rw [← Set.image_comp, hT.comp_self, Set.image_id]
  · refine Or.inr (Or.inr (Or.inr ⟨?_, h2, h1⟩))
    rw [Set.image_eq_preimage_of_inverse hT.leftInverse hT.rightInverse]
    ext μ
    exact transpose_mem_symplecticLabels_iff N M μ

/-- Property. For `N` and `M` at least `2` the parameter pairs of the symplectic label set are the
pairs `(q, -q ^ (2 * N + 1))` with `q ^ 2` a primitive root of unity of order
`2 * N + 2 * M + 2`. -/
theorem isFusionParameter_symplecticLabels_iff {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) {q r : ℂ} :
    IsFusionParameter (symplecticLabels N M) q r ↔
      IsPrimitiveRoot (q ^ 2) (2 * N + 2 * M + 2) ∧ r = -q ^ (2 * N + 1) := by
  refine ⟨fun h => ?_, fun ⟨hq, hr⟩ =>
    hr ▸ isFusionParameter_symplecticLabels (by omega) (by omega) hq⟩
  have hT : YoungDiagram.transpose '' symplecticLabels N M = symplecticLabels M N := by
    rw [Set.image_eq_preimage_of_inverse YoungDiagram.transpose_transpose
      YoungDiagram.transpose_transpose]
    exact Set.ext (transpose_mem_symplecticLabels_iff N M)
  obtain ⟨l, hl, h1, h2⟩ := exists_symplecticBound (by omega) hM h
  obtain ⟨l', hl', h3, h4⟩ :=
    exists_symplecticBound (by omega) hN (hT ▸ isFusionParameter_transpose h)
  obtain rfl := hl.unique hl'
  have hr : r ≠ 0 := fun h0 => by
    have hq : q = 0 := by simpa [h0] using h2
    exact hl.ne_zero (by omega) (by simp [hq])
  have h5 := mul_inv_cancel₀ hr
  rw [neg_injective h4, h2] at h5
  have h6 : (q ^ 2) ^ (N + M + 1) = -1 := by linear_combination -h5
  obtain ⟨c, hc⟩ := hl.dvd_of_pow_eq_one ((N + M + 1) * 2) (by rw [pow_mul, h6]; norm_num)
  obtain rfl : c = 1 := by
    have h7 : c < 2 := by
      by_contra! h7
      nlinarith
    interval_cases c <;> omega
  exact ⟨by convert hl using 1; omega, h2⟩

section Category

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl FurtherTheory.AssociatedFusion

universe v u

/-- Property. The label set of a parameter pair `(q, r)` labels the fusion category of the pair.
This category is the source's (7.7 (b), 9.2): the semisimple quotient of the category of tangles by
the Kauffman relations at `q` and `r`, here with finitely many simple objects up to isomorphism.
Its simple objects are labelled with the one-box rule by `S`, the generator `V` by the one box; and
if `S` is the list `orthogonalLabels N M`, by `completedLabels N M`. -/
theorem exists_labelling_of_isFusionParameter {D : Type u} [Category.{v} D] [Abelian D]
    [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
    [BraidedCategory D] [IsSemisimple D] {V : D} {S : Set YoungDiagram} {q r : ℂ}
    (h : IsFusionParameter S q r)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hfin : (GrothendieckRing.simpleClasses D).Finite) :
    ∃ (T : Set YoungDiagram) (Y : YoungDiagram → D),
      (T = S ∨ ∃ N M, S = orthogonalLabels N M ∧ T = completedLabels N M) ∧
      IsBoxRuleLabelling T Y ∧ Nonempty (Y oneBox ≅ V) := by
  obtain ⟨l, N, M, o, o', hl, hd, hS, hb, hb'⟩ := isFusionParameter_iff.1 h
  obtain ⟨Y, hY, hV⟩ := exists_marked hK (by rwa [add_comm]) hl hb hb' hfin
  refine ⟨_, Y, ?_, hY, hV⟩
  by_cases ho : o = true ∧ o' = true
  · obtain ⟨rfl, rfl⟩ := ho
    exact Or.inr ⟨N, M, hS.trans (labelSet_true_true N M), if_pos ⟨rfl, rfl⟩⟩
  · exact Or.inl ((if_neg ho).trans hS.symm)

/-- Example. The fusion categories with two orthogonal relations. For `N` and `M` at least `3` and
every primitive root of unity `q` of order `2 * (N + M - 2)` there is a category of the parameter
pair `(q, q ^ (N - 1))`. Its simple objects are labelled by `completedLabels N M`, and by
`orthogonalLabels N M` under no naming. -/
theorem exists_category_completedLabels {N M l : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hl : l + 2 = N + M) {q : ℂ} (hq : IsPrimitiveRoot q (2 * l)) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (V : C),
      IsKauffmanQuotient ℂ V (q - q⁻¹) (q ^ (N - 1))
        (1 + (q ^ (N - 1) - (q ^ (N - 1))⁻¹) / (q - q⁻¹)) ∧
      (∃ Y : YoungDiagram → C, IsBoxRuleLabelling (completedLabels N M) Y ∧
        Nonempty (Y oneBox ≅ V)) ∧
      ∀ Y : YoungDiagram → C, ¬ IsBoxRuleLabelling (orthogonalLabels N M) Y := by
  have hp := isFusionParameter_orthogonalLabels (by omega) (by omega) hl hq
  rw [← labelSet_true_true] at hp
  obtain ⟨l', hl', hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hM hp
  obtain ⟨-, -, -, -, -, -, hd, -⟩ := isFusionParameter_iff.1 hp
  rw [add_comm] at hd
  obtain ⟨C, _, _, _, _, _, _, _, _, _, V, hK⟩ := exists_isKauffmanQuotient_family.{v, u}
    (o := true) hl' (hb.1.trans_le hb.2.1) (by omega : 1 ≤ N) hd
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, V, hK,
    exists_marked_completed hK hd hl' hb hb' hN hM,
    not_isBoxRuleLabelling_orthogonalLabels ℂ hN hM⟩

end Category

end TubaWenzl.FusionParametersSanity

namespace Supplements.FusionParameters

open TubaWenzl TubaWenzl.FusionParametersSanity

/-- Non-example. In a parameter pair `r` is a root of unity too: the source's 9.1 (a) excludes the
pairs with `q` a root of unity and `r` none. -/
theorem isOfFinOrder_right {S : Set YoungDiagram} {q r : ℂ} (h : IsFusionParameter S q r) :
    IsOfFinOrder r := by
  obtain ⟨n, rfl | rfl⟩ := exists_pow_of_isFusionParameter h
  · exact (isOfFinOrder_of_isFusionParameter h).pow
  · rw [← neg_one_mul]
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num⟩).mul
      (isOfFinOrder_of_isFusionParameter h).pow

/-- Example. The second pairs of `O(2)` in the source's 9.1 (d): for every primitive root of unity
`q` of order `2 * l` the pair `(q, -q⁻¹)` belongs to the orthogonal label set with bounds `l` and
`2`. -/
theorem isFusionParameter_orthogonalLabels_neg_inv {l : ℕ} (hl : 2 ≤ l) {q : ℂ}
    (hq : IsPrimitiveRoot q (2 * l)) : IsFusionParameter (orthogonalLabels l 2) q (-q⁻¹) := by
  have h1 : q ^ l = -1 := (hq.pow (by omega) (mul_comm 2 l)).eq_neg_one_of_two_right
  have h2 : -q⁻¹ = q ^ (l - 1) := by
    rw [neg_eq_iff_eq_neg]
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, ← pow_succ', Nat.sub_add_cancel (by omega), h1, neg_neg]
  rw [h2]
  exact isFusionParameter_orthogonalLabels hl le_rfl rfl hq

/-- Example. The pairs of `Sp(1)` in the source's 9.1 (e): `r = -q ^ 3` when the first column has at
most one box, and `r = q ^ (-3)` when the first row has at most one. -/
theorem isFusionParameter_symplecticLabels_one {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot (q ^ 2) (2 * N + 4)) :
    IsFusionParameter (symplecticLabels 1 N) q (-q ^ 3) ∧
      IsFusionParameter (symplecticLabels N 1) q (q ^ 3)⁻¹ := by
  have h := isFusionParameter_symplecticLabels (N := N) (M := 1) hN one_pos hq
  refine ⟨isFusionParameter_symplecticLabels one_pos hN (by rwa [add_right_comm, add_comm]), ?_⟩
  have h1 : q ^ (2 * N + 4) = -1 := by
    have h2 : IsPrimitiveRoot ((q ^ 2) ^ (N + 2)) 2 := hq.pow (by omega) (by ring)
    rw [← h2.eq_neg_one_of_two_right, ← pow_mul]
    ring
  convert h using 1
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg, ← pow_add, show 3 + (2 * N + 1) = 2 * N + 4 by ring, h1, neg_neg]

end Supplements.FusionParameters
