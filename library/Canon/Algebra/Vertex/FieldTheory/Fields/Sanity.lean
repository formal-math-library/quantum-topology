import Canon.Algebra.Vertex.FieldTheory.Fields

noncomputable section

open HVertexOperator

namespace VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The field `a z^m` with a single coefficient `a` (for `m = 0`, the constant field `a`,
whose modes are all creation modes; for `m = -1`, the field `a z^{-1}`, a pure annihilation
mode `A_0 = a`). -/
def monomialField (a : Module.End R V) (m : ℤ) : VertexOperator R V :=
  of_coeff (fun k => if k = m then a else 0) fun _ => ⟨m, fun k hk => by
    by_contra h
    exact hk (by simp [show k ≠ m by omega])⟩

/-- The coefficients of `a z^m`. -/
theorem coeff_monomialField (a : Module.End R V) (m k : ℤ) :
    coeff (monomialField a m) k = if k = m then a else 0 :=
  rfl

/-- A constant field is all creation part, so `:a B(z): = a B(z)` (`a` acts on the left).
Catalogue: rt-def-normal-ordering. -/
theorem coeff_normalOrder_monomialField_zero (a : Module.End R V) (B : VertexOperator R V)
    (j : ℤ) : coeff (normalOrder (monomialField a 0) B) j = a * coeff B j := by
  ext v
  change ∑ᶠ k, normalOrderTerm (monomialField a 0) B j k v = _
  have h : ∀ k ≠ (0 : ℤ), normalOrderTerm (monomialField a 0) B j k v = 0 := by
    intro k hk
    unfold normalOrderTerm
    split_ifs
    · rw [coeff_monomialField, if_neg hk, zero_mul, LinearMap.zero_apply]
    · rw [coeff_monomialField, if_neg hk, mul_zero, LinearMap.zero_apply]
  rw [finsum_eq_single _ 0 h, normalOrderTerm, if_pos le_rfl, coeff_monomialField, if_pos rfl,
    sub_zero]

/-- The field `a z^{-1}` is all annihilation part, so `:(a z^{-1}) B(z): = B(z) a z^{-1}`
(`a` acts on the right): the `z^j`-coefficient is `b_{j+1} a`.
Catalogue: rt-def-normal-ordering. -/
theorem coeff_normalOrder_monomialField_neg_one (a : Module.End R V) (B : VertexOperator R V)
    (j : ℤ) : coeff (normalOrder (monomialField a (-1)) B) j = coeff B (j + 1) * a := by
  ext v
  change ∑ᶠ k, normalOrderTerm (monomialField a (-1)) B j k v = _
  have h : ∀ k ≠ (-1 : ℤ), normalOrderTerm (monomialField a (-1)) B j k v = 0 := by
    intro k hk
    unfold normalOrderTerm
    split_ifs
    · rw [coeff_monomialField, if_neg hk, zero_mul, LinearMap.zero_apply]
    · rw [coeff_monomialField, if_neg hk, mul_zero, LinearMap.zero_apply]
  rw [finsum_eq_single _ (-1) h, normalOrderTerm, if_neg (by omega), coeff_monomialField,
    if_pos rfl, sub_neg_eq_add]

/-- For commuting fields the normally ordered product is the ordinary product; here
`B(z) = b` constant with `b` commuting with every coefficient of `A`, and `:A(z) b: = A(z) b`.
Catalogue: rt-def-normal-ordering. -/
theorem coeff_normalOrder_of_commute (A : VertexOperator R V) (b : Module.End R V)
    (hb : ∀ k, Commute b (coeff A k)) (j : ℤ) :
    coeff (normalOrder A (monomialField b 0)) j = coeff A j * b := by
  ext v
  change ∑ᶠ k, normalOrderTerm A (monomialField b 0) j k v = _
  have h : ∀ k ≠ j, normalOrderTerm A (monomialField b 0) j k v = 0 := by
    intro k hk
    unfold normalOrderTerm
    split_ifs
    · rw [coeff_monomialField, if_neg (by omega), mul_zero, LinearMap.zero_apply]
    · rw [coeff_monomialField, if_neg (by omega), zero_mul, LinearMap.zero_apply]
  rw [finsum_eq_single _ j h, normalOrderTerm, coeff_monomialField, sub_self, if_pos rfl]
  split_ifs
  · rfl
  · rw [(hb j).eq]

/-- For `k < 0` (the `|z| > |w|` half), `HasOPE` gives
`a_k b_l = b_l a_k + ∑_{n < -k} C(-k-1, n) (C_n)_{l+k+1+n}`. -/
theorem HasOPE.mul_eq_of_neg {A B : VertexOperator R V} {C : ℕ →₀ VertexOperator R V}
    (h : HasOPE A B C) {k : ℤ} (hk : k < 0) (l : ℤ) :
    coeff A k * coeff B l = coeff B l * coeff A k +
      ∑ n ∈ Finset.range (-k).toNat, ((-k).toNat - 1).choose n • coeff (C n) (l + k + 1 + n) := by
  rw [← sub_eq_iff_eq_add', h k l]
  have hc : ∀ n : ℕ, Ring.choose (-k - 1) n = (((-k).toNat - 1).choose n : ℤ) := fun n => by
    rw [show -k - 1 = (((-k).toNat - 1 : ℕ) : ℤ) by omega, Ring.choose_natCast]
  simp only [hc, natCast_zsmul]
  refine (Finset.sum_subset Finset.subset_union_left fun n _ hn => ?_).trans
    (Finset.sum_subset Finset.subset_union_right fun n _ hn => ?_).symm
  · rw [Finsupp.notMem_support_iff.1 hn, map_zero, Pi.zero_apply, smul_zero]
  · rw [Nat.choose_eq_zero_of_lt (by simp at hn; omega), zero_smul]

/-- Test, the free-field OPE `a(z)a*(w) = c/(z-w) + :a(z)a*(w):`: if
`[a_k, b_l] = c δ_{k+l,-1}` (i.e. `[A(z), B(w)] = c δ(z-w)`), then the OPE has the single
singular coefficient `C_0 = c` (the constant field). With `c = -1` this is (5.5-2).
Catalogue: rt-def-operator-product-expansion. -/
theorem hasOPE_of_commutator_delta (A B : VertexOperator R V) (c : Module.End R V)
    (h : ∀ k l, coeff A k * coeff B l - coeff B l * coeff A k = if k + l = -1 then c else 0) :
    HasOPE A B (Finsupp.single 0 (monomialField c 0)) := by
  intro k l
  rw [h k l, Finset.sum_subset (Finsupp.support_single_subset) fun n hn hn' => ?_,
    Finset.sum_singleton, Finsupp.single_eq_same, coeff_monomialField, Ring.choose_zero_right,
    one_smul, Nat.cast_zero, add_zero]
  · exact if_congr (by omega) rfl rfl
  · rw [Finsupp.notMem_support_iff.1 hn', map_zero, Pi.zero_apply, smul_zero]

/-- Test, a double pole `A(z)B(w) = c/(z-w)^2 + :A(z)B(w):` (as for `∂a(z) a*(w)` up to sign):
if `[a_k, b_l] = (-k-1) c δ_{k+l,-2}` for every `k`, the OPE has the single singular coefficient
`C_1 = c`; the factor `-k-1 = C(-k-1, 1)` is the binomial of `(z-w)^{-2}`, expanded in `w/z`
(`k < 0`) or in `z/w` (`k ≥ 0`, where it is `-(k+1)`).
Catalogue: rt-def-operator-product-expansion. -/
theorem hasOPE_of_commutator_delta_deriv (A B : VertexOperator R V) (c : Module.End R V)
    (h : ∀ k l, coeff A k * coeff B l - coeff B l * coeff A k =
      if k + l = -2 then (-k - 1) • c else 0) :
    HasOPE A B (Finsupp.single 1 (monomialField c 0)) := by
  intro k l
  rw [h k l, Finset.sum_subset (Finsupp.support_single_subset) fun n hn hn' => ?_,
    Finset.sum_singleton, Finsupp.single_eq_same, coeff_monomialField, Ring.choose_one_right,
    smul_ite, smul_zero]
  · exact if_congr (by push_cast; omega) rfl rfl
  · rw [Finsupp.notMem_support_iff.1 hn', map_zero, Pi.zero_apply, smul_zero]

/-- A constant field `a` (no negative powers of `z`) that commutes with every coefficient of `B`
has trivial OPE with `B`: `A(z)B(w) = :A(z)B(w):` and `B(w)A(z) = :A(z)B(w):`.
Catalogue: rt-def-operator-product-expansion. -/
theorem hasOPE_monomialField_zero (a : Module.End R V) (B : VertexOperator R V)
    (hb : ∀ l, Commute a (coeff B l)) : HasOPE (monomialField a 0) B 0 := by
  intro k l
  rw [Finsupp.support_zero, Finset.sum_empty, coeff_monomialField]
  split_ifs with hk
  · exact sub_eq_zero.2 (hb l).eq
  · rw [zero_mul, mul_zero, sub_zero]

/-- Non-instance: two constant fields `a`, `b` with `ab ≠ ba` have no OPE: `[A(z), B(w)] = [a, b]`
is killed by no power of `z - w`. The `|z| > |w|` half alone forces `C = 0` (from `k < 0`), and
then the `|w| > |z|` half fails at `(k, l) = (0, 0)`.
Catalogue: rt-def-operator-product-expansion. -/
theorem not_hasOPE_monomialField_zero_of_mul_ne (a b : Module.End R V) (hab : a * b ≠ b * a)
    (C : ℕ →₀ VertexOperator R V) : ¬ HasOPE (monomialField a 0) (monomialField b 0) C := by
  intro h
  have key : ∀ n : ℕ, ∀ j : ℤ, coeff (C n) j = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j
      have hn := h (-(n : ℤ) - 1) j
      rw [coeff_monomialField, if_neg (by omega), zero_mul, mul_zero, sub_zero,
        show -(-(n : ℤ) - 1) - 1 = n by ring] at hn
      by_cases hs : n ∈ C.support
      · rw [Finset.sum_eq_single n (fun m _ hm => ?_) (fun h' => absurd hs h'),
          Ring.choose_natCast, Nat.choose_self, Nat.cast_one, one_smul,
          show j + (-(n : ℤ) - 1) + 1 + n = j by ring] at hn
        · exact hn.symm
        · rcases lt_or_gt_of_ne hm with hm | hm
          · rw [ih m hm, smul_zero]
          · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, zero_smul]
      · rw [Finsupp.notMem_support_iff.1 hs, map_zero, Pi.zero_apply]
  have h0 := h 0 0
  simp only [key, smul_zero, Finset.sum_const_zero, coeff_monomialField] at h0
  exact hab (sub_eq_zero.1 h0)

/-- Non-instance: `a z^{-1}` and the constant field `b` with `ab ≠ ba` are not mutually local and
have no OPE with finitely many singular terms: the expansion forces `C_n(w) = (-w)^n [a, b]` for
every `n` (so the finiteness of the singular part is not vacuous).
Catalogue: rt-def-operator-product-expansion. -/
theorem not_exists_hasOPE_of_mul_ne (a b : Module.End R V) (hab : a * b ≠ b * a) :
    ¬ ∃ C, HasOPE (monomialField a (-1)) (monomialField b 0) C := by
  rintro ⟨C, h⟩
  replace h := fun k l (hk : k < 0) => h.mul_eq_of_neg hk l
  have key : ∀ n : ℕ, coeff (C n) n = (-1 : ℤ) ^ n • (a * b - b * a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hn := h (-(n : ℤ) - 1) n (by omega)
      have ht : (-(-(n : ℤ) - 1)).toNat = n + 1 := by omega
      have hc : ∀ m : ℕ, (n : ℤ) + (-(n : ℤ) - 1) + 1 + m = m := fun m => by ring
      rw [ht, Nat.add_sub_cancel, Finset.sum_range_succ, Nat.choose_self,
        one_smul, coeff_monomialField, coeff_monomialField] at hn
      simp only [hc] at hn
      rcases n with _ | n
      · rw [if_pos (show -((0 : ℕ) : ℤ) - 1 = -1 by simp),
          if_pos (show ((0 : ℕ) : ℤ) = 0 by simp), Finset.range_zero, Finset.sum_empty,
          zero_add] at hn
        rw [pow_zero, one_smul, hn]
        abel
      · rw [if_neg (show ¬(-((n + 1 : ℕ) : ℤ) - 1 = -1) by omega),
          if_neg (show ¬(((n + 1 : ℕ) : ℤ) = 0) by omega)] at hn
        simp only [zero_mul, zero_add] at hn
        have hs : ∑ m ∈ Finset.range (n + 1), (n + 1).choose m • coeff (C m) (m : ℤ) =
            ∑ m ∈ Finset.range (n + 1),
              (((n + 1).choose m : ℤ) * (-1) ^ m) • (a * b - b * a) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [ih m (by simpa using hm), ← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
        have halt :
            ∑ m ∈ Finset.range (n + 1), ((n + 1).choose m : ℤ) * (-1) ^ m = (-1) ^ n := by
          simpa [mul_comm, Nat.choose_self] using
            Int.alternating_sum_range_choose_eq_choose (n := n) (m := n)
        rw [hs, ← Finset.sum_smul, halt] at hn
        rw [pow_succ, mul_neg_one, neg_smul]
        exact (neg_eq_of_add_eq_zero_right hn.symm).symm
  obtain ⟨N, hN⟩ := C.support.exists_nat_subset_range
  have hCN : C N = 0 := Finsupp.notMem_support_iff.1 fun hm => by simpa using hN hm
  have h0 := key N
  rw [hCN, map_zero, Pi.zero_apply] at h0
  have h2 := congrArg (fun x => (-1 : ℤ) ^ N • x) h0
  simp only [smul_zero, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h2
  exact hab (sub_eq_zero.1 h2.symm)

end VertexOperator

namespace WickPairing

/-- The factors `a(z)`, `a*(z)`, `∂a(z)`, `∂a*(z)` in the `sl₂` case (`ι = Unit`). -/
abbrev fa : FreeFieldFactor Unit := ⟨(), false, 0⟩
/-- `a*(z)`. -/
abbrev fa' : FreeFieldFactor Unit := ⟨(), true, 0⟩
/-- `∂a(z)`. -/
abbrev fda : FreeFieldFactor Unit := ⟨(), false, 1⟩
/-- `∂a*(z)`. -/
abbrev fda' : FreeFieldFactor Unit := ⟨(), true, 1⟩

/-- `z - w` in `K((z,w))`. -/
abbrev zw (K : Type*) [Field K] : BivariateLaurentField K :=
  algebraMap (MvPowerSeries (Fin 2) K) (BivariateLaurentField K)
    (MvPowerSeries.X 0 - MvPowerSeries.X 1)

variable (K : Type*) [Field K]

/-- Test (5.5-1), (5.5-2) at `n = m = 0`: the pairing of `a(z)` with `a*(w)` contributes
`1/(z-w)`, that of `a*(z)` with `a(w)` contributes `-1/(z-w)`.
Catalogue: rt-def-wick-contraction. -/
theorem contractionFunction_order_zero :
    FreeFieldFactor.contractionFunction K fa fa' = 1 / zw K ∧
      FreeFieldFactor.contractionFunction K fa' fa = -1 / zw K := by
  constructor <;> simp [FreeFieldFactor.contractionFunction]

/-- Test (5.5-1) with derivatives: `∂_z a(z) · a*(w) ↦ -1/(z-w)^2`, `a(z) · ∂_w a*(w) ↦
1/(z-w)^2`, `∂_z a*(z) · ∂_w a(w) ↦ 2/(z-w)^3` (the `z`-derivative carries the sign).
Catalogue: rt-def-wick-contraction. -/
theorem contractionFunction_deriv :
    FreeFieldFactor.contractionFunction K fda fa' = -1 / zw K ^ 2 ∧
      FreeFieldFactor.contractionFunction K fa fda' = 1 / zw K ^ 2 ∧
      FreeFieldFactor.contractionFunction K fda' fda = 2 / zw K ^ 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [FreeFieldFactor.contractionFunction, Nat.factorial]

/-- Non-instance: two factors of the same kind cannot be paired; the only pairing of `a(z)`
with `a(w)` is the empty one.
Catalogue: rt-def-wick-contraction. -/
theorem pairs_eq_empty_of_same_kind (B : WickPairing [fa] [fa]) : B.pairs = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun p hp => B.dual_ne p hp ?_
  have : ∀ p : Fin [fa].length × Fin [fa].length, [fa][p.1].dual = [fa][p.2].dual := by decide
  exact this p

/-- Non-instance: single pairings are disjoint, so `a(z)a(z)` and `a*(w)` have at most one
single pairing at a time (two single pairings cannot share the factor `a*(w)`).
Catalogue: rt-def-wick-contraction. -/
theorem card_pairs_le_one (B : WickPairing [fa, fa] [fa']) : B.pairs.card ≤ 1 := by
  rw [← Finset.card_image_iff.2 B.injOn_snd]
  exact (Finset.card_le_univ _).trans (by simp)

/-- The empty pairing between `a(z)a*(z)` and `a*(w)`. -/
def emptyPairing : WickPairing [fa, fa'] [fa'] where
  pairs := ∅
  injOn_fst := by simp
  injOn_snd := by simp
  index_eq := by simp
  dual_ne := by simp

/-- The empty pairing gives `:P(z)Q(w):_∅ = :P(z)Q(w):`: function `1`, no factor removed (the
monomials `{a, a*}` and `{a*}` as multisets of factors).
Catalogue: rt-def-wick-contraction. -/
theorem contraction_emptyPairing :
    emptyPairing.contraction K = Finsupp.single ({fa, fa'}, {fa'}) 1 := by
  rw [contraction, show emptyPairing.remainder = ({fa, fa'}, {fa'}) by decide]
  simp [contractionFunction, emptyPairing]

/-- The double pairing of `a(z)a(z)a*(z)` with `a*(w)a*(w)` pairing the first two
factors of each. -/
def doublePairing : WickPairing [fa, fa, fa'] [fa', fa'] where
  pairs := {(0, 0), (1, 1)}
  injOn_fst := Finset.card_image_iff.1 (by decide)
  injOn_snd := Finset.card_image_iff.1 (by decide)
  index_eq := by decide
  dual_ne := by decide

/-- A double pairing multiplies the single-pairing functions and removes the paired factors:
`:a a a*(z) · a* a*(w):_B = (z-w)^{-2} :a*(z):`.
Catalogue: rt-def-wick-contraction. -/
theorem contraction_doublePairing :
    doublePairing.contraction K = Finsupp.single ({fa'}, 0) (1 / zw K ^ 2) := by
  rw [contraction, show doublePairing.remainder = ({fa'}, 0) by decide]
  congr 1
  simp [contractionFunction, doublePairing, FreeFieldFactor.contractionFunction, sq]

/-- The single pairing of the first `a(z)` of `a a* a (z)` with `a*(w)`. -/
def firstAPairing : WickPairing [fa, fa', fa] [fa'] where
  pairs := {(0, 0)}
  injOn_fst := by simp
  injOn_snd := by simp
  index_eq := by decide
  dual_ne := by decide

/-- The single pairing of the last `a(z)` of `a a* a (z)` with `a*(w)`. -/
def lastAPairing : WickPairing [fa, fa', fa] [fa'] where
  pairs := {(2, 0)}
  injOn_fst := by simp
  injOn_snd := by simp
  index_eq := by decide
  dual_ne := by decide

/-- The contraction depends on the normally ordered monomial left over, not on the order of its
factors: pairing either `a(z)` of `a a* a (z)` with `a*(w)` gives the same contraction
`(z-w)^{-1} :a*(z)a(z):`.
Catalogue: rt-def-wick-contraction. -/
theorem contraction_firstAPairing_eq_lastAPairing :
    firstAPairing.contraction K = lastAPairing.contraction K := by
  rw [contraction, contraction, show firstAPairing.remainder = lastAPairing.remainder by decide]
  congr 1

/-- The factor `∂_z a*_{α₃}(z)` of the free fields of `sl₃` (general case of §5.5.1,
index set `Δ₊ = {α₁, α₂, α₃ = α₁ + α₂}` as `Fin 3`): index `α₃`, kind `a*`, one
`z`-derivative.
Catalogue: rt-def-wick-contraction. -/
def sl3DerivDualFactor : FreeFieldFactor (Fin 3) := ⟨2, true, 1⟩

/-- A triple pairing for `sl₃` between `P(z) = :a_{α₁} ∂a_{α₂} a*_{α₃}:(z)` and
`Q(w) = :a*_{α₁} a*_{α₂} a_{α₃} a_{α₁}:(w)`: each factor of `P` paired with the factor
of `Q` of the same index and opposite kind in the same position; the last `a_{α₁}(w)`
stays unpaired.
Catalogue: rt-def-wick-contraction. -/
def sl3TriplePairing :
    WickPairing [⟨(0 : Fin 3), false, 0⟩, ⟨1, false, 1⟩, ⟨2, true, 0⟩]
      [⟨(0 : Fin 3), true, 0⟩, ⟨1, true, 0⟩, ⟨2, false, 0⟩, ⟨0, false, 0⟩] where
  pairs := {(0, 0), (1, 1), (2, 2)}
  injOn_fst := Finset.card_image_iff.1 (by decide)
  injOn_snd := Finset.card_image_iff.1 (by decide)
  index_eq := by decide
  dual_ne := by decide

/-- The triple pairing pairs three factors and leaves exactly `a_{α₁}(w)`.
Catalogue: rt-def-wick-contraction. -/
theorem sl3TriplePairing_card_remainder :
    sl3TriplePairing.pairs.card = 3 ∧ sl3TriplePairing.remainder = (0, {⟨0, false, 0⟩}) := by
  constructor <;> decide

end WickPairing

