import Canon.Lemmas.Complexity.MonomialBound
import Canon.Lemmas.Complexity.NumberField.Computable
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.Complexity.PolyTime.Orbits
import Canon.Lemmas.JonesCounting.Post
import Canon.Lemmas.LaurentPolynomial.FiniteRange

/-!
# The value of a list of monomials at a point of a number field, in polynomial time

A Laurent polynomial in two variables with integer coefficients is written by the list of its
monomials, three integers `j`, `i`, `c` for the monomial `c * a ^ i * z ^ j`
(`Complexity.monomialList`, `Complexity.monomialCode`). For a field `K` with a finite basis over
`ℚ` and two fixed units `a₀`, `z₀` of `K`, the value of the polynomial at `(a₀, z₀)` is computed
in polynomial time from the word of the polynomial and a bound of the absolute values of its
exponents, given in unary: the exponents are written in binary, so the bound is what keeps the
powers short.

## Main statements

* `Complexity.sum_map_filter_range_flatMap_triple`: a sum over the triples of consecutive
  members of a list, by the places divisible by three.
* `Complexity.exists_polyTime_eval₂_monomialCode`: the value at `(a₀, z₀)` as a fraction
  computed in polynomial time.
* `Complexity.exists_polyTime_repr_eval₂_monomialCode`: for a basis with one vector, the
  coordinate of the value as `(P - M) / D` with three natural numbers computed in polynomial
  time.
-/

namespace Complexity

open PCode Computability LaurentPolynomial

/-! ### Triples of consecutive members of a list -/

/-- The list of the members of a list of triples has three times its length. -/
theorem length_flatMap_triple {β : Type*} (L : List (β × β × β)) :
    (L.flatMap fun x => [x.1, x.2.1, x.2.2]).length = 3 * L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- **A sum over the triples of a list.** For the list of the members of a list of triples, the
sum over the places `t` divisible by three of a function of the members at the places `t`,
`t + 1`, `t + 2` is the sum of the function over the triples. -/
theorem sum_map_filter_range_flatMap_triple {β M : Type*} [AddCommMonoid M] (d : β)
    (G : β → β → β → M) (L : List (β × β × β)) :
    (((List.range (L.flatMap fun x => [x.1, x.2.1, x.2.2]).length).filter
        fun t => t % 3 = 0).map
      fun t => G ((L.flatMap fun x => [x.1, x.2.1, x.2.2]).getD t d)
        ((L.flatMap fun x => [x.1, x.2.1, x.2.2]).getD (t + 1) d)
        ((L.flatMap fun x => [x.1, x.2.1, x.2.2]).getD (t + 2) d)).sum =
      (L.map fun x => G x.1 x.2.1 x.2.2).sum := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L x ih =>
    have hlen := length_flatMap_triple L
    set l := L.flatMap fun x => [x.1, x.2.1, x.2.2] with hl
    have hl' : ((L ++ [x]).flatMap fun x => [x.1, x.2.1, x.2.2]) =
        l ++ [x.1, x.2.1, x.2.2] := by
      rw [List.flatMap_append, List.flatMap_singleton]
    rw [hl', List.length_append, hlen]
    have hrange : List.range (3 * L.length + [x.1, x.2.1, x.2.2].length) =
        List.range (3 * L.length) ++ [3 * L.length, 3 * L.length + 1, 3 * L.length + 2] := by
      change List.range (3 * L.length + 3) = _
      rw [List.range_succ, List.range_succ, List.range_succ]
      simp
    rw [hrange, List.filter_append, List.map_append, List.sum_append, List.map_append,
      List.sum_append, ← ih, hlen]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      obtain ⟨ht1, ht2⟩ := List.mem_filter.1 ht
      have ht1' : t < 3 * L.length := List.mem_range.1 ht1
      have ht2' : t % 3 = 0 := by simpa using ht2
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
        List.getD_append _ _ _ _ (by omega)]
    · have h0 : (3 * L.length) % 3 = 0 := by omega
      have h1 : (3 * L.length + 1) % 3 ≠ 0 := by omega
      have h2 : (3 * L.length + 2) % 3 ≠ 0 := by omega
      simp only [List.filter_cons, h0, h1, h2, decide_true, decide_false, if_true,
        Bool.false_eq_true, if_false, List.filter_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega)]
      have e0 : 3 * L.length - l.length = 0 := by omega
      have e1 : 3 * L.length + 1 - l.length = 1 := by omega
      have e2 : 3 * L.length + 2 - l.length = 2 := by omega
      rw [e0, e1, e2]
      rfl

/-! ### The term of a monomial -/

section Term

variable {K : Type*} [Field K]

/-- The term `c * a₀ ^ i * z₀ ^ j` of a monomial whose three integers `j`, `i`, `c` are written
as pairs of an absolute value and a sign, the absolute values of the exponents being cut at
`U`. -/
def monomialTerm (a₀ z₀ : K) (U : ℕ) (j i c : ℕ × Bool) : K :=
  (bif c.2 then -(c.1 : K) else (c.1 : K)) * (bif i.2 then a₀⁻¹ else a₀) ^ min i.1 U *
    (bif j.2 then z₀⁻¹ else z₀) ^ min j.1 U

/-- A power with an integer exponent, from the absolute value and the sign of the exponent. -/
theorem cond_inv_pow_natAbs (y : K) {e : ℤ} {U : ℕ} (he : e.natAbs ≤ U) :
    (bif decide (e < 0) then y⁻¹ else y) ^ min e.natAbs U = y ^ e := by
  rw [min_eq_left he]
  rcases lt_or_ge e 0 with h | h
  · rw [decide_eq_true h, cond_true, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega
  · rw [decide_eq_false (not_lt.2 h), cond_false, ← zpow_natCast]
    congr 1
    omega

/-- The term of a monomial with exponents of absolute value at most `U`. -/
theorem monomialTerm_eq (a₀ z₀ : K) {U : ℕ} {j i : ℤ} (c : ℤ) (hj : j.natAbs ≤ U)
    (hi : i.natAbs ≤ U) :
    monomialTerm a₀ z₀ U (j.natAbs, decide (j < 0)) (i.natAbs, decide (i < 0))
      (c.natAbs, decide (c < 0)) = (c : K) * a₀ ^ i * z₀ ^ j := by
  have hc : (bif decide (c < 0) then -(c.natAbs : K) else (c.natAbs : K)) = (c : K) := by
    rcases lt_or_ge c 0 with h | h
    · rw [decide_eq_true h, cond_true]
      have e : (c : K) = -((c.natAbs : ℤ) : K) := by
        rw [← Int.cast_neg]
        congr 1
        omega
      rw [e, Int.cast_natCast]
    · rw [decide_eq_false (not_lt.2 h), cond_false]
      have e : (c : K) = ((c.natAbs : ℤ) : K) := by
        congr 1
        omega
      rw [e, Int.cast_natCast]
  unfold monomialTerm
  rw [hc, cond_inv_pow_natAbs a₀ hi, cond_inv_pow_natAbs z₀ hj]

end Term

/-! ### The value of the list of monomials -/

/-- The list of the monomials of a polynomial is the list of the members of the triples of an
exponent of the outer variable, an exponent of the inner variable and the coefficient. -/
theorem monomialList_eq_flatMap (p : LaurentPolynomial (LaurentPolynomial ℤ)) :
    monomialList p = ((p.coeff.support.sort (· ≤ ·)).flatMap fun j =>
      ((p.coeff j).coeff.support.sort (· ≤ ·)).map fun i =>
        (j, i, (p.coeff j).coeff i)).flatMap fun x => [x.1, x.2.1, x.2.2] := by
  unfold monomialList
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.flatMap_map]

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- The term of the monomial at a place of the list, as a function of the bound, the list and
the place, is computed in polynomial time. -/
theorem fieldPolyTime_monomialTerm (b : Module.Basis (Fin n) ℚ K) (a₀ z₀ : K) :
    FieldPolyTime b fun p : (List Unit × List (ℕ × Bool)) × ℕ =>
      monomialTerm a₀ z₀ p.1.1.length (p.1.2.getD p.2 (0, false))
        (p.1.2.getD (p.2 + 1) (0, false)) (p.1.2.getD (p.2 + 2) (0, false)) := by
  have hget : ∀ r : ℕ, PolyTime fun p : (List Unit × List (ℕ × Bool)) × ℕ =>
      p.1.2.getD (p.2 + r) (0, false) := fun r =>
    PolyTime.listGetD_nat (l := fun p : (List Unit × List (ℕ × Bool)) × ℕ => p.1.2)
      (n := fun p => p.2 + r) (d := fun _ => (0, false)) (by fun_prop) (by fun_prop)
      (polyTime_const _)
  have hU : PolyTime fun p : (List Unit × List (ℕ × Bool)) × ℕ =>
      List.replicate p.1.1.length () :=
    PolyTime.length (f := fun p : (List Unit × List (ℕ × Bool)) × ℕ => p.1.1) (by fun_prop)
  have hpow : ∀ (y : K) (r : ℕ), FieldPolyTime b
      fun p : (List Unit × List (ℕ × Bool)) × ℕ =>
        (bif (p.1.2.getD (p.2 + r) (0, false)).2 then y⁻¹ else y) ^
          min (p.1.2.getD (p.2 + r) (0, false)).1 p.1.1.length := fun y r =>
    (FieldPolyTime.cond (PolyTime.snd (hget r)) (FieldPolyTime.const b y⁻¹)
      (FieldPolyTime.const b y)).pow_min (PolyTime.fst (hget r)) hU
  have hcoef : FieldPolyTime b fun p : (List Unit × List (ℕ × Bool)) × ℕ =>
      bif (p.1.2.getD (p.2 + 2) (0, false)).2
        then -((p.1.2.getD (p.2 + 2) (0, false)).1 : K)
        else ((p.1.2.getD (p.2 + 2) (0, false)).1 : K) :=
    FieldPolyTime.cond (PolyTime.snd (hget 2))
      (FieldPolyTime.natCast b (PolyTime.fst (hget 2))).neg
      (FieldPolyTime.natCast b (PolyTime.fst (hget 2)))
  exact ((hcoef.mul (hpow a₀ 1)).mul (hpow z₀ 0)).congr fun p => rfl

/-- **The value of a list of monomials, in polynomial time.** For two units `a₀`, `z₀` of a
field `K` with a finite basis `b` over `ℚ`, some function `E` computed in polynomial time sends
a number `U` in unary and the list of integers that the word of a Laurent polynomial `p` in two
variables writes, read as absolute values and signs, to a valid fraction whose value is the
value of `p` at `(a₀, z₀)`, whenever the exponents of the monomials of `p` have absolute value
at most `U`. -/
theorem exists_polyTime_eval₂_monomialCode (b : Module.Basis (Fin n) ℚ K) (a₀ z₀ : Kˣ) :
    ∃ E : List Unit × List (ℕ × Bool) → Frac n, PolyTime E ∧
      ∀ (U A : ℕ) (p : LaurentPolynomial (LaurentPolynomial ℤ)), MonomialBounded U A p →
        (E (List.replicate U (), intPairs (monomialCode p))).Valid b ∧
        (E (List.replicate U (), intPairs (monomialCode p))).val b =
          eval₂ (eval₂ (Int.castRingHom K) a₀) z₀ p := by
  have hidx : PolyTime fun q : List Unit × List (ℕ × Bool) =>
      (List.range q.2.length).filter fun t => t % 3 = 0 :=
    PolyTime.filter (p := fun (_ : List Unit × List (ℕ × Bool)) (t : ℕ) => decide (t % 3 = 0))
      (by fun_prop) (PolyTime.listRange (PolyTime.length PolyTime.snd'))
  obtain ⟨E, hE, hE'⟩ := (FieldListPolyTime.map
    (g := fun (q : List Unit × List (ℕ × Bool)) (t : ℕ) =>
      monomialTerm (a₀ : K) (z₀ : K) q.1.length (q.2.getD t (0, false))
        (q.2.getD (t + 1) (0, false)) (q.2.getD (t + 2) (0, false)))
    (fieldPolyTime_monomialTerm b (a₀ : K) (z₀ : K)) hidx).sum
  refine ⟨E, hE, fun U A p hp => ⟨(hE' _).1, ?_⟩⟩
  rw [(hE' _).2]
  -- the list of the pairs is the list of the members of triples of pairs
  set Lz : List (ℤ × ℤ × ℤ) := (p.coeff.support.sort (· ≤ ·)).flatMap fun j =>
    ((p.coeff j).coeff.support.sort (· ≤ ·)).map fun i => (j, i, (p.coeff j).coeff i) with hLz
  have hpairs : intPairs (monomialCode p) =
      (Lz.map fun x : ℤ × ℤ × ℤ => ((x.1.natAbs, decide (x.1 < 0)),
        (x.2.1.natAbs, decide (x.2.1 < 0)), (x.2.2.natAbs, decide (x.2.2 < 0)))).flatMap
        fun x => [x.1, x.2.1, x.2.2] := by
    rw [monomialCode, intPairs_intListCode, monomialList_eq_flatMap, List.map_flatMap,
      List.flatMap_map]
    rfl
  have hbound : ∀ x ∈ Lz, x.1.natAbs ≤ U ∧ x.2.1.natAbs ≤ U := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [Finset.mem_sort] at hj hi
    exact (hp j i).2 (Finsupp.mem_support_iff.1 hi)
  simp only [List.length_replicate]
  rw [hpairs, sum_map_filter_range_flatMap_triple, List.map_map]
  have hterm : (Lz.map ((fun x : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) =>
        monomialTerm (a₀ : K) (z₀ : K) U x.1 x.2.1 x.2.2) ∘
      fun x : ℤ × ℤ × ℤ => ((x.1.natAbs, decide (x.1 < 0)),
        (x.2.1.natAbs, decide (x.2.1 < 0)), (x.2.2.natAbs, decide (x.2.2 < 0))))) =
      Lz.map fun x => (x.2.2 : K) * (a₀ : K) ^ x.2.1 * (z₀ : K) ^ x.1 :=
    List.map_congr_left fun x hx =>
      monomialTerm_eq (a₀ : K) (z₀ : K) x.2.2 (hbound x hx).1 (hbound x hx).2
  rw [hterm, hLz, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, eval₂_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply, List.map_map, ← List.sum_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset, eval₂_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  rfl

/-- **The coordinate of the value of a list of monomials, in polynomial time.** For a field `K`
with a basis `b` of one vector over `ℚ` and two units `a₀`, `z₀`, three functions `P`, `M`, `D`
with natural values, computed in polynomial time from a number `U` in unary and the list of
integers that the word of a Laurent polynomial `p` in two variables writes, give the
coordinate of the value of `p` at `(a₀, z₀)` as `(P - M) / D`, with `D ≠ 0`, whenever the
exponents of the monomials of `p` have absolute value at most `U`. -/
theorem exists_polyTime_repr_eval₂_monomialCode (b : Module.Basis (Fin 1) ℚ K) (a₀ z₀ : Kˣ) :
    ∃ P M D : List Unit × List (ℕ × Bool) → ℕ, PolyTime P ∧ PolyTime M ∧ PolyTime D ∧
      ∀ (U A : ℕ) (p : LaurentPolynomial (LaurentPolynomial ℤ)), MonomialBounded U A p →
        D (List.replicate U (), intPairs (monomialCode p)) ≠ 0 ∧
        b.repr (eval₂ (eval₂ (Int.castRingHom K) a₀) z₀ p) 0 =
          ((P (List.replicate U (), intPairs (monomialCode p)) : ℚ) -
              M (List.replicate U (), intPairs (monomialCode p))) /
            D (List.replicate U (), intPairs (monomialCode p)) := by
  obtain ⟨E, hE, hE'⟩ := exists_polyTime_eval₂_monomialCode b a₀ z₀
  -- the coordinate of `1`, a fixed rational number `(u - v) / w`
  obtain ⟨u, v, w, hw, huvw⟩ : ∃ u v w : ℕ, w ≠ 0 ∧ b.repr 1 0 = ((u : ℚ) - v) / w := by
    refine ⟨(b.repr 1 0).num.toNat, (-(b.repr 1 0).num).toNat, (b.repr 1 0).den,
      (b.repr 1 0).den_ne_zero, ?_⟩
    have e : (((b.repr 1 0).num.toNat : ℚ) - ((-(b.repr 1 0).num).toNat : ℚ)) =
        ((b.repr 1 0).num : ℚ) := by
      have e' : (((b.repr 1 0).num.toNat : ℤ) - ((-(b.repr 1 0).num).toNat : ℤ)) =
          (b.repr 1 0).num := by omega
      exact_mod_cast congrArg (Int.cast : ℤ → ℚ) e'
    rw [e, Rat.num_div_den]
  -- the four natural numbers of a fraction
  have hN₁ : PolyTime fun q => ((E q).1 0).1 :=
    PolyTime.fst ((polyTime_apply (0 : Fin 1)).comp (PolyTime.fst hE))
  have hN₂ : PolyTime fun q => ((E q).1 0).2 :=
    PolyTime.snd ((polyTime_apply (0 : Fin 1)).comp (PolyTime.fst hE))
  have hD₁ : PolyTime fun q => ((E q).2 0).1 :=
    PolyTime.fst ((polyTime_apply (0 : Fin 1)).comp (PolyTime.snd hE))
  have hD₂ : PolyTime fun q => ((E q).2 0).2 :=
    PolyTime.snd ((polyTime_apply (0 : Fin 1)).comp (PolyTime.snd hE))
  have hpos : PolyTime fun q => ((E q).1 0).1 * ((E q).2 0).1 + ((E q).1 0).2 * ((E q).2 0).2 :=
    (hN₁.mul hD₁).add (hN₂.mul hD₂)
  have hneg : PolyTime fun q => ((E q).1 0).1 * ((E q).2 0).2 + ((E q).1 0).2 * ((E q).2 0).1 :=
    (hN₁.mul hD₂).add (hN₂.mul hD₁)
  have habs : PolyTime fun q =>
      (((E q).2 0).1 - ((E q).2 0).2) + (((E q).2 0).2 - ((E q).2 0).1) :=
    (hD₁.natSub hD₂).add (hD₂.natSub hD₁)
  refine ⟨fun q => (((E q).1 0).1 * ((E q).2 0).1 + ((E q).1 0).2 * ((E q).2 0).2) * u +
      (((E q).1 0).1 * ((E q).2 0).2 + ((E q).1 0).2 * ((E q).2 0).1) * v,
    fun q => (((E q).1 0).1 * ((E q).2 0).2 + ((E q).1 0).2 * ((E q).2 0).1) * u +
      (((E q).1 0).1 * ((E q).2 0).1 + ((E q).1 0).2 * ((E q).2 0).2) * v,
    fun q => ((((E q).2 0).1 - ((E q).2 0).2) + (((E q).2 0).2 - ((E q).2 0).1)) *
      ((((E q).2 0).1 - ((E q).2 0).2) + (((E q).2 0).2 - ((E q).2 0).1)) * w,
    (hpos.mul (polyTime_const u)).add (hneg.mul (polyTime_const v)),
    (hneg.mul (polyTime_const u)).add (hpos.mul (polyTime_const v)),
    (habs.mul habs).mul (polyTime_const w), fun U A p hp => ?_⟩
  obtain ⟨hvalid, hval⟩ := hE' U A p hp
  beta_reduce
  generalize E (List.replicate U (), intPairs (monomialCode p)) = x at hvalid hval ⊢
  -- the denominator of the fraction is not zero
  have hb0 : b 0 ≠ 0 := b.ne_zero 0
  have hden : IntVec.val b x.2 = (((x.2 0).1 : K) - ((x.2 0).2 : K)) * b 0 := by
    rw [IntVec.val, Fin.sum_univ_one]
  have hnum : IntVec.val b x.1 = (((x.1 0).1 : K) - ((x.1 0).2 : K)) * b 0 := by
    rw [IntVec.val, Fin.sum_univ_one]
  have hd : ((x.2 0).1 : ℚ) - ((x.2 0).2 : ℚ) ≠ 0 := by
    intro h0
    refine hvalid ?_
    have h1 : ((x.2 0).1 : K) - ((x.2 0).2 : K) = 0 := by
      have h2 := congrArg (algebraMap ℚ K) h0
      rwa [map_sub, map_natCast, map_natCast, map_zero] at h2
    rw [hden, h1, zero_mul]
  have hd' : (x.2 0).1 ≠ (x.2 0).2 := fun h => hd (by rw [h, sub_self])
  have hdnat : (((x.2 0).1 - (x.2 0).2) + ((x.2 0).2 - (x.2 0).1) : ℕ) ≠ 0 := by omega
  refine ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hdnat hdnat) hw, ?_⟩
  -- the value is a rational number
  have hρ : eval₂ (eval₂ (Int.castRingHom K) a₀) z₀ p =
      ((((x.1 0).1 : ℚ) - ((x.1 0).2 : ℚ)) / (((x.2 0).1 : ℚ) - ((x.2 0).2 : ℚ))) • (1 : K) := by
    rw [← hval, Frac.val, hnum, hden, mul_div_mul_right _ _ hb0, Algebra.smul_def, mul_one,
      map_div₀, map_sub, map_sub, map_natCast, map_natCast, map_natCast, map_natCast]
  rw [hρ, map_smul, Finsupp.smul_apply, smul_eq_mul, huvw]
  have hsq : ((((x.2 0).1 - (x.2 0).2 : ℕ) : ℚ) + (((x.2 0).2 - (x.2 0).1 : ℕ) : ℚ)) *
      ((((x.2 0).1 - (x.2 0).2 : ℕ) : ℚ) + (((x.2 0).2 - (x.2 0).1 : ℕ) : ℚ)) =
      (((x.2 0).1 : ℚ) - ((x.2 0).2 : ℚ)) * (((x.2 0).1 : ℚ) - ((x.2 0).2 : ℚ)) := by
    rcases le_total (x.2 0).1 (x.2 0).2 with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, Nat.cast_sub h]
      ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero, Nat.cast_sub h]
  have hw' : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hw
  push_cast
  rw [hsq]
  field_simp
  ring

end Complexity
