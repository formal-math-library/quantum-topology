import Canon.InformationTheory.Code.ChineseRemainder
import Canon.NumberTheory.PrimitiveRoot.Algorithm
import Mathlib.Algebra.Field.ZMod
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.GCD

noncomputable section

open Polynomial Function

namespace ChineseRemainderCodeSanity

section Unfold

variable {R : Type*} [EuclideanDomain R] {_ : DecidableEq R} {stop : R → Prop}
  {_ : DecidablePred stop} {r s t r' s' t' : R}

lemma xgcdUntil_stop (h : stop r) :
    EuclideanDomain.xgcdUntil stop r s t r' s' t' = (r, s, t) := by
  rw [EuclideanDomain.xgcdUntil, if_pos h]

lemma xgcdUntil_zero (h : ¬ stop r) :
    EuclideanDomain.xgcdUntil stop r s t 0 s' t' = (0, s', t') := by
  rw [EuclideanDomain.xgcdUntil, if_neg h, dif_pos rfl]

lemma xgcdUntil_step (h : ¬ stop r) (h' : r' ≠ 0) :
    EuclideanDomain.xgcdUntil stop r s t r' s' t' =
      EuclideanDomain.xgcdUntil stop r' s' t' (r % r') (s - r / r' * s') (t - r / r' * t') := by
  rw [EuclideanDomain.xgcdUntil, if_neg h, dif_neg h']

lemma xgcdUntil_eq_xgcdTraceAux (r s t r' s' t' : R) :
    EuclideanDomain.xgcdUntil stop r s t r' s' t' =
      ((EuclideanDomain.xgcdTraceAux r s t r' s' t').find? fun x => decide (stop x.1)).getD
        ((EuclideanDomain.xgcdTraceAux r s t r' s' t').getLast?.getD (0, 0, 0)) := by
  induction r' using (EuclideanDomain.r_wellFounded (R := R)).induction generalizing r s t s' t'
  rename_i r' ih
  rw [EuclideanDomain.xgcdTraceAux]
  by_cases h : stop r
  · rw [xgcdUntil_stop h]
    split <;> simp only [List.find?_cons, h, decide_true, Option.getD_some]
  by_cases h' : r' = 0
  · subst h'
    rw [xgcdUntil_zero h, dif_pos rfl]
    by_cases h0 : stop 0 <;>
      simp only [List.find?_cons, h, h0, decide_false, decide_true, List.find?_nil,
        Option.getD_some, Option.getD_none, List.getLast?_cons_cons, List.getLast?_singleton]
  · rw [xgcdUntil_step h h', dif_neg h', ih _ (EuclideanDomain.mod_lt r h')]
    rw [EuclideanDomain.xgcdTraceAux]
    split <;> simp only [List.find?_cons, h, decide_false, List.getLast?_cons_cons]

/-- The stopped EEA is the first row of `EEA(a, b) = EuclideanDomain.xgcdTrace a b` (of
`Canon.NumberTheory.PrimitiveRoot.Algorithm`) whose remainder passes the test, and the last row
`(r_{λ+1}, s_{λ+1}, t_{λ+1})` if none does.
Catalogue: nt-con-chinese-remainder-error-correcting-code. -/
theorem xgcdUntil_eq_xgcdTrace (a b : R) :
    EuclideanDomain.xgcdUntil stop a 1 0 b 0 1 =
      ((EuclideanDomain.xgcdTrace a b).find? fun x => decide (stop x.1)).getD
        ((EuclideanDomain.xgcdTrace a b).getLast?.getD (0, 0, 0)) :=
  xgcdUntil_eq_xgcdTraceAux a 1 0 b 0 1

end Unfold

/-- For `k = 1`, `ρ` is evaluation at one point of a constant, hence a bijection.
Catalogue: nt-con-coordinatewise-polynomial-evaluation-map-at-k-distinct-point. -/
theorem evalAtPoints_one_bijective {R : Type*} [CommRing R] (s : Fin 1 → R) :
    Bijective (evalAtPoints s) := by
  have h : evalAtPoints s = id := by
    funext r j
    rw [Subsingleton.elim j 0]
    simp only [evalAtPoints, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Matrix.vandermonde_apply, Fin.val_eq_zero, pow_zero, one_mul,
      Finset.sum_singleton, id_eq]
  rw [h]
  exact bijective_id

/-- Over `ℤ/5`, at the points `2, 3`, `ρ(1, 4) = (1 + 4·2, 1 + 4·3) = (4, 3)`.
Catalogue: nt-con-coordinatewise-polynomial-evaluation-map-at-k-distinct-point. -/
theorem evalAtPoints_zmod5 :
    evalAtPoints (![2, 3] : Fin 2 → ZMod 5) ![1, 4] = ![4, 3] := by
  funext j
  fin_cases j <;>
    simp only [evalAtPoints, Matrix.mulVec, dotProduct, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.vandermonde_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, pow_zero, mul_one, Nat.mod_succ, pow_one] <;>
    decide

/-- The `j`-th coordinate of `ρ(r)` is the value of `r_0 + r_1 X + ⋯ + r_{k-1} X^{k-1}` at `s_j`.
Catalogue: nt-con-coordinatewise-polynomial-evaluation-map-at-k-distinct-point. -/
theorem evalAtPoints_apply_eq_eval {R : Type*} [CommRing R] {k : ℕ} (s r : Fin k → R)
    (j : Fin k) : evalAtPoints s r j = (∑ i, C (r i) * X ^ (i : ℕ)).eval (s j) := by
  simp only [evalAtPoints, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, eval_finsetSum,
    eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- At distinct points of a field, `ρ` is a bijection.
Catalogue: nt-con-coordinatewise-polynomial-evaluation-map-at-k-distinct-point. -/
theorem evalAtPoints_bijective {K : Type*} [Field K] {k : ℕ} (s : Fin k → K)
    (hs : Injective s) : Bijective (evalAtPoints s) := by
  have hu : IsUnit (Matrix.vandermonde s) :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hs))
  exact ⟨Matrix.mulVec_injective_iff_isUnit.2 hu, Matrix.mulVec_surjective_iff_isUnit.2 hu⟩

local instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- With `m = 0` (only the zero polynomial has degree `< 0`) the Reed–Solomon code is zero.
Catalogue: nt-def-reed-solomon-code. -/
theorem reedSolomonCode_zero {F : Type*} [Field F] [DecidableEq F] {k : ℕ} (x : Fin k → F) :
    reedSolomonCode x 0 = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hv
  rw [mem_degreeLT, Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hg
  rw [hg, map_zero]
  exact Submodule.zero_mem _

/-- `(1, 2)` is not a Reed–Solomon codeword for `m = 1` at the points `0, 1` of `ℤ/3`: codewords
of constants have equal coordinates.
Catalogue: nt-def-reed-solomon-code. -/
theorem not_mem_reedSolomonCode_one :
    (![1, 2] : Fin 2 → ZMod 3) ∉ reedSolomonCode ![0, 1] 1 := by
  intro hv
  obtain ⟨g, hg, h⟩ := Submodule.mem_map.1 hv
  have hg' : g.degree ≤ 0 := Nat.WithBot.lt_one_iff_le_zero.1 (by exact_mod_cast mem_degreeLT.1 hg)
  rw [eq_C_of_degree_le_zero hg'] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, LinearMap.pi_apply,
    Matrix.cons_val_zero, leval_apply, eval_C, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- With no errors (`ℓ = 0`), at distinct points and for `m ≤ k`, decoding the encoding of `g`,
`deg g < m`, returns `g`: it is interpolation.
Catalogue: nt-def-reed-solomon-code. -/
theorem reedSolomonDecode_no_errors {F : Type*} [Field F] [DecidableEq F] {k m : ℕ}
    (x : Fin k → F) (hx : Injective x) (hmk : m ≤ k) (g : F[X]) (hg : g.degree < m) :
    reedSolomonDecode x m 0 (fun i => g.eval (x i)) = some g := by
  have hdeg : g.degree < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hg.trans_le (by exact_mod_cast hmk)
  have hh : Lagrange.interpolate Finset.univ x (fun i => g.eval (x i)) = g :=
    (Lagrange.eq_interpolate (s := Finset.univ) (v := x) (fun a _ b _ h => hx h) hdeg).symm
  have hstop : ¬ (Lagrange.nodal Finset.univ x).degree < ↑(m + 0) := by
    rw [Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]
    exact not_lt.2 (by exact_mod_cast (by omega : m + 0 ≤ k))
  have key : ∀ {dq : DecidableEq F[X]} {inst : DecidablePred fun r : F[X] => r.degree < ↑(m + 0)},
      @EuclideanDomain.xgcdUntil F[X] _ dq (fun r : F[X] => r.degree < ↑(m + 0)) inst
        (Lagrange.nodal Finset.univ x) 1 0 g 0 1 = (g, 0, 1) := by
    intro dq inst
    by_cases g0 : g = 0
    · subst g0
      exact xgcdUntil_zero hstop
    · rw [xgcdUntil_step (stop := fun r : F[X] => r.degree < ↑(m + 0)) hstop g0]
      exact xgcdUntil_stop (by simpa using hg)
  rw [reedSolomonDecode, hh, key]
  simp only [isUnit_one, IsUnit.dvd, ↓reduceIte, EuclideanDomain.div_one]

local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

lemma injective_pts : Injective (![0, 1, 2] : Fin 3 → ZMod 5) := by decide

lemma nodal_pts : Lagrange.nodal Finset.univ (![0, 1, 2] : Fin 3 → ZMod 5) =
    X * (X - 1) * (X - 2) := by
  rw [Lagrange.nodal, Fin.prod_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, map_zero, sub_zero, Matrix.cons_val_one, map_one,
    Matrix.cons_val, map_ofNat]

lemma interpolate_pts {h : (ZMod 5)[X]} {z : Fin 3 → ZMod 5} (hd : h.degree < 3)
    (hz : ∀ i, h.eval (![0, 1, 2] i) = z i) :
    Lagrange.interpolate Finset.univ ![0, 1, 2] z = h :=
  (Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) _ injective_pts.injOn
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hd) fun i _ => hz i).symm

/-- One error corrected: over `ℤ/5` at the points `0, 1, 2` (`k = 3 = 2ℓ + m`, `m = ℓ = 1`), the
word `(1, 1, 3)`, the encoding `(1, 1, 1)` of `1` with position `2` corrupted, interpolates to
`h = X² − X + 1`; `EEA(X(X − 1)(X − 2), h)` stops at `r_2 = 2 − X` (degree `< 2`) with
`t_2 = 2 − X`, and the decoder returns `1`.
Catalogue: nt-def-reed-solomon-code. -/
theorem reedSolomonDecode_one_error :
    reedSolomonDecode (![0, 1, 2] : Fin 3 → ZMod 5) 1 1 ![1, 1, 3] = some (C 1) := by
  have hh : Lagrange.interpolate Finset.univ ![0, 1, 2] (![1, 1, 3] : Fin 3 → ZMod 5) =
      X ^ 2 - X + 1 := by
    refine interpolate_pts (by compute_degree!) fun i => ?_
    fin_cases i <;> simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one] <;> decide
  have hdh : (X ^ 2 - X + 1 : (ZMod 5)[X]).degree = 2 := by compute_degree!
  have hmon : (X ^ 2 - X + 1 : (ZMod 5)[X]).Monic := by monicity!
  have hdr : (2 - X : (ZMod 5)[X]).degree = 1 := by compute_degree!
  have hqr := div_modByMonic_unique (f := X * (X - 1) * (X - 2)) (X - 2) (2 - X) hmon
    ⟨by ring, by rw [hdr, hdh]; decide⟩
  rw [divByMonic_eq_div _ hmon, modByMonic_eq_mod _ hmon] at hqr
  have hdf : (X * (X - 1) * (X - 2) : (ZMod 5)[X]).degree = 3 := by compute_degree!
  have hr0 : (2 - X : (ZMod 5)[X]) ≠ 0 := fun h0 => absurd (h0 ▸ hdr) (by decide)
  unfold reedSolomonDecode
  rw [hh, nodal_pts, xgcdUntil_step, xgcdUntil_step, hqr.2, hqr.1, xgcdUntil_stop]
  · simp only [mul_one, zero_sub, neg_sub]
    rw [if_pos ⟨1, by ring⟩, EuclideanDomain.div_self hr0, map_one]
  · rw [hdr]; decide
  · rw [hdh]; decide
  · rw [hqr.2]; exact hr0
  · rw [hdf]; decide
  · rw [← degree_ne_bot, hdh]; decide

/-- Two errors detected: with the same points and `m = ℓ = 1`, the word `(0, 1, 4)` (two positions
away from every codeword, the constants) interpolates to `X²`; the EEA stops at `r_2 = 2X` with
`t_2 = −(X + 2)`, which does not divide `2X`, and the decoder reports an error.
Catalogue: nt-def-reed-solomon-code. -/
theorem reedSolomonDecode_two_errors :
    reedSolomonDecode (![0, 1, 2] : Fin 3 → ZMod 5) 1 1 ![0, 1, 4] = none := by
  have hh : Lagrange.interpolate Finset.univ ![0, 1, 2] (![0, 1, 4] : Fin 3 → ZMod 5) = X ^ 2 := by
    refine interpolate_pts (by compute_degree!) fun i => ?_
    fin_cases i <;> simp only [eval_pow, eval_X] <;> decide
  have hdh : (X ^ 2 : (ZMod 5)[X]).degree = 2 := by compute_degree!
  have hmon : (X ^ 2 : (ZMod 5)[X]).Monic := monic_X_pow 2
  have hdr : (2 * X : (ZMod 5)[X]).degree = 1 := by compute_degree!
  have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.ofNat_eq_zero _ 5
  have hqr := div_modByMonic_unique (f := X * (X - 1) * (X - 2)) (X + 2) (2 * X) hmon
    ⟨by linear_combination X ^ 2 * h5, by rw [hdr, hdh]; decide⟩
  rw [divByMonic_eq_div _ hmon, modByMonic_eq_mod _ hmon] at hqr
  have hdf : (X * (X - 1) * (X - 2) : (ZMod 5)[X]).degree = 3 := by compute_degree!
  have hr0 : (2 * X : (ZMod 5)[X]) ≠ 0 := fun h0 => absurd (h0 ▸ hdr) (by decide)
  have hnd : ¬ (0 - (X + 2) * 1 : (ZMod 5)[X]) ∣ 2 * X := by
    rintro ⟨g, hg⟩
    have h3 := congrArg (Polynomial.eval (3 : ZMod 5)) hg
    simp only [eval_mul, eval_sub, eval_add, eval_zero, eval_one, eval_X, eval_ofNat] at h3
    rw [show (0 - ((3 : ZMod 5) + 2) * 1) = 0 by decide, zero_mul] at h3
    exact absurd h3 (by decide)
  unfold reedSolomonDecode
  rw [hh, nodal_pts, xgcdUntil_step, xgcdUntil_step, hqr.2, hqr.1, xgcdUntil_stop]
  · exact if_neg hnd
  · rw [hdr]; decide
  · rw [hdh]; decide
  · rw [hqr.2]; exact hr0
  · rw [hdf]; decide
  · rw [← degree_ne_bot, hdh]; decide

/-- The moduli `3, 5, 7`. -/
def n3 : Fin 3 → ℕ := ![3, 5, 7]

lemma n3_coprime : Pairwise (Nat.Coprime on n3) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- A received word, given by integer representatives. -/
def recv (v : Fin 3 → ℤ) : (i : Fin 3) → ZMod (n3 i) := fun i => (v i : ZMod (n3 i))

/-- The CRT encoding of `23` for the moduli `3, 5, 7` is `(2, 3, 2)` (Sunzi's remainders).
Catalogue: nt-con-chinese-remainder-error-correcting-code. -/
theorem crtEncode_23 : Int.crtEncode n3 23 = recv ![2, 3, 2] := by
  funext i
  fin_cases i <;> decide

/-- For `a = 1` and the word `(1, 1, 0)` the good positions are `{0, 1}`.
Catalogue: nt-def-good-and-bad-positions-in-a-corrupted-crt-encoding. -/
theorem crtGoodPositions_example : Int.crtGoodPositions n3 1 (recv ![1, 1, 0]) = {0, 1} := by
  decide

/-- For `a = 1` and the word `(1, 1, 0)` the only bad position is `2`.
Catalogue: nt-def-good-and-bad-positions-in-a-corrupted-crt-encoding. -/
theorem crtBadPositions_example : Int.crtBadPositions n3 1 (recv ![1, 1, 0]) = {2} := by
  decide

/-- Good and bad positions partition the index set.
Catalogue: nt-def-good-and-bad-positions-in-a-corrupted-crt-encoding. -/
theorem crtGood_union_bad {k : ℕ} (n : Fin k → ℕ) (a : ℤ) (b : (i : Fin k) → ZMod (n i)) :
    Int.crtGoodPositions n a b ∪ Int.crtBadPositions n a b = Finset.univ ∧
      Disjoint (Int.crtGoodPositions n a b) (Int.crtBadPositions n a b) :=
  ⟨Finset.filter_union_filter_not_eq _ _, Finset.disjoint_filter_filter_not _ _ _⟩

/-- The number of bad positions is the Hamming distance from the encoding.
Catalogue: nt-def-good-and-bad-positions-in-a-corrupted-crt-encoding. -/
theorem card_crtBadPositions {k : ℕ} (n : Fin k → ℕ) (a : ℤ) (b : (i : Fin k) → ZMod (n i)) :
    (Int.crtBadPositions n a b).card = hammingDist (Int.crtEncode n a) b := by
  simp only [Int.crtBadPositions, ne_eq, hammingDist]

/-- With no errors (the received word is the encoding itself) no position is bad and every
position is good.
Catalogue: nt-def-good-and-bad-positions-in-a-corrupted-crt-encoding. -/
theorem crtBadPositions_crtEncode {k : ℕ} (n : Fin k → ℕ) (a : ℤ) :
    Int.crtBadPositions n a (Int.crtEncode n a) = ∅ ∧
      Int.crtGoodPositions n a (Int.crtEncode n a) = Finset.univ := by
  simp only [Int.crtBadPositions, Int.crtGoodPositions, ne_eq, not_true_eq_false,
    Finset.filter_false, Finset.filter_true, and_self]

/-- The stopped EEA on `(105, 91)` with `r* = 7`: the remainders `105, 91, 14, 7`, stopping at
`r_3 = 7 ≤ 7` with `(s_3, t_3) = (−6, 7)`.
Catalogue: nt-con-chinese-remainder-error-correcting-code. -/
theorem xgcdUntil_105_91 :
    EuclideanDomain.xgcdUntil (fun r : ℤ => r ≤ 7) 105 1 0 91 0 1 = (7, -6, 7) := by
  rw [EuclideanDomain.xgcdUntil, if_neg (by norm_num), dif_neg (by norm_num),
    EuclideanDomain.xgcdUntil, if_neg (by norm_num), dif_neg (by norm_num),
    EuclideanDomain.xgcdUntil, if_neg (by norm_num), dif_neg (by norm_num),
    EuclideanDomain.xgcdUntil, if_pos (by norm_num)]
  norm_num

lemma crt_lift {v : Fin 3 → ℤ} {c : ℕ} (hv : ∀ i, recv v i = ((c : ℕ) : ZMod (n3 i))) :
    ((ZMod.prodEquivPi n3 n3_coprime).symm (recv v)).val = c % 105 := by
  have e : (ZMod.prodEquivPi n3 n3_coprime).symm (recv v) = ((c : ℕ) : ZMod (∏ i, n3 i)) := by
    rw [RingEquiv.symm_apply_eq]
    funext i
    rw [ZMod.prodEquivPi_apply, map_natCast]
    exact hv i
  rw [e, ZMod.val_natCast, show ∏ i, n3 i = 105 by
    simp only [n3, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.reduceMul, Matrix.cons_val]]

lemma prod_n3 : ∏ i, (n3 i : ℤ) = 105 := by
  simp only [n3, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Nat.cast_ofNat,
    Matrix.cons_val_one, Int.reduceMul, Matrix.cons_val]

/-- With moduli `3, 5, 7`, `M = 1`, `P = 7` (`105 > 2·1·7²`, one error), the word `(1, 1, 0)`,
the encoding `(1, 1, 1)` of `1` with position `2` corrupted, is decoded to `1`.
Catalogue: nt-con-chinese-remainder-error-correcting-code. -/
theorem crtDecode_corrects_one_error :
    Int.crtDecode n3 n3_coprime 1 7 (recv ![1, 1, 0]) = some 1 := by
  have hc := crt_lift (v := ![1, 1, 0]) (c := 91) (by intro i; fin_cases i <;> decide)
  simp only [Int.crtDecode, hc, prod_n3]
  rw [xgcdUntil_step, xgcdUntil_step, xgcdUntil_step, xgcdUntil_stop] <;> norm_num

/-- With the same parameters, the word `(0, 1, 2)` (two positions away from every codeword of
`0 ≤ a ≤ 1`) gives `t' = −2 ∤ r' = 3`, and the decoder reports an error.
Catalogue: nt-con-chinese-remainder-error-correcting-code. -/
theorem crtDecode_error :
    Int.crtDecode n3 n3_coprime 1 7 (recv ![0, 1, 2]) = none := by
  have hc := crt_lift (v := ![0, 1, 2]) (c := 51) (by intro i; fin_cases i <;> decide)
  simp only [Int.crtDecode, hc, prod_n3]
  rw [xgcdUntil_step, xgcdUntil_step, xgcdUntil_stop] <;> norm_num

/-- With no moduli (`k = 0`, `n = 1`) the only admissible bound is `M = 0`, and the decoder
returns `0`, the only message.
Catalogue: nt-con-chinese-remainder-error-correcting-code. -/
theorem crtDecode_fin_zero (n : Fin 0 → ℕ) (hn : Pairwise (Nat.Coprime on n)) (P : ℕ)
    (b : (i : Fin 0) → ZMod (n i)) : Int.crtDecode n hn 0 P b = some 0 := by
  have hv : ∀ y : ZMod (∏ i, n i), y.val = 0 := by
    rw [Fin.prod_univ_zero]
    decide
  have hc : ((ZMod.prodEquivPi n hn).symm b).val = 0 := hv _
  simp only [Int.crtDecode]
  rw [hc, Nat.cast_zero, show ∏ i : Fin 0, (n i : ℤ) = 1 from Fin.prod_univ_zero _, xgcdUntil_zero]
  all_goals norm_num

end ChineseRemainderCodeSanity
