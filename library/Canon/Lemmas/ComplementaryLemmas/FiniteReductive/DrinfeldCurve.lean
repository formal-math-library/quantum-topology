import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.HermitianCount
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.StableRadical
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# A Hermitian form for the Drinfeld curve

Let `σ` be the power map `x ↦ x ^ q` of an algebraically closed field in which `q = 0`. The points
of the Drinfeld curve `x y ^ q - y x ^ q = 1` with `c g v ^ (q ^ (2 n)) = v` for a matrix `g` over
the field with `q` elements are counted with the form `x y ^ q - y x ^ q - z ^ (q + 1)` on the
twisted space, the triples `(x, y, z)` with `c g (x, y) ^ (q ^ (2 n)) = (x, y)` and
`d z ^ (q ^ (2 n)) = z`. The sum of the conjugates of its values is a Hermitian form over the field
with `q ^ 2` elements.

## Main definitions

* `ComplementaryLemmas.DrinfeldCurve.twistedSpace`: the twisted space.
* `ComplementaryLemmas.DrinfeldCurve.pairing`: the sesquilinear form.
* `ComplementaryLemmas.DrinfeldCurve.eigenvectors`: the vectors of the radical with `z = 0`.

## Main results

* `ComplementaryLemmas.DrinfeldCurve.balance_twistedSpace`: the number of zeros of the Hermitian form.
-/

noncomputable section

open Polynomial ComplementaryLemmas.HermitianCount

namespace ComplementaryLemmas.DrinfeldCurve

variable {k : Type*} [Field k] [IsAlgClosed k]

section Twisted

variable {Q : ℕ} (hQ : 1 < Q) (hk : (Q : k) = 0)

include hQ hk

/-- The number of solutions of an equation `a y ^ (Q ^ 2) + b y ^ Q = y` with `a ≠ 0`. -/
theorem card_additive_eq {a : k} (ha : a ≠ 0) (b : k) :
    Nat.card {y : k // a * y ^ (Q ^ 2) + b * y ^ Q = y} = Q ^ 2 := by
  classical
  let P : k[X] := C a * X ^ (Q ^ 2) + (C b * X ^ Q - X)
  have hlt : (C b * X ^ Q - X : k[X]).degree < (C a * X ^ (Q ^ 2)).degree := by
    rw [degree_C_mul_X_pow _ ha]
    have h1 : Q < Q ^ 2 := by nlinarith
    refine (degree_sub_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt ?_) ?_)
    · exact_mod_cast h1
    · rw [degree_X]
      exact_mod_cast hQ.trans h1
  have hdeg : P.natDegree = Q ^ 2 := by
    rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt),
      natDegree_C_mul_X_pow _ a ha]
  have hP : P ≠ 0 := fun h ↦ by
    rw [h, natDegree_zero] at hdeg
    exact (pow_ne_zero 2 (by omega)) hdeg.symm
  have hsep : P.Separable := by
    have : P.derivative = -1 := by
      simp [P, derivative_X_pow, hk]
    rw [Polynomial.Separable, this]
    exact isCoprime_one_right.neg_right
  have h := card_rootSet_eq_natDegree (K := k) hsep (IsAlgClosed.splits _)
  rw [hdeg, ← Nat.card_eq_fintype_card] at h
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun b ↦ ?_)) h
  rw [mem_rootSet_of_ne hP]
  simp only [P, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply]
  constructor <;> intro h <;> linear_combination h

/-- The number of vectors `v` with `M v ^ Q = v` for an invertible matrix `M`. -/
theorem card_twisted {τ : k →+* k} (hτ : ∀ x, τ x = x ^ Q) {a b c d : k} (h : a * d - b * c ≠ 0) :
    Nat.card {v : k × k // a * τ v.1 + b * τ v.2 = v.1 ∧ c * τ v.1 + d * τ v.2 = v.2} = Q ^ 2 := by
  by_cases hc : c = 0
  · subst hc
    rw [mul_zero, sub_zero] at h
    have h1 := card_add_mul_pow_eq hQ hk (right_ne_zero_of_mul h) 0
    have : Finite {y : k // 0 + d * y ^ Q = y} := Nat.finite_of_card_ne_zero (by omega)
    let _ := Fintype.ofFinite {y : k // 0 + d * y ^ Q = y}
    have e : {v : k × k // a * τ v.1 + b * τ v.2 = v.1 ∧ 0 * τ v.1 + d * τ v.2 = v.2} ≃
        Σ y : {y : k // 0 + d * y ^ Q = y}, {x : k // b * τ y + a * x ^ Q = x} :=
      { toFun v := ⟨⟨v.1.2, by linear_combination v.2.2 - d * hτ v.1.2⟩, v.1.1, by
          linear_combination v.2.1 - a * hτ v.1.1⟩
        invFun p := ⟨(p.2, p.1), by linear_combination p.2.2 + a * hτ p.2,
          by linear_combination p.1.2 + d * hτ p.1⟩
        left_inv v := rfl
        right_inv p := rfl }
    have h2 : ∀ y : {y : k // 0 + d * y ^ Q = y},
        Nat.card {x : k // b * τ y + a * x ^ Q = x} = Q := fun y ↦
      card_add_mul_pow_eq hQ hk (left_ne_zero_of_mul h) _
    have : ∀ y : {y : k // 0 + d * y ^ Q = y}, Finite {x : k // b * τ y + a * x ^ Q = x} :=
      fun y ↦ Nat.finite_of_card_ne_zero (by rw [h2]; omega)
    rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun y _ ↦ h2 y, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, h1, smul_eq_mul, sq]
  · have hα : -(c * τ ((a * d - b * c) / c)) ≠ 0 :=
      neg_ne_zero.2 (mul_ne_zero hc ((map_ne_zero τ).2 (div_ne_zero h hc)))
    have hτ2 : ∀ y, y ^ Q ^ 2 = τ (τ y) := fun y ↦ by rw [hτ, hτ, ← pow_mul, sq]
    have hx : ∀ v : k × k, a * τ v.1 + b * τ v.2 = v.1 ∧ c * τ v.1 + d * τ v.2 = v.2 →
        a / c * v.2 - (a * d - b * c) / c * τ v.2 = v.1 := fun v hv ↦ by
      field_simp
      linear_combination c * hv.1 - a * hv.2
    rw [← card_additive_eq hQ hk hα (c * τ (a / c) + d)]
    refine Nat.card_congr
      { toFun v := ⟨v.1.2, ?_⟩
        invFun y := ⟨(a / c * y - (a * d - b * c) / c * τ y, y), ?_⟩
        left_inv v := Subtype.ext (Prod.ext (hx v.1 v.2) rfl)
        right_inv y := rfl }
    · have h1 := congrArg τ (hx v.1 v.2)
      rw [map_sub, map_mul, map_mul] at h1
      rw [hτ2, ← hτ]
      linear_combination v.2.2 + c * h1
    · have h1 := y.2
      rw [hτ2, ← hτ] at h1
      have h2 : c * τ (a / c * y - (a * d - b * c) / c * τ y) + d * τ y = y := by
        rw [map_sub, map_mul, map_mul]
        linear_combination h1
      refine ⟨?_, h2⟩
      generalize τ (a / c * y - (a * d - b * c) / c * τ y) = z at h2 ⊢
      field_simp
      linear_combination a * h2

end Twisted

section Sum

variable {σ : k →+* k} {N : ℕ}

variable (σ N) in
/-- The sum of the first `N` conjugates of `x` under `σ`. -/
def conjSum (x : k) : k := ∑ i ∈ Finset.range N, σ^[i] x

omit [IsAlgClosed k]

theorem conjSum_add (x y : k) : conjSum σ N (x + y) = conjSum σ N x + conjSum σ N y := by
  simp only [conjSum, iterate_map_add, Finset.sum_add_distrib]

theorem conjSum_mul {t : k} (ht : σ t = t) (x : k) : conjSum σ N (t * x) = t * conjSum σ N x := by
  simp only [conjSum, iterate_map_mul, Function.iterate_fixed ht, Finset.mul_sum]

variable {x : k} (hx : σ^[N] x = x)

include hx

theorem conjSum_map : conjSum σ N (σ x) = conjSum σ N x := by
  have h := Finset.sum_range_succ' (fun i ↦ σ^[i] x) N
  rw [Finset.sum_range_succ, hx] at h
  simpa only [conjSum, Function.iterate_succ_apply, Function.iterate_zero_apply,
    add_left_inj] using h.symm

theorem map_conjSum : σ (conjSum σ N x) = conjSum σ N x := by
  rw [conjSum, map_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ Function.Commute.self_iterate σ i x).trans (conjSum_map hx)

omit hx

variable {q : ℕ}

theorem iterate_eq_pow (hσ : ∀ x, σ x = x ^ q) (i : ℕ) (x : k) : σ^[i] x = x ^ q ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_one, Function.iterate_zero_apply]
  | succ i ih => rw [Function.iterate_succ_apply', ih, hσ, pow_succ, pow_mul]

variable [IsAlgClosed k]

/-- The number of solutions of `c x ^ (q ^ N) = x` for `c ≠ 0`. -/
theorem card_mul_iterate_eq (hσ : ∀ x, σ x = x ^ q) (hq : 1 < q) (hk : (q : k) = 0) (hN : N ≠ 0)
    {c : k} (hc : c ≠ 0) : Nat.card {x : k // c * σ^[N] x = x} = q ^ N := by
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_))
    (card_add_mul_pow_eq (one_lt_pow₀ hq hN) (by rw [Nat.cast_pow, hk, zero_pow hN]) hc 0)
  rw [iterate_eq_pow hσ, zero_add]

/-- The sum of the conjugates is not zero on the whole finite field. -/
theorem exists_conjSum_ne_zero (hσ : ∀ x, σ x = x ^ q) (hq : 1 < q) (hk : (q : k) = 0)
    (hN : N ≠ 0) : ∃ e, σ^[N] e = e ∧ conjSum σ N e ≠ 0 := by
  classical
  by_contra! h
  let P : k[X] := ∑ i ∈ Finset.range N, X ^ q ^ i
  have hP : P ≠ 0 := fun h0 ↦ by
    have h1 := congrArg derivative h0
    rw [derivative_sum, Finset.sum_eq_single 0, derivative_zero, pow_zero, pow_one,
      derivative_X] at h1
    · exact one_ne_zero h1
    · intro i _ hi
      rw [derivative_X_pow, Nat.cast_pow, hk, zero_pow hi, map_zero, zero_mul]
    · exact fun h0 ↦ (h0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hN))).elim
  have hdeg : P.natDegree ≤ q ^ (N - 1) := natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
    rw [natDegree_X_pow]
    have := Finset.mem_range.1 hi
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hcard := card_mul_iterate_eq hσ hq hk hN one_ne_zero
  have hsub : {x : k | 1 * σ^[N] x = x} ⊆ (P.roots.toFinset : Set k) := fun x hx ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_finsetSum]
    have h1 := h x (by rwa [Set.mem_ofPred_eq, one_mul] at hx)
    simpa only [eval_pow, eval_X, conjSum, iterate_eq_pow hσ] using h1
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := (h1.trans (Multiset.toFinset_card_le _)).trans ((card_roots' P).trans hdeg)
  have h3 : q ^ N ≤ q ^ (N - 1) := hcard ▸ h2
  have h4 := Nat.pow_lt_pow_right hq (show N - 1 < N by omega)
  omega

end Sum

section Space

variable {k : Type*} [Field k] (σ : k →+* k)

/-- The elements that `σ` fixes. -/
abbrev fixed : Subfield k := σ.eqLocusField (RingHom.id k)

/-- The elements that the square of `σ` fixes. -/
abbrev fixedTwo : Subfield k := (σ.comp σ).eqLocusField (RingHom.id k)

variable {σ} in
theorem iterate_fixedTwo (s : fixedTwo σ) (n : ℕ) : σ^[2 * n] s = s := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed s.2 n

/-- The triples `(x, y, z)` with `c g (x, y) ^ (q ^ (2 n)) = (x, y)` and `d z ^ (q ^ (2 n)) = z`,
where `σ` raises to the power `q`. -/
def twistedSpace (g : Matrix.SpecialLinearGroup (Fin 2) k) (n : ℕ) (c d : k) :
    Submodule (fixedTwo σ) (k × k × k) where
  carrier := {v | c * (g.1 0 0 * σ^[2 * n] v.1 + g.1 0 1 * σ^[2 * n] v.2.1) = v.1 ∧
    c * (g.1 1 0 * σ^[2 * n] v.1 + g.1 1 1 * σ^[2 * n] v.2.1) = v.2.1 ∧ d * σ^[2 * n] v.2.2 = v.2.2}
  add_mem' {v w} hv hw := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Prod.fst_add, Prod.snd_add, Prod.fst_add, iterate_map_add, iterate_map_add]
      linear_combination hv.1 + hw.1
    · rw [Prod.fst_add, Prod.snd_add, Prod.fst_add, iterate_map_add, iterate_map_add]
      linear_combination hv.2.1 + hw.2.1
    · rw [Prod.snd_add, Prod.snd_add, iterate_map_add]
      linear_combination hv.2.2 + hw.2.2
  zero_mem' := by simp
  smul_mem' s v hv := by
    have h : ∀ x : k, σ^[2 * n] (s • x) = s * σ^[2 * n] x := fun x ↦ by
      rw [Subfield.smul_def, smul_eq_mul, iterate_map_mul, iterate_fixedTwo]
    refine ⟨?_, ?_, ?_⟩
    · show c * (g.1 0 0 * σ^[2 * n] (s • v.1) + g.1 0 1 * σ^[2 * n] (s • v.2.1)) = s * v.1
      rw [h, h]
      linear_combination s * hv.1
    · show c * (g.1 1 0 * σ^[2 * n] (s • v.1) + g.1 1 1 * σ^[2 * n] (s • v.2.1)) = s * v.2.1
      rw [h, h]
      linear_combination s * hv.2.1
    · show d * σ^[2 * n] (s • v.2.2) = s * v.2.2
      rw [h]
      linear_combination s * hv.2.2

variable {σ} {q : ℕ} {g : Matrix.SpecialLinearGroup (Fin 2) k} {n : ℕ} {c d : k} [IsAlgClosed k]

/-- The number of elements of the twisted space. -/
theorem card_twistedSpace (hσ : ∀ x, σ x = x ^ q) (hq : 1 < q) (hk : (q : k) = 0) (hn : n ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) : Nat.card (twistedSpace σ g n c d) = q ^ (6 * n) := by
  have hn2 : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
  have e : twistedSpace σ g n c d ≃
      {v : k × k // c * g.1 0 0 * (σ ^ (2 * n)) v.1 + c * g.1 0 1 * (σ ^ (2 * n)) v.2 = v.1 ∧
        c * g.1 1 0 * (σ ^ (2 * n)) v.1 + c * g.1 1 1 * (σ ^ (2 * n)) v.2 = v.2} ×
      {z : k // d * σ^[2 * n] z = z} :=
    { toFun v := (⟨(v.1.1, v.1.2.1), by
          simp only [RingHom.coe_pow, mul_assoc, ← mul_add]
          exact ⟨v.2.1, v.2.2.1⟩⟩, ⟨v.1.2.2, v.2.2.2⟩)
      invFun p := ⟨(p.1.1.1, p.1.1.2, p.2.1), by
          have h := p.1.2
          simp only [RingHom.coe_pow, mul_assoc, ← mul_add] at h
          exact ⟨h.1, h.2, p.2.2⟩⟩
      left_inv v := rfl
      right_inv p := rfl }
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  rw [Nat.card_congr e, Nat.card_prod, card_twisted (one_lt_pow₀ hq hn2)
    (by rw [Nat.cast_pow, hk, zero_pow hn2]) (fun x ↦ iterate_eq_pow hσ _ x),
    card_mul_iterate_eq hσ hq hk hn2 hd, ← pow_mul, ← pow_add]
  · congr 1
    ring
  · have h : c * g.1 0 0 * (c * g.1 1 1) - c * g.1 0 1 * (c * g.1 1 0) = c ^ 2 := by
      linear_combination c ^ 2 * hdet
    rw [h]
    exact pow_ne_zero 2 hc

end Space

section Form

variable {k : Type*} [Field k] (σ : k →+* k)

/-- The pairing with `v, v ↦ x y ^ q - y x ^ q - z ^ (q + 1)` for `v = (x, y, z)`. -/
def pairing (v w : k × k × k) : k := v.1 * σ w.2.1 - v.2.1 * σ w.1 - v.2.2 * σ w.2.2

variable {σ}

theorem pairing_add_left (v v' w : k × k × k) :
    pairing σ (v + v') w = pairing σ v w + pairing σ v' w := by
  simp only [pairing, Prod.fst_add, Prod.snd_add]
  ring

theorem pairing_add_right (v w w' : k × k × k) :
    pairing σ v (w + w') = pairing σ v w + pairing σ v w' := by
  simp only [pairing, Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem pairing_smul_left (s : k) (v w : k × k × k) :
    pairing σ (s • v) w = s * pairing σ v w := by
  simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem pairing_smul_right (s : k) (v w : k × k × k) :
    pairing σ v (s • w) = σ s * pairing σ v w := by
  simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]
  ring

variable {g : Matrix.SpecialLinearGroup (Fin 2) k} (hg : ∀ i j, σ (g.1 i j) = g.1 i j) {n : ℕ}
  {c d : k} (hc : c * σ c = 1) (hd : d * σ d = 1)

include hg hc hd

/-- The values of the pairing on the twisted space lie in the field with `q ^ (2 n)` elements. -/
theorem iterate_pairing {v w : k × k × k} (hv : v ∈ twistedSpace σ g n c d)
    (hw : w ∈ twistedSpace σ g n c d) : σ^[2 * n] (pairing σ v w) = pairing σ v w := by
  have hcomm : ∀ x, σ (σ^[2 * n] x) = σ^[2 * n] (σ x) := Function.Commute.self_iterate σ (2 * n)
  have h1 := congrArg σ hw.1
  have h2 := congrArg σ hw.2.1
  have h3 := congrArg σ hw.2.2
  simp only [map_mul, map_add, hg, hcomm] at h1 h2 h3
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  have e : σ^[2 * n] (pairing σ v w) = σ^[2 * n] v.1 * σ^[2 * n] (σ w.2.1) -
      σ^[2 * n] v.2.1 * σ^[2 * n] (σ w.1) - σ^[2 * n] v.2.2 * σ^[2 * n] (σ w.2.2) := by
    simp only [pairing, iterate_map_sub, iterate_map_mul]
  obtain ⟨hv1, hv2, hv3⟩ := hv
  rw [e, pairing]
  generalize σ^[2 * n] v.1 = a₁ at *
  generalize σ^[2 * n] v.2.1 = a₂ at *
  generalize σ^[2 * n] v.2.2 = a₃ at *
  generalize σ^[2 * n] (σ w.1) = b₁ at *
  generalize σ^[2 * n] (σ w.2.1) = b₂ at *
  generalize σ^[2 * n] (σ w.2.2) = b₃ at *
  rw [← h1, ← h2, ← h3, ← hv1, ← hv2, ← hv3]
  linear_combination -(a₁ * b₂ - a₂ * b₁) * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * hc -
    (a₁ * b₂ - a₂ * b₁) * hdet + a₃ * b₃ * hd

end Form

section Nondegenerate

variable {k : Type*} [Field k] [IsAlgClosed k] {σ : k →+* k} {q : ℕ} (hσ : ∀ x, σ x = x ^ q)
  (hq : 1 < q) (hk : (q : k) = 0)

include hσ hq in
theorem exists_map_eq (x : k) : ∃ y, σ y = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (by omega : 0 < q)
  exact ⟨y, (hσ y).trans hy⟩

include hσ hq hk in
/-- The number of solutions of `c x ^ (q ^ N) = x`. -/
theorem card_mul_iterate_le {N : ℕ} (hN : N ≠ 0) (c : k) :
    Finite {x : k // c * σ^[N] x = x} ∧ Nat.card {x : k // c * σ^[N] x = x} ≤ q ^ N := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h : Subsingleton {x : k // 0 * σ^[N] x = x} := ⟨fun x y ↦ Subtype.ext (by
      rw [← x.2, ← y.2, zero_mul, zero_mul])⟩
    exact ⟨inferInstance,
      (Finite.card_le_one_iff_subsingleton.2 h).trans (Nat.one_le_pow _ _ (by omega))⟩
  · have h := card_mul_iterate_eq hσ hq hk hN hc
    exact ⟨Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ (by omega)), h.le⟩

variable {g : Matrix.SpecialLinearGroup (Fin 2) k} {n : ℕ} (hn : n ≠ 0) {c d : k}

include hσ hq hk hn in
/-- The vectors of the twisted plane do not lie on a line. -/
theorem exists_twisted_ne (hc : c ≠ 0) {a b : k} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ v : k × k, (v.1, v.2, 0) ∈ twistedSpace σ g n c d ∧ a * v.1 ≠ b * v.2 := by
  by_contra! h
  have hn2 : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
  have h' : ∀ v ∈ twistedSpace σ g n c 1, a * v.1 = b * v.2.1 := fun v hv ↦
    h (v.1, v.2.1) ⟨hv.1, hv.2.1, by rw [iterate_map_zero, mul_zero]⟩
  -- a coordinate that determines the vectors of the plane
  obtain ⟨m, φ, hφ, hinj⟩ : ∃ (m : k) (φ : k × k × k → k),
      (∀ v ∈ twistedSpace σ g n c 1, m * σ^[2 * n] (φ v) = φ v) ∧
        ∀ v ∈ twistedSpace σ g n c 1, ∀ w ∈ twistedSpace σ g n c 1, φ v = φ w →
          v.1 = w.1 ∧ v.2.1 = w.2.1 := by
    rcases eq_or_ne b 0 with rfl | hb
    · have h0 : ∀ v ∈ twistedSpace σ g n c 1, v.1 = 0 := fun v hv ↦ by
        have h1 := h' v hv
        rw [zero_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left (hab.resolve_right (not_not.2 rfl))
      refine ⟨c * g.1 1 1, fun v ↦ v.2.1, fun v hv ↦ ?_, fun v hv w hw hvw ↦
        ⟨(h0 v hv).trans (h0 w hw).symm, hvw⟩⟩
      have h1 := hv.2.1
      rw [h0 v hv, iterate_map_zero, mul_zero, zero_add, ← mul_assoc] at h1
      exact h1
    · have h0 : ∀ v ∈ twistedSpace σ g n c 1, v.2.1 = a / b * v.1 := fun v hv ↦ by
        rw [div_mul_eq_mul_div, h' v hv, mul_div_cancel_left₀ _ hb]
      refine ⟨c * (g.1 0 0 + g.1 0 1 * σ^[2 * n] (a / b)), fun v ↦ v.1, fun v hv ↦ ?_,
        fun v hv w hw hvw ↦ ⟨hvw, ?_⟩⟩
      · have h1 := hv.1
        rw [h0 v hv, iterate_map_mul] at h1
        linear_combination h1
      · rw [h0 v hv, h0 w hw]
        exact congrArg _ hvw
  have hV := card_twistedSpace (g := g) hσ hq hk hn hc one_ne_zero
  obtain ⟨hf1, hle1⟩ := card_mul_iterate_le hσ hq hk hn2 m
  obtain ⟨hf2, hle2⟩ := card_mul_iterate_le hσ hq hk hn2 1
  have hle := Nat.card_le_card_of_injective (fun v : twistedSpace σ g n c 1 ↦
    ((⟨φ v, hφ v v.2⟩, ⟨v.1.2.2, v.2.2.2⟩) :
      {x : k // m * σ^[2 * n] x = x} × {x : k // 1 * σ^[2 * n] x = x})) fun v w hvw ↦ by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw
    obtain ⟨h3, h4⟩ := hinj v v.2 w w.2 (congrArg Subtype.val h1)
    exact Subtype.ext (Prod.ext h3 (Prod.ext h4 (congrArg Subtype.val h2)))
  rw [hV, Nat.card_prod] at hle
  have h1 := hle.trans (Nat.mul_le_mul hle1 hle2)
  rw [← pow_add] at h1
  have h2 := (Nat.pow_le_pow_iff_right hq).1 h1
  omega

omit [IsAlgClosed k] in
/-- The twisted space is stable under the scalars of the field with `q ^ (2 n)` elements. -/
theorem smul_mem_twistedSpace {x : k} (hx : σ^[2 * n] x = x) {v : k × k × k}
    (hv : v ∈ twistedSpace σ g n c d) : x • v ∈ twistedSpace σ g n c d := by
  refine ⟨?_, ?_, ?_⟩
  · show c * (g.1 0 0 * σ^[2 * n] (x * v.1) + g.1 0 1 * σ^[2 * n] (x * v.2.1)) = x * v.1
    rw [iterate_map_mul, iterate_map_mul, hx]
    linear_combination x * hv.1
  · show c * (g.1 1 0 * σ^[2 * n] (x * v.1) + g.1 1 1 * σ^[2 * n] (x * v.2.1)) = x * v.2.1
    rw [iterate_map_mul, iterate_map_mul, hx]
    linear_combination x * hv.2.1
  · show d * σ^[2 * n] (x * v.2.2) = x * v.2.2
    rw [iterate_map_mul, hx]
    linear_combination x * hv.2.2

variable (hg : ∀ i j, σ (g.1 i j) = g.1 i j) (hc : c * σ c = 1) (hd : d * σ d = 1)

include hσ hq hk hn hg hc hd in
/-- The pairing of the twisted space is not degenerate. -/
theorem eq_zero_of_forall_pairing {u : k × k × k} (hu : u ∈ twistedSpace σ g n c d)
    (h : ∀ w ∈ twistedSpace σ g n c d, conjSum σ (2 * n) (pairing σ u w) = 0) : u = 0 := by
  have hn2 : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
  have h0 : ∀ w ∈ twistedSpace σ g n c d, pairing σ u w = 0 := fun w hw ↦ by
    by_contra hne
    obtain ⟨e, he, heT⟩ := exists_conjSum_ne_zero hσ hq hk hn2
    obtain ⟨x, hx⟩ := exists_map_eq hσ hq (e / pairing σ u w)
    have hxE : σ^[2 * n] x = x := σ.injective (by
      rw [Function.Commute.self_iterate σ (2 * n) x, hx]
      refine (eq_div_iff hne).2 ?_
      calc σ^[2 * n] (e / pairing σ u w) * pairing σ u w
          = σ^[2 * n] (e / pairing σ u w) * σ^[2 * n] (pairing σ u w) := by
            rw [iterate_pairing hg hc hd hu hw]
        _ = e := by rw [← iterate_map_mul, div_mul_cancel₀ _ hne, he])
    have h1 := h _ (smul_mem_twistedSpace hxE hw)
    rw [pairing_smul_right, hx, div_mul_cancel₀ _ hne] at h1
    exact heT h1
  have h3 : u.2.2 = 0 := by
    have h1 := h0 (0, 0, u.2.2) ⟨by simp, by simp, hu.2.2⟩
    simp only [pairing, map_zero, mul_zero, sub_zero, zero_sub, neg_eq_zero, mul_eq_zero,
      map_eq_zero, or_self] at h1
    exact h1
  by_contra hne
  obtain ⟨a, ha⟩ := exists_map_eq hσ hq u.2.1
  obtain ⟨b, hb⟩ := exists_map_eq hσ hq u.1
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hab
    rw [hab.1, map_zero] at ha
    rw [hab.2, map_zero] at hb
    exact hne (Prod.ext hb.symm (Prod.ext ha.symm h3))
  obtain ⟨v, hv, hne'⟩ := exists_twisted_ne (g := g) (d := d) hσ hq hk hn
    (left_ne_zero_of_mul_eq_one hc) hab
  have h1 := h0 _ hv
  refine hne' (σ.injective ?_)
  rw [map_mul, map_mul, ha, hb]
  simp only [pairing, map_zero, mul_zero, sub_zero] at h1
  linear_combination -h1

omit [IsAlgClosed k] in
/-- An element of norm one is fixed by the square of `σ`. -/
theorem map_map_eq_of_mul_map (hc : c * σ c = 1) : σ (σ c) = c := by
  have h := congrArg σ hc
  rw [map_mul, map_one] at h
  exact (left_inv_eq_right_inv hc h).symm

omit [IsAlgClosed k] in
include hg hc hd in
/-- The twisted space is stable under the square of `σ`, with a sign in the last coordinate. -/
theorem map_map_mem_twistedSpace {v : k × k × k} (hv : v ∈ twistedSpace σ g n c d) :
    (σ (σ v.1), σ (σ v.2.1), -σ (σ v.2.2)) ∈ twistedSpace σ g n c d := by
  have hcomm : ∀ x, σ^[2 * n] (σ (σ x)) = σ (σ (σ^[2 * n] x)) := fun x ↦ by
    rw [Function.Commute.self_iterate σ (2 * n), Function.Commute.self_iterate σ (2 * n)]
  have h := fun {x y : k} (h : x = y) ↦ congrArg σ (congrArg σ h)
  have h1 := h hv.1
  have h2 := h hv.2.1
  have h3 := h hv.2.2
  simp only [map_mul, map_add, hg, map_map_eq_of_mul_map hc, map_map_eq_of_mul_map hd,
    ← hcomm] at h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  show d * σ^[2 * n] (-σ (σ v.2.2)) = -σ (σ v.2.2)
  rw [iterate_map_neg, mul_neg, h3]

include hσ hq hk hn hg hc hd in
/-- The radical of the bilinear form on the twisted space. -/
theorem forall_conjSum_pairing_add_eq_zero_iff {v : k × k × k} (hv : v ∈ twistedSpace σ g n c d) :
    (∀ w ∈ twistedSpace σ g n c d, conjSum σ (2 * n) (pairing σ v w + pairing σ w v) = 0) ↔
      σ (σ v.1) = v.1 ∧ σ (σ v.2.1) = v.2.1 ∧ σ (σ v.2.2) = -v.2.2 := by
  have key : ∀ w ∈ twistedSpace σ g n c d, conjSum σ (2 * n) (pairing σ v w + pairing σ w v) =
      conjSum σ (2 * n) (pairing σ (v - (σ (σ v.1), σ (σ v.2.1), -σ (σ v.2.2))) w) := fun w hw ↦ by
    rw [conjSum_add, ← conjSum_map (iterate_pairing hg hc hd hw hv), ← conjSum_add]
    congr 1
    simp only [pairing, map_sub, map_mul, Prod.fst_sub, Prod.snd_sub]
    ring
  constructor
  · intro h
    have h1 := eq_zero_of_forall_pairing hσ hq hk hn hg hc hd
      (sub_mem hv (map_map_mem_twistedSpace hg hc hd hv)) fun w hw ↦ (key w hw).symm.trans (h w hw)
    rw [sub_eq_zero] at h1
    exact ⟨(congrArg Prod.fst h1).symm, (congrArg (fun v ↦ v.2.1) h1).symm,
      neg_eq_iff_eq_neg.1 (congrArg (fun v ↦ v.2.2) h1).symm⟩
  · rintro ⟨h1, h2, h3⟩ w hw
    have h0 : v - (σ (σ v.1), σ (σ v.2.1), -σ (σ v.2.2)) = 0 := by
      rw [h1, h2, h3, neg_neg]
      exact sub_self v
    rw [key w hw, h0]
    simp [pairing, conjSum]

end Nondegenerate

section Radical

variable {k : Type*} [Field k] (σ : k →+* k) (g : Matrix.SpecialLinearGroup (Fin 2) k) (c : k)

/-- The vectors `v` over the field with `q ^ 2` elements with `c g v = v`. -/
def eigenvectors : Submodule (fixedTwo σ) (fixedTwo σ × fixedTwo σ) where
  carrier := {v | c * (g.1 0 0 * v.1 + g.1 0 1 * v.2) = v.1 ∧
    c * (g.1 1 0 * v.1 + g.1 1 1 * v.2) = v.2}
  add_mem' {v w} hv hw := by
    constructor
    · rw [Prod.fst_add, Prod.snd_add, Subfield.coe_add, Subfield.coe_add]
      linear_combination hv.1 + hw.1
    · rw [Prod.fst_add, Prod.snd_add, Subfield.coe_add, Subfield.coe_add]
      linear_combination hv.2 + hw.2
  zero_mem' := by simp
  smul_mem' s v hv := by
    constructor
    · rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, Subfield.coe_mul,
        Subfield.coe_mul]
      linear_combination s * hv.1
    · rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, Subfield.coe_mul,
        Subfield.coe_mul]
      linear_combination s * hv.2

variable {σ g c} [IsAlgClosed k] {q : ℕ} (hσ : ∀ x, σ x = x ^ q) (hq : 1 < q) (hk : (q : k) = 0)

include hσ hq hk

theorem card_fixedTwo : Nat.card (fixedTwo σ) = q ^ 2 := by
  rw [← card_mul_iterate_eq hσ hq hk two_ne_zero one_ne_zero]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [one_mul]; rfl)

theorem card_eigenvectors : Nat.card (eigenvectors σ g c) =
    q ^ (2 * Module.finrank (fixedTwo σ) (eigenvectors σ g c)) := by
  have h := card_fixedTwo hσ hq hk
  have : Finite (fixedTwo σ) :=
    Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ (by omega))
  rw [Module.natCard_eq_pow_finrank (K := fixedTwo σ), h, pow_mul]

omit [IsAlgClosed k] hσ hq hk in
theorem iterate_eq_neg_one_pow_mul {z : k} (hz : σ (σ z) = -z) (n : ℕ) :
    σ^[2 * n] z = (-1) ^ n * z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, Function.iterate_add_apply]
    show σ^[2 * n] (σ (σ z)) = _
    rw [hz, iterate_map_neg, ih]
    ring

variable {n : ℕ} {d : k}

open scoped Classical in
theorem card_radical : Nat.card {v : twistedSpace σ g n c d //
    σ (σ v.1.1) = v.1.1 ∧ σ (σ v.1.2.1) = v.1.2.1 ∧ σ (σ v.1.2.2) = -v.1.2.2} =
      q ^ (2 * (Module.finrank (fixedTwo σ) (eigenvectors σ g c) +
        if d = (-1) ^ n then 1 else 0)) := by
  have hfix : ∀ {x : k}, σ (σ x) = x → σ^[2 * n] x = x := fun {x} hx ↦ iterate_fixedTwo ⟨x, hx⟩ n
  let e : {v : twistedSpace σ g n c d //
      σ (σ v.1.1) = v.1.1 ∧ σ (σ v.1.2.1) = v.1.2.1 ∧ σ (σ v.1.2.2) = -v.1.2.2} ≃
        eigenvectors σ g c × {z : k // σ (σ z) = -z ∧ d * (-1) ^ n * z = z} :=
    { toFun v := (⟨(⟨v.1.1.1, v.2.1⟩, ⟨v.1.1.2.1, v.2.2.1⟩), by
          have h1 := v.1.2.1
          have h2 := v.1.2.2.1
          rw [hfix v.2.1, hfix v.2.2.1] at h1 h2
          exact ⟨h1, h2⟩⟩, ⟨v.1.1.2.2, v.2.2.2, by
          have h3 := v.1.2.2.2
          rwa [iterate_eq_neg_one_pow_mul v.2.2.2, ← mul_assoc] at h3⟩)
      invFun p := ⟨⟨(p.1.1.1, p.1.1.2, p.2.1), by
          refine ⟨?_, ?_, ?_⟩
          · rw [hfix p.1.1.1.2, hfix p.1.1.2.2]
            exact p.1.2.1
          · rw [hfix p.1.1.1.2, hfix p.1.1.2.2]
            exact p.1.2.2
          · rw [iterate_eq_neg_one_pow_mul p.2.2.1, ← mul_assoc]
            exact p.2.2.2⟩, p.1.1.1.2, p.1.1.2.2, p.2.2.1⟩
      left_inv v := rfl
      right_inv p := rfl }
  have h1 : ((-1 : k) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [Nat.card_congr e, Nat.card_prod, card_eigenvectors hσ hq hk, mul_add, pow_add]
  congr 1
  split_ifs with h
  · rw [← card_mul_iterate_eq hσ hq hk two_ne_zero (neg_ne_zero.2 one_ne_zero)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
    rw [h, h1, one_mul, neg_one_mul, neg_eq_iff_eq_neg]
    exact and_iff_left rfl
  · rw [mul_zero, pow_zero, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y ↦ ?_⟩, ⟨⟨0, by simp⟩⟩⟩
    have h2 : ∀ z : {z : k // σ (σ z) = -z ∧ d * (-1) ^ n * z = z}, z.1 = 0 := fun z ↦ by
      by_contra hz
      have h3 := mul_right_cancel₀ hz (z.2.2.trans (one_mul z.1).symm)
      exact h (by linear_combination (-1) ^ n * h3 - d * h1)
    exact Subtype.ext ((h2 x).trans (h2 y).symm)

variable (hn : n ≠ 0) (hg : ∀ i j, σ (g.1 i j) = g.1 i j) (hc : c * σ c = 1) (hd : d * σ d = 1)

include hn hg hc hd

open scoped Classical in
theorem balance_sq_twistedSpace :
    balance (fun v : twistedSpace σ g n c d ↦ conjSum σ (2 * n) (pairing σ v.1 v.1)) ^ 2 =
      q ^ (2 * (3 * n + (Module.finrank (fixedTwo σ) (eigenvectors σ g c) +
        if d = (-1) ^ n then 1 else 0))) := by
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have hd0 : d ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have hV := card_twistedSpace (g := g) hσ hq hk hn hc0 hd0
  have : Finite (twistedSpace σ g n c d) :=
    Nat.finite_of_card_ne_zero (by rw [hV]; exact pow_ne_zero _ (by omega))
  let _ := Fintype.ofFinite (twistedSpace σ g n c d)
  have hfix : ∀ v w : twistedSpace σ g n c d, σ (conjSum σ (2 * n) (pairing σ v.1 w.1)) =
      conjSum σ (2 * n) (pairing σ v.1 w.1) := fun v w ↦
    map_conjSum (iterate_pairing hg hc hd v.2 w.2)
  rw [balance_sq (S := fixed σ) (B := fun v w ↦ conjSum σ (2 * n) (pairing σ v.1 w.1 +
    pairing σ w.1 v.1)), hV]
  · have h := card_radical (g := g) (c := c) (d := d) (n := n) hσ hq hk
    have e : Nat.card {v : twistedSpace σ g n c d // ∀ w : twistedSpace σ g n c d,
        conjSum σ (2 * n) (pairing σ v.1 w.1 + pairing σ w.1 v.1) = 0} =
        Nat.card {v : twistedSpace σ g n c d //
          σ (σ v.1.1) = v.1.1 ∧ σ (σ v.1.2.1) = v.1.2.1 ∧ σ (σ v.1.2.2) = -v.1.2.2} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ by
        rw [← forall_conjSum_pairing_add_eq_zero_iff hσ hq hk hn hg hc hd v.2]
        exact Subtype.forall)
    rw [e, h]
    push_cast
    rw [← pow_add]
    congr 1
    ring
  · exact fun v ↦ hfix v v
  · intro t ht ht0
    have ht' : σ t = t := ht
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.succ_pos q)
    have hs' : s * σ s = t := by rw [hσ, ← hs, pow_succ, mul_comm]
    have hs0 : s ≠ 0 := left_ne_zero_of_mul (hs'.trans_ne ht0)
    have hss : σ (σ s) = s := by
      have h := congrArg σ hs'
      rw [map_mul, ht', ← hs', mul_comm s] at h
      exact mul_left_cancel₀ ((map_ne_zero σ).2 hs0) h
    let u : (fixedTwo σ)ˣ := Units.mk0 ⟨s, hss⟩ fun h ↦ hs0 (congrArg Subtype.val h)
    refine (Nat.card_congr ((MulAction.toPerm u).subtypeEquiv fun v ↦ ?_)).symm
    have h : conjSum σ (2 * n) (pairing σ (s • v.1) (s • v.1)) =
        t * conjSum σ (2 * n) (pairing σ v.1 v.1) := by
      rw [pairing_smul_left, pairing_smul_right, ← mul_assoc, hs', conjSum_mul ht']
    show _ ↔ conjSum σ (2 * n) (pairing σ (s • v.1) (s • v.1)) = t
    rw [h, mul_eq_left₀ ht0]
  · intro v w
    show conjSum σ (2 * n) (pairing σ (v.1 + w.1) (v.1 + w.1)) = _
    rw [pairing_add_left, pairing_add_right, pairing_add_right]
    simp only [conjSum_add]
    ring
  · intro v w w'
    show conjSum σ (2 * n) (pairing σ v.1 (w.1 + w'.1) + pairing σ (w.1 + w'.1) v.1) = _
    rw [pairing_add_left, pairing_add_right]
    simp only [conjSum_add]
    ring
  · intro v w hvw
    generalize ht : conjSum σ (2 * n) (pairing σ v.1 w.1 + pairing σ w.1 v.1) = t at hvw
    have ht' : σ t⁻¹ = t⁻¹ := by
      rw [map_inv₀, ← ht, conjSum_add, map_add, hfix, hfix]
    refine ⟨(⟨t⁻¹, by show σ (σ t⁻¹) = t⁻¹; rw [ht', ht']⟩ : fixedTwo σ) • w, ?_⟩
    show conjSum σ (2 * n) (pairing σ v.1 (t⁻¹ • w.1) + pairing σ (t⁻¹ • w.1) v.1) = 1
    rw [pairing_smul_left, pairing_smul_right, ht', ← mul_add, conjSum_mul ht', ht,
      inv_mul_cancel₀ hvw]
  · intro v hv
    obtain ⟨a, ha, haT⟩ := exists_conjSum_ne_zero hσ hq hk two_ne_zero
    have ha' : σ (σ a) = a := ha
    have h2 : conjSum σ 2 a = a + σ a := by simp [conjSum, Finset.sum_range_succ]
    rw [h2] at haT
    have h := hv ((⟨a, ha'⟩ : fixedTwo σ) • v)
    have h3 : conjSum σ (2 * n) (pairing σ v.1 (a • v.1) + pairing σ (a • v.1) v.1) = 0 := h
    rw [pairing_smul_left, pairing_smul_right, ← add_mul, add_comm,
      conjSum_mul (by rw [map_add, ha', add_comm])] at h3
    exact (mul_eq_zero.1 h3).resolve_left haT

open scoped Classical in
/-- The number of zeros of the Hermitian form on the twisted space. -/
theorem balance_twistedSpace :
    balance (fun v : twistedSpace σ g n c d ↦ conjSum σ (2 * n) (pairing σ v.1 v.1)) =
      (-q) ^ (3 * n + (Module.finrank (fixedTwo σ) (eigenvectors σ g c) +
        if d = (-1) ^ n then 1 else 0)) := by
  have hV := card_twistedSpace (g := g) hσ hq hk hn (left_ne_zero_of_mul_eq_one hc)
    (left_ne_zero_of_mul_eq_one hd)
  have : Finite (twistedSpace σ g n c d) :=
    Nat.finite_of_card_ne_zero (by rw [hV]; exact pow_ne_zero _ (by omega))
  refine eq_neg_pow_of_sq_eq hq (balance_sq_twistedSpace hσ hq hk hn hg hc hd) ?_
  have : NeZero ((q + 1 : ℕ) : k) :=
    ⟨by rw [Nat.cast_add, hk, zero_add, Nat.cast_one]; exact one_ne_zero⟩
  have hs : ∀ s : rootsOfUnity (q + 1) k, (s.1 : k) * σ s.1 = 1 := fun s ↦ by
    have h := congrArg Units.val ((mem_rootsOfUnity _ _).1 s.2)
    rw [Units.val_pow_eq_pow_val, pow_succ, Units.val_one] at h
    rw [hσ, mul_comm, h]
  let _ : MulAction (rootsOfUnity (q + 1) k) (twistedSpace σ g n c d) :=
    { smul s v := ⟨(s.1 : k) • v.1, smul_mem_twistedSpace (iterate_fixedTwo
        ⟨(s.1 : k), map_map_eq_of_mul_map (hs s)⟩ n) v.2⟩
      one_smul v := Subtype.ext (one_smul k v.1)
      mul_smul s s' v := Subtype.ext (mul_smul (s.1 : k) (s'.1 : k) v.1) }
  have h := card_dvd_balance_sub_one (G := rootsOfUnity (q + 1) k)
    (H := fun v : twistedSpace σ g n c d ↦ conjSum σ (2 * n) (pairing σ v.1 v.1)) (z := 0)
    (fun s v ↦ ?_) ?_ (fun s ↦ Subtype.ext (smul_zero (s.1 : k))) fun s v hsv hv ↦ ?_
  · rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity] at h
    exact_mod_cast h
  · show conjSum σ (2 * n) (pairing σ ((s.1 : k) • v.1) ((s.1 : k) • v.1)) = _
    rw [pairing_smul_left, pairing_smul_right, ← mul_assoc, hs, one_mul]
  · simp [pairing, conjSum]
  · have h1 : (s.1 : k) • v.1 = v.1 := congrArg Subtype.val hsv
    have h2 : ((s.1 : k) - 1) • v.1 = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    exact Subtype.ext (Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right fun h ↦
      hv (Subtype.ext h))))

end Radical

end ComplementaryLemmas.DrinfeldCurve
