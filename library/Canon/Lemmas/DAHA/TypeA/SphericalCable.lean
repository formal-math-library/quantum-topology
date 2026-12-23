/-
The symmetrising idempotent and the maps of cables through the spherical algebra.
-/
import Canon.DAHA.TypeA.IteratedJones
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Torus
import Canon.Lemmas.DAHA.TypeA.SigmaWord

/-!
# The maps of cables through the spherical double affine Hecke algebra

The finite Hecke algebra has one idempotent `S` with `T_i S = S T_i = t^(1/2) S`, as soon as the
numbers `1 + t + ⋯ + t^(k-1)` for `k ≤ N` are not zero.  The symmetric polynomials are mapped to the
spherical algebra `S H S` by `f ↦ S f(X) S`.  The image under `γ_{m,n}`, applied to `1`, is
`ĝ(f(X)) 1` for every word `ĝ` of the pair.

## Main definitions

* `DAHA.TypeA.IsSymmetrizer S`: `S` is the symmetrising idempotent.

## Main results

* `DAHA.TypeA.existsUnique_isSymmetrizer`: it exists and is unique.
* `DAHA.TypeA.IsSymmetrizer.iteratedJonesValue_eq`: the value `J^N` through the spherical algebra.
-/

noncomputable section

namespace DAHA.TypeA

open Finset

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-! ### The symmetriser of elements that satisfy the Hecke relations -/

section Hecke

variable {A : Type*} [Ring A] [_root_.Algebra K A]

/-- The product `T_(k-j+1) ⋯ T_k` of `j` letters. -/
def cosetWord (T : ℕ → A) (k : ℕ) : ℕ → A
  | 0 => 1
  | j + 1 => T (k - j) * cosetWord T k j

/-- The sum of the elements `v^(l(w)) T_w` of the Hecke algebra of `T_0, …, T_(k-1)`. -/
def heckeSum (v : Kˣ) (T : ℕ → A) : ℕ → A
  | 0 => 1
  | k + 1 => (∑ j ∈ range (k + 2), (v : K) ^ j • cosetWord T k j) * heckeSum v T k

/-- The product of the numbers `1 + v² + ⋯ + v^(2m)` for `m ≤ k`. -/
def poincareValue (v : Kˣ) (k : ℕ) : K :=
  ∏ m ∈ range k, ∑ j ∈ range (m + 2), ((v : K) ^ 2) ^ j

/-- On an element that every letter multiplies by `v` from the right the sum is a number. -/
theorem mul_heckeSum {T : ℕ → A} {S : A} (hS : ∀ i < n, S * T i = (v : K) • S) :
    ∀ k ≤ n, S * heckeSum v T k = poincareValue v k • S := by
  have hw : ∀ k < n, ∀ j ≤ k + 1, S * cosetWord T k j = (v : K) ^ j • S := by
    intro k hk j
    induction j with
    | zero => simp [cosetWord]
    | succ j ih =>
      intro hj
      rw [cosetWord, ← mul_assoc, hS _ (by omega), smul_mul_assoc, ih (by omega), smul_smul,
        pow_succ']
  intro k
  induction k with
  | zero => simp [heckeSum, poincareValue]
  | succ k ih =>
    intro hk
    have h : S * ∑ j ∈ range (k + 2), (v : K) ^ j • cosetWord T k j =
        (∑ j ∈ range (k + 2), ((v : K) ^ 2) ^ j) • S := by
      rw [mul_sum, sum_smul]
      refine sum_congr rfl fun j hj => ?_
      rw [mul_smul_comm, hw k (by omega) j (Nat.lt_succ_iff.1 (mem_range.1 hj)), smul_smul,
        ← pow_add, ← pow_mul, two_mul]
    rw [heckeSum, ← mul_assoc, h, smul_mul_assoc, ih (by omega), smul_smul, poincareValue,
      poincareValue, prod_range_succ, mul_comm]

/-- The elements satisfy the relations of the Hecke algebra. -/
structure HeckeRelations (n : ℕ) (v : Kˣ) (T : ℕ → A) : Prop where
  /-- The quadratic relation. -/
  sq : ∀ i < n, T i * T i = 1 + ((v : K) - ↑v⁻¹) • T i
  /-- The braid relation. -/
  braid : ∀ i, i + 1 < n → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1)
  /-- Letters that are not neighbours commute. -/
  far : ∀ i j, i + 1 < j → j < n → Commute (T i) (T j)

/-- The relations in the opposite algebra. -/
theorem HeckeRelations.op {T : ℕ → A} (h : HeckeRelations n v T) :
    HeckeRelations n v fun i => MulOpposite.op (T i) where
  sq i hi := by rw [← MulOpposite.op_mul, h.sq i hi]; rfl
  braid i hi := by
    simp only [← MulOpposite.op_mul, ← mul_assoc]
    rw [h.braid i hi]
  far i j hi hj := (h.far i j hi hj).op

/-- Every letter multiplies the sum by `v` from the left. -/
theorem HeckeRelations.mul_heckeSum_left {T : ℕ → A} (h : HeckeRelations n v T) :
    ∀ k ≤ n, ∀ i < k, T i * heckeSum v T k = (v : K) • heckeSum v T k := by
  intro k
  induction k with
  | zero => exact fun _ i hi => absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    intro hk i hi
    have ih' := ih (by omega)
    -- letters far below the word
    have hlow : ∀ j, i + j < k → T i * cosetWord T k j = cosetWord T k j * T i := by
      intro j
      induction j with
      | zero => simp [cosetWord]
      | succ j hj =>
        intro hij
        rw [cosetWord, ← mul_assoc, (h.far i (k - j) (by omega) (by omega)).eq, mul_assoc,
          hj (by omega), mul_assoc]
    -- letters inside the word
    have hhigh : ∀ j ≤ k + 1, k + 1 < i + j →
        T i * cosetWord T k j = cosetWord T k j * T (i - 1) := by
      intro j
      induction j with
      | zero => omega
      | succ j hj =>
        intro hjk hij
        rcases eq_or_lt_of_le (show k + 1 ≤ i + j by omega) with he | hlt
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          have h1 : k - j' = i := by omega
          have h2 : k - (j' + 1) = i - 1 := by omega
          have h3 := h.braid (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at h3
          have h4 : ∀ m, i - 1 + m < k →
              T (i - 1) * cosetWord T k m = cosetWord T k m * T (i - 1) := by
            intro m
            induction m with
            | zero => simp [cosetWord]
            | succ m hm =>
              intro him
              rw [cosetWord, ← mul_assoc, (h.far (i - 1) (k - m) (by omega) (by omega)).eq,
                mul_assoc, hm (by omega), mul_assoc]
          rw [cosetWord, cosetWord, h1, h2]
          calc T i * (T (i - 1) * (T i * cosetWord T k j'))
              = T i * T (i - 1) * T i * cosetWord T k j' := by simp only [mul_assoc]
            _ = T (i - 1) * T i * T (i - 1) * cosetWord T k j' := by rw [h3]
            _ = T (i - 1) * (T i * (T (i - 1) * cosetWord T k j')) := by simp only [mul_assoc]
            _ = T (i - 1) * (T i * cosetWord T k j') * T (i - 1) := by
              rw [h4 j' (by omega)]; simp only [mul_assoc]
        · rw [cosetWord, ← mul_assoc, ← (h.far (k - j) i (by omega) (by omega)).eq, mul_assoc,
            hj (by omega) hlt, mul_assoc]
    set H := heckeSum v T k
    -- the terms of the sum
    have hterm : ∀ j ∈ range (k + 2), j ≠ k - i → j ≠ k - i + 1 →
        T i * ((v : K) ^ j • cosetWord T k j * H) =
          (v : K) • ((v : K) ^ j • cosetWord T k j * H) := by
      intro j hj h1 h2
      have hj' : j ≤ k + 1 := by simpa [Nat.lt_succ_iff] using hj
      rw [smul_mul_assoc, mul_smul_comm, smul_comm (v : K), ← mul_assoc]
      congr 1
      by_cases hij : i + j < k
      · rw [hlow j hij, mul_assoc, ih' i (by omega), mul_smul_comm]
      · rw [hhigh j hj' (by omega), mul_assoc, ih' (i - 1) (by omega), mul_smul_comm]
    have hsplit : ∀ f : ℕ → A, ∑ j ∈ range (k + 2), f j =
        f (k - i) + f (k - i + 1) +
          ∑ j ∈ (range (k + 2)).erase (k - i) |>.erase (k - i + 1), f j := by
      intro f
      rw [← add_sum_erase (range (k + 2)) f (a := k - i) (by simp; omega),
        ← add_sum_erase ((range (k + 2)).erase (k - i)) f (a := k - i + 1) (by simp), add_assoc]
    have hc : cosetWord T k (k - i + 1) = T i * cosetWord T k (k - i) := by
      rw [cosetWord, show k - (k - i) = i by omega]
    have hpair : T i * ((v : K) ^ (k - i) • cosetWord T k (k - i) * H +
          (v : K) ^ (k - i + 1) • cosetWord T k (k - i + 1) * H) =
        (v : K) • ((v : K) ^ (k - i) • cosetWord T k (k - i) * H +
          (v : K) ^ (k - i + 1) • cosetWord T k (k - i + 1) * H) := by
      rw [hc]
      set c := cosetWord T k (k - i)
      have h5 : T i * (T i * c * H) = c * H + ((v : K) - ↑v⁻¹) • (T i * c * H) := by
        rw [← mul_assoc, ← mul_assoc, h.sq i (by omega), add_mul, add_mul, one_mul, smul_mul_assoc,
          smul_mul_assoc]
      have hv : (v : K) * (↑v⁻¹ : K) = 1 := v.mul_inv
      simp only [smul_mul_assoc, mul_add, mul_smul_comm, h5, smul_add, smul_smul, ← mul_assoc]
      have e1 : (v : K) ^ (k - i + 1) * ((v : K) - ↑v⁻¹) =
          (v : K) * (v : K) ^ (k - i + 1) - (v : K) ^ (k - i) := by
        rw [mul_sub, pow_succ, mul_assoc _ (v : K) (↑v⁻¹ : K), hv]; ring
      rw [e1, sub_smul, ← pow_succ', ← pow_succ']
      abel
    rw [heckeSum, sum_mul, mul_sum, smul_sum, hsplit, hsplit fun j => (v : K) • _]
    rw [← mul_add, ← smul_add, hpair]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_erase] at hj
    exact hterm j hj.2.2 hj.2.1 hj.1

end Hecke

/-! ### The symmetrising idempotent -/

/-- The `T_i` of the double affine Hecke algebra satisfy the relations. -/
theorem heckeRelations : HeckeRelations n v
    fun i => ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) where
  sq i hi := by
    have h := mk_rel (n := n) (q := q) (e := e) (v := v) (.quadratic i hi)
    simp only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero] at h
    have h' := (hecke_inv h).1
    rw [mul_sub, sub_eq_iff_eq_add, ← Algebra.commutes, ← Algebra.smul_def] at h'
    simpa only [val_tUnit] using h'
  braid i hi := by
    simpa only [Units.val_mul] using
      congrArg Units.val (rels (n := n) (q := q) (e := e) (v := v) |>.braid i hi)
  far i j hi hj :=
    congrArg Units.val (rels (n := n) (q := q) (e := e) (v := v) |>.far i j hi hj).eq

/-- The finite Hecke algebra inside the double affine one: the algebra of the `T_i`. -/
def finiteHecke (n : ℕ) (q e v : Kˣ) : Subalgebra K (ScaledAlgebra n q e v) :=
  _root_.Algebra.adjoin K (Set.range fun i : ℕ =>
    ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v))

/-- The symmetrising idempotent of the finite Hecke algebra: it is not zero, lies in the algebra of
the `T_i`, is idempotent and has `T_i S = S T_i = t^(1/2) S`. -/
structure IsSymmetrizer (S : ScaledAlgebra n q e v) : Prop where
  /-- It lies in the algebra of the `T_i`. -/
  mem : S ∈ finiteHecke n q e v
  /-- It is not zero. -/
  ne_zero : S ≠ 0
  /-- It is idempotent. -/
  mul_self : S * S = S
  /-- The `T_i` multiply it by `t^(1/2)` from the left. -/
  tUnit_mul : ∀ i < n, ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * S =
    (v : K) • S
  /-- The `T_i` multiply it by `t^(1/2)` from the right. -/
  mul_tUnit : ∀ i < n, S * ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
    (v : K) • S

/-- An element of the finite Hecke algebra is a number on all elements that the `T_i` multiply by
`t^(1/2)` and on all symmetric polynomials. -/
theorem exists_value_of_mem_finiteHecke {a : ScaledAlgebra n q e v} (ha : a ∈ finiteHecke n q e v) :
    ∃ c : K, (∀ S : ScaledAlgebra n q e v,
      (∀ i < n, ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * S = (v : K) • S) →
        a * S = c • S) ∧
      (∀ S : ScaledAlgebra n q e v,
        (∀ i < n, S * ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
          (v : K) • S) → S * a = c • S) ∧
      ∀ f : Laurent K n, (∀ i, simpleSwap i f = f) → scaledRep n q e v a f = c • f := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    by_cases hi : i < n
    · refine ⟨v, fun S hS => hS i hi, fun S hS => hS i hi, fun f hf => ?_⟩
      rw [polynomialRep_tUnit_apply, heckeUnit_apply v hi, ← mul_one f,
        demazureLusztig_mul v _ (hf _), demazureLusztig_apply_one, mul_smul_comm]
    · have h1 : (tUnit i : (ScaledAlgebra n q e v)ˣ) = 1 := by rw [tUnit, dif_neg hi]
      exact ⟨1, by simp [h1], by simp [h1], by simp [h1]⟩
  | algebraMap r =>
    exact ⟨r, by simp [Algebra.smul_def], fun S _ => by rw [← Algebra.commutes, Algebra.smul_def],
      fun f _ => by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, h1, h2, h3⟩ := ha
    obtain ⟨d, k1, k2, k3⟩ := hb
    exact ⟨c + d, fun S hS => by rw [add_mul, h1 S hS, k1 S hS, add_smul],
      fun S hS => by rw [mul_add, h2 S hS, k2 S hS, add_smul],
      fun f hf => by rw [map_add, LinearMap.add_apply, h3 f hf, k3 f hf, add_smul]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, h1, h2, h3⟩ := ha
    obtain ⟨d, k1, k2, k3⟩ := hb
    exact ⟨c * d,
      fun S hS => by rw [mul_assoc, k1 S hS, mul_smul_comm, h1 S hS, smul_smul, mul_comm d],
      fun S hS => by rw [← mul_assoc, h2 S hS, smul_mul_assoc, k2 S hS, smul_smul],
      fun f hf => by
        rw [map_mul, Module.End.mul_apply, k3 f hf, map_smul, h3 f hf, smul_smul, mul_comm d]⟩

namespace IsSymmetrizer

variable {S S' : ScaledAlgebra n q e v}

/-- The idempotent is `1` on the elements that the `T_i` multiply by `t^(1/2)` and on the symmetric
polynomials. -/
theorem apply_eq (hS : IsSymmetrizer S) :
    (∀ H : ScaledAlgebra n q e v,
      (∀ i < n, ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * H = (v : K) • H) →
        S * H = H) ∧
      (∀ H : ScaledAlgebra n q e v,
        (∀ i < n, H * ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
          (v : K) • H) → H * S = H) ∧
      ∀ f : Laurent K n, (∀ i, simpleSwap i f = f) → scaledRep n q e v S f = f := by
  obtain ⟨c, h1, h2, h3⟩ := exists_value_of_mem_finiteHecke hS.mem
  have hc : c = 1 := by
    have h := h1 S hS.tUnit_mul
    rw [hS.mul_self] at h
    exact (smul_left_injective K hS.ne_zero (by simpa using h)).symm
  subst hc
  simp only [one_smul] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- There is at most one symmetrising idempotent. -/
theorem eq (hS : IsSymmetrizer S) (hS' : IsSymmetrizer S') : S = S' :=
  (hS'.apply_eq.2.1 S hS.mul_tUnit).symm.trans (hS.apply_eq.1 S' hS'.tUnit_mul)

end IsSymmetrizer

/-- The sum lies in the finite Hecke algebra and multiplies `1` by its number. -/
theorem heckeSum_mem (k : ℕ) (hk : k ≤ n) :
    heckeSum v (fun i => ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) k ∈
        finiteHecke n q e v ∧
      scaledRep n q e v (heckeSum v
        (fun i => ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) k) 1 =
          poincareValue v k • (1 : Laurent K n) := by
  set T : ℕ → ScaledAlgebra n q e v := fun i => (tUnit i : (ScaledAlgebra n q e v)ˣ)
  have hT : ∀ i, T i ∈ finiteHecke n q e v := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hw : ∀ k < n, ∀ j ≤ k + 1, cosetWord T k j ∈ finiteHecke n q e v ∧
      scaledRep n q e v (cosetWord T k j) 1 = (v : K) ^ j • (1 : Laurent K n) := by
    intro k hk j
    induction j with
    | zero => exact fun _ => ⟨one_mem _, by simp [cosetWord]⟩
    | succ j ih =>
      intro hj
      refine ⟨mul_mem (hT _) (ih (by omega)).1, ?_⟩
      rw [cosetWord, map_mul, Module.End.mul_apply, (ih (by omega)).2, map_smul,
        polynomialRep_tUnit_apply, heckeUnit_apply v (by omega), demazureLusztig_apply_one,
        smul_smul, pow_succ]
  induction k with
  | zero => exact ⟨one_mem _, by simp [heckeSum, poincareValue]⟩
  | succ k ih =>
    have hj : ∀ j ∈ range (k + 2), j ≤ k + 1 := fun j hj => Nat.lt_succ_iff.1 (mem_range.1 hj)
    refine ⟨mul_mem (sum_mem fun j h => Subalgebra.smul_mem _ (hw k hk j (hj j h)).1 _)
      (ih (by omega)).1, ?_⟩
    rw [heckeSum, map_mul, Module.End.mul_apply, (ih (by omega)).2, map_smul, map_sum,
      LinearMap.sum_apply, poincareValue, poincareValue, prod_range_succ, mul_smul, sum_smul]
    congr 1
    refine sum_congr rfl fun j h => ?_
    rw [map_smul, LinearMap.smul_apply, (hw k hk j (hj j h)).2, smul_smul, ← pow_add, ← pow_mul,
      two_mul]

/-- If the numbers `1 + t + ⋯ + t^(k-1)` for `k ≤ N` are not zero, there is exactly one
symmetrising idempotent. -/
theorem existsUnique_isSymmetrizer
    (hv : ∀ k ≤ n + 1, k ≠ 0 → ∑ j ∈ range k, ((v : K) ^ 2) ^ j ≠ 0) :
    ∃! S : ScaledAlgebra n q e v, IsSymmetrizer S := by
  set T : ℕ → ScaledAlgebra n q e v := fun i => (tUnit i : (ScaledAlgebra n q e v)ˣ)
  have hT : HeckeRelations n v T := heckeRelations
  have hP : poincareValue v n ≠ 0 :=
    prod_ne_zero_iff.2 fun m hm => hv _ (by have := mem_range.1 hm; omega) (by omega)
  set L := heckeSum v T n
  have hL : ∀ i < n, T i * L = (v : K) • L := hT.mul_heckeSum_left n le_rfl
  obtain ⟨R, hR⟩ : ∃ R, MulOpposite.op R = heckeSum v (fun i => MulOpposite.op (T i)) n :=
    ⟨_, MulOpposite.op_unop _⟩
  have hRT : ∀ i < n, R * T i = (v : K) • R := fun i hi => by
    have h := hT.op.mul_heckeSum_left n le_rfl i hi
    rw [← hR] at h
    exact MulOpposite.op_injective h
  have h1 : R * L = poincareValue v n • R := mul_heckeSum hRT n le_rfl
  have h2 : R * L = poincareValue v n • L := by
    have h := mul_heckeSum (n := n) (v := v) (T := fun i => MulOpposite.op (T i))
      (S := MulOpposite.op L) (fun i hi => MulOpposite.unop_injective (hL i hi)) n le_rfl
    rw [← hR] at h
    exact MulOpposite.op_injective h
  have hRL : R = L := smul_right_injective _ hP (h1.symm.trans h2)
  rw [hRL] at h1 hRT
  obtain ⟨hmem, hone⟩ := heckeSum_mem (q := q) (e := e) (v := v) n le_rfl
  have hS : IsSymmetrizer ((poincareValue v n)⁻¹ • L) :=
    { mem := Subalgebra.smul_mem _ hmem _
      ne_zero := fun h => by
        have h0 := (smul_eq_zero_iff_right (inv_ne_zero hP)).1 h
        change scaledRep n q e v L 1 = _ at hone
        rw [h0, map_zero, LinearMap.zero_apply] at hone
        exact smul_ne_zero hP one_ne_zero hone.symm
      mul_self := by
        rw [smul_mul_smul_comm, h1, smul_smul, mul_assoc, inv_mul_cancel₀ hP, mul_one]
      tUnit_mul := fun i hi => by
        change T i * _ = _
        rw [mul_smul_comm, hL i hi, smul_comm]
      mul_tUnit := fun i hi => by
        change _ * T i = _
        rw [smul_mul_assoc, hRT i hi, smul_comm] }
  exact ⟨_, hS, fun S hS' => hS'.eq hS⟩

/-! ### The spherical algebra and the maps of cables -/

namespace IsSymmetrizer

variable {r : Kˣ} {S : Algebra n (r ^ 2) v} {f g : Laurent K n}

/-- The idempotent commutes with what commutes with the `T_i`. -/
theorem commute (hS : IsSymmetrizer S) {H : Algebra n (r ^ 2) v}
    (hH : ∀ i, Commute ((tUnit i : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) H) :
    Commute S H :=
  (Algebra.adjoin_le (S := Subalgebra.centralizer K {H}) (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact (hH i).eq.symm) hS.mem _ rfl).symm

/-- A word in `τ₊`, `τ₋` fixes the idempotent. -/
theorem tauWord_eq (hS : IsSymmetrizer S) (w : FreeGroup (Fin 2)) : tauWord n r v w S = S := by
  rw [tauWord_eq_scalarTauWord]
  exact Algebra.adjoin_le (S := AlgHom.equalizer
    (scalarTauWord n (r ^ 2) 1 v r w).toAlgHom (AlgHom.id K _)) (by
      rintro _ ⟨i, rfl⟩
      exact scalarTauWord_tUnit w i) hS.mem

/-- The map `f ↦ S f(X) S` on symmetric polynomials takes values in the spherical algebra and is
multiplicative. -/
theorem sphere (hS : IsSymmetrizer S) (hf : f ∈ symmetricLaurent K n)
    (hg : g ∈ symmetricLaurent K n) :
    S * ofLaurent f * S ∈ sphericalAlgebra n r v ∧
      S * ofLaurent (f * g) * S = S * ofLaurent f * S * (S * ofLaurent g * S) := by
  have hcf := hS.commute (commute_tUnit_ofLaurent (mem_symmetricLaurent.1 hf))
  have hcg := hS.commute (commute_tUnit_ofLaurent (mem_symmetricLaurent.1 hg))
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, hS.tUnit_mul i i.2, smul_mul_assoc, smul_mul_assoc]
  · rw [mul_assoc, hS.mul_tUnit i i.2, mul_smul_comm]
  · calc S * ofLaurent (f * g) * S = S * ofLaurent f * (ofLaurent g * S) := by
          rw [map_mul]; simp only [mul_assoc]
      _ = S * ofLaurent f * (S * ofLaurent g) := by rw [hcg.eq]
      _ = S * ofLaurent f * (S * S * (S * ofLaurent g)) := by
          rw [hS.mul_self, ← mul_assoc S S, hS.mul_self]
      _ = S * ofLaurent f * S * (S * ofLaurent g * S) := by
          rw [mul_assoc S (ofLaurent g), ← hcg.eq]; simp only [mul_assoc]

/-- The element `S (∑ X_i^k) S` is the image of `S (∑ Y_i^k) S` under the word of the matrix that
carries `(0, 1)` to `(1, 0)`. -/
theorem tauWord_sigma_powerSum (hS : IsSymmetrizer S) (k : ℕ) :
    tauWord n r v sigmaWord (S * (∑ j : Fin (n + 1),
        ((y j : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) ^ k) * S) =
      S * (∑ j : Fin (n + 1), ((x j : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) ^ k) * S := by
  set p : Laurent K n := ∑ j, mon (eps j) ^ k
  have hp : ∀ i, simpleSwap i p = p := fun i => by
    simp only [p, map_sum, map_pow, simpleSwap_mon, swapExponent_eps]
    exact Equiv.sum_comp (Equiv.swap i.castSucc i.succ) fun j => (mon (eps j) : Laurent K n) ^ k
  have hx : (ofLaurent p : Algebra n (r ^ 2) v) =
      ∑ j : Fin (n + 1), ((x j : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) ^ k := by
    simp only [p, map_sum, map_pow, ofLaurent_mon_eps]
  have hy : (yLaurent p : Algebra n (r ^ 2) v) =
      ∑ j : Fin (n + 1), ((y j : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) ^ k := by
    simp only [p, map_sum, map_pow, yLaurent_mon_eps]
  have hr : r * r * 1 = r ^ 2 := by rw [mul_one, sq]
  have h := scalarTauWord_sigma_sq_ofLaurent (v := v) hr (simpleSwap_invertVars hp)
  rw [map_mul, AlgEquiv.mul_apply, scalarTauWord_sigma_ofLaurent hr, invertVars_invertVars] at h
  rw [map_mul, map_mul, hS.tauWord_eq, ← hy, ← hx, tauWord_eq_scalarTauWord, h]

/-- The map `Γ_{m,n}` through the spherical algebra: `γ(S f(X) S) 1 = ĝ(f(X)) 1`, a symmetric
polynomial. -/
theorem tauWord_sphere_apply_one (hS : IsSymmetrizer S) (hf : f ∈ symmetricLaurent K n)
    (w : FreeGroup (Fin 2)) :
    polynomialRep n (r ^ 2) v (tauWord n r v w (S * ofLaurent f * S)) 1 = cableMap n r v w f ∧
      cableMap n r v w f ∈ symmetricLaurent K n := by
  have hs : cableMap n r v w f ∈ symmetricLaurent K n := mem_symmetricLaurent.2 fun i => by
    rw [cableMap, tauWord_eq_scalarTauWord]
    exact simpleSwap_polynomialRep (scalarTauWord_commute
      (fun i _ => (commute_tUnit_ofLaurent (mem_symmetricLaurent.1 hf) i).symm) w)
      (fun j => map_one _) i
  refine ⟨?_, hs⟩
  have h1 : polynomialRep n (r ^ 2) v S 1 = 1 := hS.apply_eq.2.2 1 fun i => map_one _
  rw [map_mul (tauWord n r v w), map_mul (tauWord n r v w), hS.tauWord_eq, map_mul, map_mul,
    Module.End.mul_apply, Module.End.mul_apply, h1]
  exact hS.apply_eq.2.2 _ (mem_symmetricLaurent.1 hs)

/-- The value `J^N` with the maps `Γ_{m,n}(f) = γ_{m,n}(S f(X) S) 1` through the spherical
algebra. -/
theorem iteratedJonesValue_eq (hS : IsSymmetrizer S) {μ : YoungDiagram} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) {ms : List (ℤ × ℤ)} {gs : List (FreeGroup (Fin 2))}
    (hgs : List.Forall₂ IsCableWord ms gs) :
    iteratedJonesValue n r v hP hgs = evalPow v (gs.foldr (fun w f =>
      polynomialRep n (r ^ 2) v (tauWord n r v w (S * ofLaurent f * S)) 1) P) := by
  have h : ∀ l : List (FreeGroup (Fin 2)),
      l.foldr (cableMap n r v) P = l.foldr (fun w f =>
        polynomialRep n (r ^ 2) v (tauWord n r v w (S * ofLaurent f * S)) 1) P ∧
      l.foldr (cableMap n r v) P ∈ symmetricLaurent K n := by
    intro l
    induction l with
    | nil => exact ⟨rfl, mem_symmetricLaurent.2 hP.symmetric⟩
    | cons w l ih =>
      have h := hS.tauWord_sphere_apply_one ih.2 w
      exact ⟨by rw [List.foldr_cons, List.foldr_cons, ← ih.1, h.1], h.2⟩
  rw [iteratedJonesValue, (h gs).1]

end IsSymmetrizer

end DAHA.TypeA

end
