/-
Jordan matrices over an algebra and over the matrices of a representation of it.
-/
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Jordan matrices and change of the base algebra

A ring homomorphism from `D` to the `d × d` matrices over a field turns `m × m` matrices over `D`
into `d m × d m` matrices over the field.  It carries the unipotent Jordan matrix with blocks of
sizes `b₁, …, bᵣ` to the one in which every `bᵢ` occurs `d` times, and the sizes of the blocks are
determined by the matrix up to conjugation.

## Main statements

* `ComplementaryLemmas.TraceFormula.comp_map_jordanMatrix`: the blocks are repeated.
* `ComplementaryLemmas.TraceFormula.exists_conj_iff`: the sizes of the blocks are determined.
* `ComplementaryLemmas.TraceFormula.exists_conj_comp_map_iff`: both in terms of partitions.
-/

open scoped Matrix

namespace ComplementaryLemmas.TraceFormula

variable {R S K ι κ η : Type*}

/-- The unipotent Jordan matrix with blocks of sizes `b i`: the entries on and next above the
diagonal of each block are `1`. -/
def jordanMatrix (R : Type*) [Semiring R] [DecidableEq ι] (b : ι → ℕ) :
    Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) R :=
  Matrix.of fun x y => if x.1 = y.1 ∧ ((x.2 : ℕ) = y.2 ∨ (x.2 : ℕ) + 1 = y.2) then 1 else 0

/-- The blocks of the sizes `b i`, each repeated for every `k`, as the pairs of a place in the
blocks and a `k`. -/
def repeatEquiv (κ : Type*) (b : ι → ℕ) :
    (Σ i, Fin (b i)) × κ ≃ Σ p : ι × κ, Fin (b p.1) where
  toFun x := ⟨(x.1.1, x.2), x.1.2⟩
  invFun x := (⟨x.1.1, x.2⟩, x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Each block is repeated.**  A ring homomorphism to matrices carries the Jordan matrix with
blocks of sizes `b i` to the Jordan matrix with the same blocks, each as often as the matrices have
rows, up to a permutation of the basis. -/
theorem comp_map_jordanMatrix [Semiring R] [Semiring S] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (φ : S →+* Matrix κ κ R) (b : ι → ℕ) :
    Matrix.comp _ _ _ _ R ((jordanMatrix S b).map φ) =
      (jordanMatrix R fun p : ι × κ => b p.1).submatrix (repeatEquiv κ b) (repeatEquiv κ b) := by
  ext ⟨x, k⟩ ⟨y, l⟩
  change φ (if x.1 = y.1 ∧ ((x.2 : ℕ) = y.2 ∨ (x.2 : ℕ) + 1 = y.2) then 1 else 0) k l =
    if (x.1, k) = (y.1, l) ∧ ((x.2 : ℕ) = y.2 ∨ (x.2 : ℕ) + 1 = y.2) then 1 else 0
  by_cases h : x.1 = y.1 ∧ ((x.2 : ℕ) = y.2 ∨ (x.2 : ℕ) + 1 = y.2)
  · simp [h, Matrix.one_apply]
  · rw [if_neg h, if_neg fun h' => h ⟨(Prod.ext_iff.1 h'.1).1, h'.2⟩, map_zero, Matrix.zero_apply]

/-- The sizes of the repeated blocks: each size occurs as often as there are indices `k`. -/
theorem map_val_repeat [Fintype ι] [Fintype κ] (b : ι → ℕ) :
    (Finset.univ : Finset (ι × κ)).val.map (fun p => b p.1) =
      Fintype.card κ • (Finset.univ : Finset ι).val.map b := by
  classical
  refine Multiset.ext.2 fun s => ?_
  rw [Multiset.count_nsmul, Multiset.count_map, Multiset.count_map, ← Finset.filter_val,
    ← Finset.filter_val, Finset.card_val, Finset.card_val, ← Finset.univ_product_univ,
    mul_comm]
  have : (Finset.univ ×ˢ Finset.univ : Finset (ι × κ)).filter (fun p => s = b p.1) =
      (Finset.univ.filter fun i => s = b i) ×ˢ Finset.univ := by
    ext
    simp
  rw [this, Finset.card_product, Finset.card_univ]

/-- Two places in the blocks are equal if the blocks and the numbers are. -/
theorem place_eq_iff {b : ι → ℕ} {x y : Σ i, Fin (b i)} :
    x = y ↔ x.1 = y.1 ∧ (x.2 : ℕ) = y.2 := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, c⟩ := y
  constructor
  · rintro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    exact congrArg _ (Fin.ext h)

section Field

variable [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The `k`-th power of a Jordan matrix less the identity: ones on the `k`-th upper diagonal. -/
theorem jordanMatrix_sub_one_pow (b : ι → ℕ) (k : ℕ) :
    (jordanMatrix K b - 1) ^ k =
      Matrix.of fun x y => if x.1 = y.1 ∧ (x.2 : ℕ) + k = y.2 then 1 else 0 := by
  induction k with
  | zero =>
    ext x y
    simp [Matrix.one_apply, place_eq_iff]
  | succ k ih =>
    have h1 : ∀ z y, (jordanMatrix K b - 1) z y =
        if z.1 = y.1 ∧ (z.2 : ℕ) + 1 = y.2 then 1 else 0 := fun z y => by
      simp only [jordanMatrix, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, place_eq_iff]
      by_cases h : z.1 = y.1 <;> by_cases h' : (z.2 : ℕ) = y.2 <;> simp [h, h']
    rw [pow_succ, ih]
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply, h1, ite_mul, one_mul, zero_mul, ← ite_and]
    by_cases h : x.1 = y.1 ∧ (x.2 : ℕ) + (k + 1) = y.2
    · have hb : b x.1 = b y.1 := congrArg b h.1
      have hy := y.2.2
      rw [if_pos h, Finset.sum_eq_single ⟨x.1, x.2 + k, by omega⟩]
      · exact if_pos ⟨⟨rfl, rfl⟩, h.1, by dsimp only; omega⟩
      · exact fun z _ hz => if_neg fun hz' => hz (place_eq_iff.2 ⟨hz'.1.1.symm, hz'.1.2.symm⟩)
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun z _ => if_neg fun hz => h ⟨hz.1.1.trans hz.2.1, ?_⟩
      omega

/-- The rank of the `k`-th power of a Jordan matrix less the identity. -/
theorem rank_jordanMatrix_sub_one_pow (b : ι → ℕ) (k : ℕ) :
    ((jordanMatrix K b - 1) ^ k).rank = ∑ i, (b i - k) := by
  let incl : (Σ i, Fin (b i - k)) → Σ i, Fin (b i) := fun d =>
    ⟨d.1, d.2.castLE (Nat.sub_le _ _)⟩
  let shift : (Σ i, Fin (b i - k)) → Σ i, Fin (b i) := fun d =>
    ⟨d.1, d.2 + k, by have := d.2.2; omega⟩
  have hi : Function.Injective incl := fun d e h => by
    rw [place_eq_iff] at h ⊢
    exact h
  have hs : Function.Injective shift := fun d e h => by
    rw [place_eq_iff] at h ⊢
    exact ⟨h.1, Nat.add_right_cancel h.2⟩
  let A : Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i - k)) K := (1 : Matrix _ _ K).submatrix id incl
  let B : Matrix (Σ i, Fin (b i - k)) (Σ i, Fin (b i)) K := (1 : Matrix _ _ K).submatrix shift id
  have hAB : (jordanMatrix K b - 1) ^ k = A * B := by
    rw [jordanMatrix_sub_one_pow]
    ext x y
    simp only [A, B, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id,
      Matrix.of_apply, ite_mul, one_mul, zero_mul, ← ite_and]
    by_cases h : x.1 = y.1 ∧ (x.2 : ℕ) + k = y.2
    · have hb : b x.1 = b y.1 := congrArg b h.1
      have hy := y.2.2
      rw [if_pos h, Finset.sum_eq_single ⟨x.1, x.2, by omega⟩]
      · exact (if_pos ⟨rfl, place_eq_iff.2 h⟩).symm
      · refine fun z _ hz => if_neg fun hz' => hz ?_
        have h1 := place_eq_iff.1 hz'.1
        exact place_eq_iff.2 ⟨h1.1.symm, h1.2.symm⟩
      · simp
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun z _ => if_neg fun hz => h ?_).symm
      have h1 := place_eq_iff.1 hz.1
      have h2 := place_eq_iff.1 hz.2
      exact ⟨h1.1.trans h2.1, by rw [h1.2]; exact h2.2⟩
  have hA : Aᵀ * A = 1 := by
    ext d e
    simp [A, Matrix.mul_apply, Matrix.one_apply, hi.eq_iff]
  have hB : B * Bᵀ = 1 := by
    ext d e
    simp [B, Matrix.mul_apply, Matrix.one_apply, hs.eq_iff]
  have hc : Fintype.card (Σ i, Fin (b i - k)) = ∑ i, (b i - k) := by simp
  rw [hAB, ← hc]
  refine le_antisymm ((Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)) ?_
  calc Fintype.card (Σ i, Fin (b i - k)) = (Aᵀ * (A * B) * Bᵀ).rank := by
        rw [← Matrix.mul_assoc, hA, Matrix.one_mul, hB, Matrix.rank_one]
    _ ≤ (Aᵀ * (A * B)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (A * B).rank := Matrix.rank_mul_le_right _ _

/-- Two Jordan matrices that are conjugate have powers of one rank. -/
theorem sum_sub_eq_of_conj {b : ι → ℕ} {c : κ → ℕ}
    {P : Matrix (Σ i, Fin (b i)) (Σ i, Fin (c i)) K}
    {Q : Matrix (Σ i, Fin (c i)) (Σ i, Fin (b i)) K}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (h : jordanMatrix K b * P = P * jordanMatrix K c) (k : ℕ) :
    ∑ i, (b i - k) = ∑ i, (c i - k) := by
  have h1 : (jordanMatrix K b - 1) * P = P * (jordanMatrix K c - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, h, Matrix.one_mul, Matrix.mul_one]
  have h2 : (jordanMatrix K b - 1) ^ k * P = P * (jordanMatrix K c - 1) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc]
  have h3 : (jordanMatrix K b - 1) ^ k = P * (jordanMatrix K c - 1) ^ k * Q := by
    rw [← h2, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have h4 : (jordanMatrix K c - 1) ^ k = Q * (jordanMatrix K b - 1) ^ k * P := by
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  rw [← rank_jordanMatrix_sub_one_pow (K := K), ← rank_jordanMatrix_sub_one_pow (K := K)]
  apply le_antisymm
  · rw [h3]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [h4]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Field

/-- The sum of the parts above `k` and the number of parts that occur there. -/
theorem sum_sub_eq_add_card [Fintype ι] (b : ι → ℕ) (k : ℕ) :
    ∑ i, (b i - k) = ∑ i, (b i - (k + 1)) + (Finset.univ.filter fun i => k < b i).card := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

/-- The number of parts above `k` is that of the parts `k + 1` and of those above. -/
theorem card_filter_lt_eq [Fintype ι] (b : ι → ℕ) (k : ℕ) :
    (Finset.univ.filter fun i => k < b i).card =
      ((Finset.univ : Finset ι).val.map b).count (k + 1) +
        (Finset.univ.filter fun i => k + 1 < b i).card := by
  classical
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter,
    Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

/-- Positive numbers are determined, up to their order, by the sums of their parts above each
`k`. -/
theorem map_val_eq_of_sum_sub_eq [Fintype ι] [Fintype κ] {b : ι → ℕ} {c : κ → ℕ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (h : ∀ k, ∑ i, (b i - k) = ∑ i, (c i - k)) :
    (Finset.univ : Finset ι).val.map b = (Finset.univ : Finset κ).val.map c := by
  have h1 : ∀ k, (Finset.univ.filter fun i => k < b i).card =
      (Finset.univ.filter fun i => k < c i).card := fun k => by
    have := h k
    rw [sum_sub_eq_add_card, sum_sub_eq_add_card c, h (k + 1)] at this
    exact Nat.add_left_cancel this
  refine Multiset.ext.2 fun s => ?_
  cases s with
  | zero =>
    rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem]
    · simpa using fun i => (hc i).ne'
    · simpa using fun i => (hb i).ne'
  | succ k =>
    have := h1 k
    rw [card_filter_lt_eq, card_filter_lt_eq c, h1 (k + 1)] at this
    exact Nat.add_right_cancel this

variable [Field K]

/-- **The sizes of the blocks are determined** by a Jordan matrix over a field up to conjugation. -/
theorem map_val_eq_of_conj [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : ι → ℕ}
    {c : κ → ℕ} (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    {P : Matrix (Σ i, Fin (b i)) (Σ i, Fin (c i)) K}
    {Q : Matrix (Σ i, Fin (c i)) (Σ i, Fin (b i)) K}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (h : jordanMatrix K b * P = P * jordanMatrix K c) :
    (Finset.univ : Finset ι).val.map b = (Finset.univ : Finset κ).val.map c :=
  map_val_eq_of_sum_sub_eq hb hc (sum_sub_eq_of_conj hPQ hQP h)

/-- Families of numbers with one multiset of values differ by a bijection of the indices. -/
theorem exists_equiv_of_map_val_eq [Fintype ι] [Fintype κ] {b : ι → ℕ} {c : κ → ℕ}
    (h : (Finset.univ : Finset ι).val.map b = (Finset.univ : Finset κ).val.map c) :
    ∃ e : ι ≃ κ, ∀ i, c (e i) = b i := by
  classical
  have hcard : ∀ s, Fintype.card {i // b i = s} = Fintype.card {j // c j = s} := fun s => by
    have := congrArg (Multiset.count s) h
    rw [Multiset.count_map, Multiset.count_map, ← Finset.filter_val, ← Finset.filter_val,
      Finset.card_val, Finset.card_val] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun s => Fintype.equivOfCardEq (hcard s), fun i =>
    Equiv.ofFiberEquiv_map _ i⟩

section Order

variable {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Semiring R]

/-- A matrix whose basis is put into another order is conjugate to what it was conjugate to. -/
theorem exists_conj_submatrix (E : l ≃ m) {A : Matrix m m R} {B : Matrix n n R}
    (h : ∃ (P : Matrix m n R) (Q : Matrix n m R), P * Q = 1 ∧ Q * P = 1 ∧ A * P = P * B) :
    ∃ (P : Matrix l n R) (Q : Matrix n l R),
      P * Q = 1 ∧ Q * P = 1 ∧ A.submatrix E E * P = P * B := by
  obtain ⟨P, Q, hPQ, hQP, h⟩ := h
  refine ⟨P.submatrix E id, Q.submatrix id E, ?_, ?_, ?_⟩
  · have := Matrix.submatrix_mul_equiv P Q E (Equiv.refl _) E
    rw [hPQ, Matrix.submatrix_one_equiv] at this
    exact this
  · have := Matrix.submatrix_mul_equiv Q P id E id
    rw [hQP, Matrix.submatrix_id_id] at this
    exact this
  · have h1 := Matrix.submatrix_mul_equiv A P E E id
    have h2 := Matrix.submatrix_mul_equiv P B E (Equiv.refl _) id
    rw [h1, h, ← h2]
    rfl

/-- Conjugacy of matrices does not depend on the order of the basis. -/
theorem exists_conj_submatrix_iff (E : l ≃ m) (A : Matrix m m R) (B : Matrix n n R) :
    (∃ (P : Matrix l n R) (Q : Matrix n l R),
        P * Q = 1 ∧ Q * P = 1 ∧ A.submatrix E E * P = P * B) ↔
      ∃ (P : Matrix m n R) (Q : Matrix n m R), P * Q = 1 ∧ Q * P = 1 ∧ A * P = P * B := by
  refine ⟨fun h => ?_, exists_conj_submatrix E⟩
  have := exists_conj_submatrix E.symm h
  rwa [Matrix.submatrix_submatrix, E.self_comp_symm, Matrix.submatrix_id_id] at this

end Order

/-- **Jordan matrices over a field are conjugate exactly if they have the same sizes of blocks**,
each equally often. -/
theorem exists_conj_iff [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : ι → ℕ}
    {c : κ → ℕ} (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    (∃ (P : Matrix (Σ i, Fin (b i)) (Σ i, Fin (c i)) K)
        (Q : Matrix (Σ i, Fin (c i)) (Σ i, Fin (b i)) K),
        P * Q = 1 ∧ Q * P = 1 ∧ jordanMatrix K b * P = P * jordanMatrix K c) ↔
      (Finset.univ : Finset ι).val.map b = (Finset.univ : Finset κ).val.map c := by
  refine ⟨fun ⟨P, Q, hPQ, hQP, h⟩ => map_val_eq_of_conj hb hc hPQ hQP h, fun h => ?_⟩
  obtain ⟨e, he⟩ := exists_equiv_of_map_val_eq h
  obtain rfl : b = fun i => c (e i) := funext fun i => (he i).symm
  let E : (Σ i, Fin (c (e i))) ≃ Σ j, Fin (c j) := e.sigmaCongrLeft (β := fun j => Fin (c j))
  have hE : jordanMatrix K (fun i => c (e i)) = (jordanMatrix K c).submatrix E E := by
    ext x y
    change (if x.1 = y.1 ∧ _ then (1 : K) else 0) = if e x.1 = e y.1 ∧ _ then 1 else 0
    simp only [e.apply_eq_iff_eq]
    rfl
  rw [hE]
  exact exists_conj_submatrix E ⟨1, 1, Matrix.mul_one _, Matrix.mul_one _, by
    rw [Matrix.mul_one, Matrix.one_mul]⟩

/-- **The transfer of unipotent classes.**  Let a ring homomorphism go to the `d × d` matrices over
a field.  It carries the Jordan matrix with blocks of the sizes of a partition `p` to a conjugate of
the Jordan matrix of `q` exactly if `q` has each part of `p` repeated `d` times. -/
theorem exists_conj_comp_map_iff [Semiring S] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype η] [DecidableEq η] (φ : S →+* Matrix κ κ K) {m n : ℕ}
    (p : Nat.Partition m) (q : Nat.Partition n) {b : ι → ℕ} {c : η → ℕ}
    (hb : (Finset.univ : Finset ι).val.map b = p.parts)
    (hc : (Finset.univ : Finset η).val.map c = q.parts) :
    (∃ (P : Matrix ((Σ i, Fin (b i)) × κ) (Σ i, Fin (c i)) K)
        (Q : Matrix (Σ i, Fin (c i)) ((Σ i, Fin (b i)) × κ) K), P * Q = 1 ∧ Q * P = 1 ∧
          Matrix.comp _ _ _ _ K ((jordanMatrix S b).map φ) * P = P * jordanMatrix K c) ↔
      q.parts = Fintype.card κ • p.parts := by
  have hb0 : ∀ i, 0 < b i := fun i =>
    p.parts_pos (hb ▸ Multiset.mem_map_of_mem b (Finset.mem_univ i))
  have hc0 : ∀ i, 0 < c i := fun i =>
    q.parts_pos (hc ▸ Multiset.mem_map_of_mem c (Finset.mem_univ i))
  rw [comp_map_jordanMatrix, exists_conj_submatrix_iff,
    exists_conj_iff (b := fun p : ι × κ => b p.1) (fun i => hb0 i.1) hc0, map_val_repeat, hb, hc,
    eq_comm]

end ComplementaryLemmas.TraceFormula
