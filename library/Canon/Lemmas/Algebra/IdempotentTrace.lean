/-
The trace of an idempotent matrix is a natural number.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Traces of idempotent matrices

Over a field the trace of an idempotent matrix is its rank
(`Matrix.trace_eq_rank_of_isIdempotentElem`). Hence over an integral domain the trace of an
idempotent matrix is a natural number, the rank of the matrix over the field of fractions
(`Matrix.trace_eq_rank_map_of_isIdempotentElem`).

The same holds block by block. Let `s` be a function on the indices and let `P` be a square
matrix that is block diagonal for `s`: `P i j = 0` whenever `s i ≠ s j`. Then `P ↦` its diagonal
block `P.toSquareBlock s c` is multiplicative (`Matrix.toSquareBlock_mul`), so the blocks of an
idempotent are idempotents, and the block trace `Matrix.blockTrace P s c`, the sum of the
diagonal entries `P i i` over the indices with `s i = c`, is a natural number
(`Matrix.blockTrace_eq_rank_map_of_isIdempotentElem`).

These numbers do not change under ring homomorphisms: if `blockTrace P s c = r` for a natural
number `r`, then `blockTrace (P.map f) s c = r` for every ring homomorphism `f`
(`Matrix.blockTrace_map_eq_natCast`).
-/

namespace Matrix

variable {n σ : Type*} [Fintype n] [DecidableEq n]

section Field

variable {K : Type*} [Field K]

/-- Over a field, the trace of an idempotent matrix is its rank. -/
theorem trace_eq_rank_of_isIdempotentElem {P : Matrix n n K} (hP : IsIdempotentElem P) :
    P.trace = (P.rank : K) := by
  have h : IsIdempotentElem (toLin' P) := by
    have h1 := congrArg toLin' hP.eq
    rwa [toLin'_mul] at h1
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ h).trace
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K n), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin'] at ht
  rw [ht, rank, toLin'_apply']

end Field

section Map

variable {R S : Type*} [CommRing R] [CommRing S]

omit [DecidableEq n] in
/-- The image of an idempotent matrix under a ring homomorphism of the coefficients is
idempotent. -/
theorem isIdempotentElem_map {P : Matrix n n R} (hP : IsIdempotentElem P) (f : R →+* S) :
    IsIdempotentElem (P.map f) := by
  rw [IsIdempotentElem, ← Matrix.map_mul, hP.eq]

/-- Over an integral domain, the trace of an idempotent matrix is a natural number: the rank of
the matrix over the field of fractions. -/
theorem trace_eq_rank_map_of_isIdempotentElem [IsDomain R] {P : Matrix n n R}
    (hP : IsIdempotentElem P) :
    P.trace = ((P.map (algebraMap R (FractionRing R))).rank : R) := by
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_natCast, AddMonoidHom.map_trace (algebraMap R (FractionRing R)) P]
  exact trace_eq_rank_of_isIdempotentElem (isIdempotentElem_map hP _)

end Map

section Block

variable {R S : Type*} [CommRing R] [CommRing S] [DecidableEq σ]

/-- The block trace of a square matrix for a function `s` on the indices: the sum of the diagonal
entries over the indices in the class `c` of `s`. -/
def blockTrace (P : Matrix n n R) (s : n → σ) (c : σ) : R :=
  ∑ i with s i = c, P i i

omit [DecidableEq n] in
/-- The block trace is the trace of the diagonal block. -/
theorem trace_toSquareBlock (P : Matrix n n R) (s : n → σ) (c : σ) :
    (P.toSquareBlock s c).trace = blockTrace P s c := by
  rw [Matrix.trace, blockTrace, Finset.sum_subtype (p := fun i => s i = c) _ (by simp)]
  rfl

omit [DecidableEq n] in
/-- The block trace commutes with ring homomorphisms of the coefficients. -/
theorem blockTrace_map (P : Matrix n n R) (f : R →+* S) (s : n → σ) (c : σ) :
    blockTrace (P.map f) s c = f (blockTrace P s c) := by
  simp [blockTrace, map_sum]

omit [DecidableEq n] in
/-- A block trace that is a natural number stays this natural number under every ring
homomorphism of the coefficients. -/
theorem blockTrace_map_eq_natCast {P : Matrix n n R} {s : n → σ} {c : σ} {r : ℕ}
    (hr : blockTrace P s c = r) (f : R →+* S) : blockTrace (P.map f) s c = r := by
  rw [blockTrace_map, hr, map_natCast]

omit [DecidableEq n] in
/-- Taking diagonal blocks is multiplicative on matrices that are block diagonal. -/
theorem toSquareBlock_mul {P : Matrix n n R} (Q : Matrix n n R) {s : n → σ}
    (hP : ∀ i j, s i ≠ s j → P i j = 0) (c : σ) :
    (P * Q).toSquareBlock s c = P.toSquareBlock s c * Q.toSquareBlock s c := by
  ext i j
  have h1 : (P * Q).toSquareBlock s c i j = ∑ k, P i k * Q k j := rfl
  have h2 : (P.toSquareBlock s c * Q.toSquareBlock s c) i j =
      ∑ k : {a // s a = c}, P i k * Q k j := rfl
  rw [h1, h2, ← Finset.sum_subtype (Finset.univ.filter fun a => s a = c) (by simp)
    (fun k => P i k * Q k j)]
  refine (Finset.sum_filter_of_ne fun k _ hk => ?_).symm
  by_contra hne
  exact hk (by rw [hP i k (by rw [i.2]; exact Ne.symm hne), zero_mul])

omit [DecidableEq n] in
/-- Taking diagonal blocks is multiplicative when the right factor is block diagonal. -/
theorem toSquareBlock_mul_of_right (P : Matrix n n R) {Q : Matrix n n R} {s : n → σ}
    (hQ : ∀ i j, s i ≠ s j → Q i j = 0) (c : σ) :
    (P * Q).toSquareBlock s c = P.toSquareBlock s c * Q.toSquareBlock s c := by
  ext i j
  have h1 : (P * Q).toSquareBlock s c i j = ∑ k, P i k * Q k j := rfl
  have h2 : (P.toSquareBlock s c * Q.toSquareBlock s c) i j =
      ∑ k : {a // s a = c}, P i k * Q k j := rfl
  rw [h1, h2, ← Finset.sum_subtype (Finset.univ.filter fun a => s a = c) (by simp)
    (fun k => P i k * Q k j)]
  refine (Finset.sum_filter_of_ne fun k _ hk => ?_).symm
  by_contra hne
  exact hk (by rw [hQ k j (by rw [j.2]; exact hne), mul_zero])

omit [DecidableEq n] in
/-- The block traces of the two products of a block diagonal matrix with another matrix are
equal. -/
theorem blockTrace_mul_comm {P : Matrix n n R} (Q : Matrix n n R) {s : n → σ}
    (hP : ∀ i j, s i ≠ s j → P i j = 0) (c : σ) :
    blockTrace (P * Q) s c = blockTrace (Q * P) s c := by
  rw [← trace_toSquareBlock, ← trace_toSquareBlock, toSquareBlock_mul Q hP,
    toSquareBlock_mul_of_right Q hP, Matrix.trace_mul_comm]

omit [DecidableEq n] in
/-- The diagonal blocks of a block diagonal idempotent matrix are idempotent. -/
theorem isIdempotentElem_toSquareBlock {P : Matrix n n R} (hP : IsIdempotentElem P)
    {s : n → σ} (hs : ∀ i j, s i ≠ s j → P i j = 0) (c : σ) :
    IsIdempotentElem (P.toSquareBlock s c) := by
  rw [IsIdempotentElem, ← toSquareBlock_mul P hs, hP.eq]

/-- Over an integral domain, every block trace of a block diagonal idempotent matrix is a natural
number: the rank of the block over the field of fractions. -/
theorem blockTrace_eq_rank_map_of_isIdempotentElem [IsDomain R] {P : Matrix n n R}
    (hP : IsIdempotentElem P) {s : n → σ} (hs : ∀ i j, s i ≠ s j → P i j = 0) (c : σ) :
    blockTrace P s c =
      (((P.toSquareBlock s c).map (algebraMap R (FractionRing R))).rank : R) := by
  classical
  rw [← trace_toSquareBlock]
  exact trace_eq_rank_map_of_isIdempotentElem (isIdempotentElem_toSquareBlock hP hs c)

end Block

end Matrix
