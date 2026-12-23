/-
The Burau matrix of a strand that jumps over its neighbours.
-/
import Canon.Lemmas.Burau.Alexander
import Canon.Lemmas.Burau.Mirror

/-!
# The Burau matrix of a jump

A braid word is read from its first letter to its last.  Multiplying a vector of labels of the
strands, from the left, by the transposes of the Burau matrices (with parameters `1` and `x`)
of the letters, in the order of the word, gives the matrix `Burau.timeMat x w`: the transpose of
the Burau matrix of the word.  Its blocks are the Burau blocks with parameters `x` and `1`.

When the strand in position `p` jumps upwards over `k` strands, through the letters
`σ_p⁻¹, …, σ_(p+k-1)⁻¹`, or downwards, through the letters `σ_(p-1), …, σ_(p-k)`, the labels
of the other strands are only shifted (`Burau.timeMat_up_mulVec`, `Burau.timeMat_down_mulVec`).
The label of the jumping strand is then determined by the fact that `timeMat` preserves the
pairing with the vector `(1, x, x², …)` (`Burau.fixedVec_dotProduct_timeMat_mulVec`).

The principal minors of `1 - timeMat x w` are the Alexander determinant of the word times a
power of `x` (`Burau.det_updateRow_one_sub_timeMat`).
-/

namespace Burau

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The matrix by which a braid word acts on the labels of the strands when it is read from
its first letter to its last: the transpose of the Burau matrix of the word with parameters
`1` and `x`. -/
def timeMat (x : Rˣ) (w : List (Fin (m - 1) × Bool)) : Matrix (Fin m) (Fin m) R :=
  ((rep 1 x m (Braid.BraidGroup.mk m (FreeGroup.mk w)) : (Matrix (Fin m) (Fin m) R)ˣ) :
    Matrix (Fin m) (Fin m) R).transpose

/-- The empty word acts as the identity. -/
theorem timeMat_nil (x : Rˣ) : timeMat x ([] : List (Fin (m - 1) × Bool)) = 1 := by
  have h : FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 := rfl
  rw [timeMat, h, map_one, map_one, Units.val_one, Matrix.transpose_one]

/-- A word acts by its first part and then by its second part. -/
theorem timeMat_append (x : Rˣ) (w₁ w₂ : List (Fin (m - 1) × Bool)) :
    timeMat x (w₁ ++ w₂) = timeMat x w₂ * timeMat x w₁ := by
  rw [timeMat, timeMat, timeMat, ← FreeGroup.mul_mk, map_mul, map_mul, Units.val_mul,
    Matrix.transpose_mul]

/-- A word acts by its first letter and then by the other letters. -/
theorem timeMat_cons (x : Rˣ) (l : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool)) :
    timeMat x (l :: w) = timeMat x w * timeMat x [l] :=
  timeMat_append x [l] w

/-- A generator acts by the Burau block with parameters `x` and `1`. -/
theorem timeMat_singleton_true (x : Rˣ) (i : Fin (m - 1)) :
    timeMat x [(i, true)] = blockMat (block (x : R) 1) i := by
  have h : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
  rw [timeMat, h, Braid.BraidGroup.mk_of, rep_σ, gen_val, blockMat_transpose, block_transpose,
    Units.val_one]

/-- The transpose of the inverse Burau block with parameters `1` and `x` is the inverse block
with parameters `x` and `1`. -/
theorem blockInv_one_transpose (x : Rˣ) : (blockInv 1 x).transpose = blockInv x 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [blockInv, mul_comm]

/-- The inverse of a generator acts by the inverse Burau block with parameters `x` and `1`. -/
theorem timeMat_singleton_false (x : Rˣ) (i : Fin (m - 1)) :
    timeMat x [(i, false)] = blockMat (blockInv x 1) i := by
  have h : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
  rw [timeMat, h, map_inv, map_inv, Braid.BraidGroup.mk_of, rep_σ, gen_inv_val,
    blockMat_transpose, blockInv_one_transpose]

/-- The action of a word on the labels of the strands preserves the pairing with the vector
`(1, x, x², …)`. -/
theorem fixedVec_dotProduct_timeMat_mulVec (x : Rˣ) (w : List (Fin (m - 1) × Bool))
    (v : Fin m → R) :
    fixedVec (x : R) m ⬝ᵥ (timeMat x w).mulVec v = fixedVec (x : R) m ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, timeMat, Matrix.vecMul_transpose, rep_mulVec_fixedVec]

/-- The principal minors of `1 - timeMat x w`: replacing the row `q` of this matrix by the
`q`-th unit vector gives a matrix whose determinant is the Alexander determinant of the word,
with parameters `x` and `1`, times `x ^ q`. -/
theorem det_updateRow_one_sub_timeMat (x : Rˣ) (w : List (Fin (m - 1) × Bool)) (q : Fin m) :
    ((1 - timeMat x w).updateRow q (Pi.single q 1)).det =
      alex x 1 (Braid.BraidGroup.mk m (FreeGroup.mk w)) * (x : R) ^ (q : ℕ) := by
  rcases m with _ | m
  · exact q.elim0
  rw [← Matrix.adjugate_apply, timeMat, ← Matrix.transpose_one, ← Matrix.transpose_sub,
    ← Matrix.adjugate_transpose, Matrix.transpose_apply, adjugate_one_sub_rep,
    Matrix.smul_apply, Matrix.vecMulVec_apply, alex_comm, smul_eq_mul]
  simp [fixedVec]

/-- The letter of a braid word on `m` strands given by a position and a sign, if the position
is in range. -/
def letterOfNat (m : ℕ) (l : ℕ × Bool) : Option (Fin (m - 1) × Bool) :=
  if h : l.1 < m - 1 then some (⟨l.1, h⟩, l.2) else none

/-- **A jump upwards only shifts the labels of the other strands.**  When the strand in
position `p` jumps upwards over `k` strands, through the letters `σ_p⁻¹, …, σ_(p+k-1)⁻¹`, the
strands in the positions below `p` and above `p + k` keep their labels, and the strand that
arrives in a position `p ≤ a < p + k` carries the label of the position `a + 1`. -/
theorem timeMat_up_mulVec (x : Rˣ) {p k : ℕ} (hk : p + k < m) (v : Fin m → R) :
    (∀ a : Fin m, (a : ℕ) < p ∨ p + k < (a : ℕ) →
      (timeMat x (((List.range k).map fun b => (p + b, false)).filterMap (letterOfNat m))).mulVec
        v a = v a) ∧
    (∀ a b : Fin m, p ≤ (a : ℕ) → (a : ℕ) < p + k → (b : ℕ) = (a : ℕ) + 1 →
      (timeMat x (((List.range k).map fun b => (p + b, false)).filterMap (letterOfNat m))).mulVec
        v a = v b) := by
  induction k generalizing p v with
  | zero =>
    refine ⟨fun a _ => ?_, fun a b h1 h2 _ => absurd h1 (by omega)⟩
    rw [List.range_zero, List.map_nil, List.filterMap_nil, timeMat_nil, Matrix.one_mulVec]
  | succ k ih =>
    have hp : p < m - 1 := by omega
    have hl : letterOfNat m (p + 0, false) = some (⟨p, hp⟩, false) := by
      simp [letterOfNat, hp]
    have hrest : (List.map Nat.succ (List.range k)).map (fun b => (p + b, false)) =
        (List.range k).map fun b => (p + 1 + b, false) := by
      rw [List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Prod.mk.injEq, and_true]
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.filterMap_cons_some hl, hrest, timeMat_cons,
      timeMat_singleton_false]
    simp only [← Matrix.mulVec_mulVec, blockMat_mulVec]
    obtain ⟨ih1, ih2⟩ := ih (p := p + 1) (by omega) (blockFun (blockInv x 1) ⟨p, hp⟩ v)
    have hlo : ∀ c : Fin m, c = lo (⟨p, hp⟩ : Fin (m - 1)) ↔ (c : ℕ) = p := fun c => by
      rw [Fin.ext_iff, lo_val]
    have hhi : ∀ c : Fin m, c = hi (⟨p, hp⟩ : Fin (m - 1)) ↔ (c : ℕ) = p + 1 := fun c => by
      rw [Fin.ext_iff, hi_val]
    refine ⟨fun a ha => ?_, fun a b h1 h2 h3 => ?_⟩
    · rw [ih1 a (by omega), blockFun_of_ne]
      · rw [Ne, hlo]
        omega
      · rw [Ne, hhi]
        omega
    · by_cases hap : (a : ℕ) = p
      · rw [ih1 a (by omega)]
        have ha : a = lo (⟨p, hp⟩ : Fin (m - 1)) := (hlo a).2 hap
        have hb : b = hi (⟨p, hp⟩ : Fin (m - 1)) := (hhi b).2 (by omega)
        rw [ha, hb, blockFun_lo]
        simp [blockInv]
      · rw [ih2 a b (by omega) (by omega) h3, blockFun_of_ne]
        · rw [Ne, hlo]
          omega
        · rw [Ne, hhi]
          omega

/-- **A jump downwards only shifts the labels of the other strands.**  When the strand in
position `p` jumps downwards over `k` strands, through the letters `σ_(p-1), …, σ_(p-k)`, the
strands in the positions below `p - k` and above `p` keep their labels, and the strand that
arrives in a position `p - k < a ≤ p` carries the label of the position `a - 1`. -/
theorem timeMat_down_mulVec (x : Rˣ) {p k : ℕ} (hk : k ≤ p) (hp : p < m) (v : Fin m → R) :
    (∀ a : Fin m, (a : ℕ) + k < p ∨ p < (a : ℕ) →
      (timeMat x (((List.range k).map fun b => (p - 1 - b, true)).filterMap
        (letterOfNat m))).mulVec v a = v a) ∧
    (∀ a b : Fin m, p < (a : ℕ) + k → (a : ℕ) ≤ p → (b : ℕ) + 1 = (a : ℕ) →
      (timeMat x (((List.range k).map fun b => (p - 1 - b, true)).filterMap
        (letterOfNat m))).mulVec v a = v b) := by
  induction k generalizing p v with
  | zero =>
    refine ⟨fun a _ => ?_, fun a b h1 h2 _ => absurd h1 (by omega)⟩
    rw [List.range_zero, List.map_nil, List.filterMap_nil, timeMat_nil, Matrix.one_mulVec]
  | succ k ih =>
    have hp' : p - 1 < m - 1 := by omega
    have hl : letterOfNat m (p - 1 - 0, true) = some (⟨p - 1, hp'⟩, true) := by
      simp [letterOfNat, hp']
    have hrest : (List.map Nat.succ (List.range k)).map (fun b => (p - 1 - b, true)) =
        (List.range k).map fun b => (p - 1 - 1 - b, true) := by
      rw [List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Prod.mk.injEq, and_true]
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.filterMap_cons_some hl, hrest, timeMat_cons,
      timeMat_singleton_true]
    simp only [← Matrix.mulVec_mulVec, blockMat_mulVec]
    obtain ⟨ih1, ih2⟩ := ih (p := p - 1) (by omega) (by omega)
      (blockFun (block (x : R) 1) ⟨p - 1, hp'⟩ v)
    have hlo : ∀ c : Fin m, c = lo (⟨p - 1, hp'⟩ : Fin (m - 1)) ↔ (c : ℕ) = p - 1 := fun c => by
      rw [Fin.ext_iff, lo_val]
    have hhi : ∀ c : Fin m, c = hi (⟨p - 1, hp'⟩ : Fin (m - 1)) ↔ (c : ℕ) = p := fun c => by
      rw [Fin.ext_iff, hi_val]
      show (c : ℕ) = p - 1 + 1 ↔ (c : ℕ) = p
      omega
    refine ⟨fun a ha => ?_, fun a b h1 h2 h3 => ?_⟩
    · rw [ih1 a (by omega), blockFun_of_ne]
      · rw [Ne, hlo]
        omega
      · rw [Ne, hhi]
        omega
    · by_cases hap : (a : ℕ) = p
      · rw [ih1 a (by omega)]
        have ha : a = hi (⟨p - 1, hp'⟩ : Fin (m - 1)) := (hhi a).2 hap
        have hb : b = lo (⟨p - 1, hp'⟩ : Fin (m - 1)) := (hlo b).2 (by omega)
        rw [ha, hb, blockFun_hi]
        simp [block]
      · rw [ih2 a b (by omega) (by omega) h3, blockFun_of_ne]
        · rw [Ne, hlo]
          omega
        · rw [Ne, hhi]
          omega

end Burau
