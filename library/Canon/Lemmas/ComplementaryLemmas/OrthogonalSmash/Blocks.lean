import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Existence
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Pairing

/-!
# Orthogonal matrices on vectors of several blocks

Block sums and exchanges of two neighbouring blocks of coordinates are determined by what they do to
vectors `(u, v)`.

## Main definitions

* `join h u v`: the vector `(u, v)`.
* `exchange p q r`: the orthogonal matrix that exchanges two blocks of `q` and `r` coordinates after
  the first `p` coordinates.
-/

open Matrix OrthogonalSpectrum FurtherNotions.UnitCentral

namespace ComplementaryLemmas.OrthogonalSmash

section Join

/-- The vector `(u, v)`. -/
def join {a b l : ℕ} (h : a + b = l) (u : Fin a → ℝ) (v : Fin b → ℝ) : Fin l → ℝ :=
  Fin.append u v ∘ Fin.cast h.symm

theorem join_apply {a b l : ℕ} (h : a + b = l) (u : Fin a → ℝ) (v : Fin b → ℝ) (i : Fin l) :
    join h u v i = if hi : i.1 < a then u ⟨i, hi⟩ else v ⟨i - a, by omega⟩ :=
  append_eq_dite u v _

theorem exists_join {a b l : ℕ} (h : a + b = l) (w : Fin l → ℝ) :
    ∃ (u : Fin a → ℝ) (v : Fin b → ℝ), join h u v = w :=
  ⟨fun i => w ⟨i, by omega⟩, fun i => w ⟨a + i, by omega⟩, funext fun i => by grind [join_apply]⟩

theorem join_join {a b c d e l : ℕ} (h₁ : a + b = d) (h₂ : d + c = l) (h₃ : b + c = e)
    (h₄ : a + e = l) (u : Fin a → ℝ) (v : Fin b → ℝ) (w : Fin c → ℝ) :
    join h₂ (join h₁ u v) w = join h₄ u (join h₃ v w) :=
  funext fun i => by grind [join_apply]

theorem join_empty {k : ℕ} (u : Fin k → ℝ) (v : Fin 0 → ℝ) : join rfl u v = u :=
  funext fun i => (join_apply _ _ _ _).trans (dif_pos i.2)

theorem empty_join {k : ℕ} (u : Fin k → ℝ) (v : Fin 0 → ℝ) : join (Nat.zero_add k) v u = u :=
  funext fun i => (join_apply _ _ _ _).trans (dif_neg i.1.not_lt_zero)

end Join

section BlockSum

/-- Orthogonal matrices that act in the same way on vectors are equal. -/
theorem orthogonal_ext {l : ℕ} {C D : orthogonalGroup (Fin l) ℝ}
    (h : ∀ w, C.1 *ᵥ w = D.1 *ᵥ w) : C = D :=
  Subtype.ext (mulVec_injective (funext h))

theorem mul_mulVec {l : ℕ} (C D : orthogonalGroup (Fin l) ℝ) (w : Fin l → ℝ) :
    (C * D).1 *ᵥ w = C.1 *ᵥ (D.1 *ᵥ w) :=
  (mulVec_mulVec w C.1 D.1).symm

variable {k p l : ℕ} (h : k + p = l)

theorem blockSum_join (C : orthogonalGroup (Fin k) ℝ) (D : orthogonalGroup (Fin p) ℝ)
    (u : Fin k → ℝ) (v : Fin p → ℝ) :
    (blockSum h C D).1 *ᵥ join h u v = join h (C.1 *ᵥ u) (D.1 *ᵥ v) := by
  subst h
  refine (submatrix_mulVec_equiv (fromBlocks C.1 0 0 D.1) _ _ _).trans ?_
  rw [fromBlocks_mulVec]
  funext i
  induction i using Fin.addCases <;> simp [join, Function.comp_def]

theorem blockSum_mul (C C' : orthogonalGroup (Fin k) ℝ) (D D' : orthogonalGroup (Fin p) ℝ) :
    blockSum h (C * C') (D * D') = blockSum h C D * blockSum h C' D' :=
  orthogonal_ext fun w => by
    obtain ⟨u, v, rfl⟩ := exists_join h w
    simp only [mul_mulVec, blockSum_join]

theorem blockSum_one : blockSum h (1 : orthogonalGroup (Fin k) ℝ)
    (1 : orthogonalGroup (Fin p) ℝ) = 1 :=
  orthogonal_ext fun w => by
    obtain ⟨u, v, rfl⟩ := exists_join h w
    simp only [blockSum_join, OneMemClass.coe_one, one_mulVec]

theorem continuous_blockSum : Continuous fun C : orthogonalGroup (Fin k) ℝ ×
    orthogonalGroup (Fin p) ℝ => blockSum h C.1 C.2 :=
  Continuous.subtype_mk (((continuous_subtype_val.comp continuous_fst).matrix_fromBlocks
    continuous_const continuous_const (continuous_subtype_val.comp continuous_snd)).matrix_reindex
      _ _) _

/-- Block sums are associative. -/
theorem blockSum_blockSum {q a b : ℕ} (h₁ : k + p = a) (h₂ : a + q = l) (h₃ : p + q = b)
    (h₄ : k + b = l) (C : orthogonalGroup (Fin k) ℝ) (D : orthogonalGroup (Fin p) ℝ)
    (F : orthogonalGroup (Fin q) ℝ) :
    blockSum h₂ (blockSum h₁ C D) F = blockSum h₄ C (blockSum h₃ D F) :=
  orthogonal_ext fun w => by
    obtain ⟨u, z, rfl⟩ := exists_join h₂ w
    obtain ⟨u, v, rfl⟩ := exists_join h₁ u
    rw [blockSum_join, blockSum_join, join_join h₁ h₂ h₃ h₄, join_join h₁ h₂ h₃ h₄, blockSum_join,
      blockSum_join]

theorem blockSum_empty (C : orthogonalGroup (Fin k) ℝ) (D : orthogonalGroup (Fin 0) ℝ) :
    blockSum rfl C D = C :=
  orthogonal_ext fun w => by
    have := blockSum_join rfl C D w 0
    rwa [join_empty, join_empty] at this

theorem empty_blockSum (C : orthogonalGroup (Fin k) ℝ) (D : orthogonalGroup (Fin 0) ℝ) :
    blockSum (Nat.zero_add k) D C = C :=
  orthogonal_ext fun w => by
    have := blockSum_join (Nat.zero_add k) D C 0 w
    rwa [empty_join, empty_join] at this

end BlockSum

section Exchange

/-- The orthogonal matrix that exchanges two blocks of `q` and `r` coordinates after the first `p`
coordinates. -/
def exchange (p q r : ℕ) {l : ℕ} (h : p + q + r ≤ l) : orthogonalGroup (Fin l) ℝ :=
  permutationMatrix
    { toFun i := ⟨if i.1 < p then i else if i.1 < p + r then i + q else
        if i.1 < p + q + r then i - r else i, by split_ifs <;> omega⟩
      invFun i := ⟨if i.1 < p then i else if i.1 < p + q then i + r else
        if i.1 < p + q + r then i - q else i, by split_ifs <;> omega⟩
      left_inv i := Fin.ext (by dsimp only; split_ifs <;> omega)
      right_inv i := Fin.ext (by dsimp only; split_ifs <;> omega) }

theorem exchange_mulVec {p q r l : ℕ} (h : p + q + r ≤ l) (w : Fin l → ℝ) (i : Fin l) :
    ((exchange p q r h).1 *ᵥ w) i = w ⟨if i.1 < p then i else if i.1 < p + r then i + q else
        if i.1 < p + q + r then i - r else i, by split_ifs <;> omega⟩ :=
  congrFun (permMatrix_mulVec _) i

/-- `(a, b, c) ↦ (a, c, b)`. -/
theorem exchange_join {a b c k k' l : ℕ} (h₁ : a + b = k) (h₂ : k + c = l) (h₃ : a + c = k')
    (h₄ : k' + b = l) (u : Fin a → ℝ) (v : Fin b → ℝ) (w : Fin c → ℝ) :
    (exchange a b c (l := l) (by omega)).1 *ᵥ join h₂ (join h₁ u v) w =
      join h₄ (join h₃ u w) v :=
  funext fun i => (exchange_mulVec _ _ i).trans (by split_ifs <;> grind [join_apply])

/-- `(a, b, c, d) ↦ (a, c, b, d)`. -/
theorem exchange_join_join {a b c d k k' p p' l : ℕ} (h₁ : a + b = k) (h₂ : c + d = p)
    (h₃ : k + p = l) (h₄ : a + c = k') (h₅ : b + d = p') (h₆ : k' + p' = l) (u : Fin a → ℝ)
    (v : Fin b → ℝ) (w : Fin c → ℝ) (z : Fin d → ℝ) :
    (exchange a b c (l := l) (by omega)).1 *ᵥ join h₃ (join h₁ u v) (join h₂ w z) =
      join h₆ (join h₄ u w) (join h₅ v z) :=
  funext fun i => (exchange_mulVec _ _ i).trans (by grind [join_apply])

/-- `(b, c) ↦ (c, b)`. -/
theorem exchange_zero_join {b c l : ℕ} (h : b + c = l) (h' : c + b = l) (v : Fin b → ℝ)
    (w : Fin c → ℝ) : (exchange 0 b c (l := l) (by omega)).1 *ᵥ join h v w = join h' w v := by
  have := exchange_join (Nat.zero_add b) h (Nat.zero_add c) h' 0 v w
  rwa [empty_join, empty_join] at this

/-- `(b, c, d) ↦ (c, b, d)`. -/
theorem exchange_zero_join_join {b c d p p' l : ℕ} (h₂ : c + d = p) (h₃ : b + p = l)
    (h₅ : b + d = p') (h₆ : c + p' = l) (v : Fin b → ℝ) (w : Fin c → ℝ) (z : Fin d → ℝ) :
    (exchange 0 b c (l := l) (by omega)).1 *ᵥ join h₃ v (join h₂ w z) =
      join h₆ w (join h₅ v z) := by
  have := exchange_join_join (Nat.zero_add b) h₂ h₃ (Nat.zero_add c) h₅ h₆ 0 v w z
  rwa [empty_join, empty_join] at this

/-- The exchange of the two blocks in the middle, on block sums. -/
theorem exchange_mul_blockSum {a b c d k k' p p' l : ℕ} (h₁ : a + b = k) (h₂ : c + d = p)
    (h₃ : k + p = l) (h₄ : a + c = k') (h₅ : b + d = p') (h₆ : k' + p' = l)
    (A : orthogonalGroup (Fin a) ℝ) (B : orthogonalGroup (Fin b) ℝ) (C : orthogonalGroup (Fin c) ℝ)
    (D : orthogonalGroup (Fin d) ℝ) :
    exchange a b c (by omega) * blockSum h₃ (blockSum h₁ A B) (blockSum h₂ C D) =
      blockSum h₆ (blockSum h₄ A C) (blockSum h₅ B D) * exchange a b c (by omega) :=
  orthogonal_ext fun w => by
    obtain ⟨u, v, rfl⟩ := exists_join h₃ w
    obtain ⟨u, u', rfl⟩ := exists_join h₁ u
    obtain ⟨v, v', rfl⟩ := exists_join h₂ v
    simp only [mul_mulVec, blockSum_join, exchange_join_join h₁ h₂ h₃ h₄ h₅ h₆]

theorem exchange_zero_mul_blockSum {b c l : ℕ} (h : b + c = l) (h' : c + b = l)
    (B : orthogonalGroup (Fin b) ℝ) (C : orthogonalGroup (Fin c) ℝ) :
    exchange 0 b c (by omega) * blockSum h B C = blockSum h' C B * exchange 0 b c (by omega) :=
  orthogonal_ext fun w => by
    obtain ⟨u, v, rfl⟩ := exists_join h w
    simp only [mul_mulVec, blockSum_join, exchange_zero_join h h']

theorem extend_exchange {p q r k m l : ℕ} (h : p + q + r ≤ k) (h' : k + m = l) :
    extend h' (exchange p q r h) = exchange p q r (by omega) :=
  orthogonal_ext fun w => by
    obtain ⟨u, v, rfl⟩ := exists_join h' w
    rw [extend, blockSum_join, OneMemClass.coe_one, one_mulVec]
    funext i
    rw [exchange_mulVec, join_apply, join_apply]
    simp only [exchange_mulVec]
    grind

theorem mul_exchange_zero_right {l : ℕ} (C : orthogonalGroup (Fin l) ℝ) {p q : ℕ}
    (h : p + q + 0 ≤ l) : C * exchange p q 0 h = C := by
  refine (congrArg (C * ·) (orthogonal_ext fun w => funext fun i => ?_)).trans (mul_one C)
  rw [exchange_mulVec, OneMemClass.coe_one, one_mulVec]
  exact congrArg w (Fin.ext (by grind))

theorem mul_exchange_zero_mid {l : ℕ} (C : orthogonalGroup (Fin l) ℝ) {p r : ℕ}
    (h : p + 0 + r ≤ l) : C * exchange p 0 r h = C := by
  refine (congrArg (C * ·) (orthogonal_ext fun w => funext fun i => ?_)).trans (mul_one C)
  rw [exchange_mulVec, OneMemClass.coe_one, one_mulVec]
  exact congrArg w (Fin.ext (by grind))

theorem exchange_zero_mul_exchange_zero {n m k : ℕ} (h : n + m = k) (h' : m + n = k) :
    exchange 0 m n (by omega) * exchange 0 n m (l := k) (by omega) = 1 :=
  orthogonal_ext fun w => by
    obtain ⟨u, v, rfl⟩ := exists_join h w
    rw [mul_mulVec, exchange_zero_join h h', exchange_zero_join h' h, OneMemClass.coe_one,
      one_mulVec]

theorem permutationMatrix_swapBehind {n m p l : ℕ} (h : n + (m + p) = l) :
    permutationMatrix (swapBehind n p m l h) = exchange n p m (by omega) :=
  congrArg permutationMatrix (Equiv.ext fun i => Fin.ext ((swapBehind_apply h i).trans (by grind)))

theorem blockSwap_eq_exchange (n m k : ℕ) (h : n + m = k) :
    blockSwap n m k h = exchange 0 m n (by omega) :=
  congrArg permutationMatrix (Equiv.ext fun i => Fin.ext (by
    subst h
    induction i using Fin.addCases <;> simp [Nat.add_comm]))

/-- The cyclic permutation of the coordinates exchanges the first coordinate with the others. -/
theorem eq_exchange {n : ℕ} {C : orthogonalGroup (Fin (n + 1)) ℝ}
    (hC : (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = (finRotate (n + 1)).permMatrix ℝ) :
    C = exchange 0 1 n (by omega) :=
  (Subtype.ext hC : C = permutationMatrix (finRotate (n + 1))).trans
    (congrArg permutationMatrix (Equiv.ext fun i => Fin.ext ((coe_finRotate i).trans (by
      have := i.2
      simp only [Fin.ext_iff, Fin.val_last, Equiv.coe_fn_mk]
      split_ifs <;> omega))))

end Exchange

end ComplementaryLemmas.OrthogonalSmash
