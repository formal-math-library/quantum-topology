import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.Burau.ColouringHom

/-!
# Fox colourings of a block sum

The vectors over `ℤ/N` fixed by the Burau matrix of a braid at `t = -1` are the Fox colourings
modulo `N` of its closure.  For a block sum of two braid words such a vector is fixed exactly when
its two blocks are fixed by the two words; since the fixed vectors of a word are stable under
adding a constant vector, the block sum has `|Fix w₁| * |Fix w₂| / N` fixed vectors.  This is the
rule for the number of Fox colourings of a connected sum.

## Main results

* `Braid.mulVec_eq_self_iff_artinTuple_sr`: a vector is fixed by the Burau matrix at `t = -1` of
  a word exactly when the tuple of its reflections in the dihedral group is fixed by the word.
* `Braid.mulVec_blockSum_eq_self_iff`: the vectors fixed by a block sum.
* `Braid.fixedVecBlockSumEquiv`: they are the pairs of fixed vectors of the two words that agree
  on the common strand.
* `Braid.numFixed_blockSum`: `numFixed N (w₁ ⊕ w₂) * N = numFixed N w₁ * numFixed N w₂`.
-/

namespace Braid

open Matrix

variable {N : ℕ}

/-- A vector over `ℤ/N` is fixed by the Burau matrix at `t = -1` of the braid of a word exactly
when the tuple of the reflections `sr (c k)` of the dihedral group is fixed by the word. -/
theorem mulVec_eq_self_iff_artinTuple_sr {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (c : Fin n → ZMod N) :
    (Burau.rep (-1 : (ZMod N)ˣ) 1 n (BraidGroup.mk n (FreeGroup.mk w))).val *ᵥ c = c ↔
      artinTuple w (fun k => DihedralGroup.sr (c k)) = fun k => DihedralGroup.sr (c k) := by
  rw [artinTuple_sr]
  constructor
  · intro h
    rw [h]
  · intro h
    funext k
    exact DihedralGroup.sr.inj (congrFun h k)

variable {m n : ℕ}

/-- **The vectors fixed by a block sum.**  A vector over `ℤ/N` is fixed by the Burau matrix at
`t = -1` of the block sum of two words exactly when its two blocks are fixed by the matrices of
the two words. -/
theorem mulVec_blockSum_eq_self_iff (w₁ : List (Fin (m + 1 - 1) × Bool))
    (w₂ : List (Fin (n + 1 - 1) × Bool)) (c : Fin (m + n + 1) → ZMod N) :
    (Burau.rep (-1 : (ZMod N)ˣ) 1 (m + n + 1)
        (BraidGroup.mk (m + n + 1) (FreeGroup.mk (blockSum w₁ w₂)))).val *ᵥ c = c ↔
      (Burau.rep (-1 : (ZMod N)ˣ) 1 (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk w₁))).val *ᵥ
          tupleBlock 0 (by omega) c = tupleBlock 0 (by omega) c ∧
        (Burau.rep (-1 : (ZMod N)ˣ) 1 (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk w₂))).val *ᵥ
          tupleBlock m (by omega) c = tupleBlock m (by omega) c := by
  rw [mulVec_eq_self_iff_artinTuple_sr, mulVec_eq_self_iff_artinTuple_sr,
    mulVec_eq_self_iff_artinTuple_sr, artinTuple_blockSum_eq_self_iff]
  rfl

/-- **The fixed vectors of a block sum.**  The vectors over `ℤ/N` fixed by the Burau matrix at
`t = -1` of a block sum correspond to the pairs of a vector fixed by the first word and a vector
fixed by the second word that agree on the common strand. -/
def fixedVecBlockSumEquiv (N : ℕ) (w₁ : List (Fin (m + 1 - 1) × Bool))
    (w₂ : List (Fin (n + 1 - 1) × Bool)) :
    {c : Fin (m + n + 1) → ZMod N // (Burau.rep (-1 : (ZMod N)ˣ) 1 (m + n + 1)
        (BraidGroup.mk (m + n + 1) (FreeGroup.mk (blockSum w₁ w₂)))).val *ᵥ c = c} ≃
      {p : {c₁ : Fin (m + 1) → ZMod N // (Burau.rep (-1 : (ZMod N)ˣ) 1 (m + 1)
            (BraidGroup.mk (m + 1) (FreeGroup.mk w₁))).val *ᵥ c₁ = c₁} ×
          {c₂ : Fin (n + 1) → ZMod N // (Burau.rep (-1 : (ZMod N)ˣ) 1 (n + 1)
            (BraidGroup.mk (n + 1) (FreeGroup.mk w₂))).val *ᵥ c₂ = c₂} //
        p.1.1 (Fin.last m) = p.2.1 0} where
  toFun c := ⟨(⟨tupleBlock 0 (by omega) c.1, ((mulVec_blockSum_eq_self_iff w₁ w₂ c.1).1 c.2).1⟩,
      ⟨tupleBlock m (by omega) c.1, ((mulVec_blockSum_eq_self_iff w₁ w₂ c.1).1 c.2).2⟩),
    congrArg c.1 (Fin.ext (by simp))⟩
  invFun p := ⟨glueTuple p.1.1.1 p.1.2.1, by
    rw [mulVec_blockSum_eq_self_iff, tupleBlock_zero_glueTuple, tupleBlock_glueTuple _ _ p.2]
    exact ⟨p.1.1.2, p.1.2.2⟩⟩
  left_inv c := Subtype.ext (glueTuple_tupleBlock c.1)
  right_inv p := Subtype.ext (Prod.ext (Subtype.ext (tupleBlock_zero_glueTuple _ _))
    (Subtype.ext (tupleBlock_glueTuple _ _ p.2)))

/-- **Fox colourings of a block sum.**  The number of vectors over `ℤ/N` fixed by the Burau
matrix at `t = -1` of the block sum of two braid words, times `N`, is the product of the numbers
for the two words: every fixed vector of the second word can be moved by a constant vector so
that it agrees with a given fixed vector of the first word on the common strand. -/
theorem numFixed_blockSum (N : ℕ) (w₁ : List (Fin (m + 1 - 1) × Bool))
    (w₂ : List (Fin (n + 1 - 1) × Bool)) :
    Burau.numFixed N (BraidGroup.mk (m + n + 1) (FreeGroup.mk (blockSum w₁ w₂))) * N =
      Burau.numFixed N (BraidGroup.mk (m + 1) (FreeGroup.mk w₁)) *
        Burau.numFixed N (BraidGroup.mk (n + 1) (FreeGroup.mk w₂)) := by
  set B₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod N) :=
    (Burau.rep (-1 : (ZMod N)ˣ) 1 (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk w₁))).val with hB₁
  set B₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod N) :=
    (Burau.rep (-1 : (ZMod N)ˣ) 1 (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk w₂))).val with hB₂
  have hone : B₂ *ᵥ 1 = 1 := Burau.rep_neg_one_mulVec_one _
  let e : {p : {c₁ : Fin (m + 1) → ZMod N // B₁ *ᵥ c₁ = c₁} ×
        {c₂ : Fin (n + 1) → ZMod N // B₂ *ᵥ c₂ = c₂} // p.1.1 (Fin.last m) = p.2.1 0} × ZMod N ≃
      {c₁ : Fin (m + 1) → ZMod N // B₁ *ᵥ c₁ = c₁} ×
        {c₂ : Fin (n + 1) → ZMod N // B₂ *ᵥ c₂ = c₂} :=
    { toFun := fun q => (q.1.1.1, ⟨q.1.1.2.1 + q.2 • 1, by
        rw [mulVec_add, mulVec_smul, hone, q.1.1.2.2]⟩)
      invFun := fun p => (⟨(p.1, ⟨p.2.1 - (p.2.1 0 - p.1.1 (Fin.last m)) • 1, by
          rw [mulVec_sub, mulVec_smul, hone, p.2.2]⟩), by simp⟩,
        p.2.1 0 - p.1.1 (Fin.last m))
      left_inv := fun q => by
        obtain ⟨⟨⟨c₁, c₂⟩, hq⟩, d⟩ := q
        simp only at hq
        refine Prod.ext (Subtype.ext (Prod.ext rfl (Subtype.ext ?_))) ?_
        · funext k
          simp [hq]
        · simp [hq]
      right_inv := fun p => by
        refine Prod.ext rfl (Subtype.ext ?_)
        funext k
        simp }
  have h := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at h
  rw [Burau.numFixed, Burau.numFixed, Burau.numFixed,
    Nat.card_congr (fixedVecBlockSumEquiv N w₁ w₂)]
  exact h

end Braid
