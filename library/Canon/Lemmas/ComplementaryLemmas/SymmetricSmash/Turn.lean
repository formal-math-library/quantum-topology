import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Elements

/-!
# Moving the last letter to the end of the first block

Of `m + q + 1` letters the last one is moved in front of the middle block of `q` letters. Block
sums and exchanges commute with this bijection.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.turn`
-/

namespace ComplementaryLemmas.SymmetricSmash

variable {a b c d : ℕ}

/-- A block sum on the first block. -/
@[simp]
theorem blk_castAdd (e : Fin a ≃ Fin b) (f : Fin c ≃ Fin d) (i : Fin a) :
    blk e f (i.castAdd c) = (e i).castAdd d := by
  simp [blk]

/-- A block sum on the second block. -/
@[simp]
theorem blk_natAdd (e : Fin a ≃ Fin b) (f : Fin c ≃ Fin d) (i : Fin c) :
    blk e f (i.natAdd a) = (f i).natAdd b := by
  simp [blk]

/-- The extension by one letter on the old letters. -/
@[simp]
theorem up_castSucc (e : Fin a ≃ Fin b) (i : Fin a) : up e i.castSucc = (e i).castSucc :=
  blk_castAdd e _ i

/-- The extension by one letter on the new letter. -/
@[simp]
theorem up_last (e : Fin a ≃ Fin b) : up e (Fin.last a) = Fin.last b :=
  blk_natAdd e (Equiv.refl (Fin 1)) 0

/-- The exchange of the last two letters fixes the others. -/
@[simp]
theorem swp_castSucc_castSucc (i : Fin a) : swp a i.castSucc.castSucc = i.castSucc.castSucc :=
  blk_castAdd (Equiv.refl (Fin a)) (Equiv.swap (0 : Fin 2) 1) i

/-- The exchange of the last two letters. -/
@[simp]
theorem swp_castSucc_last : swp a (Fin.last a).castSucc = Fin.last (a + 1) :=
  (blk_natAdd (Equiv.refl (Fin a)) (Equiv.swap (0 : Fin 2) 1) 0).trans (by simp; rfl)

/-- The exchange of the last two letters. -/
@[simp]
theorem swp_last : swp a (Fin.last (a + 1)) = (Fin.last a).castSucc :=
  (blk_natAdd (Equiv.refl (Fin a)) (Equiv.swap (0 : Fin 2) 1) 1).trans (by simp; rfl)

/-- Of `m + q + 1` letters the last one is moved in front of the middle block of `q` letters. -/
def turn (m q : ℕ) : Fin (m + q + 1) ≃ Fin (m + 1 + q) :=
  (blk (Equiv.refl (Fin m)) (finAddFlip : Fin (q + 1) ≃ Fin (1 + q))).trans
    (finCongr (Nat.add_assoc m 1 q).symm)

/-- The first block stays. -/
@[simp]
theorem turn_castAdd (m q : ℕ) (i : Fin m) :
    turn m q (i.castAdd q).castSucc = i.castSucc.castAdd q :=
  Fin.ext (Eq.trans (b := (blk (Equiv.refl (Fin m)) (finAddFlip : Fin (q + 1) ≃ Fin (1 + q))
    (i.castAdd (q + 1)) : ℕ)) rfl (by rw [blk_castAdd]; rfl))

/-- The middle block moves by one. -/
@[simp]
theorem turn_natAdd (m q : ℕ) (i : Fin q) :
    turn m q (i.natAdd m).castSucc = i.natAdd (m + 1) :=
  Fin.ext ((congrArg Fin.val (blk_natAdd (Equiv.refl (Fin m)) (finAddFlip : Fin (q + 1) ≃ _)
    (i.castAdd 1))).trans (by simp; omega))

/-- The last letter moves to the end of the first block. -/
@[simp]
theorem turn_last (m q : ℕ) : turn m q (Fin.last (m + q)) = (Fin.last m).castAdd q :=
  Fin.ext ((congrArg Fin.val (blk_natAdd (Equiv.refl (Fin m)) (finAddFlip : Fin (q + 1) ≃ _)
    (Fin.natAdd q 0))).trans (by rw [finAddFlip_apply_natAdd]; simp))

/-- Bijections out of `m + q + 1` letters agree if they do on the three blocks. -/
theorem ext_blocks {m q : ℕ} {e f : Fin (m + q + 1) ≃ Fin a}
    (h₁ : ∀ i : Fin m, e (i.castAdd q).castSucc = f (i.castAdd q).castSucc)
    (h₂ : ∀ i : Fin q, e (i.natAdd m).castSucc = f (i.natAdd m).castSucc)
    (h₃ : e (Fin.last _) = f (Fin.last _)) : e = f :=
  Equiv.ext fun i => Fin.lastCases h₃ (fun i => Fin.addCases h₁ h₂ i) i

/-- Block sums commute with moving the last letter. -/
theorem up_blk_trans_turn {m m' q q' : ℕ} (δ : Fin m ≃ Fin m') (ε : Fin q ≃ Fin q') :
    (up (blk δ ε)).trans (turn m' q') = (turn m q).trans (blk (up δ) ε) :=
  ext_blocks
    (fun i => by simp only [Equiv.trans_apply, up_castSucc, blk_castAdd, turn_castAdd])
    (fun i => by simp only [Equiv.trans_apply, up_castSucc, blk_natAdd, turn_natAdd])
    (by simp only [Equiv.trans_apply, up_last, turn_last, blk_castAdd])

/-- Moving the last letter twice commutes with exchanges. -/
theorem up_turn_trans_turn (m q : ℕ) :
    ((up (turn m q)).trans (turn (m + 1) q)).trans (blk (swp m) (Equiv.refl (Fin q))) =
      (swp (m + q)).trans ((up (turn m q)).trans (turn (m + 1) q)) :=
  Equiv.ext fun i => by
    induction i using Fin.lastCases with
    | last => simp only [Equiv.trans_apply, up_last, turn_last, blk_castAdd, swp_last, up_castSucc,
        turn_castAdd]
    | cast i =>
      induction i using Fin.lastCases with
      | last => simp only [Equiv.trans_apply, up_castSucc, turn_last, turn_castAdd, blk_castAdd,
          swp_castSucc_last, up_last]
      | cast i =>
        induction i using Fin.addCases with
        | left i => simp only [Equiv.trans_apply, up_castSucc, turn_castAdd, blk_castAdd,
            swp_castSucc_castSucc]
        | right i => simp only [Equiv.trans_apply, up_castSucc, turn_natAdd, blk_natAdd,
            swp_castSucc_castSucc, Equiv.refl_apply]

/-- Exchanges commute with bijections of the other letters. -/
theorem up_up_trans_swp (e : Fin a ≃ Fin b) :
    (up (up e)).trans (swp b) = (swp a).trans (up (up e)) :=
  Equiv.ext fun i => by
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp

end ComplementaryLemmas.SymmetricSmash
