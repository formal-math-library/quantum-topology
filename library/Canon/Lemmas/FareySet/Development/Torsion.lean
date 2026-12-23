/-
Closed walks through the corners of a table of glued triangles have matrices of infinite order.
-/
import Canon.Lemmas.FareySet.Development.NormalForm

/-!
# Closed walks have no torsion

The matrices of the closed walks at a corner of a table of glued triangles
(`FareySet.Development.Walk`) form a subgroup of the modular group: the group of the deck
transformations of the unfolding of the table into the Farey triangulation.  This file shows
that it acts on the cusps without torsion: a closed walk whose matrix has a power equal to the
identity or its opposite has the identity or its opposite for matrix.

The proof pulls a closed walk tight as a loop.  In normal form the walk turns, then repeats
blocks "cross a side, turn once or twice", then possibly crosses a last side.  Moving the base
corner along the loop conjugates the matrix; either the loop becomes a product of blocks, which
has infinite order because its trace is at least `2`
(`FareySet.Development.IsBlockProduct.not_isTorsion`), or its first and last moves cancel and
the number of blocks drops.

## Main statements

* `FareySet.Development.Walk.eqSign_one_of_isTorsion`
-/

open scoped MatrixGroups

namespace FareySet

namespace Development

variable {F ι : Type*} {side : F → Fin 3 → ι}

/-- The two forms of a closed walk in normal form, by induction on the number `k` of blocks: a
loop made of turns and `k` blocks has a matrix of infinite order up to sign or equal to the
identity up to sign; a loop made of `k` blocks and the crossing of a last side has a matrix of
infinite order up to sign. -/
theorem isTorsion_blockWalk_aux (hs : Surface.SideLeTwo side) (k : ℕ) :
    (∀ (a a' : F × Fin 3) (M W : SL(2, ℤ)), IsTurn a a' M → BlockWalk side a' a W k →
        IsTorsion (M * W) → EqSign (M * W) 1) ∧
      ∀ (b c : F × Fin 3) (W : SL(2, ℤ)), BlockWalk side b c W k → Glued side c b →
        ¬ IsTorsion (W * cross) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    constructor
    · intro a a' M W hM hW ht
      cases hW with
      | nil =>
        rcases hM with ⟨-, rfl⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact .of_eq (mul_one 1)
        · exact absurd e.symm (next_ne_self _)
        · exact absurd e.symm (next_next_ne_self _)
      | @one c₀ d W₀ k₀ h₀ hg =>
        exfalso
        rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [one_mul] at ht
          exact (h₀.one hg).isBlockProduct.not_isTorsion
            ((h₀.one hg).neg_entry (Nat.succ_ne_zero _)) ht
        · have e : turn⁻¹ * (turn * (W₀ * (cross * turn))) * turn =
              W₀ * (cross * turn * turn) := by group
          have ht' := (isTorsion_conj (g := turn)).mpr ht
          rw [e] at ht'
          exact (h₀.two hg).isBlockProduct.not_isTorsion
            ((h₀.two hg).neg_entry (Nat.succ_ne_zero _)) ht'
        · have e : (turn * turn)⁻¹ * (turn * turn * (W₀ * (cross * turn))) * (turn * turn) =
              -(W₀ * cross) := by
            have e' : (turn * turn)⁻¹ * (turn * turn * (W₀ * (cross * turn))) * (turn * turn) =
                W₀ * cross * (turn * turn * turn) := by group
            rw [e', turn_mul_turn_mul_turn, mul_neg_one]
          have ht' := (isTorsion_conj (g := turn * turn)).mpr ht
          rw [e] at ht'
          rw [next_next_next] at h₀
          exact (ih k₀ (Nat.lt_succ_self _)).2 d c₀ W₀ h₀ hg (isTorsion_neg.mp ht')
      | @two c₀ d W₀ k₀ h₀ hg =>
        exfalso
        rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [one_mul] at ht
          exact (h₀.two hg).isBlockProduct.not_isTorsion
            ((h₀.two hg).neg_entry (Nat.succ_ne_zero _)) ht
        · have e : turn⁻¹ * (turn * (W₀ * (cross * turn * turn))) * turn = -(W₀ * cross) := by
            have e' : turn⁻¹ * (turn * (W₀ * (cross * turn * turn))) * turn =
                W₀ * cross * (turn * turn * turn) := by group
            rw [e', turn_mul_turn_mul_turn, mul_neg_one]
          have ht' := (isTorsion_conj (g := turn)).mpr ht
          rw [e] at ht'
          rw [next_next_next] at h₀
          exact (ih k₀ (Nat.lt_succ_self _)).2 d c₀ W₀ h₀ hg (isTorsion_neg.mp ht')
        · have e : (turn * turn)⁻¹ * (turn * turn * (W₀ * (cross * turn * turn))) *
              (turn * turn) = -(W₀ * (cross * turn)) := by
            have e' : (turn * turn)⁻¹ * (turn * turn * (W₀ * (cross * turn * turn))) *
                (turn * turn) = W₀ * cross * (turn * turn * turn) * turn := by group
            rw [e', turn_mul_turn_mul_turn, mul_neg_one, neg_mul, mul_assoc]
          have ht' := (isTorsion_conj (g := turn * turn)).mpr ht
          rw [e] at ht'
          exact (h₀.one hg).isBlockProduct.not_isTorsion
            ((h₀.one hg).neg_entry (Nat.succ_ne_zero _)) (isTorsion_neg.mp ht')
    · intro b c W hW hg ht
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · obtain ⟨rfl, -⟩ := hW.eq_of_zero
        exact hg.2 rfl
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        obtain ⟨d, W', hbd, h'⟩ := hW.exists_head k' rfl
        obtain rfl : d = c := hbd.eq_of_glued hs hg.symm
        rcases h' with ⟨h', rfl⟩ | ⟨h', rfl⟩
        · have e : cross⁻¹ * (cross * turn * W' * cross) * cross = -(turn * W') := by
            have e' : cross⁻¹ * (cross * turn * W' * cross) * cross =
                turn * W' * (cross * cross) := by group
            rw [e', cross_mul_cross, mul_neg_one]
          have ht' := (isTorsion_conj (g := cross)).mpr ht
          rw [e] at ht'
          have h1 := (ih k' (Nat.lt_succ_self _)).1 d (next d) turn W'
            (Or.inr (Or.inl ⟨rfl, rfl⟩)) h' (isTorsion_neg.mp ht')
          exact next_ne_self d (IsTurn.eq_of_eqSign (Or.inr (Or.inl ⟨rfl, rfl⟩))
            (Or.inl ⟨rfl, rfl⟩) h'.isBlockProduct h1).2
        · have e : cross⁻¹ * (cross * turn * turn * W' * cross) * cross =
              -(turn * turn * W') := by
            have e' : cross⁻¹ * (cross * turn * turn * W' * cross) * cross =
                turn * turn * W' * (cross * cross) := by group
            rw [e', cross_mul_cross, mul_neg_one]
          have ht' := (isTorsion_conj (g := cross)).mpr ht
          rw [e] at ht'
          have h1 := (ih k' (Nat.lt_succ_self _)).1 d (next (next d)) (turn * turn) W'
            (Or.inr (Or.inr ⟨rfl, rfl⟩)) h' (isTorsion_neg.mp ht')
          exact next_next_ne_self d (IsTurn.eq_of_eqSign (Or.inr (Or.inr ⟨rfl, rfl⟩))
            (Or.inl ⟨rfl, rfl⟩) h'.isBlockProduct h1).2

/-- **Closed walks have no torsion.**  If the matrix of a closed walk has a power with positive
exponent equal to the identity or its opposite, then it is the identity or its opposite. -/
theorem Walk.eqSign_one_of_isTorsion (hs : Surface.SideLeTwo side) {a : F × Fin 3}
    {h : SL(2, ℤ)} (hw : Walk side a a h) (ht : IsTorsion h) : EqSign h 1 := by
  obtain ⟨a', c, M, W, k, hM, hW, ⟨rfl, hm⟩ | ⟨hg, hm⟩⟩ := hw.hasNormalForm hs
  · exact hm.trans ((isTorsion_blockWalk_aux hs k).1 _ a' M W hM hW (hm.isTorsion ht))
  · exfalso
    have ht' : IsTorsion (M * W * cross) := hm.isTorsion ht
    rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [one_mul] at ht'
      exact (isTorsion_blockWalk_aux hs k).2 _ c W hW hg ht'
    · have e : turn⁻¹ * (turn * W * cross) * turn = W * (cross * turn) := by group
      have ht'' := (isTorsion_conj (g := turn)).mpr ht'
      rw [e] at ht''
      exact hW.isBlockProduct.mul_cross_turn.1.not_isTorsion
        (Or.inl hW.isBlockProduct.mul_cross_turn.2) ht''
    · have e : (turn * turn)⁻¹ * (turn * turn * W * cross) * (turn * turn) =
          W * (cross * turn * turn) := by group
      have ht'' := (isTorsion_conj (g := turn * turn)).mpr ht'
      rw [e] at ht''
      exact hW.isBlockProduct.mul_cross_turn_turn.1.not_isTorsion
        (Or.inr hW.isBlockProduct.mul_cross_turn_turn.2) ht''

end Development

end FareySet
