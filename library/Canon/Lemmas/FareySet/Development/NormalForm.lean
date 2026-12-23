/-
Normal forms of the walks through the corners of a table of glued triangles: the unfolding into
the Farey triangulation is injective, and closed walks have matrices of infinite order.
-/
import Canon.Lemmas.FareySet.Development.Walk

/-!
# Normal forms of walks

Every walk through the corners of a table of glued triangles
(`FareySet.Development.Walk`) has, up to sign, the matrix of a walk in *normal form*: turns at
the first corner, then blocks "cross a side, turn once or twice"
(`FareySet.Development.BlockWalk`), then possibly the crossing of one last side.  The matrix of
the blocks has positive diagonal and nonpositive off-diagonal entries
(`FareySet.Development.IsBlockProduct`), and comparing signs gives the facts about the unfolding
of the table into the Farey triangulation that make it the universal cover:

* a walk whose matrix is, up to sign, the matrix of turns inside one triangle ends where these
  turns end, and one whose matrix is, up to sign, the matrix of the crossing of a side ends at
  the corner across the side at which it started (the unfolding is injective);
* a walk that starts at a corner whose side is not glued unfolds on one side of that side;
* a closed walk whose matrix has finite order up to sign has the identity or its opposite for
  matrix (the group of the closed walks acts on the cusps without torsion).

## Main statements

* `FareySet.Development.Walk.hasNormalForm`
* `FareySet.Development.Walk.eq_of_isTurn`
* `FareySet.Development.Walk.glued_of_eqSign_cross`
* `FareySet.Development.Walk.mul_nonneg_of_forall_not_glued`
* `FareySet.Development.Walk.eqSign_one_of_isTorsion`

This file contains lemmas only; its definitions are auxiliary notions for them.
-/

open scoped MatrixGroups

namespace FareySet

namespace Development

variable {F ι : Type*} {side : F → Fin 3 → ι}

/-- Two matrices of the modular group are equal up to sign: they act in the same way on the
cusps. -/
def EqSign (m m' : SL(2, ℤ)) : Prop := m = m' ∨ m = -m'

namespace EqSign

/-- Equal matrices are equal up to sign. -/
theorem of_eq {m m' : SL(2, ℤ)} (e : m = m') : EqSign m m' := Or.inl e

/-- Opposite matrices are equal up to sign. -/
theorem of_eq_neg {m m' : SL(2, ℤ)} (e : m = -m') : EqSign m m' := Or.inr e

/-- Equality up to sign is symmetric. -/
theorem symm {m m' : SL(2, ℤ)} (h : EqSign m m') : EqSign m' m := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

/-- Equality up to sign is transitive. -/
theorem trans {m m' m'' : SL(2, ℤ)} (h : EqSign m m') (h' : EqSign m' m'') : EqSign m m'' := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)

/-- Equality up to sign is kept by multiplication on the right. -/
theorem mul_right {m m' : SL(2, ℤ)} (h : EqSign m m') (g : SL(2, ℤ)) :
    EqSign (m * g) (m' * g) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_mul _ _)

/-- A matrix equal up to sign to a matrix of finite order up to sign has finite order up to
sign. -/
theorem isTorsion {m m' : SL(2, ℤ)} (h : EqSign m m') (ht : IsTorsion m) : IsTorsion m' := by
  rcases h with rfl | rfl
  · exact ht
  · exact isTorsion_neg.mp ht

end EqSign

/-! ### Comparison of signs -/

/-- Turns followed by a product of blocks have, up to sign, the matrix of turns only when there
is no block and the turns are the same. -/
theorem IsTurn.eq_of_eqSign {a a' b' : F × Fin 3} {M N W : SL(2, ℤ)} (hM : IsTurn a a' M)
    (hN : IsTurn a b' N) (hW : IsBlockProduct W) (h : EqSign (M * W) N) :
    W = 1 ∧ a' = b' := by
  obtain ⟨h00, h11, h01, h10⟩ := hW
  rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h with h | h <;>
  obtain ⟨e00, e01, e10, e11⟩ := apply_eq_of_eq h <;>
  simp only [mul_apply_zero_zero, mul_apply_zero_one, mul_apply_one_zero, mul_apply_one_one,
    turn_apply_zero_zero, turn_apply_zero_one, turn_apply_one_zero, turn_apply_one_one,
    neg_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
    Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true] at e00 e01 e10 e11 <;>
  first
    | (exfalso; omega)
    | exact ⟨ext_apply (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega), rfl⟩

/-- Turns followed by a product of blocks and the crossing of a side never have, up to sign, the
matrix of turns. -/
theorem IsTurn.not_eqSign_mul_cross {a a' b' : F × Fin 3} {M N W : SL(2, ℤ)}
    (hM : IsTurn a a' M) (hN : IsTurn a b' N) (hW : IsBlockProduct W) :
    ¬ EqSign (M * W * cross) N := by
  intro h
  obtain ⟨h00, h11, h01, h10⟩ := hW
  rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h with h | h <;>
  obtain ⟨e00, e01, e10, e11⟩ := apply_eq_of_eq h <;>
  simp only [mul_apply_zero_zero, mul_apply_zero_one, mul_apply_one_zero, mul_apply_one_one,
    turn_apply_zero_zero, turn_apply_zero_one, turn_apply_one_zero, turn_apply_one_one,
    cross_apply_zero_zero, cross_apply_zero_one, cross_apply_one_zero, cross_apply_one_one,
    neg_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
    Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true] at e00 e01 e10 e11 <;>
  omega

/-- Turns followed by a product of blocks never have, up to sign, the matrix of the crossing of
a side. -/
theorem IsTurn.not_eqSign_cross {a a' : F × Fin 3} {M W : SL(2, ℤ)} (hM : IsTurn a a' M)
    (hW : IsBlockProduct W) : ¬ EqSign (M * W) cross := by
  intro h
  obtain ⟨h00, h11, h01, h10⟩ := hW
  rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h with h | h <;>
  obtain ⟨e00, e01, e10, e11⟩ := apply_eq_of_eq h <;>
  simp only [mul_apply_zero_zero, mul_apply_zero_one, mul_apply_one_zero, mul_apply_one_one,
    turn_apply_zero_zero, turn_apply_zero_one, turn_apply_one_zero, turn_apply_one_one,
    cross_apply_zero_zero, cross_apply_zero_one, cross_apply_one_zero, cross_apply_one_one,
    neg_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
    Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true] at e00 e01 e10 e11 <;>
  omega

/-! ### Normal forms -/

/-- The matrix `m` is, up to sign, the matrix of a walk in normal form from the corner `a` to
the corner `b`: turns at `a`, then blocks, then possibly the crossing of one last side. -/
def HasNormalForm (side : F → Fin 3 → ι) (a b : F × Fin 3) (m : SL(2, ℤ)) : Prop :=
  ∃ (a' c : F × Fin 3) (M W : SL(2, ℤ)) (k : ℕ), IsTurn a a' M ∧ BlockWalk side a' c W k ∧
    ((c = b ∧ EqSign m (M * W)) ∨ (Glued side c b ∧ EqSign m (M * W * cross)))

/-- **Every walk has a normal form.** -/
theorem Walk.hasNormalForm (hs : Surface.SideLeTwo side) {a b : F × Fin 3} {m : SL(2, ℤ)}
    (h : Walk side a b m) : HasNormalForm side a b m := by
  induction h with
  | refl =>
    exact ⟨a, a, 1, 1, 0, Or.inl ⟨rfl, rfl⟩, BlockWalk.nil, Or.inl ⟨rfl, .of_eq (mul_one 1).symm⟩⟩
  | @rot b m _ ih =>
    obtain ⟨a', c, M, W, k, hM, hW, ⟨rfl, hm⟩ | ⟨hg, hm⟩⟩ := ih
    · cases hW with
      | nil =>
        rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨next a', next a', turn, 1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩), BlockWalk.nil,
            Or.inl ⟨rfl, (hm.mul_right turn).trans (.of_eq ?_)⟩⟩
          rw [mul_one, mul_one, one_mul]
        · refine ⟨next (next a), next (next a), turn * turn, 1, 0,
            Or.inr (Or.inr ⟨rfl, rfl⟩), BlockWalk.nil,
            Or.inl ⟨rfl, (hm.mul_right turn).trans (.of_eq ?_)⟩⟩
          rw [mul_one, mul_one]
        · have e : turn * turn * 1 * turn = -(1 * 1) := by
            rw [mul_one, mul_one, turn_mul_turn_mul_turn]
          exact ⟨a, a, 1, 1, 0, Or.inl ⟨rfl, rfl⟩, BlockWalk.nil,
            Or.inl ⟨(next_next_next a).symm, (hm.mul_right turn).trans (.of_eq_neg e)⟩⟩
      | @one c₀ d W₀ k₀ h₀ hg =>
        refine ⟨a', next (next d), M, W₀ * (cross * turn * turn), k₀ + 1, hM, h₀.two hg,
          Or.inl ⟨rfl, (hm.mul_right turn).trans (.of_eq ?_)⟩⟩
        group
      | @two c₀ d W₀ k₀ h₀ hg =>
        have e : M * (W₀ * (cross * turn * turn)) * turn = -(M * W₀ * cross) := by
          have e' : M * (W₀ * (cross * turn * turn)) * turn =
              M * W₀ * cross * (turn * turn * turn) := by group
          rw [e', turn_mul_turn_mul_turn, mul_neg_one]
        exact ⟨a', c₀, M, W₀, k₀, hM, h₀, Or.inr ⟨by rwa [next_next_next],
          (hm.mul_right turn).trans (.of_eq_neg e)⟩⟩
    · refine ⟨a', next b, M, W * (cross * turn), k + 1, hM, hW.one hg,
        Or.inl ⟨rfl, (hm.mul_right turn).trans (.of_eq ?_)⟩⟩
      group
  | @flip b b' m _ hbb' ih =>
    obtain ⟨a', c, M, W, k, hM, hW, ⟨rfl, hm⟩ | ⟨hg, hm⟩⟩ := ih
    · exact ⟨a', c, M, W, k, hM, hW, Or.inr ⟨hbb', hm.mul_right cross⟩⟩
    · have hc : c = b' := hg.symm.eq_of_glued hs hbb'
      have e : M * W * cross * cross = -(M * W) := by
        rw [mul_assoc, cross_mul_cross, mul_neg_one]
      exact ⟨a', c, M, W, k, hM, hW, Or.inl ⟨hc, (hm.mul_right cross).trans (.of_eq_neg e)⟩⟩

/-! ### The unfolding is injective -/

/-- **A walk with the matrix of turns ends where the turns end**: if the matrix of a walk from
`a` to `b` is, up to sign, the matrix of turns from `a` to `b'` inside one triangle, then
`b = b'`. -/
theorem Walk.eq_of_isTurn (hs : Surface.SideLeTwo side) {a b b' : F × Fin 3} {m N : SL(2, ℤ)}
    (h : Walk side a b m) (hN : IsTurn a b' N) (e : EqSign m N) : b = b' := by
  obtain ⟨a', c, M, W, k, hM, hW, ⟨rfl, hm⟩ | ⟨hg, hm⟩⟩ := h.hasNormalForm hs
  · obtain ⟨hW1, rfl⟩ := hM.eq_of_eqSign hN hW.isBlockProduct (hm.symm.trans e)
    exact (hW.eq_of_eq_one hW1).1
  · exact absurd (hm.symm.trans e) (hM.not_eqSign_mul_cross hN hW.isBlockProduct)

/-- A walk whose matrix is the identity up to sign is closed. -/
theorem Walk.eq_of_eqSign_one (hs : Surface.SideLeTwo side) {a b : F × Fin 3} {m : SL(2, ℤ)}
    (h : Walk side a b m) (e : EqSign m 1) : b = a :=
  h.eq_of_isTurn hs (Or.inl ⟨rfl, rfl⟩) e

/-- **A walk with the matrix of the crossing of a side ends across that side**: if the matrix
of a walk from `a` to `b` is `cross` up to sign, then `b` is glued to `a`. -/
theorem Walk.glued_of_eqSign_cross (hs : Surface.SideLeTwo side) {a b : F × Fin 3}
    {m : SL(2, ℤ)} (h : Walk side a b m) (e : EqSign m cross) : Glued side a b := by
  obtain ⟨a', c, M, W, k, hM, hW, ⟨rfl, hm⟩ | ⟨hg, hm⟩⟩ := h.hasNormalForm hs
  · exact absurd (hm.symm.trans e) (hM.not_eqSign_cross hW.isBlockProduct)
  · have h1 : EqSign (M * W) 1 := by
      have h2 := ((hm.symm.trans e).mul_right cross⁻¹)
      rwa [mul_inv_cancel_right, mul_inv_cancel] at h2
    obtain ⟨hW1, rfl⟩ := hM.eq_of_eqSign (Or.inl ⟨rfl, rfl⟩) hW.isBlockProduct h1
    obtain ⟨rfl, -⟩ := hW.eq_of_eq_one hW1
    exact hg

/-! ### Walks from a side that is not glued -/

/-- A matrix and its opposite have the same product of the entries of the first column. -/
theorem mul_eq_of_eqSign {m m' : SL(2, ℤ)} (h : EqSign m m') :
    m 0 0 * m 1 0 = m' 0 0 * m' 1 0 := by
  rcases h with rfl | rfl
  · rfl
  · rw [neg_apply, neg_apply, neg_mul_neg]

/-- One or two turns followed by a matrix whose first column has entries of opposite signs, one
of them not zero, give a matrix whose first column has no entries of opposite signs. -/
theorem mul_nonneg_turn_mul (X : SL(2, ℤ))
    (hX : (1 ≤ X 0 0 ∧ X 1 0 ≤ 0) ∨ (X 0 0 ≤ 0 ∧ 1 ≤ X 1 0)) :
    0 ≤ (turn * X) 0 0 * (turn * X) 1 0 ∧
      0 ≤ (turn * turn * X) 0 0 * (turn * turn * X) 1 0 := by
  simp only [mul_apply_zero_zero, mul_apply_zero_one, mul_apply_one_zero, mul_apply_one_one,
    turn_apply_zero_zero, turn_apply_zero_one, turn_apply_one_zero, turn_apply_one_one]
  constructor <;> rcases hX with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

/-- **A walk from a corner whose side is not glued stays on one side of it**: the two entries of
the first column of its matrix, the homogeneous coordinates of the cusp to which the walk leads,
do not have opposite signs. -/
theorem Walk.mul_nonneg_of_forall_not_glued (hs : Surface.SideLeTwo side) {a b : F × Fin 3}
    {m : SL(2, ℤ)} (ha : ∀ c, ¬ Glued side a c) (h : Walk side a b m) :
    0 ≤ m 0 0 * m 1 0 := by
  obtain ⟨a', c, M, W, k, hM, hW, hcase⟩ := h.hasNormalForm hs
  obtain ⟨h00, h11, h01, h10⟩ := hW.isBlockProduct
  -- the first column of the blocks, and of the blocks followed by a crossing
  have hX : ∃ X : SL(2, ℤ), EqSign m (M * X) ∧
      ((1 ≤ X 0 0 ∧ X 1 0 ≤ 0) ∨ (X 0 0 ≤ 0 ∧ 1 ≤ X 1 0)) := by
    rcases hcase with ⟨-, hm⟩ | ⟨-, hm⟩
    · exact ⟨W, hm, Or.inl ⟨h00, h10⟩⟩
    · refine ⟨W * cross, hm.trans (.of_eq (mul_assoc _ _ _)), Or.inr ⟨?_, ?_⟩⟩
      · simpa [mul_apply_zero_zero] using h01
      · simpa [mul_apply_one_zero] using h11
  rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hk : k = 0 := by
      by_contra hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      obtain ⟨d, -, hd, -⟩ := hW.exists_head k' rfl
      exact ha d hd
    subst hk
    obtain ⟨rfl, rfl⟩ := hW.eq_of_zero
    rcases hcase with ⟨rfl, hm⟩ | ⟨hg, -⟩
    · rw [mul_eq_of_eqSign hm]
      simp
    · exact absurd hg (ha b)
  · obtain ⟨X, hm, hX⟩ := hX
    rw [mul_eq_of_eqSign hm]
    exact (mul_nonneg_turn_mul X hX).1
  · obtain ⟨X, hm, hX⟩ := hX
    rw [mul_eq_of_eqSign hm]
    exact (mul_nonneg_turn_mul X hX).2

end Development

end FareySet
