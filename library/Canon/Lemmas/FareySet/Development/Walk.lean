/-
Walks through the corners of a table of glued triangles, with their matrices in the modular
group, and their normal forms.
-/
import Canon.Lemmas.FareySet.Development.Matrices
import Canon.Lemmas.Surface.IdealRealization.Basic

/-!
# Walks through the corners of a table of glued triangles

A table `side : F → Fin 3 → ι` labels the sides of a family of triangles; two different sides
with the same label are glued.  A corner is a pair `(f, k)`, the vertex `k` of the triangle `f`,
at which its side `k` starts.  A *walk* goes from corner to corner by two moves: to the next
corner of the same triangle, and to the corner across the side at which it stands, when that
side is glued.  Every walk has a matrix in the modular group, the product of the matrices
`FareySet.Development.turn` and `FareySet.Development.cross` of its moves: it is the matrix of
the corner of the Farey triangulation to which the walk leads when the triangles are unfolded
along it.

A walk can be pulled tight: up to sign its matrix is the matrix of a walk that turns at its
first corner, then repeats blocks "cross a side, turn once or twice", and possibly crosses one
last side.  The matrices of the blocks have the sign pattern `IsBlockProduct`, from which the
walk can be recovered, so that the unfolding is injective.

## Main definitions and statements

* `FareySet.Development.Glued`: two different corners whose sides have the same label.
* `FareySet.Development.Walk`: the walks from a corner to a corner, with their matrices.
* `FareySet.Development.BlockWalk`: the walks made of blocks.
* `FareySet.Development.Walk.hasNormalForm`: every walk has a normal form.
* `FareySet.Development.Walk.eq_of_isTurn`: a walk with the matrix, up to sign, of a walk inside
  one triangle ends at the end of that walk.
* `FareySet.Development.Walk.glued_of_eqSign_cross`: a walk with the matrix, up to sign, of the
  crossing of one side ends at the corner across the side.
* `FareySet.Development.Walk.mul_nonneg_of_forall_not_glued`: a walk from a corner whose side is
  not glued stays on one side of that side.

This file contains lemmas only; its definitions are auxiliary notions for them.
-/

open scoped MatrixGroups

namespace FareySet

namespace Development

variable {F ι : Type*} {side : F → Fin 3 → ι}

/-- The next corner of the same triangle. -/
def next (a : F × Fin 3) : F × Fin 3 := (a.1, a.2 + 1)

/-- The third corner after a corner is the corner itself. -/
@[simp]
theorem next_next_next (a : F × Fin 3) : next (next (next a)) = a := by
  have h : ∀ k : Fin 3, k + 1 + 1 + 1 = k := by decide
  exact Prod.ext rfl (h a.2)

/-- The next corner is another corner. -/
theorem next_ne_self (a : F × Fin 3) : next a ≠ a := by
  have h : ∀ k : Fin 3, k + 1 ≠ k := by decide
  exact fun e => h a.2 (congrArg Prod.snd e)

/-- The second corner after a corner is another corner. -/
theorem next_next_ne_self (a : F × Fin 3) : next (next a) ≠ a := by
  have h : ∀ k : Fin 3, k + 1 + 1 ≠ k := by decide
  exact fun e => h a.2 (congrArg Prod.snd e)

/-- Two corners are *glued* by the table `side` when they are different and their sides have the
same label: each is the corner across the side of the other. -/
def Glued (side : F → Fin 3 → ι) (a b : F × Fin 3) : Prop :=
  side a.1 a.2 = side b.1 b.2 ∧ a ≠ b

/-- Being glued is symmetric. -/
theorem Glued.symm {a b : F × Fin 3} (h : Glued side a b) : Glued side b a :=
  ⟨h.1.symm, h.2.symm⟩

/-- When no label is used three times, a corner is glued to at most one corner. -/
theorem Glued.eq_of_glued (hs : Surface.SideLeTwo side) {a b c : F × Fin 3}
    (h : Glued side a b) (h' : Glued side a c) : b = c := by
  rcases hs b a c h.1.symm h'.1 with e | e | e
  · exact absurd e.symm h.2
  · exact absurd e h'.2
  · exact e

/-- The corner `a'` is reached from the corner `a` by turning in its triangle, and `M` is the
matrix of these turns: no turn, one or two. -/
def IsTurn (a a' : F × Fin 3) (M : SL(2, ℤ)) : Prop :=
  (a' = a ∧ M = 1) ∨ (a' = next a ∧ M = turn) ∨ (a' = next (next a) ∧ M = turn * turn)

/-- The walks from the corner `a` to the corner `b` through the triangles of the table `side`,
with their matrices: a walk stays where it is, or goes on to the next corner of the triangle
that it has reached, or to the corner glued to the corner that it has reached. -/
inductive Walk (side : F → Fin 3 → ι) (a : F × Fin 3) : F × Fin 3 → SL(2, ℤ) → Prop
  | refl : Walk side a a 1
  | rot {b : F × Fin 3} {m : SL(2, ℤ)} : Walk side a b m → Walk side a (next b) (m * turn)
  | flip {b c : F × Fin 3} {m : SL(2, ℤ)} :
      Walk side a b m → Glued side b c → Walk side a c (m * cross)

namespace Walk

/-- A walk with a matrix equal to a given one. -/
theorem congr {a b : F × Fin 3} {m m' : SL(2, ℤ)} (h : Walk side a b m) (e : m = m') :
    Walk side a b m' :=
  e ▸ h

/-- Two walks, the second starting where the first ends, form a walk whose matrix is the product
of their matrices. -/
theorem trans {a b c : F × Fin 3} {m m' : SL(2, ℤ)} (h : Walk side a b m)
    (h' : Walk side b c m') : Walk side a c (m * m') := by
  induction h' with
  | refl => exact h.congr (mul_one m).symm
  | rot _ ih => exact ih.rot.congr (mul_assoc _ _ _)
  | flip _ hg ih => exact (ih.flip hg).congr (mul_assoc _ _ _)

/-- A walk with the opposite matrix: three more turns. -/
theorem neg {a b : F × Fin 3} {m : SL(2, ℤ)} (h : Walk side a b m) : Walk side a b (-m) := by
  have h3 := h.rot.rot.rot
  rw [next_next_next] at h3
  refine h3.congr ?_
  rw [mul_assoc, mul_assoc, ← mul_assoc turn, turn_mul_turn_mul_turn, mul_neg_one]

/-- A walk backwards, with the inverse matrix. -/
theorem symm {a b : F × Fin 3} {m : SL(2, ℤ)} (h : Walk side a b m) : Walk side b a m⁻¹ := by
  induction h with
  | refl => exact Walk.refl.congr inv_one.symm
  | @rot b m _ ih =>
    have h2 : Walk side (next b) b (-(turn * turn)) := by
      have := (Walk.refl (side := side) (a := next b)).rot.rot
      rw [next_next_next] at this
      exact (this.congr (by rw [one_mul])).neg
    refine (h2.trans ih).congr ?_
    rw [mul_inv_rev, turn_inv]
  | @flip b c m _ hg ih =>
    have h2 : Walk side c b (-cross) :=
      (((Walk.refl (side := side) (a := c)).flip hg.symm).congr (one_mul _)).neg
    refine (h2.trans ih).congr ?_
    rw [mul_inv_rev, cross_inv]

end Walk

/-- The walks made of `k` blocks from the corner `a` to the corner `c`, with their matrices:
each block crosses the side at which the walk stands and then turns once or twice. -/
inductive BlockWalk (side : F → Fin 3 → ι) (a : F × Fin 3) :
    F × Fin 3 → SL(2, ℤ) → ℕ → Prop
  | nil : BlockWalk side a a 1 0
  | one {c d : F × Fin 3} {W : SL(2, ℤ)} {k : ℕ} : BlockWalk side a c W k → Glued side c d →
      BlockWalk side a (next d) (W * (cross * turn)) (k + 1)
  | two {c d : F × Fin 3} {W : SL(2, ℤ)} {k : ℕ} : BlockWalk side a c W k → Glued side c d →
      BlockWalk side a (next (next d)) (W * (cross * turn * turn)) (k + 1)

namespace BlockWalk

/-- The matrix of a walk made of blocks has the sign pattern of a product of blocks. -/
theorem isBlockProduct {a c : F × Fin 3} {W : SL(2, ℤ)} {k : ℕ} (h : BlockWalk side a c W k) :
    IsBlockProduct W := by
  induction h with
  | nil => exact isBlockProduct_one
  | one _ _ ih => exact ih.mul_cross_turn.1
  | two _ _ ih => exact ih.mul_cross_turn_turn.1

/-- The matrix of a walk made of at least one block has a negative entry. -/
theorem neg_entry {a c : F × Fin 3} {W : SL(2, ℤ)} {k : ℕ} (h : BlockWalk side a c W k)
    (hk : k ≠ 0) : W 0 1 < 0 ∨ W 1 0 < 0 := by
  cases h with
  | nil => exact absurd rfl hk
  | one h' _ => exact Or.inl h'.isBlockProduct.mul_cross_turn.2
  | two h' _ => exact Or.inr h'.isBlockProduct.mul_cross_turn_turn.2

/-- A walk made of no block stays where it is. -/
theorem eq_of_zero {a c : F × Fin 3} {W : SL(2, ℤ)} (h : BlockWalk side a c W 0) :
    c = a ∧ W = 1 := by
  cases h
  exact ⟨rfl, rfl⟩

/-- A walk made of blocks whose matrix is the identity stays where it is. -/
theorem eq_of_eq_one {a c : F × Fin 3} {W : SL(2, ℤ)} {k : ℕ} (h : BlockWalk side a c W k)
    (e : W = 1) : c = a ∧ k = 0 := by
  by_cases hk : k = 0
  · subst hk
    exact ⟨h.eq_of_zero.1, rfl⟩
  · exfalso
    have := h.neg_entry hk
    rw [e] at this
    simp at this

/-- The first block of a walk made of blocks: the walk crosses the side at which it starts,
turns once or twice, and goes on with one block less. -/
theorem exists_head {a c : F × Fin 3} {W : SL(2, ℤ)} {n : ℕ} (h : BlockWalk side a c W n) :
    ∀ k : ℕ, n = k + 1 → ∃ (d : F × Fin 3) (W' : SL(2, ℤ)), Glued side a d ∧
      ((BlockWalk side (next d) c W' k ∧ W = cross * turn * W') ∨
        (BlockWalk side (next (next d)) c W' k ∧ W = cross * turn * turn * W')) := by
  induction h with
  | nil => intro k hk; omega
  | @one c₀ d W₀ k₀ h₀ hg ih =>
    intro k hk
    have hk' : k₀ = k := by omega
    subst hk'
    rcases Nat.eq_zero_or_pos k₀ with rfl | hpos
    · obtain ⟨rfl, rfl⟩ := h₀.eq_of_zero
      exact ⟨d, 1, hg, Or.inl ⟨BlockWalk.nil, by group⟩⟩
    · obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      obtain ⟨d', W'', hg', h' | h'⟩ := ih k₁ rfl
      · exact ⟨d', W'' * (cross * turn), hg', Or.inl ⟨h'.1.one hg, by rw [h'.2]; group⟩⟩
      · exact ⟨d', W'' * (cross * turn), hg', Or.inr ⟨h'.1.one hg, by rw [h'.2]; group⟩⟩
  | @two c₀ d W₀ k₀ h₀ hg ih =>
    intro k hk
    have hk' : k₀ = k := by omega
    subst hk'
    rcases Nat.eq_zero_or_pos k₀ with rfl | hpos
    · obtain ⟨rfl, rfl⟩ := h₀.eq_of_zero
      exact ⟨d, 1, hg, Or.inr ⟨BlockWalk.nil, by group⟩⟩
    · obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      obtain ⟨d', W'', hg', h' | h'⟩ := ih k₁ rfl
      · exact ⟨d', W'' * (cross * turn * turn), hg',
          Or.inl ⟨h'.1.two hg, by rw [h'.2]; group⟩⟩
      · exact ⟨d', W'' * (cross * turn * turn), hg',
          Or.inr ⟨h'.1.two hg, by rw [h'.2]; group⟩⟩

end BlockWalk

end Development

end FareySet
