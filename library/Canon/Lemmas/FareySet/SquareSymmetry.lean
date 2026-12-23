/-
Symmetries of the square: bijections of its vertices and its two triangulations.
-/
import Canon.Lemmas.FareySet.Polygon
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Symmetries of the square

The Farey set of a square is the cyclically ordered set of its four vertices, with the trivial
group.  This file collects the facts about bijections of the vertices that are needed to compute
with mapping classes of the square: the bijections that preserve the cyclic order are the four
rotations, a bijection that maps every side to itself is the identity, and the labels of the
sides of the two triangulations `FareySet.Polygon.square`.

## Main results

* `FareySet.Polygon.btw_finRotate_iff`: the rotation preserves the cyclic order.
* `FareySet.Polygon.perm_apply_eq_add_of_btw`: a bijection that preserves the cyclic order of
  the vertices of the square is a rotation.
* `FareySet.Polygon.perm_eq_one_of_map_side`: a bijection that maps every side of the square to
  itself is the identity.
* `FareySet.Polygon.perm_eq_one_of_square_label`: a bijection that preserves the indices of
  the pairs in a triangulation of the square is the identity.
-/

namespace FareySet

namespace Polygon

/-- The weak cyclic order of the vertices of a polygon is decidable. -/
@[reducible]
def btwDecidable {N : ℕ} (a b c : Fin N) : Decidable (btw a b c) :=
  decidable_of_iff _ Fin.btw_iff.symm

attribute [local instance] btwDecidable sbtwDecidable

/-- The rotation of the square by one vertex preserves the cyclic order. -/
theorem btw_finRotate_iff (a b c : Fin 4) :
    btw (finRotate 4 a) (finRotate 4 b) (finRotate 4 c) ↔ btw a b c := by
  revert a b c
  decide

/-- The reflection of the square that exchanges the vertices `1` and `3` reverses the cyclic
order. -/
theorem btw_swap_iff (a b c : Fin 4) :
    btw (Equiv.swap (1 : Fin 4) 3 a) (Equiv.swap (1 : Fin 4) 3 b) (Equiv.swap (1 : Fin 4) 3 c) ↔
      btw c b a := by
  revert a b c
  decide

/-- Four vertices of the square that occur in the cyclic order of `0`, `1`, `2`, `3` are the
translates of `0`, `1`, `2`, `3` by the first of them. -/
theorem eq_add_of_sbtw {a b c d : Fin 4} (h1 : sbtw a b c) (h2 : sbtw a c d) :
    b = 1 + a ∧ c = 2 + a ∧ d = 3 + a := by
  revert a b c d
  decide

/-- A bijection of the vertices of the square that preserves the cyclic order is a rotation. -/
theorem perm_apply_eq_add_of_btw (φ : Equiv.Perm (Fin 4))
    (h : ∀ a b c : Fin 4, btw (φ a) (φ b) (φ c) ↔ btw a b c) (x : Fin 4) : φ x = x + φ 0 := by
  have hs : ∀ a b c : Fin 4, sbtw a b c → sbtw (φ a) (φ b) (φ c) := by
    intro a b c habc
    rw [sbtw_iff_btw_not_btw] at habc ⊢
    exact ⟨(h a b c).mpr habc.1, fun hn => habc.2 ((h c b a).mp hn)⟩
  obtain ⟨h1, h2, h3⟩ := eq_add_of_sbtw (hs 0 1 2 (by decide)) (hs 0 2 3 (by decide))
  fin_cases x
  · simp
  · exact h1
  · exact h2
  · exact h3

/-- Four vertices of the square whose consecutive pairs are the sides of the square, in their
order, are `0`, `1`, `2`, `3`. -/
theorem eq_of_sides {a b c d : Fin 4} (h1 : s(a, b) = s((0 : Fin 4), 1))
    (h2 : s(b, c) = s((1 : Fin 4), 2)) (h3 : s(c, d) = s((2 : Fin 4), 3))
    (h4 : s(d, a) = s((3 : Fin 4), 0)) : a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 := by
  revert a b c d
  decide

/-- A bijection of the vertices of the square that maps every side to itself is the
identity. -/
theorem perm_eq_one_of_map_side (ψ : Equiv.Perm (Fin 4))
    (h : ∀ k : Fin 4, Sym2.map ψ s(k, k + 1) = s(k, k + 1)) : ψ = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := eq_of_sides (h 0) (h 1) (h 2) (h 3)
  ext x
  fin_cases x
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · exact congrArg Fin.val h2
  · exact congrArg Fin.val h3

/-- The side from `k` to `k + 1` has index `k` in both triangulations of the square. -/
theorem square_label_side (d : Bool) (k : Fin 4) :
    (square d).label s(k, k + 1) = some (Fin.castSucc k) := by
  rw [square_label]
  revert d k
  decide

/-- In a triangulation of the square, the only pair of vertices with the index `k < 4` is the
side from `k` to `k + 1`. -/
theorem eq_side_of_square_label (d : Bool) (k : Fin 4) (a b : Fin 4)
    (h : (square d).label s(a, b) = some (Fin.castSucc k)) : s(a, b) = s(k, k + 1) := by
  rw [square_label] at h
  revert d k a b
  decide

/-- A bijection of the vertices of the square under which every pair has the same index in a
triangulation of the square as its image in a triangulation of the square is the identity: the
four sides have four different indices. -/
theorem perm_eq_one_of_square_label (d d' : Bool) (ψ : Equiv.Perm (Fin 4))
    (h : ∀ s : Sym2 (Fin 4), (square d).label (Sym2.map ψ s) = (square d').label s) : ψ = 1 := by
  apply perm_eq_one_of_map_side
  intro k
  have h1 := h s(k, k + 1)
  rw [square_label_side, Sym2.map_mk] at h1
  exact eq_side_of_square_label d k _ _ h1

/-- The two triangulations of the square are different. -/
theorem square_true_ne_false : square true ≠ square false := by
  intro h
  have h1 := congrArg (fun T => T.label s((0 : Fin 4), 2)) h
  simp only [square_label] at h1
  revert h1
  decide

end Polygon

end FareySet
