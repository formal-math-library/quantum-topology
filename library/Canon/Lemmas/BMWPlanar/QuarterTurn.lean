/-
The two quarter turns of a label of the planar algebra BMW have the same class.
-/
import Canon.Lemmas.BMWPlanar.ClosedString
import Canon.Lemmas.BMWPlanar.Programs

/-!
# The two quarter turns of a label

A label of the planar algebra BMW placed on two strings with a shaded region on their left is
turned by a quarter turn.  Turned clockwise it stands between a cap on its right and a cup on its
left; turned counter-clockwise it stands between a cap on its left and a cup on its right.  The
two differ by a half turn of the box, which relation (i) allows: in every planar algebra
presented by a set of relations that contains the relations (i) to (v), the two have the same
class (`PlanarAlgebraB.BMW.ofWord_quarterTurn`, and for classes of tangles
`PlanarAlgebraB.BMW.mk_place_eq_mk_ofWord_quarterTurn`).
-/

namespace PlanarAlgebraB

namespace BMW

variable {K : Type*} [CommRing K] {a x : Kˣ}
  {S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j))}

/-- Relation (i) inside a quarter turn, on the last two of three strings: the box turned
clockwise, between a cap on its right and a cup on its left, has the class of the box turned
counter-clockwise, between a cap on its left and a cup on its right. -/
theorem ofWord_quarterTurn_three (hS : relations a x ⊆ S) (l : Label 2) :
    Presented.ofWord K S 3 [Slice.cap 3, Slice.box 2 l, Slice.cup 1] =
      Presented.ofWord K S 3 [Slice.cap 1, Slice.box 2 l, Slice.cup 3] := by
  have hv : ∀ cw ∈ [((1 : K), [Slice.box 0 l]), (-1, halfTurn l)], Valid false 2 cw.2 2 := by
    simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      halfTurn]
  have hp : (2, [((1 : K), [Slice.box 0 l]), (-1, halfTurn l)]) ∈ relationList a x := by
    cases l <;> simp [relationList]
  have h := sum_ofWord_ctx (S := S) hv (sum_ofWord_of_mem hS hp hv)
    (k := 3) (c := 5) (i := 2) (u := [Slice.cap 3]) (v := [Slice.cup 1]) (by decide)
  have h1 : Presented.ofWord K S 3 [Slice.cap 3, Slice.cap 2, Slice.cap 3, Slice.box 4 l,
      Slice.cup 5, Slice.cup 4, Slice.cup 1] =
      Presented.ofWord K S 3 [Slice.cap 1, Slice.box 2 l, Slice.cup 3] := by
    cases l <;> exact Presented.ofWord_eq_of_runMoves [Move.up 5, Move.up 4, Move.up 3,
      Move.up 2, Move.del 1, Move.up 0, Move.up 1, Move.up 2, Move.del 3] (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_smul, neg_smul,
    add_zero, halfTurn, Slice.shift, Slice.box, Slice.cap, Slice.cup, List.cons_append,
    List.nil_append] at h
  simp only [Slice.box, Slice.cap, Slice.cup] at h1 ⊢
  rw [h1] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- Relation (i) inside a quarter turn, on the strings `i` and `i + 1` of `n` strings, for odd
`i`: the box turned clockwise has the class of the box turned counter-clockwise. -/
theorem ofWord_quarterTurn (hS : relations a x ⊆ S) (l : Label 2) {n i : ℕ} (hi : i % 2 = 1)
    (hn : i + 2 ≤ n) :
    Presented.ofWord K S n [Slice.cap (i + 2), Slice.box (i + 1) l, Slice.cup i] =
      Presented.ofWord K S n [Slice.cap i, Slice.box (i + 1) l, Slice.cup (i + 2)] := by
  obtain ⟨m, rfl⟩ : ∃ m, i = 2 * m + 1 := ⟨i / 2, by omega⟩
  have hs : shade false (2 * m) = false := by
    clear hi hn
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, shade_add_two]; exact ih
  obtain ⟨F, hF⟩ := Presented.exists_algHom_shift (K := K) (R := S) (i := 2 * m) (j := 3)
    (k := n) hs (by omega)
  have h := congrArg F (ofWord_quarterTurn_three (S := S) hS l)
  rw [hF _ (by cases l <;> decide), hF _ (by cases l <;> decide)] at h
  exact h

/-- The two quarter turns for classes of tangles: whenever the label turned counter-clockwise on
the strings `i` and `i + 1`, between a cap on its left and a cup on its right, is an `n`-tangle,
it has the class of the label placed on these strings, which is turned clockwise. -/
theorem mk_place_eq_mk_ofWord_quarterTurn (hS : relations a x ⊆ S) (l : Label 2) (n i : ℕ)
    (h : Valid false n [Slice.cap i, Slice.box (i + 1) l, Slice.cup (i + 2)] n) :
    Presented.mk K S n (MonoidAlgebra.of K _ (place l n i)) =
      Presented.mk K S n (MonoidAlgebra.of K _
        (TangleB.ofWord [Slice.cap i, Slice.box (i + 1) l, Slice.cup (i + 2)] h)) := by
  have hs : shade false (i + 1) = false := h.2.1.2
  have hi : i % 2 = 1 := by
    have h0 := (shade_false_eq_false_iff (i + 1)).1 hs
    omega
  have hn : i + 2 ≤ n := by
    have h3 : i + 2 + 2 ≤ n - 0 + 2 - 2 + 2 := h.2.2.1
    omega
  have e : placeWord l i = [Slice.cap (i + 2), Slice.box (i + 1) l, Slice.cup i] := by
    rw [placeWord, if_neg (by omega)]
  have hv : Valid false n (placeWord l i) n := by
    rw [e]
    refine ⟨?_, ⟨?_, hs⟩, ?_, ?_⟩
    · show i + 2 ≤ n
      exact hn
    · show i + 1 + 2 ≤ n - 0 + 2
      omega
    · show i + 2 ≤ n - 0 + 2 - 2 + 2
      omega
    · show n - 0 + 2 - 2 + 2 - 2 + 0 = n
      omega
  rw [place, dif_pos hv, ← Presented.ofWord_of_valid hv, ← Presented.ofWord_of_valid h, e]
  exact ofWord_quarterTurn hS l hi hn

end BMW

end PlanarAlgebraB
