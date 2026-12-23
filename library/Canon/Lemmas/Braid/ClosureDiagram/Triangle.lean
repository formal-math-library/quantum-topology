import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Braid.ClosureDiagram.Tail
import Canon.Lemmas.Diagram.MoveComponents

/-!
# The braid relation in a closed braid diagram

The closure diagrams of two braid words that end in the two sides of a braid relation differ
by a third Reidemeister move. The first part of this file lists the arcs at the crossings of
three positive letters at the end of a word; the second part identifies the move.
-/

section

/-!
## Three letters at the end of a braid word

The arcs of the closure diagram of a word `w ++ [(x, true), (y, true), (z, true)]` at the
crossings of its three last letters: the arcs between two of these crossings, the arcs that
arrive from the last letters of `w` and leave for its first letters, and the arcs that run
around the closure at a strand position where no letter of `w` crosses.

### Main results

* `Braid.Triple.first`, `Braid.Triple.second`, `Braid.Triple.third`: the three last crossings.
* `Braid.Triple.edge_first_second`, `Braid.Triple.edge_second_third`,
  `Braid.Triple.edge_first_third`: the arcs between them.
* `Braid.Triple.edge_head_first`, `Braid.Triple.edge_head_second`,
  `Braid.Triple.edge_third_head`, `Braid.Triple.edge_second_head`: the arcs from and to the
  letters of `w`.
* `Braid.Triple.edge_third_first`, `Braid.Triple.edge_second_second`: the arcs around the
  closure.
* `Braid.Triple.tailDart`: the twelve darts at the three last crossings.
-/

namespace Braid

open Diagram

variable {n : ℕ}

namespace Triple

variable (w : List (Fin (n - 1) × Bool)) (x y z : Fin (n - 1))

/-- The crossing of the first of the three last letters. -/
def first : Fin (w ++ [(x, true), (y, true), (z, true)]).length :=
  ⟨w.length, by simp⟩

/-- The crossing of the second of the three last letters. -/
def second : Fin (w ++ [(x, true), (y, true), (z, true)]).length :=
  ⟨w.length + 1, by simp⟩

/-- The crossing of the third of the three last letters. -/
def third : Fin (w ++ [(x, true), (y, true), (z, true)]).length :=
  ⟨w.length + 2, by simp⟩

/-- The first of the three last crossings has the index `w.length`. -/
theorem first_val : (first w x y z).val = w.length :=
  rfl

/-- The second of the three last crossings has the index `w.length + 1`. -/
theorem second_val : (second w x y z).val = w.length + 1 :=
  rfl

/-- The third of the three last crossings has the index `w.length + 2`. -/
theorem third_val : (third w x y z).val = w.length + 2 :=
  rfl

/-- The letter of the first of the three last crossings is `(x, true)`. -/
theorem get_first : (w ++ [(x, true), (y, true), (z, true)]).get (first w x y z) = (x, true) :=
  get_append_of_val w _ _ 0 (by simp) rfl

/-- The letter of the second of the three last crossings is `(y, true)`. -/
theorem get_second : (w ++ [(x, true), (y, true), (z, true)]).get (second w x y z) = (y, true) :=
  get_append_of_val w _ _ 1 (by simp) rfl

/-- The letter of the third of the three last crossings is `(z, true)`. -/
theorem get_third : (w ++ [(x, true), (y, true), (z, true)]).get (third w x y z) = (z, true) :=
  get_append_of_val w _ _ 2 (by simp) rfl

/-- The first and the second of the three last crossings are different. -/
theorem first_ne_second : first w x y z ≠ second w x y z :=
  fun h => absurd (congrArg Fin.val h) (by simp [first_val, second_val])

/-- The first and the third of the three last crossings are different. -/
theorem first_ne_third : first w x y z ≠ third w x y z :=
  fun h => absurd (congrArg Fin.val h) (by simp [first_val, third_val])

/-- The second and the third of the three last crossings are different. -/
theorem second_ne_third : second w x y z ≠ third w x y z :=
  fun h => absurd (congrArg Fin.val h) (by simp [second_val, third_val])

/-- The word `w ++ [(x, true), (y, true), (z, true)]` has three letters more than `w`. -/
theorem val_lt (m : Fin (w ++ [(x, true), (y, true), (z, true)]).length) :
    m.val < w.length + 3 := by
  have hlt := m.isLt
  simp only [List.length_append, List.length_cons, List.length_nil] at hlt
  exact hlt

/-- The letters after those of `w` are the three last letters. -/
theorem eq_of_le (m : Fin (w ++ [(x, true), (y, true), (z, true)]).length)
    (hm : w.length ≤ m.val) :
    m = first w x y z ∨ m = second w x y z ∨ m = third w x y z := by
  have hlt := val_lt w x y z m
  rcases Nat.lt_or_ge m.val (w.length + 1) with h | h
  · exact Or.inl (Fin.ext (by rw [first_val]; omega))
  rcases Nat.lt_or_ge m.val (w.length + 2) with h' | h'
  · exact Or.inr (Or.inl (Fin.ext (by rw [second_val]; omega)))
  · exact Or.inr (Or.inr (Fin.ext (by rw [third_val]; omega)))

/-- The first of the three last letters crosses at the strand positions `x` and `x + 1`. -/
theorem touches_first (p : ℕ) :
    Touches (w ++ [(x, true), (y, true), (z, true)]) p (first w x y z) ↔
      p = x.val ∨ p = x.val + 1 := by
  unfold Touches
  rw [get_first]

/-- The second of the three last letters crosses at the strand positions `y` and `y + 1`. -/
theorem touches_second (p : ℕ) :
    Touches (w ++ [(x, true), (y, true), (z, true)]) p (second w x y z) ↔
      p = y.val ∨ p = y.val + 1 := by
  unfold Touches
  rw [get_second]

/-- The third of the three last letters crosses at the strand positions `z` and `z + 1`. -/
theorem touches_third (p : ℕ) :
    Touches (w ++ [(x, true), (y, true), (z, true)]) p (third w x y z) ↔
      p = z.val ∨ p = z.val + 1 := by
  unfold Touches
  rw [get_third]

/-- The word `w` is the beginning of the word `w ++ [(x, true), (y, true), (z, true)]`. -/
theorem isWordPrefix : IsWordPrefix w (w ++ [(x, true), (y, true), (z, true)]) :=
  isWordPrefix_append w _

/-- A letter of `w` is not the first of the three last letters. -/
theorem head_ne_first (a : Fin w.length) : (isWordPrefix w x y z).head a ≠ first w x y z :=
  fun h => absurd (congrArg Fin.val h) (by
    rw [IsWordPrefix.head_val, first_val]
    exact ne_of_lt a.isLt)

/-- A letter of `w` is not the second of the three last letters. -/
theorem head_ne_second (a : Fin w.length) : (isWordPrefix w x y z).head a ≠ second w x y z :=
  fun h => absurd (congrArg Fin.val h) (by
    rw [IsWordPrefix.head_val, second_val]
    have := a.isLt
    omega)

/-- A letter of `w` is not the third of the three last letters. -/
theorem head_ne_third (a : Fin w.length) : (isWordPrefix w x y z).head a ≠ third w x y z :=
  fun h => absurd (congrArg Fin.val h) (by
    rw [IsWordPrefix.head_val, third_val]
    have := a.isLt
    omega)

/-- No letter of the longer word crosses at a strand position exactly if no letter of `w` and
none of the three last letters crosses there. -/
theorem forall_not_touches_iff (p : ℕ) :
    (∀ m : Fin (w ++ [(x, true), (y, true), (z, true)]).length,
        ¬ Touches (w ++ [(x, true), (y, true), (z, true)]) p m) ↔
      ((∀ a : Fin w.length, ¬ Touches w p a) ∧ ¬ (p = x.val ∨ p = x.val + 1) ∧
        ¬ (p = y.val ∨ p = y.val + 1) ∧ ¬ (p = z.val ∨ p = z.val + 1)) := by
  constructor
  · intro h
    exact ⟨fun a ha => h _ ((isWordPrefix w x y z).touches_head.2 ha),
      fun hq => h _ ((touches_first w x y z p).2 hq),
      fun hq => h _ ((touches_second w x y z p).2 hq),
      fun hq => h _ ((touches_third w x y z p).2 hq)⟩
  · rintro ⟨h0, h1, h2, h3⟩ m hm
    by_cases hlt : m.val < w.length
    · rw [(isWordPrefix w x y z).eq_head_of_lt hlt] at hm
      exact h0 _ ((isWordPrefix w x y z).touches_head.1 hm)
    · rcases eq_of_le w x y z m (not_lt.1 hlt) with rfl | rfl | rfl
      · exact h1 ((touches_first w x y z p).1 hm)
      · exact h2 ((touches_second w x y z p).1 hm)
      · exact h3 ((touches_third w x y z p).1 hm)

variable {w x y z} {p : ℕ}

/-- The arc from the first to the second of the three last crossings, at a strand position where
both letters cross. -/
theorem edge_first_second (h1 : p = x.val ∨ p = x.val + 1) (h2 : p = y.val ∨ p = y.val + 1) :
    closureEdge (w ++ [(x, true), (y, true), (z, true)])
        (first w x y z, dartAt (w ++ [(x, true), (y, true), (z, true)]) (first w x y z) p true) =
      (second w x y z,
        dartAt (w ++ [(x, true), (y, true), (z, true)]) (second w x y z) p false) :=
  closureEdge_of_val_lt ((touches_first w x y z p).2 h1) ((touches_second w x y z p).2 h2)
    (by rw [first_val, second_val]; omega)
    (fun m'' h h' => by rw [first_val] at h; rw [second_val] at h'; omega)

/-- The arc from the second to the third of the three last crossings, at a strand position where
both letters cross. -/
theorem edge_second_third (h2 : p = y.val ∨ p = y.val + 1) (h3 : p = z.val ∨ p = z.val + 1) :
    closureEdge (w ++ [(x, true), (y, true), (z, true)])
        (second w x y z,
          dartAt (w ++ [(x, true), (y, true), (z, true)]) (second w x y z) p true) =
      (third w x y z, dartAt (w ++ [(x, true), (y, true), (z, true)]) (third w x y z) p false) :=
  closureEdge_of_val_lt ((touches_second w x y z p).2 h2) ((touches_third w x y z p).2 h3)
    (by rw [second_val, third_val]; omega)
    (fun m'' h h' => by rw [second_val] at h; rw [third_val] at h'; omega)

/-- The arc from the first to the third of the three last crossings, at a strand position where
these two letters cross and the second one does not. -/
theorem edge_first_third (h1 : p = x.val ∨ p = x.val + 1) (h2 : ¬ (p = y.val ∨ p = y.val + 1))
    (h3 : p = z.val ∨ p = z.val + 1) :
    closureEdge (w ++ [(x, true), (y, true), (z, true)])
        (first w x y z, dartAt (w ++ [(x, true), (y, true), (z, true)]) (first w x y z) p true) =
      (third w x y z, dartAt (w ++ [(x, true), (y, true), (z, true)]) (third w x y z) p false) :=
  closureEdge_of_val_lt ((touches_first w x y z p).2 h1) ((touches_third w x y z p).2 h3)
    (by rw [first_val, third_val]; omega)
    (fun m'' h h' hq => by
      rw [first_val] at h
      rw [third_val] at h'
      have hm : m'' = second w x y z := Fin.ext (by rw [second_val]; omega)
      rw [hm] at hq
      exact h2 ((touches_second w x y z p).1 hq))

section Touched

variable {j k : Fin w.length} (hj : Touches w p j) (hjk : IsCyclicNext (Touches w p) j k)
  (hkj : k ≤ j)

include hj hjk hkj

/-- The arc from the last letter of `w` at a strand position where the first of the three last
letters crosses. -/
theorem edge_head_first (h1 : p = x.val ∨ p = x.val + 1) :
    closureEdge (w ++ [(x, true), (y, true), (z, true)])
        ((isWordPrefix w x y z).head j, dartAt w j p true) =
      (first w x y z, dartAt (w ++ [(x, true), (y, true), (z, true)]) (first w x y z) p false) :=
  (isWordPrefix w x y z).closureEdge_head_last hj hjk hkj (m := first w x y z) le_rfl
    ((touches_first w x y z p).2 h1) (fun m' h h' => by rw [first_val] at h'; omega)

/-- The arc from the last letter of `w` at a strand position where the second of the three last
letters crosses and the first one does not. -/
theorem edge_head_second (h1 : ¬ (p = x.val ∨ p = x.val + 1)) (h2 : p = y.val ∨ p = y.val + 1) :
    closureEdge (w ++ [(x, true), (y, true), (z, true)])
        ((isWordPrefix w x y z).head j, dartAt w j p true) =
      (second w x y z,
        dartAt (w ++ [(x, true), (y, true), (z, true)]) (second w x y z) p false) :=
  (isWordPrefix w x y z).closureEdge_head_last hj hjk hkj (m := second w x y z)
    (by rw [second_val]; omega) ((touches_second w x y z p).2 h2)
    (fun m' h h' hq => by
      rw [second_val] at h'
      have hm : m' = first w x y z := Fin.ext (by rw [first_val]; omega)
      rw [hm] at hq
      exact h1 ((touches_first w x y z p).1 hq))

omit hj in
/-- The arc to the first letter of `w` at a strand position where the third of the three last
letters crosses. -/
theorem edge_third_head (h3 : p = z.val ∨ p = z.val + 1) :
    closureEdge (w ++ [(x, true), (y, true), (z, true)])
        (third w x y z, dartAt (w ++ [(x, true), (y, true), (z, true)]) (third w x y z) p true) =
      ((isWordPrefix w x y z).head k, dartAt w k p false) :=
  (isWordPrefix w x y z).closureEdge_tail_last hjk hkj (m := third w x y z)
    (by rw [third_val]; omega) ((touches_third w x y z p).2 h3)
    (fun m' h => by
      have := val_lt w x y z m'
      rw [third_val] at h
      omega)

omit hj in
/-- The arc to the first letter of `w` at a strand position where the second of the three last
letters crosses and the third one does not. -/
theorem edge_second_head (h2 : p = y.val ∨ p = y.val + 1) (h3 : ¬ (p = z.val ∨ p = z.val + 1)) :
    closureEdge (w ++ [(x, true), (y, true), (z, true)])
        (second w x y z,
          dartAt (w ++ [(x, true), (y, true), (z, true)]) (second w x y z) p true) =
      ((isWordPrefix w x y z).head k, dartAt w k p false) :=
  (isWordPrefix w x y z).closureEdge_tail_last hjk hkj (m := second w x y z)
    (by rw [second_val]; omega) ((touches_second w x y z p).2 h2)
    (fun m' h hq => by
      have := val_lt w x y z m'
      rw [second_val] at h
      have hm : m' = third w x y z := Fin.ext (by rw [third_val]; omega)
      rw [hm] at hq
      exact h3 ((touches_third w x y z p).1 hq))

end Touched

section Untouched

variable (hw : ∀ j : Fin w.length, ¬ Touches w p j)

include hw

/-- The arc around the closure from the third to the first of the three last crossings, at a
strand position where these two letters cross and no letter of `w` does. -/
theorem edge_third_first (h3 : p = z.val ∨ p = z.val + 1) (h1 : p = x.val ∨ p = x.val + 1) :
    closureEdge (w ++ [(x, true), (y, true), (z, true)])
        (third w x y z, dartAt (w ++ [(x, true), (y, true), (z, true)]) (third w x y z) p true) =
      (first w x y z, dartAt (w ++ [(x, true), (y, true), (z, true)]) (first w x y z) p false) :=
  closureEdge_of_val_le ((touches_third w x y z p).2 h3) ((touches_first w x y z p).2 h1)
    (by rw [first_val, third_val]; omega)
    (fun m'' h => by
      have := val_lt w x y z m''
      rw [third_val] at h
      omega)
    (fun m'' h hq => by
      rw [first_val] at h
      rw [(isWordPrefix w x y z).eq_head_of_lt h] at hq
      exact hw _ ((isWordPrefix w x y z).touches_head.1 hq))

/-- The arc around the closure from the second of the three last crossings to itself, at a
strand position where only this letter crosses. -/
theorem edge_second_second (h2 : p = y.val ∨ p = y.val + 1)
    (h1 : ¬ (p = x.val ∨ p = x.val + 1)) (h3 : ¬ (p = z.val ∨ p = z.val + 1)) :
    closureEdge (w ++ [(x, true), (y, true), (z, true)])
        (second w x y z,
          dartAt (w ++ [(x, true), (y, true), (z, true)]) (second w x y z) p true) =
      (second w x y z,
        dartAt (w ++ [(x, true), (y, true), (z, true)]) (second w x y z) p false) :=
  closureEdge_of_val_le ((touches_second w x y z p).2 h2) ((touches_second w x y z p).2 h2)
    le_rfl
    (fun m'' h hq => by
      have := val_lt w x y z m''
      rw [second_val] at h
      have hm : m'' = third w x y z := Fin.ext (by rw [third_val]; omega)
      rw [hm] at hq
      exact h3 ((touches_third w x y z p).1 hq))
    (fun m'' h hq => by
      rw [second_val] at h
      rcases Nat.lt_or_ge m''.val w.length with hlt | hge
      · rw [(isWordPrefix w x y z).eq_head_of_lt hlt] at hq
        exact hw _ ((isWordPrefix w x y z).touches_head.1 hq)
      · have hm : m'' = first w x y z := Fin.ext (by rw [first_val]; omega)
        rw [hm] at hq
        exact h1 ((touches_first w x y z p).1 hq))

end Untouched

variable (w x y z)

/-- The twelve darts at the three last crossings, listed by the place of the crossing among the
three and by the label of the dart. -/
def tailDart (q : Fin 3 × ZMod 4) :
    Fin (w ++ [(x, true), (y, true), (z, true)]).length × ZMod 4 :=
  (![first w x y z, second w x y z, third w x y z] q.1, q.2)

/-- The twelve darts at the three last crossings are different. -/
theorem tailDart_injective : Function.Injective (tailDart w x y z) := by
  rintro ⟨k, d⟩ ⟨k', d'⟩ h
  have h1 : ![first w x y z, second w x y z, third w x y z] k =
      ![first w x y z, second w x y z, third w x y z] k' := congrArg Prod.fst h
  have h2 : d = d' := congrArg Prod.snd h
  have hk : k = k' := by
    fin_cases k <;> fin_cases k' <;>
    first
    | rfl
    | exact absurd h1 (first_ne_second w x y z)
    | exact absurd h1 (first_ne_third w x y z)
    | exact absurd h1 (second_ne_third w x y z)
    | exact absurd h1 (first_ne_second w x y z).symm
    | exact absurd h1 (first_ne_third w x y z).symm
    | exact absurd h1 (second_ne_third w x y z).symm
  rw [hk, h2]

/-- A dart at a crossing of a letter of `w` is none of the twelve darts at the three last
crossings. -/
theorem head_ne_tailDart (a : Fin w.length) (d : ZMod 4) (q : Fin 3 × ZMod 4) :
    ((isWordPrefix w x y z).head a, d) ≠ tailDart w x y z q := by
  intro h
  have h1 : (isWordPrefix w x y z).head a =
      ![first w x y z, second w x y z, third w x y z] q.1 := congrArg Prod.fst h
  obtain ⟨k, d'⟩ := q
  fin_cases k
  · exact head_ne_first w x y z a h1
  · exact head_ne_second w x y z a h1
  · exact head_ne_third w x y z a h1

end Triple

end Braid


end

section

/-!
## The braid relation at the end of a braid word

Let `i` and `j = i + 1` be the indices of two neighbouring generators. The closure diagrams of the
words `w ++ [(i, true), (j, true), (i, true)]` and `w ++ [(j, true), (i, true), (j, true)]`
differ by a third Reidemeister move: the three last crossings of the first diagram are the
corners of a face with three sides, and moving a strand across this face gives, up to a
relabelling, the second diagram.

### Main results

* `Braid.Triangle.closureEdge_flipDart`: the exchange of passages at the triangle, followed by
  the exchange of the first and the third of the three last crossings, carries the arcs of the
  first closure diagram to the arcs of the second one.
* `Braid.Triangle.isoCarrying`: the first closure diagram with the triangle flipped is a
  relabelling of the second one, directions included.
* `Braid.Triangle.flipsOrientedTriangle`, `Braid.Triangle.isOrientedMove`: the two closure
  diagrams differ by a third Reidemeister move, with the directions of the strands.
-/

namespace Diagram

namespace PD

/-- The exchange of passages at a triangle with the corners `(c₃, 1)`, `(c₁, 3)`, `(c₂, 2)`, as
a product of six exchanges of two darts. -/
theorem trianglePerm_mk (D : PD) (c₁ c₂ c₃ : D.Crossing) :
    D.trianglePerm (c₃, 1) (c₁, 3) (c₂, 2) =
      Equiv.swap ((c₃, 2) : D.Dart) (c₁, 1) * Equiv.swap ((c₃, 0) : D.Dart) (c₁, 3) *
        Equiv.swap ((c₁, 0) : D.Dart) (c₂, 0) * Equiv.swap ((c₁, 2) : D.Dart) (c₂, 2) *
        Equiv.swap ((c₂, 3) : D.Dart) (c₃, 3) * Equiv.swap ((c₂, 1) : D.Dart) (c₃, 1) := by
  have e1 : (1 : ZMod 4) + 1 = 2 := by decide
  have e2 : (2 : ZMod 4) + 2 = 0 := by decide
  have e3 : (1 : ZMod 4) + 2 = 3 := by decide
  have e4 : (3 : ZMod 4) + 1 = 0 := by decide
  have e5 : (0 : ZMod 4) + 2 = 2 := by decide
  have e6 : (3 : ZMod 4) + 2 = 1 := by decide
  have e7 : (2 : ZMod 4) + 1 = 3 := by decide
  unfold trianglePerm rot opp
  simp only [e1, e2, e3, e4, e5, e6, e7]

/-- A diagram whose arcs are carried along by a permutation `ρ` of the darts that keeps it on the
sphere is a relabelling of a second diagram, directions included, if a matching `e` of the
crossings carries the moved arcs to the arcs of the second diagram, over strands to over strands
and directions to directions. -/
theorem isoCarrying_conjEdge {D D' : PD} (ρ : Equiv.Perm D.Dart) (hp : D.ConjPlanar ρ)
    (e : D.Crossing ≃ D'.Crossing) {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    (hloops : D.loops = D'.loops)
    (hedge : ∀ y : D.Dart,
      D'.edge (e (ρ y).1, (ρ y).2) = (e (ρ (D.edge y)).1, (ρ (D.edge y)).2))
    (hover : ∀ c i, D'.isOver (e c, i) = D.isOver (c, i))
    (hdir : ∀ c i, dir' (e c, i) = dir (c, i)) :
    IsoCarrying (D.conjEdge ρ) D' dir dir' := by
  refine ⟨hloops, e, fun _ => 0, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · have h := hedge (ρ.symm (c, i))
    rw [Equiv.apply_symm_apply] at h
    rw [add_zero, add_zero, D.conjEdge_edge hp]
    exact h
  · rw [add_zero]
    exact hover c i
  · rw [add_zero]
    exact hdir c i

end PD

end Diagram

namespace Braid

open Diagram

variable {n : ℕ}

namespace Triangle

variable (w : List (Fin (n - 1) × Bool)) (i j : Fin (n - 1))

/-- In the closure of the word with the last letters `i`, `j`, `i`: the arc from the first to
the second of the three last crossings at the middle of the three strand positions. -/
theorem iji_edge_first_zero (hij : i.val + 1 = j.val) :
    closureEdge (w ++ [(i, true), (j, true), (i, true)]) (Triple.first w i j i, 0) =
      (Triple.second w i j i, 2) := by
  have h := Triple.edge_first_second (w := w) (x := i) (y := j) (z := i) (p := i.val + 1)
    (by omega) (by omega)
  rwa [dartAt_right_below (by simp only [Triple.get_first]; omega),
    dartAt_left_above (by simp only [Triple.get_second]; omega)] at h

/-- In the closure of the word with the last letters `i`, `j`, `i`: the arc from the first to
the third of the three last crossings at the left of the three strand positions. -/
theorem iji_edge_first_three (hij : i.val + 1 = j.val) :
    closureEdge (w ++ [(i, true), (j, true), (i, true)]) (Triple.first w i j i, 3) =
      (Triple.third w i j i, 2) := by
  have h := Triple.edge_first_third (w := w) (x := i) (y := j) (z := i) (p := i.val)
    (by omega) (by omega) (by omega)
  rwa [dartAt_left_below (by simp only [Triple.get_first]),
    dartAt_left_above (by simp only [Triple.get_third])] at h

/-- In the closure of the word with the last letters `i`, `j`, `i`: the arc from the second to
the third of the three last crossings at the middle of the three strand positions. -/
theorem iji_edge_second_three (hij : i.val + 1 = j.val) :
    closureEdge (w ++ [(i, true), (j, true), (i, true)]) (Triple.second w i j i, 3) =
      (Triple.third w i j i, 1) := by
  have h := Triple.edge_second_third (w := w) (x := i) (y := j) (z := i) (p := i.val + 1)
    (by omega) (by omega)
  rwa [dartAt_left_below (by simp only [Triple.get_second]; omega),
    dartAt_right_above (by simp only [Triple.get_third]; omega)] at h

/-- In the closure of the word with the last letters `i`, `j`, `i`: the arc that leaves the
three last crossings at the left of the three strand positions ends above the first letter
of `w` that crosses there. -/
theorem iji_edge_third_three_head (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j') (hp : p = i.val) :
    closureEdge (w ++ [(i, true), (j, true), (i, true)]) (Triple.third w i j i, 3) =
      ((Triple.isWordPrefix w i j i).head k, dartAt w k p false) := by
  have h := Triple.edge_third_head (x := i) (y := j) (z := i) hjk hkj
    (by omega)
  rwa [dartAt_left_below (by simp only [Triple.get_third]; omega)] at h

/-- In the closure of the word with the last letters `i`, `j`, `i`: the arc that leaves the
three last crossings at the middle of the three strand positions ends above the first letter
of `w` that crosses there. -/
theorem iji_edge_third_zero_head (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j') (hp : p = i.val + 1) :
    closureEdge (w ++ [(i, true), (j, true), (i, true)]) (Triple.third w i j i, 0) =
      ((Triple.isWordPrefix w i j i).head k, dartAt w k p false) := by
  have h := Triple.edge_third_head (x := i) (y := j) (z := i) hjk hkj
    (by omega)
  rwa [dartAt_right_below (by simp only [Triple.get_third]; omega)] at h

/-- In the closure of the word with the last letters `i`, `j`, `i`: the arc that leaves the
three last crossings at the right of the three strand positions ends above the first letter
of `w` that crosses there. -/
theorem iji_edge_second_zero_head (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j') (hp : p = i.val + 2) :
    closureEdge (w ++ [(i, true), (j, true), (i, true)]) (Triple.second w i j i, 0) =
      ((Triple.isWordPrefix w i j i).head k, dartAt w k p false) := by
  have h := Triple.edge_second_head (x := i) (y := j) (z := i) hjk hkj
    (by omega) (by omega)
  rwa [dartAt_right_below (by simp only [Triple.get_second]; omega)] at h

/-- In the closure of the word with the last letters `i`, `j`, `i`: if no letter of `w`
crosses at the left of the three strand positions, the arc that leaves the three last
crossings there runs around the closure and comes back to them. -/
theorem iji_edge_third_three_closed
    (hw : ∀ j' : Fin w.length, ¬ Touches w i.val j') :
    closureEdge (w ++ [(i, true), (j, true), (i, true)]) (Triple.third w i j i, 3) =
      (Triple.first w i j i, 2) := by
  have h := Triple.edge_third_first (x := i) (y := j) (z := i) hw
    (by omega) (by omega)
  rwa [dartAt_left_below (by simp only [Triple.get_third]),
    dartAt_left_above (by simp only [Triple.get_first])] at h

/-- In the closure of the word with the last letters `i`, `j`, `i`: if no letter of `w`
crosses at the middle of the three strand positions, the arc that leaves the three last
crossings there runs around the closure and comes back to them. -/
theorem iji_edge_third_zero_closed
    (hw : ∀ j' : Fin w.length, ¬ Touches w (i.val + 1) j') :
    closureEdge (w ++ [(i, true), (j, true), (i, true)]) (Triple.third w i j i, 0) =
      (Triple.first w i j i, 1) := by
  have h := Triple.edge_third_first (x := i) (y := j) (z := i) hw
    (by omega) (by omega)
  rwa [dartAt_right_below (by simp only [Triple.get_third]; omega),
    dartAt_right_above (by simp only [Triple.get_first]; omega)] at h

/-- In the closure of the word with the last letters `i`, `j`, `i`: if no letter of `w`
crosses at the right of the three strand positions, the arc that leaves the three last
crossings there runs around the closure and comes back to them. -/
theorem iji_edge_second_zero_closed (hij : i.val + 1 = j.val)
    (hw : ∀ j' : Fin w.length, ¬ Touches w (i.val + 2) j') :
    closureEdge (w ++ [(i, true), (j, true), (i, true)]) (Triple.second w i j i, 0) =
      (Triple.second w i j i, 1) := by
  have h := Triple.edge_second_second (x := i) (y := j) (z := i) hw
    (by omega) (by omega) (by omega)
  rwa [dartAt_right_below (by simp only [Triple.get_second]; omega),
    dartAt_right_above (by simp only [Triple.get_second]; omega)] at h

/-- In the closure of the word with the last letters `i`, `j`, `i`: the arc from the last
letter of `w` that crosses at the left of the three strand positions ends above the three
last crossings. -/
theorem iji_edge_head_left (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hj : Touches w p j') (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j')
    (hp : p = i.val) :
    closureEdge (w ++ [(i, true), (j, true), (i, true)])
        ((Triple.isWordPrefix w i j i).head j', dartAt w j' p true) =
      (Triple.first w i j i, 2) := by
  have h := Triple.edge_head_first (x := i) (y := j) (z := i) hj hjk hkj
    (by omega)
  rwa [dartAt_left_above (by simp only [Triple.get_first]; omega)] at h

/-- In the closure of the word with the last letters `i`, `j`, `i`: the arc from the last
letter of `w` that crosses at the middle of the three strand positions ends above the three
last crossings. -/
theorem iji_edge_head_middle (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hj : Touches w p j') (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j')
    (hp : p = i.val + 1) :
    closureEdge (w ++ [(i, true), (j, true), (i, true)])
        ((Triple.isWordPrefix w i j i).head j', dartAt w j' p true) =
      (Triple.first w i j i, 1) := by
  have h := Triple.edge_head_first (x := i) (y := j) (z := i) hj hjk hkj
    (by omega)
  rwa [dartAt_right_above (by simp only [Triple.get_first]; omega)] at h

/-- In the closure of the word with the last letters `i`, `j`, `i`: the arc from the last
letter of `w` that crosses at the right of the three strand positions ends above the three
last crossings. -/
theorem iji_edge_head_right (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hj : Touches w p j') (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j')
    (hp : p = i.val + 2) :
    closureEdge (w ++ [(i, true), (j, true), (i, true)])
        ((Triple.isWordPrefix w i j i).head j', dartAt w j' p true) =
      (Triple.second w i j i, 1) := by
  have h := Triple.edge_head_second (x := i) (y := j) (z := i) hj hjk hkj
    (by omega) (by omega)
  rwa [dartAt_right_above (by simp only [Triple.get_second]; omega)] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: the arc from the first to
the second of the three last crossings at the middle of the three strand positions. -/
theorem jij_edge_first_three (hij : i.val + 1 = j.val) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)]) (Triple.first w j i j, 3) =
      (Triple.second w j i j, 1) := by
  have h := Triple.edge_first_second (w := w) (x := j) (y := i) (z := j) (p := i.val + 1)
    (by omega) (by omega)
  rwa [dartAt_left_below (by simp only [Triple.get_first]; omega),
    dartAt_right_above (by simp only [Triple.get_second]; omega)] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: the arc from the second to
the third of the three last crossings at the middle of the three strand positions. -/
theorem jij_edge_second_zero (hij : i.val + 1 = j.val) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)]) (Triple.second w j i j, 0) =
      (Triple.third w j i j, 2) := by
  have h := Triple.edge_second_third (w := w) (x := j) (y := i) (z := j) (p := i.val + 1)
    (by omega) (by omega)
  rwa [dartAt_right_below (by simp only [Triple.get_second]; omega),
    dartAt_left_above (by simp only [Triple.get_third]; omega)] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: the arc from the first to
the third of the three last crossings at the right of the three strand positions. -/
theorem jij_edge_first_zero (hij : i.val + 1 = j.val) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)]) (Triple.first w j i j, 0) =
      (Triple.third w j i j, 1) := by
  have h := Triple.edge_first_third (w := w) (x := j) (y := i) (z := j) (p := i.val + 2)
    (by omega) (by omega) (by omega)
  rwa [dartAt_right_below (by simp only [Triple.get_first]; omega),
    dartAt_right_above (by simp only [Triple.get_third]; omega)] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: the arc that leaves the
three last crossings at the left of the three strand positions ends above the first letter
of `w` that crosses there. -/
theorem jij_edge_second_three_head (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j') (hp : p = i.val) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)]) (Triple.second w j i j, 3) =
      ((Triple.isWordPrefix w j i j).head k, dartAt w k p false) := by
  have h := Triple.edge_second_head (x := j) (y := i) (z := j) hjk hkj
    (by omega) (by omega)
  rwa [dartAt_left_below (by simp only [Triple.get_second]; omega)] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: the arc that leaves the
three last crossings at the middle of the three strand positions ends above the first letter
of `w` that crosses there. -/
theorem jij_edge_third_three_head (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j') (hp : p = i.val + 1) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)]) (Triple.third w j i j, 3) =
      ((Triple.isWordPrefix w j i j).head k, dartAt w k p false) := by
  have h := Triple.edge_third_head (x := j) (y := i) (z := j) hjk hkj
    (by omega)
  rwa [dartAt_left_below (by simp only [Triple.get_third]; omega)] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: the arc that leaves the
three last crossings at the right of the three strand positions ends above the first letter
of `w` that crosses there. -/
theorem jij_edge_third_zero_head (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j') (hp : p = i.val + 2) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)]) (Triple.third w j i j, 0) =
      ((Triple.isWordPrefix w j i j).head k, dartAt w k p false) := by
  have h := Triple.edge_third_head (x := j) (y := i) (z := j) hjk hkj
    (by omega)
  rwa [dartAt_right_below (by simp only [Triple.get_third]; omega)] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: if no letter of `w`
crosses at the left of the three strand positions, the arc that leaves the three last
crossings there runs around the closure and comes back to them. -/
theorem jij_edge_second_three_closed (hij : i.val + 1 = j.val)
    (hw : ∀ j' : Fin w.length, ¬ Touches w i.val j') :
    closureEdge (w ++ [(j, true), (i, true), (j, true)]) (Triple.second w j i j, 3) =
      (Triple.second w j i j, 2) := by
  have h := Triple.edge_second_second (x := j) (y := i) (z := j) hw
    (by omega) (by omega) (by omega)
  rwa [dartAt_left_below (by simp only [Triple.get_second]),
    dartAt_left_above (by simp only [Triple.get_second])] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: if no letter of `w`
crosses at the middle of the three strand positions, the arc that leaves the three last
crossings there runs around the closure and comes back to them. -/
theorem jij_edge_third_three_closed (hij : i.val + 1 = j.val)
    (hw : ∀ j' : Fin w.length, ¬ Touches w (i.val + 1) j') :
    closureEdge (w ++ [(j, true), (i, true), (j, true)]) (Triple.third w j i j, 3) =
      (Triple.first w j i j, 2) := by
  have h := Triple.edge_third_first (x := j) (y := i) (z := j) hw
    (by omega) (by omega)
  rwa [dartAt_left_below (by simp only [Triple.get_third]; omega),
    dartAt_left_above (by simp only [Triple.get_first]; omega)] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: if no letter of `w`
crosses at the right of the three strand positions, the arc that leaves the three last
crossings there runs around the closure and comes back to them. -/
theorem jij_edge_third_zero_closed (hij : i.val + 1 = j.val)
    (hw : ∀ j' : Fin w.length, ¬ Touches w (i.val + 2) j') :
    closureEdge (w ++ [(j, true), (i, true), (j, true)]) (Triple.third w j i j, 0) =
      (Triple.first w j i j, 1) := by
  have h := Triple.edge_third_first (x := j) (y := i) (z := j) hw
    (by omega) (by omega)
  rwa [dartAt_right_below (by simp only [Triple.get_third]; omega),
    dartAt_right_above (by simp only [Triple.get_first]; omega)] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: the arc from the last
letter of `w` that crosses at the left of the three strand positions ends above the three
last crossings. -/
theorem jij_edge_head_left (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hj : Touches w p j') (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j')
    (hp : p = i.val) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)])
        ((Triple.isWordPrefix w j i j).head j', dartAt w j' p true) =
      (Triple.second w j i j, 2) := by
  have h := Triple.edge_head_second (x := j) (y := i) (z := j) hj hjk hkj
    (by omega) (by omega)
  rwa [dartAt_left_above (by simp only [Triple.get_second]; omega)] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: the arc from the last
letter of `w` that crosses at the middle of the three strand positions ends above the three
last crossings. -/
theorem jij_edge_head_middle (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hj : Touches w p j') (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j')
    (hp : p = i.val + 1) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)])
        ((Triple.isWordPrefix w j i j).head j', dartAt w j' p true) =
      (Triple.first w j i j, 2) := by
  have h := Triple.edge_head_first (x := j) (y := i) (z := j) hj hjk hkj
    (by omega)
  rwa [dartAt_left_above (by simp only [Triple.get_first]; omega)] at h

/-- In the closure of the word with the last letters `j`, `i`, `j`: the arc from the last
letter of `w` that crosses at the right of the three strand positions ends above the three
last crossings. -/
theorem jij_edge_head_right (hij : i.val + 1 = j.val) {p : ℕ} {j' k : Fin w.length}
    (hj : Touches w p j') (hjk : IsCyclicNext (Touches w p) j' k) (hkj : k ≤ j')
    (hp : p = i.val + 2) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)])
        ((Triple.isWordPrefix w j i j).head j', dartAt w j' p true) =
      (Triple.first w j i j, 1) := by
  have h := Triple.edge_head_first (x := j) (y := i) (z := j) hj hjk hkj
    (by omega)
  rwa [dartAt_right_above (by simp only [Triple.get_first]; omega)] at h

/-- The exchange of passages at the triangle, on the twelve darts at the three last crossings
listed as in `Triple.tailDart`. -/
def modelPerm : Equiv.Perm (Fin 3 × ZMod 4) :=
  Equiv.swap (2, 2) (0, 1) * Equiv.swap (2, 0) (0, 3) * Equiv.swap (0, 0) (1, 0) *
    Equiv.swap (0, 2) (1, 2) * Equiv.swap (1, 3) (2, 3) * Equiv.swap (1, 1) (2, 1)

/-- The exchange of passages at the triangle followed by the exchange of the first and the third
crossing, on the twelve darts at the three last crossings. -/
def modelFlip (q : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  (Equiv.swap 0 2 (modelPerm q).1, (modelPerm q).2)

/-- The exchange of passages at the triangle whose corners are the three last crossings of the
closure diagram of `w ++ [(i, true), (j, true), (i, true)]`, as a permutation of the darts. -/
def passPerm : Equiv.Perm (Fin (w ++ [(i, true), (j, true), (i, true)]).length × ZMod 4) :=
  (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).trianglePerm
      (Triple.third w i j i, 1) (Triple.first w i j i, 3) (Triple.second w i j i, 2)

/-- The exchange of passages at the triangle of the three last crossings, written with the
twelve darts at these crossings. -/
theorem passPerm_eq :
    passPerm w i j =
      Equiv.swap (Triple.tailDart w i j i (2, 2)) (Triple.tailDart w i j i (0, 1)) *
        Equiv.swap (Triple.tailDart w i j i (2, 0)) (Triple.tailDart w i j i (0, 3)) *
        Equiv.swap (Triple.tailDart w i j i (0, 0)) (Triple.tailDart w i j i (1, 0)) *
        Equiv.swap (Triple.tailDart w i j i (0, 2)) (Triple.tailDart w i j i (1, 2)) *
        Equiv.swap (Triple.tailDart w i j i (1, 3)) (Triple.tailDart w i j i (2, 3)) *
        Equiv.swap (Triple.tailDart w i j i (1, 1)) (Triple.tailDart w i j i (2, 1)) :=
  PD.trianglePerm_mk (closureDiagram (w ++ [(i, true), (j, true), (i, true)]))
    (Triple.first w i j i) (Triple.second w i j i) (Triple.third w i j i)

/-- On the twelve darts at the three last crossings, the exchange of passages is the model
one. -/
theorem passPerm_tailDart (q : Fin 3 × ZMod 4) :
    passPerm w i j (Triple.tailDart w i j i q) = Triple.tailDart w i j i (modelPerm q) := by
  rw [passPerm_eq]
  simp only [modelPerm, Equiv.Perm.mul_apply, (Triple.tailDart_injective w i j i).swap_apply]

/-- The exchange of passages fixes the darts at the crossings of the letters of `w`. -/
theorem passPerm_head (a : Fin w.length) (d : ZMod 4) :
    passPerm w i j ((Triple.isWordPrefix w i j i).head a, d) =
      ((Triple.isWordPrefix w i j i).head a, d) := by
  have hne := Triple.head_ne_tailDart w i j i a d
  rw [passPerm_eq]
  simp only [Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), Equiv.swap_apply_of_ne_of_ne (hne _) (hne _),
    Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), Equiv.swap_apply_of_ne_of_ne (hne _) (hne _),
    Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), Equiv.swap_apply_of_ne_of_ne (hne _) (hne _)]

/-- The two words of the braid relation have the same length. -/
theorem length_eq : (w ++ [(i, true), (j, true), (i, true)]).length =
    (w ++ [(j, true), (i, true), (j, true)]).length := by
  simp

/-- The matching of the crossings of the two closure diagrams: the first and the third of the
three last crossings are exchanged, and every other crossing keeps its place in the word. -/
def flipCrossing : Fin (w ++ [(i, true), (j, true), (i, true)]).length ≃
    Fin (w ++ [(j, true), (i, true), (j, true)]).length :=
  (Equiv.swap (Triple.first w i j i) (Triple.third w i j i)).trans (finCongr (length_eq w i j))

/-- The matching of the crossings keeps the crossings of the letters of `w`. -/
theorem flipCrossing_head (a : Fin w.length) :
    flipCrossing w i j ((Triple.isWordPrefix w i j i).head a) =
      (Triple.isWordPrefix w j i j).head a := by
  unfold flipCrossing
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (Triple.head_ne_first w i j i a)
    (Triple.head_ne_third w i j i a)]
  exact Fin.ext rfl

/-- The matching of the crossings sends the first of the three last crossings to the third. -/
theorem flipCrossing_first : flipCrossing w i j (Triple.first w i j i) = Triple.third w j i j := by
  unfold flipCrossing
  rw [Equiv.trans_apply, Equiv.swap_apply_left]
  exact Fin.ext rfl

/-- The matching of the crossings keeps the second of the three last crossings. -/
theorem flipCrossing_second :
    flipCrossing w i j (Triple.second w i j i) = Triple.second w j i j := by
  unfold flipCrossing
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (Triple.first_ne_second w i j i).symm
    (Triple.second_ne_third w i j i)]
  exact Fin.ext rfl

/-- The matching of the crossings sends the third of the three last crossings to the first. -/
theorem flipCrossing_third : flipCrossing w i j (Triple.third w i j i) = Triple.first w j i j := by
  unfold flipCrossing
  rw [Equiv.trans_apply, Equiv.swap_apply_right]
  exact Fin.ext rfl

/-- The matching of the darts of the two closure diagrams: the exchange of passages at the
triangle, followed by the matching of the crossings. -/
def flipDart (d : Fin (w ++ [(i, true), (j, true), (i, true)]).length × ZMod 4) :
    Fin (w ++ [(j, true), (i, true), (j, true)]).length × ZMod 4 :=
  (flipCrossing w i j (passPerm w i j d).1, (passPerm w i j d).2)

/-- The matching of the darts keeps the darts at the crossings of the letters of `w`. -/
theorem flipDart_head (a : Fin w.length) (d : ZMod 4) :
    flipDart w i j ((Triple.isWordPrefix w i j i).head a, d) =
      ((Triple.isWordPrefix w j i j).head a, d) := by
  unfold flipDart
  rw [passPerm_head]
  exact Prod.ext (flipCrossing_head w i j a) rfl

/-- The matching of the darts at the three last crossings, in terms of the model of the triangle. -/
theorem flipDart_tailDart (q : Fin 3 × ZMod 4) :
    flipDart w i j (Triple.tailDart w i j i q) = Triple.tailDart w j i j (modelFlip q) := by
  unfold flipDart modelFlip
  rw [passPerm_tailDart]
  generalize modelPerm q = q'
  obtain ⟨k, d⟩ := q'
  fin_cases k
  · exact Prod.ext (flipCrossing_first w i j) rfl
  · exact Prod.ext (flipCrossing_second w i j) rfl
  · exact Prod.ext (flipCrossing_third w i j) rfl

/-- The matching of a dart at the three last crossings, once its image in the model is known. -/
theorem flipDart_of_eq {q q' : Fin 3 × ZMod 4} (h : modelFlip q = q') :
    flipDart w i j (Triple.tailDart w i j i q) = Triple.tailDart w j i j q' := by
  rw [flipDart_tailDart, h]

/-- The matching of the darts carries the arcs of the first closure diagram that leave a crossing
downwards to arcs of the second one. -/
theorem closureEdge_flipDart_of_below (hij : i.val + 1 = j.val)
    (y : Fin (w ++ [(i, true), (j, true), (i, true)]).length × ZMod 4) (hy : y.2 = 0 ∨ y.2 = 3) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)]) (flipDart w i j y) =
      flipDart w i j (closureEdge (w ++ [(i, true), (j, true), (i, true)]) y) := by
  obtain ⟨m, d⟩ := y
  change d = 0 ∨ d = 3 at hy
  by_cases hm : m.val < w.length
  · rw [(Triple.isWordPrefix w i j i).eq_head_of_lt hm]
    obtain ⟨p, j', k, hj, hjk, hd | hd⟩ := exists_below_or_above w (⟨m.val, hm⟩, d)
    · obtain ⟨hmj, rfl⟩ := Prod.mk.inj hd
      rw [hmj]
      by_cases hor : j' < k ∨ ∀ m' : Fin (w ++ [(i, true), (j, true), (i, true)]).length,
          w.length ≤ m'.val → ¬ Touches (w ++ [(i, true), (j, true), (i, true)]) p m'
      · have hor₂ : j' < k ∨ ∀ m' : Fin (w ++ [(j, true), (i, true), (j, true)]).length,
            w.length ≤ m'.val → ¬ Touches (w ++ [(j, true), (i, true), (j, true)]) p m' := by
          rcases hor with hlt | htail
          · exact Or.inl hlt
          · right
            have h1 : ¬ (p = i.val ∨ p = i.val + 1) := fun hq =>
              htail (Triple.first w i j i) le_rfl ((Triple.touches_first w i j i p).2 hq)
            have h2 : ¬ (p = j.val ∨ p = j.val + 1) := fun hq =>
              htail (Triple.second w i j i) (Nat.le_succ _)
                ((Triple.touches_second w i j i p).2 hq)
            intro m' hm' hq
            rcases Triple.eq_of_le w j i j m' hm' with rfl | rfl | rfl
            · exact h2 ((Triple.touches_first w j i j p).1 hq)
            · exact h1 ((Triple.touches_second w j i j p).1 hq)
            · exact h2 ((Triple.touches_third w j i j p).1 hq)
        rw [flipDart_head, (Triple.isWordPrefix w i j i).closureEdge_head hj hjk hor,
          flipDart_head]
        exact (Triple.isWordPrefix w j i j).closureEdge_head hj hjk hor₂
      · rw [not_or] at hor
        obtain ⟨hkj, htail⟩ := hor
        have hp : p = i.val ∨ p = i.val + 1 ∨ p = i.val + 2 := by
          by_contra hcon
          apply htail
          intro m' hm' hq
          rcases Triple.eq_of_le w i j i m' hm' with rfl | rfl | rfl
          · have := (Triple.touches_first w i j i p).1 hq
            omega
          · have := (Triple.touches_second w i j i p).1 hq
            omega
          · have := (Triple.touches_third w i j i p).1 hq
            omega
        rcases hp with hp | hp | hp
        · have e2 : flipDart w i j (Triple.first w i j i, 2) = (Triple.second w j i j, 2) :=
            flipDart_of_eq w i j (q := (0, 2)) (q' := (1, 2)) (by decide)
          rw [flipDart_head, iji_edge_head_left w i j hij hj hjk (not_lt.1 hkj) hp, e2]
          exact jij_edge_head_left w i j hij hj hjk (not_lt.1 hkj) hp
        · have e2 : flipDart w i j (Triple.first w i j i, 1) = (Triple.first w j i j, 2) :=
            flipDart_of_eq w i j (q := (0, 1)) (q' := (0, 2)) (by decide)
          rw [flipDart_head, iji_edge_head_middle w i j hij hj hjk (not_lt.1 hkj) hp, e2]
          exact jij_edge_head_middle w i j hij hj hjk (not_lt.1 hkj) hp
        · have e2 : flipDart w i j (Triple.second w i j i, 1) = (Triple.first w j i j, 1) :=
            flipDart_of_eq w i j (q := (1, 1)) (q' := (0, 1)) (by decide)
          rw [flipDart_head, iji_edge_head_right w i j hij hj hjk (not_lt.1 hkj) hp, e2]
          exact jij_edge_head_right w i j hij hj hjk (not_lt.1 hkj) hp
    · exfalso
      have h1 : d = dartAt w k p false := (Prod.mk.inj hd).2
      rw [h1] at hy
      exact absurd ((dartAt_below_iff w k p false).1 hy) (by decide)
  · rcases Triple.eq_of_le w i j i m (not_lt.1 hm) with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl
    · have e1 : flipDart w i j (Triple.first w i j i, 0) = (Triple.second w j i j, 0) :=
        flipDart_of_eq w i j (q := (0, 0)) (q' := (1, 0)) (by decide)
      have e2 : flipDart w i j (Triple.second w i j i, 2) = (Triple.third w j i j, 2) :=
        flipDart_of_eq w i j (q := (1, 2)) (q' := (2, 2)) (by decide)
      rw [iji_edge_first_zero w i j hij, e1, e2]
      exact jij_edge_second_zero w i j hij
    · have e1 : flipDart w i j (Triple.first w i j i, 3) = (Triple.first w j i j, 0) :=
        flipDart_of_eq w i j (q := (0, 3)) (q' := (0, 0)) (by decide)
      have e2 : flipDart w i j (Triple.third w i j i, 2) = (Triple.third w j i j, 1) :=
        flipDart_of_eq w i j (q := (2, 2)) (q' := (2, 1)) (by decide)
      rw [iji_edge_first_three w i j hij, e1, e2]
      exact jij_edge_first_zero w i j hij
    · have e1 : flipDart w i j (Triple.second w i j i, 0) = (Triple.third w j i j, 0) :=
        flipDart_of_eq w i j (q := (1, 0)) (q' := (2, 0)) (by decide)
      by_cases hw : ∀ j' : Fin w.length, ¬ Touches w (i.val + 2) j'
      · have e2 : flipDart w i j (Triple.second w i j i, 1) = (Triple.first w j i j, 1) :=
        flipDart_of_eq w i j (q := (1, 1)) (q' := (0, 1)) (by decide)
        rw [iji_edge_second_zero_closed w i j hij hw, e1, e2]
        exact jij_edge_third_zero_closed w i j hij hw
      · obtain ⟨j', k, hj, hjk, hkj⟩ := exists_last_first (Touches w (i.val + 2))
          (by
            by_contra hnone
            exact hw fun j' hj' => hnone ⟨j', hj'⟩)
        rw [iji_edge_second_zero_head w i j hij hjk hkj rfl, flipDart_head, e1]
        exact jij_edge_third_zero_head w i j hij hjk hkj rfl
    · have e1 : flipDart w i j (Triple.second w i j i, 3) = (Triple.first w j i j, 3) :=
        flipDart_of_eq w i j (q := (1, 3)) (q' := (0, 3)) (by decide)
      have e2 : flipDart w i j (Triple.third w i j i, 1) = (Triple.second w j i j, 1) :=
        flipDart_of_eq w i j (q := (2, 1)) (q' := (1, 1)) (by decide)
      rw [iji_edge_second_three w i j hij, e1, e2]
      exact jij_edge_first_three w i j hij
    · have e1 : flipDart w i j (Triple.third w i j i, 0) = (Triple.third w j i j, 3) :=
        flipDart_of_eq w i j (q := (2, 0)) (q' := (2, 3)) (by decide)
      by_cases hw : ∀ j' : Fin w.length, ¬ Touches w (i.val + 1) j'
      · have e2 : flipDart w i j (Triple.first w i j i, 1) = (Triple.first w j i j, 2) :=
        flipDart_of_eq w i j (q := (0, 1)) (q' := (0, 2)) (by decide)
        rw [iji_edge_third_zero_closed w i j hw, e1, e2]
        exact jij_edge_third_three_closed w i j hij hw
      · obtain ⟨j', k, hj, hjk, hkj⟩ := exists_last_first (Touches w (i.val + 1))
          (by
            by_contra hnone
            exact hw fun j' hj' => hnone ⟨j', hj'⟩)
        rw [iji_edge_third_zero_head w i j hij hjk hkj rfl, flipDart_head, e1]
        exact jij_edge_third_three_head w i j hij hjk hkj rfl
    · have e1 : flipDart w i j (Triple.third w i j i, 3) = (Triple.second w j i j, 3) :=
        flipDart_of_eq w i j (q := (2, 3)) (q' := (1, 3)) (by decide)
      by_cases hw : ∀ j' : Fin w.length, ¬ Touches w i.val j'
      · have e2 : flipDart w i j (Triple.first w i j i, 2) = (Triple.second w j i j, 2) :=
        flipDart_of_eq w i j (q := (0, 2)) (q' := (1, 2)) (by decide)
        rw [iji_edge_third_three_closed w i j hw, e1, e2]
        exact jij_edge_second_three_closed w i j hij hw
      · obtain ⟨j', k, hj, hjk, hkj⟩ := exists_last_first (Touches w i.val)
          (by
            by_contra hnone
            exact hw fun j' hj' => hnone ⟨j', hj'⟩)
        rw [iji_edge_third_three_head w i j hij hjk hkj rfl, flipDart_head, e1]
        exact jij_edge_second_three_head w i j hij hjk hkj rfl

/-- The matching of the darts carries the arcs of the first closure diagram to the arcs of the
second one. -/
theorem closureEdge_flipDart (hij : i.val + 1 = j.val)
    (y : Fin (w ++ [(i, true), (j, true), (i, true)]).length × ZMod 4) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)]) (flipDart w i j y) =
      flipDart w i j (closureEdge (w ++ [(i, true), (j, true), (i, true)]) y) := by
  by_cases hy : y.2 = 0 ∨ y.2 = 3
  · exact closureEdge_flipDart_of_below w i j hij y hy
  · have hy' := (closureEdge_below_iff (w ++ [(i, true), (j, true), (i, true)]) y).2 hy
    have h := closureEdge_flipDart_of_below w i j hij _ hy'
    rw [closureEdge_closureEdge] at h
    rw [← h, closureEdge_closureEdge]

/-- The matching of the crossings keeps the exponent signs of the letters. -/
theorem get_flipCrossing_snd (c : Fin (w ++ [(i, true), (j, true), (i, true)]).length) :
    ((w ++ [(j, true), (i, true), (j, true)]).get (flipCrossing w i j c)).2 =
      ((w ++ [(i, true), (j, true), (i, true)]).get c).2 := by
  by_cases hc : c.val < w.length
  · rw [(Triple.isWordPrefix w i j i).eq_head_of_lt hc, flipCrossing_head]
    exact ((Triple.isWordPrefix w j i j).snd_eq _).trans
      ((Triple.isWordPrefix w i j i).snd_eq _).symm
  · rcases Triple.eq_of_le w i j i c (not_lt.1 hc) with rfl | rfl | rfl
    · rw [flipCrossing_first, Triple.get_third, Triple.get_first]
    · rw [flipCrossing_second, Triple.get_second, Triple.get_second]
    · rw [flipCrossing_third, Triple.get_first, Triple.get_third]

/-- The two closure diagrams have the same number of components without crossings. -/
theorem loops_eq : (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).loops =
    (closureDiagram (w ++ [(j, true), (i, true), (j, true)])).loops := by
  rw [loops_closureDiagram_eq_card_filter, loops_closureDiagram_eq_card_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Triple.forall_not_touches_iff, Triple.forall_not_touches_iff]
  constructor <;> rintro ⟨h, h1, h2, -⟩ <;> exact ⟨h, h2, h1, h2⟩

/-- **The braid relation flips a triangle.** The closure diagram of the word
`w ++ [(i, true), (j, true), (i, true)]` with the triangle at its three last crossings flipped is
a relabelling of the closure diagram of `w ++ [(j, true), (i, true), (j, true)]`, which carries
the directions of the strands down the braid to each other. -/
theorem isoCarrying (hij : i.val + 1 = j.val) :
    PD.IsoCarrying
      ((closureDiagram (w ++ [(i, true), (j, true), (i, true)])).flipTriangle
        (Triple.third w i j i, 1) (Triple.first w i j i, 3) (Triple.second w i j i, 2))
      (closureDiagram (w ++ [(j, true), (i, true), (j, true)]))
      (closureOrientation (w ++ [(i, true), (j, true), (i, true)])).out
      (closureOrientation (w ++ [(j, true), (i, true), (j, true)])).out := by
  have hE : ∀ (W : List (Fin (n - 1) × Bool)) (x : Fin W.length × ZMod 4),
      (closureDiagram W).edge x = closureEdge W x := fun _ _ => rfl
  have hedge : ∀ y : (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).Dart,
      (closureDiagram (w ++ [(j, true), (i, true), (j, true)])).edge (flipDart w i j y) =
        flipDart w i j ((closureDiagram (w ++ [(i, true), (j, true), (i, true)])).edge y) :=
    fun y =>
    (hE _ _).trans ((closureEdge_flipDart w i j hij y).trans
      (congrArg (flipDart w i j) (hE _ y).symm))
  have h := PD.isoCarrying_conjEdge
    (D := closureDiagram (w ++ [(i, true), (j, true), (i, true)]))
    (D' := closureDiagram (w ++ [(j, true), (i, true), (j, true)]))
    (dir := (closureOrientation (w ++ [(i, true), (j, true), (i, true)])).out)
    (dir' := (closureOrientation (w ++ [(j, true), (i, true), (j, true)])).out)
    (passPerm w i j)
    (PD.conjPlanar_trianglePerm (Triple.first_ne_third w i j i).symm
      (Triple.first_ne_second w i j i) (Triple.second_ne_third w i j i).symm
      (closureEdge_symm (iji_edge_first_three w i j hij)) (iji_edge_first_zero w i j hij)
      (iji_edge_second_three w i j hij))
    (flipCrossing w i j) (loops_eq w i j) hedge
    (fun c i' => congrArg (fun b => decide (i' = 1 ∨ i' = 3) == b) (get_flipCrossing_snd w i j c))
    (fun _ _ => rfl)
  exact h

/-- At the third of the three last crossings, the strand from the upper right to the lower left
passes over. -/
theorem isOver_third_one :
    (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).isOver (Triple.third w i j i, 1) =
      true := by
  change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) ==
    ((w ++ [(i, true), (j, true), (i, true)]).get (Triple.third w i j i)).2) = true
  rw [Triple.get_third]
  rfl

/-- At the first of the three last crossings, the strand from the upper right to the lower left
passes over. -/
theorem isOver_first_three :
    (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).isOver (Triple.first w i j i, 3) =
      true := by
  change (decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) ==
    ((w ++ [(i, true), (j, true), (i, true)]).get (Triple.first w i j i)).2) = true
  rw [Triple.get_first]
  rfl

/-- At the second of the three last crossings, the strand from the upper left to the lower right
passes under. -/
theorem isOver_second_two :
    (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).isOver (Triple.second w i j i, 2) =
      false := by
  change (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) ==
    ((w ++ [(i, true), (j, true), (i, true)]).get (Triple.second w i j i)).2) = false
  rw [Triple.get_second]
  rfl

/-- **The braid relation flips an oriented triangle.** With the strands directed down the braid,
the closure diagram of `w ++ [(j, true), (i, true), (j, true)]` is that of
`w ++ [(i, true), (j, true), (i, true)]` with a strand moved across the triangle at its three
last crossings, all three of which are positive. -/
theorem flipsOrientedTriangle (hij : i.val + 1 = j.val) :
    PD.FlipsOrientedTriangle true true true
      ⟨closureDiagram (w ++ [(i, true), (j, true), (i, true)]),
        closureOrientation (w ++ [(i, true), (j, true), (i, true)])⟩
      ⟨closureDiagram (w ++ [(j, true), (i, true), (j, true)]),
        closureOrientation (w ++ [(j, true), (i, true), (j, true)])⟩ := by
  have hb := isOver_first_three w i j
  have s1 := (sign_closureOrientation_eq_one_iff (w ++ [(i, true), (j, true), (i, true)])
    (Triple.first w i j i)).2 (by rw [Triple.get_first])
  have s2 := (sign_closureOrientation_eq_one_iff (w ++ [(i, true), (j, true), (i, true)])
    (Triple.second w i j i)).2 (by rw [Triple.get_second])
  have s3 := (sign_closureOrientation_eq_one_iff (w ++ [(i, true), (j, true), (i, true)])
    (Triple.third w i j i)).2 (by rw [Triple.get_third])
  have htm : (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).sign
      (closureOrientation (w ++ [(i, true), (j, true), (i, true)]))
      (if (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).isOver
          (Triple.first w i j i, 3) then
        Triple.third w i j i else Triple.second w i j i) = 1 :=
    (congrArg ((closureDiagram (w ++ [(i, true), (j, true), (i, true)])).sign
      (closureOrientation (w ++ [(i, true), (j, true), (i, true)]))) (if_pos hb)).trans s3
  have htb : (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).sign
      (closureOrientation (w ++ [(i, true), (j, true), (i, true)]))
      (if (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).isOver
          (Triple.first w i j i, 3) then
        Triple.second w i j i else Triple.third w i j i) = 1 :=
    (congrArg ((closureDiagram (w ++ [(i, true), (j, true), (i, true)])).sign
      (closureOrientation (w ++ [(i, true), (j, true), (i, true)]))) (if_pos hb)).trans s2
  exact PD.flipsOrientedTriangle_iff.2
    ⟨(Triple.third w i j i, 1), (Triple.first w i j i, 3), (Triple.second w i j i, 2),
    (Triple.first_ne_third w i j i).symm, Triple.first_ne_second w i j i,
    (Triple.second_ne_third w i j i).symm,
    closureEdge_symm (iji_edge_first_three w i j hij), iji_edge_first_zero w i j hij,
    iji_edge_second_three w i j hij, isOver_third_one w i j, isOver_second_two w i j,
    ⟨fun _ => htm, fun _ => rfl⟩, ⟨fun _ => htb, fun _ => rfl⟩,
    ⟨fun _ => s1, fun _ => rfl⟩, isoCarrying w i j hij⟩

/-- **The braid relation is an oriented third Reidemeister move**, of the form in which the
three crossings are positive. -/
theorem isOrientedMove (hij : i.val + 1 = j.val) :
    PD.IsOrientedMove (.inr (.inr (true, true, true)))
      ⟨closureDiagram (w ++ [(i, true), (j, true), (i, true)]),
        closureOrientation (w ++ [(i, true), (j, true), (i, true)])⟩
      ⟨closureDiagram (w ++ [(j, true), (i, true), (j, true)]),
        closureOrientation (w ++ [(j, true), (i, true), (j, true)])⟩ :=
  flipsOrientedTriangle w i j hij

end Triangle

end Braid


end
