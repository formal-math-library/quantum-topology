/-
Bicoloured dart maps with four darts at every vertex, domains on their corners, and the
rectangles of squares developed from one corner.
-/
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-!
# Developing rectangles in a bicoloured dart map

Two transverse families of circles on a surface cut it into regions.  We record this picture by
its darts, the four half-edges at each crossing: `rot` is the quarter turn counterclockwise,
`flip` exchanges the two ends of an edge and the colour tells the two families apart.  The corner
of a dart `h` is the quadrant between `h` and `rot h`; the corners of one region are the orbit
of `next`.  A domain is an integer function on corners that is constant along `next`.

The lemmas here are the bookkeeping for the combinatorial classification of the positive domains
of index one of nice diagrams: the squares met by a positive domain next to one of its corners
develop to a rectangle `pos h j s`, and such a rectangle never meets itself with a half turn.

## Main statements

* `FloerAnalysis.DartMap.east_pos`: in a developed rectangle going east commutes with going north.
* `FloerAnalysis.DartMap.pos_ne_rot_rot_pos`: a developed rectangle does not meet itself rotated
  by a half turn.
-/

namespace FloerAnalysis

/-- The darts at the crossings of two families of transverse circles: `rot` turns a dart a
quarter turn counterclockwise, `flip` takes it to the other end of its edge, and `colour` says to
which family its edge belongs. -/
structure DartMap (H : Type*) where
  /-- The next dart counterclockwise at the same vertex. -/
  rot : Equiv.Perm H
  /-- The other end of the edge. -/
  flip : Equiv.Perm H
  /-- The family of circles of the edge. -/
  colour : H → Bool
  /-- There are four darts at a vertex. -/
  rot_four : ∀ h, rot (rot (rot (rot h))) = h
  /-- A half turn moves every dart. -/
  rot_rot_ne : ∀ h, rot (rot h) ≠ h
  /-- An edge has two ends. -/
  flip_flip : ∀ h, flip (flip h) = h
  /-- The two ends of an edge are different darts. -/
  flip_ne : ∀ h, flip h ≠ h
  /-- Neighbouring darts at a vertex belong to different families. -/
  colour_rot : ∀ h, colour (rot h) = !colour h
  /-- The two ends of an edge belong to the same family. -/
  colour_flip : ∀ h, colour (flip h) = colour h

namespace DartMap

variable {H : Type*} (M : DartMap H)

/-- The next corner of the same region. -/
def next : Equiv.Perm H := M.rot * M.rot * M.rot * M.flip

/-- The dart of the same direction at the next vertex along its circle. -/
def east : Equiv.Perm H := M.rot * M.rot * M.flip

/-- The dart parallel to a given one at the next vertex across the circle of that dart, reached
along the dart a quarter turn to its left. -/
def north : Equiv.Perm H := M.rot * M.flip * M.rot

/-- The dart at the position `(j, s)` of the rectangle developed from `h`: `j` steps east, then
`s` steps north. -/
def pos (h : H) (j s : ℕ) : H := M.north^[s] (M.east^[j] h)

theorem next_apply (h : H) : M.next h = M.rot (M.rot (M.rot (M.flip h))) := rfl

theorem east_apply (h : H) : M.east h = M.rot (M.rot (M.flip h)) := rfl

theorem north_apply (h : H) : M.north h = M.rot (M.flip (M.rot h)) := rfl

theorem next_eq_rot_east (h : H) : M.next h = M.rot (M.east h) := rfl

theorem colour_east (h : H) : M.colour (M.east h) = M.colour h := by
  simp [east_apply, colour_rot, colour_flip]

theorem colour_north (h : H) : M.colour (M.north h) = M.colour h := by
  simp [north_apply, colour_rot, colour_flip]

theorem colour_next (h : H) : M.colour (M.next h) = !M.colour h := by
  simp [next_apply, colour_rot, colour_flip]

/-- A quarter turn moves every dart to a dart of the other colour. -/
theorem rot_ne (h : H) : M.rot h ≠ h := by
  intro e
  have := M.colour_rot h
  rw [e] at this
  simp at this

@[simp]
theorem pos_zero (h : H) : M.pos h 0 0 = h := rfl

theorem pos_succ_right (h : H) (j s : ℕ) : M.pos h j (s + 1) = M.north (M.pos h j s) :=
  Function.iterate_succ_apply' _ _ _

theorem pos_succ_left (h : H) (j : ℕ) : M.pos h (j + 1) 0 = M.east (M.pos h j 0) :=
  Function.iterate_succ_apply' _ _ _

theorem colour_pos (h : H) (j s : ℕ) : M.colour (M.pos h j s) = M.colour h := by
  induction s with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih => rw [pos_succ_left, colour_east, ih]
  | succ s ih => rw [pos_succ_right, colour_north, ih]

/-- The dart `k` leaves the vertex of the dart `v`. -/
def AtVertex (v k : H) : Prop :=
  k = v ∨ k = M.rot v ∨ k = M.rot (M.rot v) ∨ k = M.rot (M.rot (M.rot v))

theorem atVertex_refl (v : H) : M.AtVertex v v :=
  Or.inl rfl

variable {M}

theorem AtVertex.rot {v k : H} (h : M.AtVertex v k) : M.AtVertex v (M.rot k) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [AtVertex, M.rot_four]

theorem AtVertex.trans {v u k : H} (h : M.AtVertex v u) (h' : M.AtVertex u k) :
    M.AtVertex v k := by
  rcases h' with rfl | rfl | rfl | rfl
  exacts [h, h.rot, h.rot.rot, h.rot.rot.rot]

theorem AtVertex.symm {v k : H} (h : M.AtVertex v k) : M.AtVertex k v := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [AtVertex, M.rot_four]

/-- A property of vertices holds at all darts of a vertex as soon as it holds at one. -/
theorem AtVertex.iff {P : H → Prop} (hP : ∀ q, P (M.rot q) ↔ P q) {v k : H}
    (h : M.AtVertex v k) : P k ↔ P v := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [hP]

variable (M)

/-- The corner of `h` is a square: four steps of `next` return to it and two do not. -/
def IsSquareAt (h : H) : Prop :=
  M.next (M.next (M.next (M.next h))) = h ∧ M.next (M.next h) ≠ h

/-- A function on corners is constant on regions. -/
def IsFaceConstant (D : H → ℤ) : Prop :=
  ∀ h, D (M.next h) = D h

/-- The coefficients in opposite quadrants at the vertex of `h` have equal sums. -/
def Balanced (D : H → ℤ) (h : H) : Prop :=
  D h + D (M.rot (M.rot h)) = D (M.rot h) + D (M.rot (M.rot (M.rot h)))

/-- The quadrant of `h` has coefficient one and the other three at its vertex zero. -/
def IsTip (D : H → ℤ) (h : H) : Prop :=
  D h = 1 ∧ D (M.rot h) = 0 ∧ D (M.rot (M.rot h)) = 0 ∧ D (M.rot (M.rot (M.rot h))) = 0

theorem balanced_rot_iff (D : H → ℤ) (h : H) : M.Balanced D (M.rot h) ↔ M.Balanced D h := by
  simp only [Balanced, M.rot_four]
  constructor <;> intro e <;> linarith

variable {M}

/-- At a square going east and then north is going north and then east. -/
theorem east_north {h : H} (hsq : M.IsSquareAt h) : M.east (M.north h) = M.north (M.east h) := by
  have e := congrArg (fun x => M.rot (M.rot (M.flip (M.rot (M.flip (M.rot x)))))) hsq.1
  simp only [next_apply, M.rot_four, M.flip_flip] at e
  simp only [east_apply, north_apply]
  exact e.symm

section FaceConstant

variable {D : H → ℤ} (hD : M.IsFaceConstant D)
include hD

/-- The quadrant left of the dart one step east is the square of the given dart. -/
theorem apply_rot_east (h : H) : D (M.rot (M.east h)) = D h := hD h

/-- The quadrant diagonal to the dart one step east is the one right of the given dart. -/
theorem apply_rot_rot_east (h : H) :
    D (M.rot (M.rot (M.east h))) = D (M.rot (M.rot (M.rot h))) := by
  rw [east_apply, M.rot_four, ← hD (M.flip h), next_apply, M.flip_flip]

/-- The quadrant right of the dart one step north is the square of the given dart. -/
theorem apply_rot_rot_rot_north (h : H) :
    D (M.rot (M.rot (M.rot (M.north h)))) = D h := by
  rw [north_apply, M.rot_four, ← hD, next_apply, M.flip_flip, M.rot_four]

/-- The quadrant diagonal to the dart one step north is the one left of the given dart. -/
theorem apply_rot_rot_north (h : H) : D (M.rot (M.rot (M.north h))) = D (M.rot h) := by
  have : M.rot (M.rot (M.north h)) = M.next (M.rot h) := by
    simp [north_apply, next_apply]
  rw [this, hD]

/-- The quadrant diagonal to the dart one step east and one step north is the square of the given
dart. -/
theorem apply_rot_rot_north_east (h : H) : D (M.rot (M.rot (M.north (M.east h)))) = D h := by
  rw [apply_rot_rot_north hD, apply_rot_east hD]

end FaceConstant

variable (M) in
/-- The positions `(j, s)` with `j < L` and `s < n` of the rectangle developed from `h` carry
positive coefficients. -/
def PosOn (D : H → ℤ) (h : H) (L n : ℕ) : Prop :=
  ∀ j < L, ∀ s < n, 0 < D (M.pos h j s)

theorem PosOn.mono {D : H → ℤ} {h : H} {L L' n n' : ℕ} (hp : M.PosOn D h L n) (hL : L' ≤ L)
    (hn : n' ≤ n) : M.PosOn D h L' n' :=
  fun j hj s hs => hp j (hj.trans_le hL) s (hs.trans_le hn)

section Development

variable {D : H → ℤ} {h : H} {L n : ℕ}

/-- In a developed rectangle of squares, the position one step east is reached by going east. -/
theorem east_pos (hsq : ∀ k, 0 < D k → M.IsSquareAt k) (hp : M.PosOn D h L n) {j : ℕ}
    (hj : j < L) : ∀ {s : ℕ}, s ≤ n → M.east (M.pos h j s) = M.pos h (j + 1) s
  | 0, _ => (M.pos_succ_left h j).symm
  | s + 1, hs => by
    rw [pos_succ_right, pos_succ_right, east_north (hsq _ (hp j hj s hs)),
      east_pos hsq hp hj (Nat.le_of_succ_le hs)]

/-- The quadrant left of a vertex on a line of a developed rectangle is the square before it. -/
theorem apply_rot_pos (hD : M.IsFaceConstant D) (hsq : ∀ k, 0 < D k → M.IsSquareAt k)
    (hp : M.PosOn D h L n) {j s : ℕ} (hj : j < L) (hs : s ≤ n) :
    D (M.rot (M.pos h (j + 1) s)) = D (M.pos h j s) := by
  rw [← east_pos hsq hp hj hs, apply_rot_east hD]

/-- The quadrant diagonal to a vertex of a developed rectangle is the square below left of it. -/
theorem apply_rot_rot_pos (hD : M.IsFaceConstant D) (hsq : ∀ k, 0 < D k → M.IsSquareAt k)
    (hp : M.PosOn D h L n) {j s : ℕ} (hj : j < L) (hs : s ≤ n) :
    D (M.rot (M.rot (M.pos h (j + 1) (s + 1)))) = D (M.pos h j s) := by
  rw [pos_succ_right, ← east_pos hsq hp hj hs, apply_rot_rot_north_east hD]

/-- The quadrant right of a vertex of a developed rectangle is the square below it. -/
theorem apply_rot_rot_rot_pos (hD : M.IsFaceConstant D) (h : H) (j s : ℕ) :
    D (M.rot (M.rot (M.rot (M.pos h j (s + 1))))) = D (M.pos h j s) := by
  rw [pos_succ_right, apply_rot_rot_rot_north hD]

/-- A half turn carries a coincidence one step east to one step west. -/
theorem rot_rot_coincidence_east (hsq : ∀ k, 0 < D k → M.IsSquareAt k) (hp : M.PosOn D h L n)
    {i j s t : ℕ} (hi : i < L) (hj : j < L) (hs : s ≤ n) (ht : t ≤ n)
    (e : M.pos h i s = M.rot (M.rot (M.pos h (j + 1) t))) :
    M.pos h (i + 1) s = M.rot (M.rot (M.pos h j t)) := by
  rw [← east_pos hsq hp hj ht, east_apply, M.rot_four] at e
  rw [← east_pos hsq hp hi hs, east_apply, e, M.flip_flip]

/-- A half turn carries a coincidence one step north to one step south. -/
theorem rot_rot_coincidence_north {i j s t : ℕ}
    (e : M.pos h i s = M.rot (M.rot (M.pos h j (t + 1)))) :
    M.pos h i (s + 1) = M.rot (M.rot (M.pos h j t)) := by
  rw [pos_succ_right, north_apply] at e
  rw [pos_succ_right, north_apply, e, M.rot_four, M.flip_flip]

/-- The vertices at the two ends of a diagonal of a square do not agree with a half turn. -/
theorem pos_succ_succ_ne (hsq : ∀ k, 0 < D k → M.IsSquareAt k) (hp : M.PosOn D h L n)
    {i s : ℕ} (hi : i < L) (hs : s < n) :
    M.pos h (i + 1) (s + 1) ≠ M.rot (M.rot (M.pos h i s)) := by
  intro e
  rw [pos_succ_right, ← east_pos hsq hp hi hs.le, north_apply, ← next_eq_rot_east] at e
  refine (hsq _ (hp i hi s hs)).2 ?_
  rw [next_apply, e, M.rot_four]

/-- A developed rectangle of squares never meets itself turned by a half turn: such a
coincidence would slide to the middle, where it makes an edge or a square symmetric. -/
theorem pos_ne_rot_rot_pos (hsq : ∀ k, 0 < D k → M.IsSquareAt k) (hp : M.PosOn D h L n)
    {i j s t : ℕ} (hi : i ≤ L) (hs : s ≤ n) (hj : j ≤ L) (ht : t ≤ n) :
    M.pos h i s ≠ M.rot (M.rot (M.pos h j t)) := by
  suffices key : ∀ N i j s t : ℕ, i ≤ L → s ≤ n → j ≤ L → t ≤ n →
      (((i : ℤ) - j).natAbs + ((s : ℤ) - t).natAbs ≤ N) →
      M.pos h i s ≠ M.rot (M.rot (M.pos h j t)) from
    key _ i j s t hi hs hj ht le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro i j s t hi hs hj ht hN e
  have e' : M.pos h j t = M.rot (M.rot (M.pos h i s)) := by rw [e, M.rot_four]
  by_cases h1 : i + 2 ≤ j
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact ih (N - 2) (by omega) (i + 1) j' s t (by omega) hs (by omega) ht (by omega)
      (rot_rot_coincidence_east hsq hp (by omega) (by omega) hs ht e)
  by_cases h2 : j + 2 ≤ i
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact ih (N - 2) (by omega) (j + 1) i' t s (by omega) ht (by omega) hs (by omega)
      (rot_rot_coincidence_east hsq hp (by omega) (by omega) ht hs e')
  by_cases h3 : s + 2 ≤ t
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact ih (N - 2) (by omega) i j (s + 1) t' hi (by omega) hj (by omega) (by omega)
      (rot_rot_coincidence_north e)
  by_cases h4 : t + 2 ≤ s
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact ih (N - 2) (by omega) j i (t + 1) s' hj (by omega) hi (by omega) (by omega)
      (rot_rot_coincidence_north e')
  obtain rfl | rfl | rfl : i = j ∨ j = i + 1 ∨ i = j + 1 := by omega
  · obtain rfl | rfl | rfl : s = t ∨ t = s + 1 ∨ s = t + 1 := by omega
    · exact M.rot_rot_ne _ e.symm
    · rw [pos_succ_right, north_apply] at e
      have : M.rot (M.pos h i s) = M.flip (M.rot (M.pos h i s)) := by
        conv_lhs => rw [e]
        rw [M.rot_four]
      exact M.flip_ne _ this.symm
    · rw [pos_succ_right, north_apply] at e'
      have : M.rot (M.pos h i t) = M.flip (M.rot (M.pos h i t)) := by
        conv_lhs => rw [e']
        rw [M.rot_four]
      exact M.flip_ne _ this.symm
  · obtain rfl | rfl | rfl : s = t ∨ t = s + 1 ∨ s = t + 1 := by omega
    · rw [← east_pos hsq hp (by omega) hs, east_apply, M.rot_four] at e
      exact M.flip_ne _ e.symm
    · exact pos_succ_succ_ne hsq hp (by omega) (by omega) e'
    · exact pos_succ_succ_ne hsq hp (by omega) (by omega) (rot_rot_coincidence_north e')
  · obtain rfl | rfl | rfl : s = t ∨ t = s + 1 ∨ s = t + 1 := by omega
    · rw [← east_pos hsq hp (by omega) ht, east_apply, M.rot_four] at e'
      exact M.flip_ne _ e'.symm
    · exact pos_succ_succ_ne hsq hp (by omega) (by omega) (rot_rot_coincidence_north e)
    · exact pos_succ_succ_ne hsq hp (by omega) (by omega) e

end Development

end DartMap

end FloerAnalysis
