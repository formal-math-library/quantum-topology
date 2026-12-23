import Canon.FockGoncharov.Atlas.Sanity
import Canon.FockGoncharov.CanonicalX
import Canon.FockGoncharov.CanonicalA.Sanity
import Canon.FockGoncharov.DecorationInvolution
import Canon.Lemmas.FockGoncharov.RunningSum
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for the integral tropical points of the `X`-space and the canonical map `I_X`

The leaves of the lamination of a tropical point can be followed backwards, so that every piece
lies on one leaf, and the bounds of the searches along the leaves are shown to be harmless: the
next diagonal piece of a leaf, the closed path of a closed leaf and the last diagonal piece of a
leaf that joins two holes are found whenever they exist, and every diagonal piece lies on a
closed leaf or on a leaf that is followed from its first diagonal piece; the factor of a closed
leaf in the canonical function does not depend on the diagonal piece or on the direction from
which the leaf is read, and the factor of a leaf that joins two holes does not depend on the end
from which the leaf is followed. On the once-punctured torus the lamination with coordinates
`(1, 0, 0)` is the edge of the dual triangulation across the edge `0`, and its canonical
function is the coordinate of that edge; the lamination `(-1, 0, 2)` is the other diagonal of a
quadrilateral, and the product of the two functions is given by the exchange relation; the
lamination `(1, -1, 0)` is a closed curve, its canonical function is the trace of the monodromy,
`(A₀² + A₁² + A₂²) / (A₀ A₁)`, and the same curve with weight two gives the trace of the square
of the monodromy, which is also the value of the curve as an `A`-lamination at the image of the
point under the map from the `A`-space to the `X`-space. On the sphere with three punctures the
lamination `(1, -1, 0)` is a curve between two punctures one of which has the orientation
opposite to that of the surface, and its canonical function is the `λ`-length of the curve times
the horocycle length of that puncture; on the dumbbell graph the lamination `(-1, 0, 1)` is a
curve that passes two corners between its two diagonal pieces.

The coordinate of an edge is the number of pieces of curves that pass it from a left turn to a
right turn, minus the number of those that pass it from a right turn to a left turn.

The next sections are about the tropical points themselves. A point is determined by its
coordinates in the chart of the graph, which may be any integers; its coordinates in two charts
that differ by a flip are related by the formula (12.9) of the source, which is an involution
and keeps the sum of the coordinates and the sums (12.13) around the holes. Coordinates in
flipped charts are computed on the torus and on the dumbbell graph. Finally the coordinates of a
tropical point in a chart are shown to be the tropical values, at the point, of the coordinates
of that chart of the atlas of the `X`-space: the tropical transition maps are the
tropicalizations of the transition maps.

Two sections then prove the positivity of Theorem 12.2 of the source in the chart of the
graph, for every ribbon graph and every tropical point: the canonical function is a Laurent
polynomial with natural coefficients in the coordinates of that chart, it has a positive value
at every point with positive rational coordinates, computed by the same sums over the corners
and the same products of matrices of numbers, and so it is never the zero function.

A further section computes the canonical function, for every ribbon graph, of the tropical
points whose coordinates are all non-negative or all non-positive. For non-negative coordinates the
lamination consists of edges of the dual triangulation and the canonical function is the
monomial in the coordinates of the chart of the graph with the coordinates of the point as
exponents; in particular every coordinate of the chart is a canonical function. For non-positive
coordinates it is the monomial with the opposite exponents in the chart of the atlas in which
the decorations at all the holes are rescaled, as the equivariance of the canonical map under
the involutions of the holes requires. On the sphere with three holes the functions of the
points with one coordinate `1` or `-1` and the others `0` are extremal elements of the
`A`-space for its whole atlas, a case of Conjecture 12.2 of the source (last section).

Two sections compare the two canonical maps, for every ribbon graph. Along every
closed path without backtracking, the transport of the `A`-space at a point and the
monodromy of the `X`-space at the image of the point under the projection of the `A`-space to
the `X`-space differ by a change of frames and a factor whose square is the product of the
`X`-coordinates along the path. So a closed curve of even weight has the same value as an
`X`-lamination at the point and as an `A`-lamination at its image: statement 4 of Theorem 12.2
of the source for one curve. The projection acts on the tropical points as well: the image of a
tropical point of the `A`-space is a tropical point of the `X`-space whose coordinates in every
chart are the tropical projection of the coordinates of the point in the corresponding charts,
and the sums of its coordinates around the holes are zero. Statement 4 of Theorem 12.2 is then
checked for whole laminations in two cases: the loops around all the holes of any ribbon graph,
and the closed curve of weight two on the once-punctured torus.

Two more sections are about the action of the involutions of the holes on the `A`-space. The
canonical function of every lamination is the image of the function of its curves under the
involutions at the holes with the orientation opposite to that of the surface. For an edge of any
ribbon graph with different holes on its two sides, the edge of the dual triangulation across it
gives the coordinate of the edge, and with the opposite orientation of one of the two holes it
gives the image of this coordinate under the involution at that hole.
-/

namespace FockGoncharov

namespace CanonicalXSanity

open TrivalentRibbonGraph RibbonGraphSanity CanonicalASanity AtlasSanity

section General

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- The coordinates in the chart of `Γ` of the tropical point with the coordinates `x`. -/
@[simp]
theorem coord_ofCoord (x : E → ℤ) : (XTropicalPoint.ofCoord x : XTropicalPoint Γ).coord = x :=
  rfl

/-- A piece of a leaf run in the opposite direction twice is the piece itself. -/
theorem rev_rev (s : (E × Bool) × ℤ) : l.rev (l.rev s) = s := by
  obtain ⟨d, j⟩ := s
  have h : (otherEnd d).1 = d.1 := rfl
  simp only [XTropicalPoint.rev, otherEnd_otherEnd, h, Prod.mk.injEq, true_and]
  ring

/-- A piece of a leaf is diagonal exactly when the same piece run in the opposite direction is
diagonal. -/
theorem isSwitch_rev (s : (E × Bool) × ℤ) : l.IsSwitch (l.rev s) ↔ l.IsSwitch s := by
  obtain ⟨d, j⟩ := s
  have h : (otherEnd d).1 = d.1 := rfl
  simp only [XTropicalPoint.IsSwitch, XTropicalPoint.rev, h]
  omega

/-- The leaves can be followed backwards: the piece after a piece, run in the opposite
direction, is followed by the first piece run in the opposite direction. So every piece lies on
exactly one leaf, and the leaves do not merge. -/
theorem rev_next_rev_next (s : (E × Bool) × ℤ) : l.rev (l.next (l.rev (l.next s))) = s := by
  obtain ⟨d, j⟩ := s
  have h : ∀ d : E × Bool, (otherEnd d).1 = d.1 := fun _ => rfl
  have hr : Γ.right (otherEnd (Γ.left d)) = otherEnd d := by
    rw [right_apply, otherEnd_otherEnd, rot_left]
  have hl : Γ.left (otherEnd (Γ.right d)) = otherEnd d := by
    rw [← left_otherEnd_right (Γ := Γ) d]
  by_cases hj : j < 0
  · have h2 : ¬ (l.coord (Γ.left d).1 - 1 - (j + l.coord (Γ.left d).1) < 0) := by omega
    simp only [XTropicalPoint.next, XTropicalPoint.rev, if_pos hj, h, if_neg h2, hr,
      otherEnd_otherEnd,
      Prod.mk.injEq, true_and]
    ring
  · have h2 : l.coord (Γ.right d).1 - 1 - (j + l.coord (Γ.right d).1) < 0 := by omega
    simp only [XTropicalPoint.next, XTropicalPoint.rev, if_neg hj, h, if_pos h2, hl,
      otherEnd_otherEnd,
      Prod.mk.injEq, true_and]
    ring

variable [Fintype E]

/-- The finite set of the diagonal pieces consists exactly of the diagonal pieces. -/
theorem mem_switches (s : (E × Bool) × ℤ) : s ∈ l.switches ↔ l.IsSwitch s := by
  obtain ⟨d, j⟩ := s
  simp only [XTropicalPoint.switches, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq, XTropicalPoint.IsSwitch]
  constructor
  · rintro ⟨d', j', ⟨h1, h2⟩, rfl, rfl⟩
    omega
  · intro h
    exact ⟨d, j, by omega, rfl, rfl⟩

/-- The sums of the coordinates around the holes add up to twice the sum of all the
coordinates: every edge has a hole on each of its two sides. -/
theorem sum_holeSum : ∑ p, l.holeSum p = 2 * ∑ e, l.coord e := by
  unfold XTropicalPoint.holeSum
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The empty lamination, with all coordinates zero, has the constant function `1` as its
canonical function. -/
theorem canonicalX_zero : canonicalX Γ (.ofCoord 0 : XTropicalPoint Γ) = 1 := by
  have hs : (.ofCoord 0 : XTropicalPoint Γ).switches = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
    rw [mem_switches] at hs
    simp [XTropicalPoint.IsSwitch] at hs
    omega
  have hc : (.ofCoord 0 : XTropicalPoint Γ).closed = ∅ :=
    Finset.eq_empty_of_forall_notMem fun s h => by
      classical
      have h1 := (Finset.mem_filter.1 h).1
      simp [hs] at h1
  have hi : (.ofCoord 0 : XTropicalPoint Γ).initial = ∅ :=
    Finset.eq_empty_of_forall_notMem fun s h => by
      classical
      have h1 := (Finset.mem_filter.1 h).1
      simp [hs] at h1
  simp [canonicalX, XTropicalPoint.value, XTropicalPoint.curveValue, hc, hi]

end General

section Bound

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- One step of a leaf of the lamination `l` that turns the way of the permutation `σ` of the
oriented edges: the next oriented edge is `σ d`, and the position changes by the coordinate of
the new edge. -/
def walk (σ : Equiv.Perm (E × Bool)) (p : (E × Bool) × ℤ) : (E × Bool) × ℤ :=
  (σ p.1, p.2 + l.coord (σ p.1).1)

/-- The oriented edge reached after `t` steps of a walk is given by the permutation alone. -/
theorem walk_iterate_fst (σ : Equiv.Perm (E × Bool)) (t : ℕ) (p : (E × Bool) × ℤ) :
    ((walk l σ)^[t] p).1 = σ^[t] p.1 := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

/-- The position after `t` steps of a walk is the starting position plus the position reached
from the position `0`. -/
theorem walk_iterate_snd (σ : Equiv.Perm (E × Bool)) (t : ℕ) (d : E × Bool) (j : ℤ) :
    ((walk l σ)^[t] (d, j)).2 = j + ((walk l σ)^[t] (d, 0)).2 := by
  induction t generalizing d j with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : walk l σ (d, j) = (σ d, j + l.coord (σ d).1) := rfl
    have h2 : walk l σ (d, 0) = (σ d, 0 + l.coord (σ d).1) := rfl
    rw [h1, h2, ih (σ d) (j + l.coord (σ d).1), ih (σ d) (0 + l.coord (σ d).1)]
    ring

/-- After a number of steps in which the oriented edge returns to itself, the position of a walk
has changed by a shift that does not depend on the starting position. -/
theorem walk_iterate_add_period (σ : Equiv.Perm (E × Bool)) {m : ℕ} {d : E × Bool}
    (hm : σ^[m] d = d) (t : ℕ) (j : ℤ) :
    ((walk l σ)^[t + m] (d, j)).2 =
      ((walk l σ)^[t] (d, j)).2 + ((walk l σ)^[m] (d, 0)).2 := by
  rw [Function.iterate_add_apply]
  have h : (walk l σ)^[m] (d, j) = (d, j + ((walk l σ)^[m] (d, 0)).2) :=
    Prod.ext (by rw [walk_iterate_fst, hm]) (walk_iterate_snd l σ m d j)
  rw [h, walk_iterate_snd l σ t d (j + _), walk_iterate_snd l σ t d j]
  ring

/-- After `k` returns of the oriented edge, the position of a walk has changed by `k` times the
shift of one return. -/
theorem walk_iterate_mul_period (σ : Equiv.Perm (E × Bool)) {m : ℕ} {d : E × Bool}
    (hm : σ^[m] d = d) (r k : ℕ) (j : ℤ) :
    ((walk l σ)^[r + m * k] (d, j)).2 =
      ((walk l σ)^[r] (d, j)).2 + k * ((walk l σ)^[m] (d, 0)).2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, walk_iterate_add_period l σ hm, ih]
    push_cast
    ring

/-- Every point returns to itself under a permutation of a finite type, after at most as many
steps as the type has elements. -/
theorem exists_period {α : Type*} [Fintype α] (σ : Equiv.Perm α) (d : α) :
    ∃ m, 0 < m ∧ m ≤ Fintype.card α ∧ σ^[m] d = d := by
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => σ^[i.1] d) (by simp)
  have key : ∀ a b : ℕ, a < b → b ≤ Fintype.card α → σ^[a] d = σ^[b] d →
      ∃ m, 0 < m ∧ m ≤ Fintype.card α ∧ σ^[m] d = d := by
    intro a b hab hb hd
    refine ⟨b - a, by omega, by omega, ?_⟩
    have h2 : σ^[a] (σ^[b - a] d) = σ^[a] d := by
      rw [← Function.iterate_add_apply, hd]
      congr 1
      omega
    exact (σ.injective.iterate a) h2
  rcases Nat.lt_or_gt_of_ne (fun h' => hij (Fin.ext h')) with h' | h'
  · exact key i.1 j.1 h' (Nat.lt_succ_iff.1 j.2) h
  · exact key j.1 i.1 h' (Nat.lt_succ_iff.1 i.2) h.symm

/-- A piece in a negative position is followed by the piece reached by a left turn. -/
theorem next_of_neg {p : (E × Bool) × ℤ} (h : p.2 < 0) : l.next p = walk l Γ.left p := by
  unfold XTropicalPoint.next
  rw [if_pos h]
  rfl

/-- A piece in a non-negative position is followed by the piece reached by a right turn. -/
theorem next_of_nonneg {p : (E × Bool) × ℤ} (h : 0 ≤ p.2) : l.next p = walk l Γ.right p := by
  unfold XTropicalPoint.next
  rw [if_neg (not_lt.2 h)]
  rfl

/-- After a left turn, the piece reached is diagonal exactly when its position is not negative.
-/
theorem isSwitch_walk_left {p : (E × Bool) × ℤ} (h : p.2 < 0) :
    l.IsSwitch (walk l Γ.left p) ↔ 0 ≤ (walk l Γ.left p).2 := by
  unfold XTropicalPoint.IsSwitch walk
  simp only
  omega

/-- After a right turn, the piece reached is diagonal exactly when its position is negative. -/
theorem isSwitch_walk_right {p : (E × Bool) × ℤ} (h : 0 ≤ p.2) :
    l.IsSwitch (walk l Γ.right p) ↔ (walk l Γ.right p).2 < 0 := by
  unfold XTropicalPoint.IsSwitch walk
  simp only
  omega

/-- As long as the positions stay negative, a leaf follows the walk that always turns left. -/
theorem next_iterate_left {p : (E × Bool) × ℤ} (T : ℕ)
    (h : ∀ t < T, ((walk l Γ.left)^[t] p).2 < 0) :
    ∀ t ≤ T, l.next^[t] p = (walk l Γ.left)^[t] p := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      next_of_neg l (h t (by omega))]

/-- As long as the positions stay non-negative, a leaf follows the walk that always turns right.
-/
theorem next_iterate_right {p : (E × Bool) × ℤ} (T : ℕ)
    (h : ∀ t < T, 0 ≤ ((walk l Γ.right)^[t] p).2) :
    ∀ t ≤ T, l.next^[t] p = (walk l Γ.right)^[t] p := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      next_of_nonneg l (h t (by omega))]

variable [Fintype E]

/-- A number of steps within which a leaf that leaves a diagonal piece reaches its next diagonal
piece, if it has one: the number of oriented edges times the sum of that number and of the
absolute values of the coordinates of all the oriented edges. The tests use it to compute the
leaves by finite searches. -/
def fuel : ℕ :=
  Fintype.card (E × Bool) *
    (∑ d : E × Bool, (l.coord d.1).natAbs + Fintype.card (E × Bool))

/-- The number of steps of the search is at least the number of oriented edges. -/
theorem card_le_fuel (h : 0 < Fintype.card (E × Bool)) : Fintype.card (E × Bool) ≤ fuel l := by
  unfold fuel
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- A leaf that turns the way of `σ` from a negative position, not below the negative of the sum
of the absolute values of the coordinates, and that reaches a non-negative position at all,
reaches one within `fuel l` steps. -/
theorem walk_nonneg_within (σ : Equiv.Perm (E × Bool)) (d : E × Bool) (j : ℤ)
    (hj : -j ≤ ((∑ d : E × Bool, (l.coord d.1).natAbs : ℕ) : ℤ))
    (h : ∃ t, 0 ≤ ((walk l σ)^[t] (d, j)).2) :
    ∃ t ≤ fuel l, 0 ≤ ((walk l σ)^[t] (d, j)).2 := by
  obtain ⟨m, hm0, hmN, hm⟩ := exists_period σ d
  have hN : 0 < Fintype.card (E × Bool) := lt_of_lt_of_le hm0 hmN
  by_cases hS : 1 ≤ ((walk l σ)^[m] (d, 0)).2
  · refine ⟨m * ∑ d : E × Bool, (l.coord d.1).natAbs, ?_, ?_⟩
    · unfold fuel
      exact Nat.mul_le_mul hmN (Nat.le_add_right _ _)
    · have h1 := walk_iterate_mul_period l σ hm 0 (∑ d : E × Bool, (l.coord d.1).natAbs) j
      rw [Nat.zero_add] at h1
      rw [h1]
      simp only [Function.iterate_zero, id_eq]
      nlinarith [Int.natCast_nonneg (∑ d : E × Bool, (l.coord d.1).natAbs)]
  · obtain ⟨t, ht⟩ := h
    refine ⟨t % m, ?_, ?_⟩
    · exact le_trans (le_of_lt (Nat.mod_lt _ hm0)) (le_trans hmN (card_le_fuel l hN))
    · have h1 := walk_iterate_mul_period l σ hm (t % m) (t / m) j
      rw [Nat.mod_add_div] at h1
      rw [h1] at ht
      nlinarith [Int.natCast_nonneg (t / m)]

/-- A leaf that turns the way of `σ` from a non-negative position below the sum of the absolute
values of the coordinates, and that reaches a negative position at all, reaches one within
`fuel l` steps. -/
theorem walk_neg_within (σ : Equiv.Perm (E × Bool)) (d : E × Bool) (j : ℤ)
    (hj : j < ((∑ d : E × Bool, (l.coord d.1).natAbs : ℕ) : ℤ))
    (h : ∃ t, ((walk l σ)^[t] (d, j)).2 < 0) :
    ∃ t ≤ fuel l, ((walk l σ)^[t] (d, j)).2 < 0 := by
  obtain ⟨m, hm0, hmN, hm⟩ := exists_period σ d
  have hN : 0 < Fintype.card (E × Bool) := lt_of_lt_of_le hm0 hmN
  by_cases hS : ((walk l σ)^[m] (d, 0)).2 ≤ -1
  · refine ⟨m * ∑ d : E × Bool, (l.coord d.1).natAbs, ?_, ?_⟩
    · unfold fuel
      exact Nat.mul_le_mul hmN (Nat.le_add_right _ _)
    · have h1 := walk_iterate_mul_period l σ hm 0 (∑ d : E × Bool, (l.coord d.1).natAbs) j
      rw [Nat.zero_add] at h1
      rw [h1]
      simp only [Function.iterate_zero, id_eq]
      nlinarith [Int.natCast_nonneg (∑ d : E × Bool, (l.coord d.1).natAbs)]
  · obtain ⟨t, ht⟩ := h
    refine ⟨t % m, ?_, ?_⟩
    · exact le_trans (le_of_lt (Nat.mod_lt _ hm0)) (le_trans hmN (card_le_fuel l hN))
    · have h1 := walk_iterate_mul_period l σ hm (t % m) (t / m) j
      rw [Nat.mod_add_div] at h1
      rw [h1] at ht
      nlinarith [Int.natCast_nonneg (t / m)]

/-- The absolute value of a coordinate is at most the sum of the absolute values of the
coordinates of all the oriented edges. -/
theorem natAbs_coord_le (d : E × Bool) :
    (l.coord d.1).natAbs ≤ ∑ d : E × Bool, (l.coord d.1).natAbs :=
  Finset.single_le_sum (f := fun d : E × Bool => (l.coord d.1).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ d)

/-- **The bound of the search is harmless.** If the leaf through a diagonal piece `s` has no
diagonal piece among the `fuel l` pieces that follow `s`, then it has no diagonal piece after
`s` at all: it winds around one hole for ever. -/
theorem not_isSwitch_of_forall_lt_fuel {s : (E × Bool) × ℤ} (hs : l.IsSwitch s)
    (h : ∀ n < fuel l, ¬ l.IsSwitch (l.next^[n + 1] s)) (n : ℕ) :
    ¬ l.IsSwitch (l.next^[n + 1] s) := by
  obtain ⟨d, j⟩ := s
  have hX := natAbs_coord_le l d
  by_cases hj : j < 0
  · have hjX : -j ≤ ((∑ d : E × Bool, (l.coord d.1).natAbs : ℕ) : ℤ) := by
      have h1 : l.coord d.1 ≤ j := by
        rcases hs with h1 | h1
        · exact absurd h1.1 (not_le.2 hj)
        · exact h1.1
      omega
    have hall : ∀ t, ((walk l Γ.left)^[t] (d, j)).2 < 0 := by
      by_contra hne
      obtain ⟨t₀, ht₀⟩ := not_forall.1 hne
      obtain ⟨t, ht, ht0⟩ := walk_nonneg_within l Γ.left d j hjX ⟨t₀, not_lt.1 ht₀⟩
      classical
      have hex : ∃ t, t ≤ fuel l ∧ 0 ≤ ((walk l Γ.left)^[t] (d, j)).2 := ⟨t, ht, ht0⟩
      obtain ⟨hT, hT0⟩ := Nat.find_spec hex
      have hmin : ∀ t < Nat.find hex, ((walk l Γ.left)^[t] (d, j)).2 < 0 := by
        intro t ht'
        by_contra h0
        exact Nat.find_min hex ht' ⟨le_trans (le_of_lt ht') hT, not_lt.1 h0⟩
      have hpos : 0 < Nat.find hex := by
        rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
        · rw [h0] at hT0
          exact absurd hT0 (not_le.2 hj)
        · exact h0
      obtain ⟨T, hTe⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hpos)
      rw [hTe] at hT hT0 hmin
      have hnext := next_iterate_left l (T + 1) hmin (T + 1) le_rfl
      refine h T (by omega) ?_
      rw [hnext, Function.iterate_succ_apply', isSwitch_walk_left l (hmin T (by omega)),
        ← Function.iterate_succ_apply' (walk l Γ.left)]
      exact hT0
    have hnext := next_iterate_left l (n + 1) (fun t _ => hall t) (n + 1) le_rfl
    rw [hnext, Function.iterate_succ_apply', isSwitch_walk_left l (hall n),
      ← Function.iterate_succ_apply' (walk l Γ.left)]
    exact not_le.2 (hall (n + 1))
  · have hj0 : 0 ≤ j := not_lt.1 hj
    have hjX : j < ((∑ d : E × Bool, (l.coord d.1).natAbs : ℕ) : ℤ) := by
      have h1 : j < l.coord d.1 := by
        rcases hs with h1 | h1
        · exact h1.2
        · exact absurd h1.2 hj
      omega
    have hall : ∀ t, 0 ≤ ((walk l Γ.right)^[t] (d, j)).2 := by
      by_contra hne
      obtain ⟨t₀, ht₀⟩ := not_forall.1 hne
      obtain ⟨t, ht, ht0⟩ := walk_neg_within l Γ.right d j hjX ⟨t₀, not_le.1 ht₀⟩
      classical
      have hex : ∃ t, t ≤ fuel l ∧ ((walk l Γ.right)^[t] (d, j)).2 < 0 := ⟨t, ht, ht0⟩
      obtain ⟨hT, hT0⟩ := Nat.find_spec hex
      have hmin : ∀ t < Nat.find hex, 0 ≤ ((walk l Γ.right)^[t] (d, j)).2 := by
        intro t ht'
        by_contra h0
        exact Nat.find_min hex ht' ⟨le_trans (le_of_lt ht') hT, not_le.1 h0⟩
      have hpos : 0 < Nat.find hex := by
        rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
        · rw [h0] at hT0
          exact absurd hT0 (not_lt.2 hj0)
        · exact h0
      obtain ⟨T, hTe⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hpos)
      rw [hTe] at hT hT0 hmin
      have hnext := next_iterate_right l (T + 1) hmin (T + 1) le_rfl
      refine h T (by omega) ?_
      rw [hnext, Function.iterate_succ_apply', isSwitch_walk_right l (hmin T (by omega)),
        ← Function.iterate_succ_apply' (walk l Γ.right)]
      exact hT0
    have hnext := next_iterate_right l (n + 1) (fun t _ => hall t) (n + 1) le_rfl
    rw [hnext, Function.iterate_succ_apply', isSwitch_walk_right l (hall n),
      ← Function.iterate_succ_apply' (walk l Γ.right)]
    exact not_lt.2 (hall (n + 1))

/-- A leaf has no diagonal piece after a diagonal piece exactly when it has none among the
`fuel l` pieces that follow it. -/
theorem forall_not_isSwitch_iff {s : (E × Bool) × ℤ} (hs : l.IsSwitch s) :
    (∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] s)) ↔
      ∀ n < fuel l, ¬ l.IsSwitch (l.next^[n + 1] s) :=
  ⟨fun h n _ => h n, fun h => not_isSwitch_of_forall_lt_fuel l hs h⟩

/-- The first diagonal pieces of the leaves that join two holes are found by searches of
`fuel l` steps. -/
theorem initial_eq : l.initial =
    l.switches.filter fun s => ∀ n < fuel l, ¬ l.IsSwitch (l.next^[n + 1] (l.rev s)) := by
  classical
  ext s
  simp only [XTropicalPoint.initial, Finset.mem_filter, mem_switches]
  exact and_congr_right fun hs => forall_not_isSwitch_iff l ((isSwitch_rev l s).2 hs)

/-- A diagonal piece is a first one of a leaf that joins two holes exactly when its leaf has no
diagonal piece before it. -/
theorem mem_initial_iff (s : (E × Bool) × ℤ) :
    s ∈ l.initial ↔ l.IsSwitch s ∧ ∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] (l.rev s)) := by
  classical
  simp only [XTropicalPoint.initial, Finset.mem_filter, mem_switches]

/-- The diagonal pieces of the closed leaves are those to which their leaf returns. -/
theorem mem_closed_iff (s : (E × Bool) × ℤ) :
    s ∈ l.closed ↔ l.IsSwitch s ∧ s ∈ Function.periodicPts l.next := by
  classical
  simp only [XTropicalPoint.closed, Finset.mem_filter, mem_switches]

end Bound

section Leaves

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- The piece after a piece, run in the opposite direction, is followed by the first piece run
in the opposite direction. -/
theorem next_rev_next (s : (E × Bool) × ℤ) : l.next (l.rev (l.next s)) = l.rev s := by
  have h := congrArg l.rev (rev_next_rev_next l s)
  rwa [rev_rev] at h

/-- Different pieces are followed by different pieces. -/
theorem next_injective : Function.Injective l.next := by
  intro s t h
  rw [← rev_next_rev_next l s, h, rev_next_rev_next]

/-- Following a leaf for `n` steps, turning round and following it for `n` steps leads back to
the first piece, run in the opposite direction. -/
theorem next_iterate_rev (n : ℕ) (s : (E × Bool) × ℤ) :
    l.next^[n] (l.rev (l.next^[n] s)) = l.rev s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (l.next s)]
    exact next_rev_next l s

/-- A leaf that returns to a piece after `m` steps also returns to it after `m` steps when it is
run in the opposite direction. -/
theorem next_iterate_rev_of_eq {m : ℕ} {s : (E × Bool) × ℤ} (h : l.next^[m] s = s) :
    l.next^[m] (l.rev s) = l.rev s := by
  have h1 := next_iterate_rev l m s
  rwa [h] at h1

/-- A leaf that returns to a piece after `m` steps is there after every multiple of `m` steps. -/
theorem next_iterate_mul {m : ℕ} {s : (E × Bool) × ℤ} (h : l.next^[m] s = s) (k : ℕ) :
    l.next^[m * k] s = s :=
  Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next m s from h) k

variable [Fintype E]

/-- A closed leaf returns to each of its diagonal pieces within as many steps as there are
diagonal pieces times the bound `fuel l` between two of them. -/
theorem minimalPeriod_le {s : (E × Bool) × ℤ} (hs : l.IsSwitch s)
    (h : s ∈ Function.periodicPts l.next) :
    Function.minimalPeriod l.next s ≤ l.switches.card * fuel l := by
  classical
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts h
  let j : ℕ → ℕ := fun i => Nat.findGreatest (fun k => l.IsSwitch (l.next^[k] s)) i
  have hj : ∀ i, l.IsSwitch (l.next^[j i] s) := fun i =>
    Nat.findGreatest_spec (P := fun k => l.IsSwitch (l.next^[k] s)) (Nat.zero_le i) hs
  have hle : ∀ i, j i ≤ i := fun i => Nat.findGreatest_le i
  have hlt : ∀ i, i - j i < fuel l := by
    intro i
    by_contra hcon
    have hnone := not_isSwitch_of_forall_lt_fuel l (hj i) fun n hn => by
      rw [← Function.iterate_add_apply]
      exact Nat.findGreatest_is_greatest (P := fun k => l.IsSwitch (l.next^[k] s))
        (show j i < n + 1 + j i by omega) (by have := hle i; omega)
    have h1 := hnone (Function.minimalPeriod l.next s * (j i + 1) - j i - 1)
    rw [← Function.iterate_add_apply] at h1
    have h2 : Function.minimalPeriod l.next s * (j i + 1) - j i - 1 + 1 + j i =
        Function.minimalPeriod l.next s * (j i + 1) := by
      have : j i + 1 ≤ Function.minimalPeriod l.next s * (j i + 1) :=
        Nat.le_mul_of_pos_left _ hpos
      omega
    rw [h2, next_iterate_mul l (Function.iterate_minimalPeriod)] at h1
    exact h1 hs
  have hcard := Finset.card_le_card_of_injOn
    (s := Finset.range (Function.minimalPeriod l.next s))
    (t := l.switches ×ˢ Finset.range (fuel l)) (fun i => (l.next^[j i] s, i - j i))
    (fun i _ => by
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, mem_switches]
      exact ⟨hj i, hlt i⟩)
    (fun i hi i' hi' hii' => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hii'
      have e : ∀ i, l.next^[i] s = l.next^[i - j i] (l.next^[j i] s) := fun i => by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (hle i)]
      refine Function.iterate_injOn_Iio_minimalPeriod (f := l.next) (x := s) ?_ ?_ ?_
      · simpa using hi
      · simpa using hi'
      · change l.next^[i] s = l.next^[i'] s
        rw [e i, e i', h1, h2])
  simpa using hcard

/-- The search for the first return of the leaf to the piece `s`, within as many steps as there
are diagonal pieces times `fuel l`. -/
def returnSearch (s : (E × Bool) × ℤ) : Option (List (E × Bool)) :=
  closedRoute l.next Prod.fst s (l.switches.card * fuel l) s

/-- When the leaf returns to a diagonal piece, the search finds its closed path; when it does
not, the search finds nothing. -/
theorem returnSearch_eq {s : (E × Bool) × ℤ} (hs : l.IsSwitch s) :
    ((returnSearch l s).isSome ↔ s ∈ Function.periodicPts l.next) ∧
      l.route s = (returnSearch l s).getD [] := by
  by_cases h : s ∈ Function.periodicPts l.next
  · obtain ⟨P, hP⟩ := Nat.exists_eq_succ_of_ne_zero
      (Function.minimalPeriod_pos_of_mem_periodicPts h).ne'
    have hle := minimalPeriod_le l hs h
    have hr : returnSearch l s = some (l.route s) := by
      unfold returnSearch XTropicalPoint.route
      rw [hP]
      refine closedRoute_eq_map l.next Prod.fst s _ s P (by omega) ?_ fun k hk => ?_
      · exact (congrArg (fun n => l.next^[n] s) hP.symm).trans Function.iterate_minimalPeriod
      · exact fun he => Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero k)
          (by omega) he
    simp [hr, h]
  · have hr : returnSearch l s = none := by
      cases hr : returnSearch l s with
      | none => rfl
      | some r =>
        obtain ⟨k, -, hk⟩ := closedRoute_some_imp l.next Prod.fst s _ s r hr
        exact absurd (Function.mk_mem_periodicPts (Nat.succ_pos k) hk) h
    simp [hr, h, XTropicalPoint.route, Function.minimalPeriod_eq_zero_of_notMem_periodicPts h]

/-- The diagonal pieces of the closed leaves are found by the search. -/
theorem closed_eq : l.closed = l.switches.filter fun s => (returnSearch l s).isSome := by
  ext s
  rw [mem_closed_iff, Finset.mem_filter, mem_switches]
  exact and_congr_right fun hs => (returnSearch_eq l hs).1.symm

/-- The closed path of a diagonal piece is the one that the search finds. -/
theorem route_eq {s : (E × Bool) × ℤ} (hs : l.IsSwitch s) :
    l.route s = (returnSearch l s).getD [] :=
  (returnSearch_eq l hs).2

/-- The weight of a closed leaf is found by the search. -/
theorem mult_eq {s : (E × Bool) × ℤ} (hs : l.IsSwitch s) :
    l.mult s = (l.switches.filter fun t => (returnSearch l t).isSome ∧
      (returnSearch l t).getD [] = (returnSearch l s).getD []).card := by
  classical
  unfold XTropicalPoint.mult
  rw [closed_eq, Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun t ht => ?_
  rw [route_eq l hs, route_eq l ((mem_switches l t).1 ht)]

/-- A leaf whose diagonal pieces stop at the step `T` has its last diagonal piece there; it is
enough to look `fuel l` steps further. -/
theorem lastTime_eq {s : (E × Bool) × ℤ} {T : ℕ} (hT : l.IsSwitch (l.next^[T] s))
    (h : ∀ n < fuel l, ¬ l.IsSwitch (l.next^[n + 1] (l.next^[T] s))) :
    l.lastTime s = T ∧ l.lastSwitch s = l.next^[T] s := by
  have h1 : l.lastTime s = T := by
    refine IsGreatest.csSup_eq ⟨hT, fun n hn => ?_⟩
    by_contra hlt
    refine not_isSwitch_of_forall_lt_fuel l hT h (n - T - 1) ?_
    rw [← Function.iterate_add_apply, show n - T - 1 + 1 + T = n by omega]
    exact hn
  exact ⟨h1, congrArg (fun n => l.next^[n] s) h1⟩

/-- A leaf that joins two holes never returns to a piece: the pieces that follow one of its
first diagonal pieces are all different. -/
theorem iterate_ne_of_mem_initial {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) {T₁ T₂ : ℕ}
    (hT : T₁ < T₂) : l.next^[T₁] s ≠ l.next^[T₂] s := by
  intro heq
  obtain ⟨hsw, hnone⟩ := (mem_initial_iff l s).1 hs
  rw [show T₂ = T₁ + (T₂ - T₁ - 1 + 1) by omega, Function.iterate_add_apply] at heq
  have h2 := (next_injective l).iterate _ heq
  have h4 := hnone (T₂ - T₁ - 1)
  rw [next_iterate_rev_of_eq l h2.symm] at h4
  exact h4 ((isSwitch_rev l s).2 hsw)

/-- **A leaf that joins two holes has a last diagonal piece.** From one of its first diagonal
pieces it meets a diagonal piece at the step `lastTime`, and none afterwards. -/
theorem lastTime_spec {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) :
    l.IsSwitch (l.lastSwitch s) ∧ ∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] (l.lastSwitch s)) := by
  have hfin : {n : ℕ | l.IsSwitch (l.next^[n] s)}.Finite := by
    refine Set.Finite.of_injOn (f := fun n => l.next^[n] s) (fun n hn => ?_) (fun m _ n _ he => ?_)
      l.switches.finite_toSet
    · exact Finset.mem_coe.2 ((mem_switches l _).2 hn)
    · rcases lt_trichotomy m n with h | h | h
      · exact absurd he (iterate_ne_of_mem_initial l hs h)
      · exact h
      · exact absurd he.symm (iterate_ne_of_mem_initial l hs h)
  have h0 : {n : ℕ | l.IsSwitch (l.next^[n] s)}.Nonempty := ⟨0, ((mem_initial_iff l s).1 hs).1⟩
  refine ⟨Nat.sSup_mem h0 hfin.bddAbove, fun n hn => ?_⟩
  unfold XTropicalPoint.lastSwitch at hn
  rw [← Function.iterate_add_apply] at hn
  have h1 : n + 1 + l.lastTime s ≤ l.lastTime s := le_csSup hfin.bddAbove hn
  omega

/-- The last diagonal piece of a leaf that joins two holes, run backwards, is the first one of
the leaf run in the opposite direction, which ends after as many steps at the first piece. -/
theorem rev_lastSwitch_mem_initial {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) :
    l.rev (l.lastSwitch s) ∈ l.initial ∧ l.lastTime (l.rev (l.lastSwitch s)) = l.lastTime s ∧
      l.rev (l.lastSwitch (l.rev (l.lastSwitch s))) = s := by
  obtain ⟨h1, h2⟩ := lastTime_spec l hs
  obtain ⟨hsw, hnone⟩ := (mem_initial_iff l s).1 hs
  have h3 : l.next^[l.lastTime s] (l.rev (l.lastSwitch s)) = l.rev s := next_iterate_rev l _ s
  obtain ⟨e1, e2⟩ := lastTime_eq l (s := l.rev (l.lastSwitch s)) (T := l.lastTime s)
    (by rw [h3]; exact (isSwitch_rev l s).2 hsw) (fun n _ => by rw [h3]; exact hnone n)
  exact ⟨(mem_initial_iff l _).2 ⟨(isSwitch_rev l _).2 h1, by rw [rev_rev]; exact h2⟩, e1,
    by rw [e2, h3, rev_rev]⟩

omit [Fintype E] in
/-- A leaf that joins two holes is not the same leaf run backwards: the two names of its ends are
different pieces. -/
theorem rev_lastSwitch_ne {s : (E × Bool) × ℤ} : l.rev (l.lastSwitch s) ≠ s := by
  intro h
  have hfix : ∀ (n : ℕ) (u : (E × Bool) × ℤ), l.next^[n] u ≠ l.rev u := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => exact fun u hu => otherEnd_ne u.1 (congrArg Prod.fst hu).symm
    | one =>
      intro u hu
      have h1 : (l.next u).1 = otherEnd u.1 := congrArg Prod.fst hu
      unfold XTropicalPoint.next at h1
      split_ifs at h1
      · exact Γ.rot_ne _ ((congrArg Γ.rot h1).symm.trans (rot_left Γ u.1))
      · exact Γ.rot_ne _ ((right_apply Γ u.1).symm.trans h1)
    | more n ih _ =>
      intro u hu
      refine ih (l.next u) ?_
      have h1 : l.next (l.next^[n] (l.next u)) = l.rev u := by
        rw [← Function.iterate_succ_apply' l.next, ← Function.iterate_succ_apply]
        exact hu
      exact next_injective l (h1.trans (next_rev_next l u).symm)
  exact hfix _ s (by
    have h1 := congrArg l.rev h
    rw [rev_rev] at h1
    exact h1)

/-- **No leaf is lost.** Every diagonal piece lies on a closed leaf or on a leaf that joins two
holes and is followed from one of its first diagonal pieces. -/
theorem mem_closed_or_exists_initial {s : (E × Bool) × ℤ} (hs : l.IsSwitch s) :
    s ∈ l.closed ∨ ∃ t ∈ l.initial, ∃ T, l.next^[T] t = s := by
  by_cases hp : s ∈ Function.periodicPts l.next
  · exact Or.inl ((mem_closed_iff l s).2 ⟨hs, hp⟩)
  · right
    have hfin : {n : ℕ | l.IsSwitch (l.next^[n] (l.rev s))}.Finite := by
      refine Set.Finite.of_injOn (f := fun n => l.next^[n] (l.rev s)) (fun n hn => ?_)
        (fun m _ n _ he => ?_) l.switches.finite_toSet
      · exact Finset.mem_coe.2 ((mem_switches l _).2 hn)
      · have key : ∀ m n : ℕ, m < n → l.next^[m] (l.rev s) ≠ l.next^[n] (l.rev s) := by
          intro m n hmn he
          rw [show n = m + (n - m) by omega, Function.iterate_add_apply] at he
          have h2 := next_iterate_rev_of_eq l ((next_injective l).iterate _ he).symm
          rw [rev_rev] at h2
          exact hp (Function.mk_mem_periodicPts (show 0 < n - m by omega) h2)
        rcases lt_trichotomy m n with h | h | h
        · exact absurd he (key m n h)
        · exact h
        · exact absurd he.symm (key n m h)
    obtain ⟨T, hT, hmax⟩ := hfin.toFinset.exists_max_image id
      ⟨0, by simpa using (isSwitch_rev l s).2 hs⟩
    rw [Set.Finite.mem_toFinset] at hT
    refine ⟨l.rev (l.next^[T] (l.rev s)), (mem_initial_iff l _).2 ⟨(isSwitch_rev l _).2 hT, ?_⟩,
      T, by rw [next_iterate_rev, rev_rev]⟩
    intro n hn
    rw [rev_rev, ← Function.iterate_add_apply] at hn
    have := hmax (n + 1 + T) (by rw [Set.Finite.mem_toFinset]; exact hn)
    simp only [id_eq] at this
    omega

end Leaves

section Reversal

open XTropicalPoint

variable {E K : Type*} [DecidableEq E] [Field K] (Γ : TrivalentRibbonGraph E) (a : E → K)

/-- The transport along the oriented edge `d` followed by a left turn, in frames adapted to the
hole on the left: the matrix of the corner passed. -/
def aLeftStep (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; a (Γ.right d).1 / (a d.1 * a (Γ.left d).1), 1]

/-- The transport along the oriented edge `d` followed by a right turn, in frames adapted to the
hole on the left: the product of a crossing, a corner and a crossing. -/
def aRightStep (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![a d.1 / a (Γ.right d).1, a (Γ.left d).1; 0, a (Γ.right d).1 / a d.1]

/-- The transpose of a matrix with the two vectors of the frame exchanged. It reverses the order
of products and fixes the matrices of the diagonal passages and of the corners, so that it turns
the transport along a path into the transport along the path run backwards. -/
def flipMatrix (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![M 1 1, M 0 1; M 1 0, M 0 0]

/-- The flip of matrices reverses the order of products. -/
theorem flipMatrix_mul (M N : Matrix (Fin 2) (Fin 2) K) :
    flipMatrix (M * N) = flipMatrix N * flipMatrix M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The flip of the unit matrix is the unit matrix. -/
theorem flipMatrix_one : flipMatrix (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipMatrix]

/-- The flip of matrices commutes with powers. -/
theorem flipMatrix_pow (M : Matrix (Fin 2) (Fin 2) K) (n : ℕ) :
    flipMatrix (M ^ n) = flipMatrix M ^ n := by
  induction n with
  | zero => simp [flipMatrix_one]
  | succ n ih => rw [pow_succ, flipMatrix_mul, ih, pow_succ']

/-- The flip of a matrix has the same trace. -/
theorem trace_flipMatrix (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix.trace (flipMatrix M) = Matrix.trace M := by
  simp [flipMatrix, Matrix.trace_fin_two, add_comm]

omit [Field K] in
/-- The flip of a matrix has the same upper right entry. -/
theorem flipMatrix_apply_zero_one (M : Matrix (Fin 2) (Fin 2) K) : flipMatrix M 0 1 = M 0 1 := by
  simp [flipMatrix]

omit [DecidableEq E] in
/-- The matrix of a diagonal passage is fixed by the flip. -/
theorem flipMatrix_aCross (e : E) : flipMatrix (aCross a e) = aCross a e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipMatrix, aCross]

/-- The matrix of a passage through corners is fixed by the flip. -/
theorem flipMatrix_aCorner (c : K) : flipMatrix (aCorner c) = aCorner c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipMatrix, aCorner]

omit [DecidableEq E] in
/-- The matrix of a diagonal passage is its own inverse, when the coordinate is not zero. -/
theorem aCross_mul_self {e : E} (h : a e ≠ 0) : aCross a e * aCross a e = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aCross, h]

/-- A step of a path and the same step run backwards: the transport along the step run backwards
is the flipped transport along the step, between the diagonal passages of its two edges. -/
theorem aStep_rev (ha : ∀ e, a e ≠ 0) {d d' : E × Bool} (h : IsTurn Γ d d') :
    (if otherEnd d = Γ.left (otherEnd d') then aLeftStep Γ a (otherEnd d')
      else aRightStep Γ a (otherEnd d')) =
      aCross a d'.1 *
        flipMatrix (if d' = Γ.left d then aLeftStep Γ a d else aRightStep Γ a d) *
          aCross a d.1 := by
  have hb : ∀ b : E × Bool, (otherEnd b).1 = b.1 := fun _ => rfl
  have h1 := ha d.1
  rcases h with rfl | rfl
  · have h2 := ha (Γ.left d).1
    have h3 : Γ.left (otherEnd (Γ.left d)) = Γ.right d := by
      rw [← right_otherEnd_right (Γ := Γ) d, left_otherEnd_right, otherEnd_otherEnd]
    rw [if_neg (otherEnd_ne_left_otherEnd_left Γ d), if_pos rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [aLeftStep, aRightStep, aCross, flipMatrix, hb, right_otherEnd_left, h3,
        Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · have h2 := ha (Γ.right d).1
    rw [if_pos (left_otherEnd_right d).symm, if_neg (left_ne_right Γ d).symm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [aLeftStep, aRightStep, aCross, flipMatrix, hb, left_otherEnd_right,
        right_otherEnd_right, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- The transport along a path run backwards: the flipped transport along the path, between the
diagonal passages of its last and of its first edge. -/
theorem aPathMatrix_reverse (ha : ∀ e, a e ≠ 0) (d : E × Bool) (p : List (E × Bool))
    (hp : List.IsChain (IsTurn Γ) (d :: p)) :
    pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) ((d :: p).reverse.map otherEnd) =
      aCross a ((d :: p).getLast (List.cons_ne_nil d p)).1 *
        flipMatrix (pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: p)) * aCross a d.1 := by
  induction p generalizing d with
  | nil => simp [pathMatrix, flipMatrix_one, aCross_mul_self a (ha d.1)]
  | cons b p ih =>
    obtain ⟨hab, hp'⟩ := List.isChain_cons_cons.1 hp
    have h3 : (d :: b :: p).reverse.map otherEnd =
        (p.reverse.map otherEnd) ++ otherEnd b :: [otherEnd d] := by simp
    have h4 : (b :: p).reverse.map otherEnd = p.reverse.map otherEnd ++ [otherEnd b] := by simp
    have h5 : pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) [otherEnd b, otherEnd d] =
        aCross a b.1 *
          flipMatrix (if b = Γ.left d then aLeftStep Γ a d else aRightStep Γ a d) *
            aCross a d.1 := by
      simp only [pathMatrix, mul_one]
      exact aStep_rev Γ a ha hab
    have h6 : pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: b :: p) =
        (if b = Γ.left d then aLeftStep Γ a d else aRightStep Γ a d) *
          pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (b :: p) := rfl
    have hb := aCross_mul_self a (ha b.1)
    have key : ∀ A F G X : Matrix (Fin 2) (Fin 2) K,
        A * F * aCross a b.1 * (aCross a b.1 * G * X) = A * (F * G) * X := by
      intro A F G X
      calc A * F * aCross a b.1 * (aCross a b.1 * G * X)
          = A * F * (aCross a b.1 * aCross a b.1) * G * X := by simp only [mul_assoc]
        _ = A * (F * G) * X := by
          rw [hb]
          simp only [mul_one, mul_assoc]
    rw [h3, pathMatrix_append, ← h4, h5, h6, List.getLast_cons (List.cons_ne_nil b p), ih b hp',
      flipMatrix_mul]
    exact key _ _ _ _

/-- **The monodromy along a closed leaf has the same traces of powers in both directions.** For
coordinates that are not zero, the traces of the powers of the transport along a closed path on
the graph do not change when the path is run backwards. -/
theorem trace_aLoopMatrix_reverse (ha : ∀ e, a e ≠ 0) (r : List (E × Bool))
    (hr : List.IsChain (IsTurn Γ) (r ++ r.take 1)) (n : ℕ) :
    Matrix.trace (loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (r.reverse.map otherEnd) ^ n) =
      Matrix.trace (loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) r ^ n) := by
  cases r with
  | nil => rfl
  | cons d r =>
    have h1 : (d :: r).reverse.map otherEnd = (otherEnd d :: r.reverse.map otherEnd).rotate 1 := by
      simp [List.rotate_cons_succ]
    have h2 : loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (otherEnd d :: r.reverse.map otherEnd) =
        pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) ((d :: (r ++ [d])).reverse.map otherEnd) := by
      unfold loopMatrix
      congr 1
      simp
    have h3 := aPathMatrix_reverse Γ a ha d (r ++ [d]) (by simpa using hr)
    have hlast : (d :: (r ++ [d])).getLast (List.cons_ne_nil _ _) = d := by simp
    rw [hlast] at h3
    have h4 : loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: r) =
        pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: (r ++ [d])) := by
      unfold loopMatrix
      simp
    have hd := aCross_mul_self a (ha d.1)
    let u : (Matrix (Fin 2) (Fin 2) K)ˣ := ⟨aCross a d.1, aCross a d.1, hd, hd⟩
    have h5 : pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a)
        ((d :: (r ++ [d])).reverse.map otherEnd) =
        (u : Matrix (Fin 2) (Fin 2) K) *
          flipMatrix (pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: (r ++ [d]))) *
            ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := h3
    rw [h1, trace_loopMatrix_rotate_one, h2, h4, h5, Units.conj_pow, Matrix.trace_units_conj,
      ← flipMatrix_pow, trace_flipMatrix]

end Reversal

section Frames

open XTropicalPoint

variable {E K : Type*} [DecidableEq E] [Field K] {Γ : TrivalentRibbonGraph E}
  (l : XTropicalPoint Γ) (a : E → K)

/-- The crossing of the edge of the piece `v` when the piece is diagonal, else nothing. -/
def crossIf (v : (E × Bool) × ℤ) : Matrix (Fin 2) (Fin 2) K :=
  if l.IsSwitch v then aCross a v.1.1 else 1

omit [Field K] in
/-- A piece and the piece before it turn to the same side exactly when the piece is not
diagonal. -/
theorem isSwitch_next_iff (v : (E × Bool) × ℤ) :
    l.IsSwitch (l.next v) ↔ (v.2 < 0 ↔ ¬ (l.next v).2 < 0) := by
  unfold XTropicalPoint.IsSwitch XTropicalPoint.next
  by_cases h : v.2 < 0
  · simp only [if_pos h]
    omega
  · simp only [if_neg h]
    omega

/-- The transport along no piece is the unit matrix. -/
theorem transport_zero (s : (E × Bool) × ℤ) : l.transport a s 0 = 1 := rfl

/-- The transport along one more piece at the end. -/
theorem transport_succ (s : (E × Bool) × ℤ) (n : ℕ) :
    l.transport a s (n + 1) = l.transport a s n * l.stepMatrix a (l.next^[n] s) := by
  unfold XTropicalPoint.transport
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

/-- The transport along one more piece at the beginning. -/
theorem transport_succ' (s : (E × Bool) × ℤ) (n : ℕ) :
    l.transport a s (n + 1) = l.stepMatrix a s * l.transport a (l.next s) n := by
  unfold XTropicalPoint.transport
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  rfl

/-- The corner that a leaf passes when it leaves a piece is the corner that it passes, run
backwards, when it leaves the next piece. -/
theorem cornerTerm_rev_next (v : (E × Bool) × ℤ) :
    cornerTerm Γ a (l.rev (l.next v)) = cornerTerm Γ a v := by
  obtain ⟨d, j⟩ := v
  have hb : ∀ b : E × Bool, (otherEnd b).1 = b.1 := fun _ => rfl
  have h3 : Γ.left (otherEnd (Γ.left d)) = Γ.right d := by
    rw [← right_otherEnd_right (Γ := Γ) d, left_otherEnd_right, otherEnd_otherEnd]
  by_cases hj : j < 0
  · have h2 : ¬ (l.coord (Γ.left d).1 - 1 - (j + l.coord (Γ.left d).1) < 0) := by omega
    simp only [XTropicalPoint.next, XTropicalPoint.rev, cornerTerm, if_pos hj, if_neg h2, hb, h3,
      right_otherEnd_left]
    rw [mul_comm]
  · have h2 : l.coord (Γ.right d).1 - 1 - (j + l.coord (Γ.right d).1) < 0 := by omega
    simp only [XTropicalPoint.next, XTropicalPoint.rev, cornerTerm, if_neg hj, if_pos h2, hb,
      left_otherEnd_right, right_otherEnd_right]
    rw [mul_comm]

/-- The transport along a leaf, closed by the crossing of its last piece, is turned round by the
flip when the leaf is run backwards. -/
theorem transport_rev (n : ℕ) (s : (E × Bool) × ℤ) :
    l.transport a (l.rev (l.next^[n] s)) n * crossIf l a (l.rev s) =
      flipMatrix (l.transport a s n * crossIf l a (l.next^[n] s)) := by
  have hX : ∀ u, crossIf l a (l.rev u) = crossIf l a u := fun u =>
    if_congr (isSwitch_rev l u) rfl rfl
  have hflip : ∀ u, flipMatrix (crossIf l a u) = crossIf l a u := fun u => by
    unfold crossIf
    split_ifs
    · exact flipMatrix_aCross a _
    · exact flipMatrix_one
  induction n generalizing s with
  | zero => simp only [transport_zero, one_mul, Function.iterate_zero, id_eq, hX, hflip]
  | succ n ih =>
    have h1 : l.stepMatrix a (l.rev (l.next s)) =
        crossIf l a (l.rev (l.next s)) * aCorner (cornerTerm Γ a s) := by
      rw [← cornerTerm_rev_next l a s]
      rfl
    have h2 : l.stepMatrix a s = crossIf l a s * aCorner (cornerTerm Γ a s) := rfl
    rw [Function.iterate_succ_apply, transport_succ, transport_succ', next_iterate_rev, h1, h2,
      hX s, ← mul_assoc (l.transport a _ n), ih (l.next s)]
    simp only [flipMatrix_mul, flipMatrix_aCorner, hflip, mul_assoc]

/-- The change of frames at a piece between the frame of the hole before it and the frame of the
hole on its left. -/
def turnFrame (v : (E × Bool) × ℤ) : Matrix (Fin 2) (Fin 2) K :=
  if v.2 < 0 ↔ l.IsSwitch v then aCross a v.1.1 else 1

/-- The change of frames is its own inverse. -/
theorem turnFrame_mul_self {v : (E × Bool) × ℤ} (ha : a v.1.1 ≠ 0) :
    turnFrame l a v * turnFrame l a v = 1 := by
  unfold turnFrame
  split_ifs
  · exact aCross_mul_self a ha
  · exact mul_one _

/-- **The transport of a piece in frames adapted to the hole on the left** is the matrix of a left
turn or of a right turn. -/
theorem turnFrame_mul_stepMatrix (v : (E × Bool) × ℤ) (ha : a v.1.1 ≠ 0)
    (ha' : a (l.next v).1.1 ≠ 0) :
    turnFrame l a v * l.stepMatrix a v * turnFrame l a (l.next v) =
      if (l.next v).1 = Γ.left v.1 then aLeftStep Γ a v.1 else aRightStep Γ a v.1 := by
  have hn := isSwitch_next_iff l v
  have hX := aCross_mul_self a ha
  by_cases hj : v.2 < 0
  · have hH : turnFrame l a v * (if l.IsSwitch v then aCross a v.1.1 else 1) = 1 := by
      unfold turnFrame
      by_cases hs : l.IsSwitch v <;> simp [hj, hs, hX]
    have hH' : turnFrame l a (l.next v) = 1 := by
      unfold turnFrame
      rw [if_neg (by tauto)]
    have hdir : (l.next v).1 = Γ.left v.1 := by
      unfold XTropicalPoint.next
      rw [if_pos hj]
    rw [hH', mul_one, if_pos hdir, stepMatrix, ← mul_assoc, hH, one_mul, cornerTerm, if_pos hj]
    rfl
  · have hH : turnFrame l a v * (if l.IsSwitch v then aCross a v.1.1 else 1) =
        aCross a v.1.1 := by
      unfold turnFrame
      by_cases hs : l.IsSwitch v <;> simp [hj, hs]
    have hdir : (l.next v).1 = Γ.right v.1 := by
      unfold XTropicalPoint.next
      rw [if_neg hj]
    have hH' : turnFrame l a (l.next v) = aCross a (Γ.right v.1).1 := by
      unfold turnFrame
      rw [if_pos (by simp [hn, hj]), hdir]
    rw [hH', if_neg (by rw [hdir]; exact (left_ne_right Γ v.1).symm), stepMatrix, ← mul_assoc, hH,
      cornerTerm, if_neg hj]
    have h1 := ha
    have h2 : a (Γ.right v.1).1 ≠ 0 := hdir ▸ ha'
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [aRightStep, aCross, aCorner, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- The transport along a leaf in frames adapted to the hole on the left is the product of the
matrices of its turns. -/
theorem pathMatrix_leaf (n : ℕ) (s : (E × Bool) × ℤ)
    (ha : ∀ i ≤ n, a (l.next^[i] s).1.1 ≠ 0) :
    pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a)
        ((List.range (n + 1)).map fun i => (l.next^[i] s).1) =
      turnFrame l a s * l.transport a s n * turnFrame l a (l.next^[n] s) := by
  induction n generalizing s with
  | zero =>
    rw [transport_zero, mul_one, Function.iterate_zero, id_eq,
      turnFrame_mul_self l a (v := s) (ha 0 le_rfl)]
    rfl
  | succ n ih =>
    have h1 : (List.range (n + 1 + 1)).map (fun i => (l.next^[i] s).1) =
        s.1 :: (List.range (n + 1)).map fun i => (l.next^[i] (l.next s)).1 := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have h2 : (List.range (n + 1)).map (fun i => (l.next^[i] (l.next s)).1) =
        (l.next s).1 :: (List.range n).map fun i => (l.next^[i + 1] (l.next s)).1 := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [h1, h2, pathMatrix, ← h2, ih (l.next s) (fun i hi => ha (i + 1) (by omega)),
      ← turnFrame_mul_stepMatrix l a s (ha 0 (by omega)) (ha 1 (by omega)),
      transport_succ', Function.iterate_succ_apply]
    simp only [mul_assoc]
    rw [← mul_assoc (turnFrame l a (l.next s)) (turnFrame l a (l.next s)),
      turnFrame_mul_self l a (v := l.next s) (ha 1 (by omega)), one_mul]

end Frames

section LeafClasses

open XTropicalPoint

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- The oriented edges of the pieces of a leaf, from the piece `u` for `P + 1` steps. -/
def orbit (u : (E × Bool) × ℤ) (P : ℕ) : List (E × Bool) :=
  (List.range (P + 1)).map fun i => (l.next^[i] u).1

/-- A leaf that returns to a piece returns to each of the pieces after it. -/
theorem iterate_periodic (k : ℕ) {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u) :
    l.next^[P + 1] (l.next^[k] u) = l.next^[k] u := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h]

/-- The pieces after a piece have the same first return as the piece. -/
theorem min_period_iterate (k : ℕ) {u : (E × Bool) × ℤ} {P : ℕ}
    (hmin : ∀ j < P, l.next^[j + 1] u ≠ u) :
    ∀ j < P, l.next^[j + 1] (l.next^[k] u) ≠ l.next^[k] u := by
  intro j hj heq
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply] at heq
  exact hmin j hj ((next_injective l).iterate k heq)

/-- A piece run in the opposite direction has the same first return as the piece. -/
theorem min_period_rev {u : (E × Bool) × ℤ} {P : ℕ} (hmin : ∀ j < P, l.next^[j + 1] u ≠ u) :
    ∀ j < P, l.next^[j + 1] (l.rev u) ≠ l.rev u := by
  intro j hj heq
  have h1 := next_iterate_rev_of_eq l heq
  rw [rev_rev] at h1
  exact hmin j hj h1

/-- The closed path from the piece after a piece is the same closed path, read from its second
oriented edge. -/
theorem orbit_next {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u) :
    orbit l (l.next u) P = (orbit l u P).rotate 1 := by
  unfold orbit
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_rotate]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [← Function.iterate_succ_apply]
    rcases Nat.lt_or_ge (i + 1) (P + 1) with h3 | h3
    · rw [Nat.mod_eq_of_lt h3]
    · have h4 : i = P := by omega
      rw [h4, Nat.mod_self, h]
      rfl

/-- The closed path from the `k`-th piece after a piece is the same closed path, read from its
`k`-th oriented edge. -/
theorem orbit_iterate (k : ℕ) {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u) :
    orbit l (l.next^[k] u) P = (orbit l u P).rotate k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', orbit_next l (iterate_periodic l k h), ih,
      List.rotate_rotate]

/-- The closed path from a piece run in the opposite direction is the closed path run backwards,
up to the oriented edge from which it is read. -/
theorem orbit_rev {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u) :
    (orbit l (l.rev u) P).rotate 1 = (orbit l u P).reverse.map otherEnd := by
  unfold orbit
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_reverse, List.length_range] at h2
    have hi : l.next^[(i + 1) % (P + 1)] (l.rev u) = l.rev (l.next^[P - i] u) := by
      rcases Nat.lt_or_ge (i + 1) (P + 1) with h3 | h3
      · rw [Nat.mod_eq_of_lt h3]
        have h4 := next_iterate_rev l (i + 1) (l.next^[P - i] u)
        rw [← Function.iterate_add_apply] at h4
        have h5 : i + 1 + (P - i) = P + 1 := by omega
        rw [h5, h] at h4
        exact h4
      · have h4 : i = P := by omega
        rw [h4, Nat.mod_self, Nat.sub_self]
        rfl
    rw [List.getElem_rotate]
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
      List.length_range]
    rw [hi]
    have h6 : P + 1 - 1 - i = P - i := by omega
    rw [h6]
    rfl

/-- A leaf turns left after a piece exactly when the position of the piece is negative. -/
theorem lt_zero_iff_left (v : (E × Bool) × ℤ) : v.2 < 0 ↔ (l.next v).1 = Γ.left v.1 := by
  unfold XTropicalPoint.next
  constructor
  · intro h
    rw [if_pos h]
  · intro h
    by_contra hv
    rw [if_neg hv] at h
    exact left_ne_right Γ v.1 h.symm

/-- The closed path from a piece of a leaf that returns to the piece is a closed path on the
graph without backtracking. -/
theorem isChain_orbit {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u) :
    List.IsChain (IsTurn Γ) (orbit l u P ++ (orbit l u P).take 1) := by
  have h1 : orbit l u P ++ (orbit l u P).take 1 =
      (List.range (P + 2)).map fun i => (l.next^[i] u).1 := by
    unfold orbit
    rw [List.range_succ (n := P + 1), List.map_append]
    congr 1
    rw [List.range_succ_eq_map]
    simp [h]
  rw [h1, List.isChain_map, List.isChain_range_succ]
  intro m _
  rw [Function.iterate_succ_apply']
  unfold IsTurn XTropicalPoint.next
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Two leaves that return to their pieces `u` and `v` after the same number of steps along the
same closed path run along the same oriented edges for ever. -/
theorem fst_iterate_eq {u v : (E × Bool) × ℤ} {P : ℕ} (hu : l.next^[P + 1] u = u)
    (hv : l.next^[P + 1] v = v) (h : orbit l u P = orbit l v P) (i : ℕ) :
    (l.next^[i] u).1 = (l.next^[i] v).1 := by
  have h1 := (List.map_inj_left.1 h) (i % (P + 1))
    (List.mem_range.2 (Nat.mod_lt _ (Nat.succ_pos P)))
  have h2 := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt l.next (P + 1) u from hu) i
  have h3 := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt l.next (P + 1) v from hv) i
  rw [← h2, ← h3]
  exact h1

/-- Two leaves along the same closed path have their diagonal pieces at the same places. -/
theorem isSwitch_iterate_iff {u v : (E × Bool) × ℤ} {P : ℕ} (hu : l.next^[P + 1] u = u)
    (hv : l.next^[P + 1] v = v) (h : orbit l u P = orbit l v P) (k : ℕ) :
    l.IsSwitch (l.next^[k] u) ↔ l.IsSwitch (l.next^[k] v) := by
  have tu : ∀ i, (l.next^[i] u).2 < 0 ↔ (l.next^[i] v).2 < 0 := by
    intro i
    rw [lt_zero_iff_left, lt_zero_iff_left, ← Function.iterate_succ_apply' l.next,
      ← Function.iterate_succ_apply' l.next, fst_iterate_eq l hu hv h (i + 1),
      fst_iterate_eq l hu hv h i]
  have key : ∀ k, l.IsSwitch (l.next^[k + 1] u) ↔ l.IsSwitch (l.next^[k + 1] v) := by
    intro k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', isSwitch_next_iff,
      isSwitch_next_iff, ← Function.iterate_succ_apply' l.next,
      ← Function.iterate_succ_apply' l.next, tu k, tu (k + 1)]
  cases k with
  | zero =>
    have h1 := key P
    rwa [hu, hv] at h1
  | succ k => exact key k


/-- The period of a piece whose leaf returns to it for the first time after `P + 1` steps, and
the closed path from it. -/
theorem route_eq_orbit {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u)
    (hmin : ∀ k < P, l.next^[k + 1] u ≠ u) :
    Function.minimalPeriod l.next u = P + 1 ∧ l.route u = orbit l u P := by
  have hmem : u ∈ Function.periodicPts l.next := Function.mk_mem_periodicPts (Nat.succ_pos P) h
  have h1 : Function.minimalPeriod l.next u = P + 1 := by
    refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos P) h) ?_
    by_contra hlt
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hmem
    refine hmin (Function.minimalPeriod l.next u - 1) (by omega) ?_
    rw [show Function.minimalPeriod l.next u - 1 + 1 = Function.minimalPeriod l.next u by omega]
    exact Function.iterate_minimalPeriod
  exact ⟨h1, by unfold XTropicalPoint.route orbit; rw [h1]⟩

variable [Fintype E]

/-- A diagonal piece of a closed leaf returns to itself, and its closed path is the list of the
oriented edges of the pieces up to the first return. -/
theorem exists_period_of_mem_closed {u : (E × Bool) × ℤ} (h : u ∈ l.closed) :
    ∃ P, l.next^[P + 1] u = u ∧ (∀ k < P, l.next^[k + 1] u ≠ u) ∧
      Function.minimalPeriod l.next u = P + 1 ∧ l.route u = orbit l u P := by
  obtain ⟨P, hP⟩ := Nat.exists_eq_succ_of_ne_zero
    (Function.minimalPeriod_pos_of_mem_periodicPts ((mem_closed_iff l u).1 h).2).ne'
  have h1 : l.next^[P + 1] u = u :=
    (congrArg (fun n => l.next^[n] u) hP.symm).trans Function.iterate_minimalPeriod
  have h2 : ∀ k < P, l.next^[k + 1] u ≠ u := fun k hk he =>
    Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero k) (by omega) he
  exact ⟨P, h1, h2, route_eq_orbit l h1 h2⟩

omit [Fintype E] in
/-- Closed paths of the same length belong to the same number of steps. -/
theorem eq_of_orbit_eq {u v : (E × Bool) × ℤ} {P Q : ℕ} (h : orbit l u P = orbit l v Q) :
    P = Q := by
  have h1 := congrArg List.length h
  simpa [orbit] using h1

/-- At least as many diagonal pieces follow the closed path of a later diagonal piece of a
closed leaf as follow the closed path of the diagonal piece `s`. -/
theorem mult_le_mult_iterate (k : ℕ) {s : (E × Bool) × ℤ} (hs : s ∈ l.closed)
    (hk : l.IsSwitch (l.next^[k] s)) : l.mult s ≤ l.mult (l.next^[k] s) := by
  classical
  obtain ⟨P, h, hmin, -, hr⟩ := exists_period_of_mem_closed l hs
  have hrk := (route_eq_orbit l (iterate_periodic l k h) (min_period_iterate l k hmin)).2
  unfold XTropicalPoint.mult
  apply Finset.card_le_card_of_injOn (l.next^[k])
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨Q, h', hmin', -, hr'⟩ := exists_period_of_mem_closed l hu1
    have horb := (hr.symm.trans hu2.symm).trans hr'
    obtain rfl := eq_of_orbit_eq l horb
    refine ⟨(mem_closed_iff l _).2 ⟨(isSwitch_iterate_iff l h' h horb.symm k).2 hk,
      Function.mk_mem_periodicPts (Nat.succ_pos P) (iterate_periodic l k h')⟩, ?_⟩
    rw [(route_eq_orbit l (iterate_periodic l k h') (min_period_iterate l k hmin')).2, hrk,
      orbit_iterate l k h', orbit_iterate l k h, horb]
  · exact ((next_injective l).iterate k).injOn

/-- The weight of a closed leaf can be read from any of its diagonal pieces in the same
direction. -/
theorem mult_iterate (k : ℕ) {s : (E × Bool) × ℤ} (hs : s ∈ l.closed)
    (hk : l.IsSwitch (l.next^[k] s)) : l.mult (l.next^[k] s) = l.mult s := by
  obtain ⟨P, h, hmin, -, -⟩ := exists_period_of_mem_closed l hs
  have hs' : l.next^[k] s ∈ l.closed := (mem_closed_iff l _).2
    ⟨hk, Function.mk_mem_periodicPts (Nat.succ_pos P) (iterate_periodic l k h)⟩
  have h1 : l.next^[P * k + P + 1] (l.next^[k] s) = s := by
    rw [← Function.iterate_add_apply]
    have h2 : P * k + P + 1 + k = (P + 1) * (k + 1) := by ring
    rw [h2, Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (P + 1) s from h)]
  have h3 := mult_le_mult_iterate l (P * k + P + 1) hs'
    (by rw [h1]; exact ((mem_closed_iff l s).1 hs).1)
  rw [h1] at h3
  exact le_antisymm h3 (mult_le_mult_iterate l k hs hk)

/-- Diagonal pieces whose closed paths differ only in the oriented edge from which they are read
lie on closed leaves of the same weight. -/
theorem mult_eq_of_isRotated {s t : (E × Bool) × ℤ} (hs : s ∈ l.closed) (ht : t ∈ l.closed)
    (h : l.route s ~r l.route t) : l.mult s = l.mult t := by
  obtain ⟨P, hp, hmin, -, hr⟩ := exists_period_of_mem_closed l hs
  obtain ⟨Q, hq, hmin', -, hr'⟩ := exists_period_of_mem_closed l ht
  rw [hr, hr'] at h
  obtain ⟨k, hk⟩ : ∃ k, (orbit l s P).rotate k = orbit l t Q := h
  rw [← orbit_iterate l k hp] at hk
  obtain rfl := eq_of_orbit_eq l hk
  have hsw : l.IsSwitch (l.next^[k] s) :=
    (isSwitch_iterate_iff l (iterate_periodic l k hp) hq hk 0).2 ((mem_closed_iff l t).1 ht).1
  have hrk : l.route (l.next^[k] s) = l.route t := by
    rw [(route_eq_orbit l (iterate_periodic l k hp) (min_period_iterate l k hmin)).2, hk, hr']
  rw [← mult_iterate l k hs hsw]
  unfold XTropicalPoint.mult
  rw [hrk]

/-- A diagonal piece of a closed leaf, run in the opposite direction, is a diagonal piece of a
closed leaf of the same weight. -/
theorem mult_rev {t : (E × Bool) × ℤ} (ht : t ∈ l.closed) :
    l.rev t ∈ l.closed ∧ l.mult (l.rev t) = l.mult t := by
  classical
  have hmem : ∀ {u : (E × Bool) × ℤ}, u ∈ l.closed → l.rev u ∈ l.closed := by
    intro u hu
    obtain ⟨P, hp, -⟩ := exists_period_of_mem_closed l hu
    exact (mem_closed_iff l _).2 ⟨(isSwitch_rev l u).2 ((mem_closed_iff l u).1 hu).1,
      Function.mk_mem_periodicPts (Nat.succ_pos P) (next_iterate_rev_of_eq l hp)⟩
  have hle : ∀ {u : (E × Bool) × ℤ}, u ∈ l.closed → l.mult u ≤ l.mult (l.rev u) := by
    intro u hu
    obtain ⟨P, hp, hmin, -, hr⟩ := exists_period_of_mem_closed l hu
    unfold XTropicalPoint.mult
    apply Finset.card_le_card_of_injOn l.rev
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      obtain ⟨hv1, hv2⟩ := hv
      obtain ⟨Q, hq, hmin', -, hr'⟩ := exists_period_of_mem_closed l hv1
      have horb := (hr.symm.trans hv2.symm).trans hr'
      obtain rfl := eq_of_orbit_eq l horb
      refine ⟨hmem hv1, ?_⟩
      rw [(route_eq_orbit l (next_iterate_rev_of_eq l hp) (min_period_rev l hmin)).2,
        (route_eq_orbit l (next_iterate_rev_of_eq l hq) (min_period_rev l hmin')).2]
      apply List.rotate_injective 1
      show (orbit l (l.rev v) P).rotate 1 = (orbit l (l.rev u) P).rotate 1
      rw [orbit_rev l hq, orbit_rev l hp, horb]
    · intro v _ w _ hvw
      rw [← rev_rev l v, ← rev_rev l w, hvw]
  refine ⟨hmem ht, le_antisymm ?_ (hle ht)⟩
  have h1 := hle (hmem ht)
  rwa [rev_rev] at h1

/-- **The monodromy of a closed leaf.** The traces of the powers of the transport once around a
closed leaf are those of the product of the matrices of the turns along its closed path. -/
theorem trace_transport_eq {K : Type*} [Field K] (a : E → K) {s : (E × Bool) × ℤ}
    (ha : ∀ d ∈ l.route s, a d.1 ≠ 0) (hs : s ∈ l.closed) {n : ℕ} :
    Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ n) =
      Matrix.trace (loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (l.route s) ^ n) := by
  obtain ⟨P, h, -, hm, hr⟩ := exists_period_of_mem_closed l hs
  have h1 : orbit l s P ++ (orbit l s P).take 1 =
      (List.range (P + 1 + 1)).map fun i => (l.next^[i] s).1 := by
    unfold orbit
    rw [List.range_succ (n := P + 1), List.map_append]
    congr 1
    rw [List.range_succ_eq_map]
    simp [h]
  have ha' : ∀ i ≤ P + 1, a (l.next^[i] s).1.1 ≠ 0 := by
    intro i hi
    rw [hr] at ha
    refine ha _ (List.mem_map.2 ⟨i % (P + 1), List.mem_range.2 (Nat.mod_lt _ P.succ_pos), ?_⟩)
    exact congrArg Prod.fst (Function.IsPeriodicPt.iterate_mod_apply
      (show Function.IsPeriodicPt l.next (P + 1) s from h) i)
  have hsq := turnFrame_mul_self l a (v := s) (ha' 0 (Nat.zero_le _))
  let u : (Matrix (Fin 2) (Fin 2) K)ˣ := ⟨turnFrame l a s, turnFrame l a s, hsq, hsq⟩
  have h2 : loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (l.route s) =
      (u : Matrix (Fin 2) (Fin 2) K) * l.transport a s (P + 1) *
        ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := by
    rw [hr, loopMatrix, h1, pathMatrix_leaf l a (P + 1) s ha', h]
    rfl
  rw [h2, hm, Units.conj_pow, Matrix.trace_units_conj]

/-- **The factor of a closed leaf in the canonical function does not depend on the diagonal
piece from which the leaf is read.** Two diagonal pieces of closed leaves whose closed paths are
the same up to the oriented edge from which they are read and up to the direction lie on leaves
of the same weight, and for coordinates that are not zero the transports around them have the
same traces of powers. -/
theorem mult_trace_eq_of_routeClass_eq {K : Type*} [Field K] (a : E → K) (ha : ∀ e, a e ≠ 0)
    {s t : (E × Bool) × ℤ} (hs : s ∈ l.closed) (ht : t ∈ l.closed)
    (h : routeClass (l.route s) = routeClass (l.route t)) :
    l.mult s = l.mult t ∧ ∀ n : ℕ,
      Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ n) =
        Matrix.trace (l.transport a t (Function.minimalPeriod l.next t) ^ n) := by
  simp only [trace_transport_eq l a (fun d _ => ha d.1) hs,
    trace_transport_eq l a (fun d _ => ha d.1) ht]
  unfold routeClass at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · rw [Cycle.coe_eq_coe] at h
    exact ⟨mult_eq_of_isRotated l hs ht h,
      fun n => (trace_loopMatrix_of_isRotated Γ _ _ h n).symm⟩
  · rw [Cycle.reverse_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h
    obtain ⟨Q, hq, hmin', -, hr'⟩ := exists_period_of_mem_closed l ht
    have hrt := (route_eq_orbit l (next_iterate_rev_of_eq l hq) (min_period_rev l hmin')).2
    rw [hr'] at h ⊢
    have h1 : l.route (l.rev t) ~r (orbit l t Q).reverse.map otherEnd := by
      rw [hrt]
      exact ⟨1, orbit_rev l hq⟩
    refine ⟨?_, fun n => ?_⟩
    · rw [mult_eq_of_isRotated l hs (mult_rev l ht).1 (h.trans h1.symm), (mult_rev l ht).2]
    · exact (trace_loopMatrix_of_isRotated Γ _ _ h n).symm.trans
        (trace_aLoopMatrix_reverse Γ a ha _ (isChain_orbit l hq) n)

/-- **A leaf that joins two holes is followed from either end with the same result**: the
transport from the last diagonal piece back to the first has the same upper right entry. -/
theorem arc_rev {K : Type*} [Field K] (a : E → K) {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) :
    (l.transport a (l.rev (l.lastSwitch s)) (l.lastTime (l.rev (l.lastSwitch s))) *
        aCross a (l.lastSwitch (l.rev (l.lastSwitch s))).1.1) 0 1 =
      (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1 := by
  obtain ⟨-, hT, hz⟩ := rev_lastSwitch_mem_initial l hs
  have hsw := ((mem_initial_iff l s).1 hs).1
  have h1 : l.lastSwitch (l.rev (l.lastSwitch s)) = l.rev s := by
    have h2 := congrArg l.rev hz
    rwa [rev_rev] at h2
  rw [h1, hT, ← flipMatrix_apply_zero_one (l.transport a s (l.lastTime s) * _)]
  have h3 := transport_rev l a (l.lastTime s) s
  have h4 : crossIf l a (l.rev s) = aCross a (l.rev s).1.1 :=
    if_pos ((isSwitch_rev l s).2 hsw)
  have h5 : crossIf l a (l.next^[l.lastTime s] s) = aCross a (l.lastSwitch s).1.1 :=
    if_pos (lastTime_spec l hs).1
  rw [h4, h5] at h3
  exact congrFun (congrFun h3 0) 1

/-- The factor of a leaf that joins two holes does not depend on the end from which the leaf is
followed: two first diagonal pieces with the same name give the same entry of the transport. -/
theorem arc_eq_of_name_eq {K : Type*} [Field K] (a : E → K) {s t : (E × Bool) × ℤ}
    (ht : t ∈ l.initial)
    (h : s(s, l.rev (l.lastSwitch s)) = s(t, l.rev (l.lastSwitch t))) :
    (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1 =
      (l.transport a t (l.lastTime t) * aCross a (l.lastSwitch t).1.1) 0 1 := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rfl
  · exact arc_rev l a ht

omit [DecidableEq E] [Fintype E] in
/-- **The windings at the two ends do not change the `λ`-length.** More corners before the first
and after the last crossing leave the upper right entry of the transport as it is. -/
theorem winding_apply_zero_one {K : Type*} [Field K] (c c' : K)
    (M : Matrix (Fin 2) (Fin 2) K) : (aCorner c * M * aCorner c') 0 1 = M 0 1 := by
  simp [aCorner, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]

end LeafClasses

section Equivariance

open XTropicalPoint AtlasSanity

variable {E K : Type*} [DecidableEq E] [Field K] {Γ : TrivalentRibbonGraph E}
  (l : XTropicalPoint Γ) (a : E → K)

omit [Field K] in
/-- The hole around which a leaf turns when it leaves a piece: the one on the left before a left
turn, the one on the right before a right turn. -/
def pivot (v : (E × Bool) × ℤ) : Γ.Hole :=
  if v.2 < 0 then Γ.hole v.1 else Γ.hole (otherEnd v.1)

omit [DecidableEq E] in
/-- The frame at a hole whose decoration is rescaled by `x`. -/
def holeFrame (x : K) : Matrix (Fin 2) (Fin 2) K :=
  !![x, 0; 0, x⁻¹]

/-- A leaf run backwards from the next piece turns round the same hole. -/
theorem pivot_rev_next (v : (E × Bool) × ℤ) :
    pivot (Γ := Γ) (l.rev (l.next v)) = pivot (Γ := Γ) v := by
  obtain ⟨d, j⟩ := v
  by_cases hj : j < 0
  · have h2 : ¬ (l.coord (Γ.left d).1 - 1 - (j + l.coord (Γ.left d).1) < 0) := by omega
    simp only [pivot, XTropicalPoint.next, XTropicalPoint.rev, if_pos hj, if_neg h2,
      otherEnd_otherEnd, hole_left]
  · have h2 : l.coord (Γ.right d).1 - 1 - (j + l.coord (Γ.right d).1) < 0 := by omega
    simp only [pivot, XTropicalPoint.next, XTropicalPoint.rev, if_neg hj, if_pos h2,
      hole_otherEnd_right]

variable (g : Γ.Hole → K) (hg : ∀ p, g p ≠ 0) (a' : E → K)
  (ha' : ∀ d : E × Bool, a' d.1 = a d.1 * g (Γ.hole d) * g (Γ.hole (otherEnd d)))

include hg ha'

/-- A crossing in rescaled decorations. -/
theorem crossIf_scaled (v : (E × Bool) × ℤ) :
    crossIf l a' v * holeFrame (g (pivot v)) =
      holeFrame (g (pivot (l.rev v))) * crossIf l a v := by
  obtain ⟨d, j⟩ := v
  have h1 := hg (Γ.hole d)
  have h2 := hg (Γ.hole (otherEnd d))
  have hr : pivot (Γ := Γ) (l.rev (d, j)) =
      if l.coord d.1 ≤ j then Γ.hole (otherEnd d) else Γ.hole d := by
    simp only [pivot, XTropicalPoint.rev, otherEnd_otherEnd]
    split_ifs <;> first | rfl | omega
  unfold crossIf
  by_cases hs : l.IsSwitch (d, j)
  · rw [if_pos hs, if_pos hs, hr]
    have hs' := hs
    simp only [XTropicalPoint.IsSwitch] at hs'
    by_cases hj : j < 0
    · rw [if_pos (by omega), pivot, if_pos hj]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCross, holeFrame, ha' d, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    · rw [if_neg (by omega), pivot, if_neg hj]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCross, holeFrame, ha' d, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · rw [if_neg hs, if_neg hs, hr, one_mul, mul_one]
    have hs' := hs
    simp only [XTropicalPoint.IsSwitch] at hs'
    unfold pivot
    congr 2
    split_ifs <;> first | rfl | omega

/-- A piece with its corner in rescaled decorations. -/
theorem stepMatrix_scaled (v : (E × Bool) × ℤ) :
    l.stepMatrix a' v * holeFrame (g (pivot v)) =
      holeFrame (g (pivot (l.rev v))) * l.stepMatrix a v := by
  have key : aCorner (cornerTerm Γ a' v) * holeFrame (g (pivot v)) =
      holeFrame (g (pivot v)) * aCorner (cornerTerm Γ a v) := by
    obtain ⟨d, j⟩ := v
    have h1 := hg (Γ.hole d)
    have h2 := hg (Γ.hole (otherEnd d))
    have h3 := hg (Γ.hole (Γ.right d))
    have e1 : a' (Γ.left d).1 = a (Γ.left d).1 * g (Γ.hole d) * g (Γ.hole (Γ.right d)) := by
      rw [ha' (Γ.left d), hole_left, hole_otherEnd_left]
    have e2 : a' (Γ.right d).1 =
        a (Γ.right d).1 * g (Γ.hole (Γ.right d)) * g (Γ.hole (otherEnd d)) := by
      rw [ha' (Γ.right d), hole_otherEnd_right]
    have e0 : a' d.1 = a d.1 * g (Γ.hole d) * g (Γ.hole (otherEnd d)) := ha' d
    unfold pivot cornerTerm
    dsimp only
    by_cases hj : j < 0
    · rw [if_pos hj, if_pos hj, if_pos hj, e0, e1, e2, corner_ratio _ _ _ _ _ _ h2 h3]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCorner, holeFrame, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
    · rw [if_neg hj, if_neg hj, if_neg hj, e0, e1, e2]
      rw [show a (Γ.left d).1 * g (Γ.hole d) * g (Γ.hole (Γ.right d)) /
          (a d.1 * g (Γ.hole d) * g (Γ.hole (otherEnd d)) *
            (a (Γ.right d).1 * g (Γ.hole (Γ.right d)) * g (Γ.hole (otherEnd d)))) =
          a (Γ.left d).1 * g (Γ.hole (Γ.right d)) * g (Γ.hole d) /
            (a d.1 * g (Γ.hole (otherEnd d)) * g (Γ.hole d) *
              (a (Γ.right d).1 * g (Γ.hole (otherEnd d)) * g (Γ.hole (Γ.right d)))) by ring,
        corner_ratio _ _ _ _ _ _ h1 h3]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCorner, holeFrame, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
  calc l.stepMatrix a' v * holeFrame (g (pivot v))
      = crossIf l a' v * (aCorner (cornerTerm Γ a' v) * holeFrame (g (pivot v))) := mul_assoc _ _ _
    _ = crossIf l a' v * holeFrame (g (pivot v)) * aCorner (cornerTerm Γ a v) := by
      rw [key, mul_assoc]
    _ = _ := by
      rw [crossIf_scaled l a g hg a' ha', mul_assoc]
      rfl

/-- The transport along a leaf in rescaled decorations. -/
theorem transport_scaled (s : (E × Bool) × ℤ) (n : ℕ) :
    l.transport a' s n * holeFrame (g (pivot (l.rev (l.next^[n] s)))) =
      holeFrame (g (pivot (l.rev s))) * l.transport a s n := by
  induction n with
  | zero => simp [transport_zero]
  | succ n ih =>
    rw [transport_succ, transport_succ, Function.iterate_succ_apply', pivot_rev_next, mul_assoc,
      stepMatrix_scaled l a g hg a' ha', ← mul_assoc, ih, mul_assoc]

variable [Fintype E]

/-- The monodromy around a closed leaf does not feel the decorations. -/
theorem trace_transport_scaled {s : (E × Bool) × ℤ} (hs : s ∈ l.closed) (n : ℕ) :
    Matrix.trace (l.transport a' s (Function.minimalPeriod l.next s) ^ n) =
      Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ n) := by
  obtain ⟨P, h, -, hm, -⟩ := exists_period_of_mem_closed l hs
  have h1 := transport_scaled l a g hg a' ha' s (P + 1)
  rw [h] at h1
  have hu : holeFrame (g (pivot (l.rev s))) * holeFrame (g (pivot (l.rev s)))⁻¹ = 1 ∧
      holeFrame (g (pivot (l.rev s)))⁻¹ * holeFrame (g (pivot (l.rev s))) = 1 := by
    have := hg (pivot (l.rev s))
    constructor <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      simp [holeFrame, Matrix.mul_apply, Fin.sum_univ_two, this]
  let u : (Matrix (Fin 2) (Fin 2) K)ˣ := ⟨_, _, hu.1, hu.2⟩
  have h2 : l.transport a' s (P + 1) = (u : Matrix (Fin 2) (Fin 2) K) * l.transport a s (P + 1) *
      ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := by
    rw [← h1, mul_assoc]
    exact (Units.mul_inv_cancel_right _ u).symm.trans (mul_assoc _ _ _)
  rw [hm, h2, Units.conj_pow, Matrix.trace_units_conj]

/-- The `λ`-length of a leaf that joins two holes is multiplied by the factors of its two
holes. -/
theorem arc_scaled {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) :
    (l.transport a' s (l.lastTime s) * aCross a' (l.lastSwitch s).1.1) 0 1 =
      (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1 *
        (g (pivot (l.rev s)) * g (pivot (l.rev (l.rev (l.lastSwitch s))))) := by
  rw [rev_rev]
  have hz := (lastTime_spec l hs).1
  have h1 : crossIf l a' (l.lastSwitch s) = aCross a' (l.lastSwitch s).1.1 := if_pos hz
  have h2 : crossIf l a (l.lastSwitch s) = aCross a (l.lastSwitch s).1.1 := if_pos hz
  have h3 : (l.transport a' s (l.lastTime s) * crossIf l a' (l.lastSwitch s)) *
      holeFrame (g (pivot (l.lastSwitch s))) =
      holeFrame (g (pivot (l.rev s))) *
        (l.transport a s (l.lastTime s) * crossIf l a (l.lastSwitch s)) := by
    rw [mul_assoc, crossIf_scaled l a g hg a' ha', ← mul_assoc]
    unfold XTropicalPoint.lastSwitch
    rw [transport_scaled l a g hg a' ha', mul_assoc]
  rw [h1, h2] at h3
  have h4 := congrFun (congrFun h3 0) 1
  simp [holeFrame, Matrix.mul_apply, Fin.sum_univ_two] at h4
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  have := hg (pivot (l.lastSwitch s))
  field_simp at h4
  linear_combination h4

omit hg ha'

/-- The number of ends of curves at the hole `p`: the first diagonal pieces of the leaves that
come out of a winding around `p`, each leaf being read in both directions. -/
noncomputable def endsAt (p : Γ.Hole) : ℕ :=
  (l.initial.filter fun s => pivot (l.rev s) = p).card

/-- **The weight of the ends at a hole is the absolute value of the sum of the coordinates around
it**, as the source states after Theorem 12.1. -/
theorem endsAt_eq_natAbs_holeSum (p : Γ.Hole) : endsAt l p = (l.holeSum p).natAbs := by
  classical
  let T : Finset ((E × Bool) × ℤ) :=
    l.switches.filter fun t => (∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] t)) ∧ pivot t = p
  have hT : endsAt l p = T.card := by
    refine Finset.card_nbij' l.rev l.rev ?_ ?_ (fun s _ => rev_rev l s) (fun s _ => rev_rev l s)
    · intro s hs
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_initial_iff] at hs
      simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, mem_switches]
      exact ⟨(isSwitch_rev l s).2 hs.1.1, hs.1.2, hs.2⟩
    · intro t ht
      simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, mem_switches] at ht
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_initial_iff, rev_rev]
      exact ⟨⟨(isSwitch_rev l t).2 ht.1, ht.2.1⟩, ht.2.2⟩
  have hwalk : ∀ (σ : Equiv.Perm (E × Bool)) (t : ℕ) (d : E × Bool) (j : ℤ),
      ((walk l σ)^[t] (d, j)).2 = j + runningSum σ (fun d => l.coord d.1) d t := by
    intro σ t
    induction t with
    | zero => intro d j; simp [runningSum]
    | succ t ih =>
      intro d j
      rw [Function.iterate_succ_apply, show walk l σ (d, j) = (σ d, j + l.coord (σ d).1) from rfl,
        ih, runningSum_succ']
      ring
  have hleft : ∀ (d : E × Bool) (j : ℤ), j < 0 →
      ((∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] (d, j))) ↔
        ∀ t, j + runningSum Γ.left (fun d => l.coord d.1) d t < 0) := by
    intro d j hj
    simp only [← hwalk]
    constructor
    · intro h t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        rcases t with - | t
        · exact hj
        · have h1 := h t
          rw [next_iterate_left l (t + 1) (fun u hu => ih u hu) (t + 1) le_rfl,
            Function.iterate_succ_apply', isSwitch_walk_left l (ih t (Nat.lt_succ_self t)),
            ← Function.iterate_succ_apply' (walk l Γ.left)] at h1
          exact not_le.1 h1
    · intro h n
      rw [next_iterate_left l (n + 1) (fun u _ => h u) (n + 1) le_rfl,
        Function.iterate_succ_apply', isSwitch_walk_left l (h n),
        ← Function.iterate_succ_apply' (walk l Γ.left)]
      exact not_le.2 (h (n + 1))
  have hneg : ∀ (σ : Equiv.Perm (E × Bool)) (d : E × Bool) (t : ℕ),
      runningSum σ (fun d => -l.coord d.1) d t = -runningSum σ (fun d => l.coord d.1) d t := by
    intro σ d t
    simp [runningSum]
  have hright : ∀ (d : E × Bool) (j : ℤ), 0 ≤ j →
      ((∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] (d, j))) ↔
        ∀ t, -1 - j + runningSum Γ.right (fun d => -l.coord d.1) d t < 0) := by
    intro d j hj
    have e : (∀ t, -1 - j + runningSum Γ.right (fun d => -l.coord d.1) d t < 0) ↔
        ∀ t, 0 ≤ ((walk l Γ.right)^[t] (d, j)).2 := by
      simp only [hwalk, hneg]
      exact forall_congr' fun t => by omega
    rw [e]
    constructor
    · intro h t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        rcases t with - | t
        · exact hj
        · have h1 := h t
          rw [next_iterate_right l (t + 1) (fun u hu => ih u hu) (t + 1) le_rfl,
            Function.iterate_succ_apply', isSwitch_walk_right l (ih t (Nat.lt_succ_self t)),
            ← Function.iterate_succ_apply' (walk l Γ.right)] at h1
          exact not_lt.1 h1
    · intro h n
      rw [next_iterate_right l (n + 1) (fun u _ => h u) (n + 1) le_rfl,
        Function.iterate_succ_apply', isSwitch_walk_right l (h n),
        ← Function.iterate_succ_apply' (walk l Γ.right)]
      exact not_lt.2 (h (n + 1))
  let F : Finset (E × Bool) := Finset.univ.filter fun d => Γ.hole d = p
  let F' : Finset (E × Bool) := Finset.univ.filter fun d => Γ.hole (otherEnd d) = p
  have hL := card_escape Γ.left (fun d => l.coord d.1) F (fun d => by simp [F, hole_left])
    (fun d hd d' hd' => (hole_eq_iff Γ d d').1 (by
      simp only [F, Finset.mem_filter] at hd hd'
      rw [hd.2, hd'.2]))
    (T.filter fun t => t.2 < 0) (fun x => by
      obtain ⟨d, j⟩ := x
      simp only [T, F, Finset.mem_filter, Finset.mem_univ, true_and, mem_switches]
      constructor
      · rintro ⟨⟨hsw, hend, hp⟩, hj⟩
        dsimp only [XTropicalPoint.IsSwitch] at hsw
        rw [pivot, if_pos hj] at hp
        exact ⟨hp, by omega, hj, (hleft d j hj).1 hend⟩
      · rintro ⟨hp, hc, hj, hend⟩
        exact ⟨⟨Or.inr ⟨hc, hj⟩, (hleft d j hj).2 hend, by rw [pivot, if_pos hj]; exact hp⟩, hj⟩)
  have hR := card_escape Γ.right (fun d => -l.coord d.1) F'
    (fun d => by simp [F', hole_otherEnd_right])
    (fun d hd d' hd' => by
      simp only [F', Finset.mem_filter] at hd hd'
      have h1 := (hole_eq_iff Γ (otherEnd d) (otherEnd d')).1 (by rw [hd.2, hd'.2])
      have h2 := h1.inv.conj (g := otherEnd)
      rw [otherEnd_otherEnd, otherEnd_otherEnd, show otherEnd⁻¹ = (otherEnd : Equiv.Perm (E × Bool))
        from Equiv.ext fun d => otherEnd.injective (by simp [otherEnd_otherEnd]),
        ← right_eq_inv_left_conj] at h2
      exact h2)
    ((T.filter fun t => ¬ t.2 < 0).image fun t => (t.1, -1 - t.2)) (fun x => by
      obtain ⟨d, j⟩ := x
      simp only [T, F', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_switches, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨d', j'⟩, ⟨⟨hsw, hend, hp⟩, hj'⟩, rfl, rfl⟩
        simp only [XTropicalPoint.IsSwitch] at hsw
        dsimp only at hsw hj' ⊢
        rw [pivot, if_neg hj'] at hp
        exact ⟨hp, by omega, by omega, (hright d' j' (by omega)).1 hend⟩
      · rintro ⟨hp, hc, hj, hend⟩
        refine ⟨(d, -1 - j), ⟨⟨Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩,
          (hright d (-1 - j) (by omega)).2 ?_, ?_⟩, by omega⟩,
          rfl, by omega⟩
        · simpa using hend
        · rw [pivot, if_neg (by omega)]
          exact hp)
  rw [Finset.card_image_of_injective _ (fun u v h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (by omega))] at hR
  have hsumL : ∑ d ∈ F, l.coord d.1 = l.holeSum p := by
    rw [Finset.sum_filter]
    rfl
  have hsumR : ∑ d ∈ F', -l.coord d.1 = -l.holeSum p := by
    rw [← hsumL, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_equiv otherEnd (fun d => by simp [F, F']) (fun d _ => rfl)
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun t => t.2 < 0)
  rw [hsumL] at hL
  rw [hsumR, neg_neg] at hR
  omega

include hg ha'

/-- **The function of the curves in rescaled decorations.** It is multiplied, for each hole, by
the factor of the hole to the power of the number of ends at the hole. -/
theorem curveValue_scaled (ha : ∀ e, a e ≠ 0) :
    l.curveValue a' = l.curveValue a * ∏ p, g p ^ (l.holeSum p).natAbs := by
  classical
  have ha'0 : ∀ e, a' e ≠ 0 := fun e => by
    rw [ha' (e, false)]
    exact mul_ne_zero (mul_ne_zero (ha e) (hg _)) (hg _)
  obtain ⟨w, hw, hwinj, hwimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun s => s(s, l.rev (l.lastSwitch s))) (l.initial : Set ((E × Bool) × ℤ))
    (l.initial.image fun s => s(s, l.rev (l.lastSwitch s))) (by
      rw [Finset.coe_image]
      exact Set.surjOn_image _ _)
  have hw' : w ⊆ l.initial := fun s hs => hw hs
  have c := fun (dec : DecidableEq _) (b : E → K) =>
    prod_image_pair dec (s := l.initial) (u := w) (fun s => s(s, l.rev (l.lastSwitch s)))
      (fun s => (l.transport b s (l.lastTime s) * aCross b (l.lastSwitch s).1.1) 0 1)
      (fun _ _ _ hy hxy => arc_eq_of_name_eq l b hy hxy) hw' hwinj hwimg
  have hclosed : ∀ dec : DecidableEq (Sym2 (Cycle (E × Bool)) × K),
      @Finset.image _ _ dec (fun s => (routeClass (l.route s),
        Matrix.trace (l.transport a' s (Function.minimalPeriod l.next s) ^ l.mult s))) l.closed =
      @Finset.image _ _ dec (fun s => (routeClass (l.route s),
        Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ l.mult s))) l.closed :=
    fun dec => Finset.image_congr fun s hs => by
      rw [trace_transport_scaled l a g hg a' ha' (Finset.mem_coe.1 hs)]
  let τ : (E × Bool) × ℤ → (E × Bool) × ℤ := fun s => l.rev (l.lastSwitch s)
  have hτ : ∀ s ∈ l.initial, τ s ∈ l.initial ∧ τ (τ s) = s := fun s hs =>
    ⟨(rev_lastSwitch_mem_initial l hs).1, (rev_lastSwitch_mem_initial l hs).2.2⟩
  have hname : ∀ s ∈ l.initial, s(τ s, τ (τ s)) = s(s, τ s) := fun s hs => by
    rw [(hτ s hs).2, Sym2.eq_swap]
  have hdisj : Disjoint w (w.image τ) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu'
    exact rev_lastSwitch_ne l (hwinj (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv)
      (hname v (hw' hv)))
  have hunion : w ∪ w.image τ = l.initial := by
    refine Finset.Subset.antisymm (Finset.union_subset hw' ?_) fun s hs => ?_
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      exact (hτ v (hw' hv)).1
    · have h1 : s(s, τ s) ∈ w.image fun s => s(s, l.rev (l.lastSwitch s)) := by
        rw [hwimg]
        exact Finset.mem_image_of_mem _ hs
      obtain ⟨v, hv, hvs⟩ := Finset.mem_image.1 h1
      rcases Sym2.eq_iff.1 hvs with ⟨rfl, -⟩ | ⟨-, h2⟩
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, hv, h2⟩)
  have hG : ∏ s ∈ w, (g (pivot (l.rev s)) * g (pivot (l.rev (τ s)))) =
      ∏ p, g p ^ (l.holeSum p).natAbs := by
    rw [Finset.prod_mul_distrib, ← Finset.prod_image (f := fun s => g (pivot (l.rev s)))
        (g := τ) (fun x hx y hy hxy => ?_),
      ← Finset.prod_union hdisj, hunion, ← Finset.prod_fiberwise _ fun s => pivot (l.rev s)]
    · refine Finset.prod_congr rfl fun p _ => ?_
      rw [← endsAt_eq_natAbs_holeSum, endsAt]
      exact Finset.prod_eq_pow_card fun s hs => by rw [(Finset.mem_filter.1 hs).2]
    · rw [← (hτ x (hw' hx)).2, hxy, (hτ y (hw' hy)).2]
  unfold XTropicalPoint.curveValue
  rw [c, c, hclosed, mul_assoc, ← hG, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun s hs => arc_scaled l a g hg a' ha' (hw' hs)

omit hg ha'

/-- **The reversed orientations.** The value of the canonical function is the function of the
curves times, for each hole with a negative sum of coordinates, the horocycle length of the hole
to the power of the number of ends there, which is the opposite of that sum. -/
theorem value_eq_curveValue_mul (ha : ∀ e, a e ≠ 0)
    (hh : ∀ p, horocycleLength Γ a p ≠ 0) :
    l.value a = l.curveValue a * ∏ p, horocycleLength Γ a p ^ (-l.holeSum p).toNat := by
  obtain ⟨g, hg⟩ : ∃ g : Γ.Hole → K,
      ∀ p, g p = if p ∈ l.reversedHoles then horocycleLength Γ a p else 1 := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ p, g p ≠ 0 := fun p => by
    rw [hg]
    split_ifs
    · exact hh p
    · exact one_ne_zero
  unfold XTropicalPoint.value
  rw [curveValue_scaled l a g hg0 _ (fun d => by rw [twist_fst, hg, hg]) ha]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [hg]
  simp only [XTropicalPoint.reversedHoles, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · congr 1
    omega
  · rw [one_pow, show (-l.holeSum p).toNat = 0 by omega, pow_zero]

/-- With the orientation of the surface at every hole the value is the function of the curves. -/
theorem value_eq_curveValue (h : ∀ p, 0 ≤ l.holeSum p) : l.value a = l.curveValue a := by
  have h1 : l.reversedHoles = ∅ :=
    Finset.filter_false_of_mem fun p _ => not_lt.2 (h p)
  rw [XTropicalPoint.value, h1, twist_empty]

/-- The canonical function is the function of the curves times the powers of the horocycle
lengths of the holes with the orientation opposite to that of the surface. -/
theorem canonicalX_eq_curveValue_mul :
    canonicalX Γ l = l.curveValue coord * ∏ p, horocycleLength Γ coord p ^ (-l.holeSum p).toNat :=
  value_eq_curveValue_mul l coord coord_ne_zero (horocycleLength_coord_ne_zero Γ)

end Equivariance

section Signs

open XTropicalPoint

variable {E K : Type*} [DecidableEq E] [Field K] {Γ : TrivalentRibbonGraph E}
  (l : XTropicalPoint Γ) (a : E → K)

/-- The crossing matrix of the twisted local system, with its sign. -/
def signedCross (e : E) : Matrix (Fin 2) (Fin 2) K :=
  !![0, -a e; (a e)⁻¹, 0]

/-- The transport of the twisted local system along a piece and the corner after it, with the
signs: the corner is run forwards before a left turn and backwards before a right turn. -/
def signedStep (v : (E × Bool) × ℤ) : Matrix (Fin 2) (Fin 2) K :=
  (if l.IsSwitch v then signedCross a v.1.1 else 1) *
    aCorner (if v.2 < 0 then cornerTerm Γ a v else -cornerTerm Γ a v)

/-- The transport of the twisted local system along `n` pieces. -/
def signedTransport (s : (E × Bool) × ℤ) (n : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  ((List.range n).map fun i => signedStep l a (l.next^[i] s)).prod

omit [DecidableEq E] in
/-- **The signs are those of a twisted local system**: around a hexagon, that is, a triangle with
the crossings of its three sides, the monodromy is `1`, and going across an edge twice gives
`-1`. -/
theorem signedCross_relations {i j k : E} (hi : a i ≠ 0) (hj : a j ≠ 0) (hk : a k ≠ 0) :
    signedCross a j * aCorner (a i / (a j * a k)) * (signedCross a k * aCorner (a j / (a k * a i)))
      * (signedCross a i * aCorner (a k / (a i * a j))) = 1 ∧
      signedCross a i * signedCross a i = -1 := by
  constructor <;> ext p q <;> fin_cases p <;> fin_cases q <;>
    simp [signedCross, aCorner, Matrix.mul_apply, Fin.sum_univ_two, hi] <;> field_simp <;> ring

/-- The change of sign of the frame before a piece. -/
def signFrame (v : (E × Bool) × ℤ) : Matrix (Fin 2) (Fin 2) K :=
  if v.2 < 0 ↔ l.IsSwitch v then !![1, 0; 0, -1] else 1

/-- A signed piece is, up to sign and up to the signs of the frames, an unsigned one. -/
theorem signedStep_eq (v : (E × Bool) × ℤ) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ signedStep l a v =
      ε • (signFrame l v * l.stepMatrix a v * signFrame l (l.next v)) := by
  have hn := isSwitch_next_iff l v
  by_cases hj : v.2 < 0
  · have h1 : signFrame (K := K) l (l.next v) = 1 :=
      if_neg fun h => by simp [hn, hj] at h; omega
    by_cases hs : l.IsSwitch v
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [h1, signFrame, if_pos (iff_of_true hj hs), signedStep, stepMatrix, if_pos hs, if_pos hs,
        if_pos hj, mul_one]
      ext p q
      fin_cases p <;> fin_cases q <;>
        simp [signedCross, aCross, aCorner, Matrix.mul_apply, Fin.sum_univ_two]
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [h1, signFrame, if_neg (fun h => hs (h.1 hj)), signedStep, stepMatrix, if_neg hs,
        if_neg hs,
        if_pos hj, mul_one, one_mul, one_mul, one_smul]
  · have h1 : signFrame (K := K) l (l.next v) = !![1, 0; 0, -1] := if_pos (by simp [hn, hj])
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [h1, one_smul, signFrame, signedStep, stepMatrix, if_neg hj]
    by_cases hs : l.IsSwitch v
    · rw [if_pos hs, if_pos hs, if_neg fun h => hj (h.2 hs)]
      ext p q
      fin_cases p <;> fin_cases q <;>
        simp [signedCross, aCross, aCorner, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [if_neg hs, if_neg hs, if_pos (iff_of_false hj hs)]
      ext p q
      fin_cases p <;> fin_cases q <;> simp [aCorner, Matrix.mul_apply, Fin.sum_univ_two]

/-- The signed transport is, up to sign and up to the signs of the frames at its two ends, the
unsigned one. -/
theorem signedTransport_eq (s : (E × Bool) × ℤ) (n : ℕ) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ signedTransport l a s n =
      ε • (signFrame l s * l.transport a s n * signFrame l (l.next^[n] s)) := by
  have hsq : ∀ v, signFrame (K := K) l v * signFrame l v = 1 := by
    intro v
    unfold signFrame
    split_ifs
    · ext p q
      fin_cases p <;> fin_cases q <;> simp
    · exact mul_one _
  induction n with
  | zero =>
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [transport_zero, mul_one, Function.iterate_zero, id_eq, hsq, one_smul]
    rfl
  | succ n ih =>
    obtain ⟨ε, hε, ih⟩ := ih
    obtain ⟨δ, hδ, hstep⟩ := signedStep_eq l a (l.next^[n] s)
    refine ⟨ε * δ, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
    have h1 : signedTransport l a s (n + 1) =
        signedTransport l a s n * signedStep l a (l.next^[n] s) := by
      unfold signedTransport
      rw [List.range_succ, List.map_append, List.prod_append]
      simp
    rw [h1, ih, hstep, transport_succ, smul_mul_smul_comm, Function.iterate_succ_apply']
    simp only [mul_assoc]
    rw [← mul_assoc (signFrame l (l.next^[n] s)) (signFrame l (l.next^[n] s)), hsq, one_mul]

variable [Fintype E]

/-- **The function of a closed curve is, up to sign, the trace of the monodromy of the twisted
local system along it**, also for the powers of the monodromy. -/
theorem trace_signedTransport {s : (E × Bool) × ℤ} (hs : s ∈ l.closed) (n : ℕ) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
      Matrix.trace (signedTransport l a s (Function.minimalPeriod l.next s) ^ n) =
        ε * Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ n) := by
  obtain ⟨P, h, -, hm, -⟩ := exists_period_of_mem_closed l hs
  obtain ⟨ε, hε, h1⟩ := signedTransport_eq l a s (P + 1)
  refine ⟨ε ^ n, ?_, ?_⟩
  · rcases hε with rfl | rfl
    · exact Or.inl (one_pow n)
    · exact neg_one_pow_eq_or K n
  have hsq : signFrame (K := K) l s * signFrame l s = 1 := by
    unfold signFrame
    split_ifs
    · ext p q
      fin_cases p <;> fin_cases q <;> simp
    · exact mul_one _
  let u : (Matrix (Fin 2) (Fin 2) K)ˣ := ⟨signFrame l s, signFrame l s, hsq, hsq⟩
  have h2 : signFrame l s * l.transport a s (P + 1) * signFrame l s =
      (u : Matrix (Fin 2) (Fin 2) K) * l.transport a s (P + 1) *
        ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := rfl
  rw [hm, h1, h, h2, smul_pow, Units.conj_pow, Matrix.trace_smul, Matrix.trace_units_conj,
    smul_eq_mul]

/-- **The function of a curve between two holes is, up to sign, the pairing of the decorations
at its ends**, computed by the transport of the twisted local system. -/
theorem arc_signedTransport {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
      (signedTransport l a s (l.lastTime s) * signedCross a (l.lastSwitch s).1.1) 0 1 =
        ε * (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1 := by
  obtain ⟨ε, hε, h1⟩ := signedTransport_eq l a s (l.lastTime s)
  have hz := (lastTime_spec l hs).1
  unfold XTropicalPoint.lastSwitch at hz ⊢
  have hj : ∀ M : Matrix (Fin 2) (Fin 2) K, (signFrame (K := K) l s * M) 0 1 = M 0 1 := by
    intro M
    unfold signFrame
    split_ifs <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hneg : (l.next^[l.lastTime s] s).2 < 0
  · refine ⟨-ε, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> simp
    rw [h1, show signFrame (K := K) l (l.next^[l.lastTime s] s) = !![1, 0; 0, -1] from
      if_pos (iff_of_true hneg hz), smul_mul_assoc,
      Matrix.smul_apply, mul_assoc, mul_assoc, hj]
    simp [signedCross, aCross, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-ε, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> simp
    rw [h1, show signFrame (K := K) l (l.next^[l.lastTime s] s) = 1 from
      if_neg (fun h => hneg (h.2 hz)), mul_one, smul_mul_assoc,
      Matrix.smul_apply, mul_assoc, hj]
    simp [signedCross, aCross, Matrix.mul_apply, Fin.sum_univ_two]

end Signs

section Handedness

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- A piece of a leaf is reached by a left turn exactly when its position lies below the
coordinate of its edge. -/
theorem lt_coord_iff_left (v : (E × Bool) × ℤ) :
    (l.next v).2 < l.coord (l.next v).1.1 ↔ (l.next v).1 = Γ.left v.1 := by
  rw [← lt_zero_iff_left]
  by_cases h : v.2 < 0
  · rw [next_of_neg l h]
    simp only [walk]
    omega
  · rw [next_of_nonneg l (not_lt.1 h)]
    simp only [walk]
    omega

variable [Fintype E]

open Classical in
/-- **The sign of the coordinates.** The coordinate of a tropical point on the edge of `d` is the
number of pieces of its curves that run along `d` after a left turn and before a right turn, minus
the number of those that run along `d` after a right turn and before a left turn (p.173 of the
source). A left turn goes from an edge to the one that precedes it in the cyclic order `Γ.rot`
(p.46), as `Γ.rot (Γ.left v) = otherEnd v` says. -/
theorem coord_eq_card_sub_card (d : E × Bool) : l.coord d.1 =
    ({s ∈ l.switches | ∃ v, l.next v = s ∧
      s.1 = d ∧ d = Γ.left v.1 ∧ (l.next s).1 = Γ.right d} : Finset _).card -
    ({s ∈ l.switches | ∃ v, l.next v = s ∧
      s.1 = d ∧ d = Γ.right v.1 ∧ (l.next s).1 = Γ.left d} : Finset _).card := by
  have hv : ∀ s, ∃ v, l.next v = s := fun s => ⟨l.rev (l.next (l.rev s)), by
    rw [next_rev_next, rev_rev]⟩
  have hr : ∀ v : (E × Bool) × ℤ, (l.next v).1 = Γ.right v.1 ↔ ¬ (l.next v).1 = Γ.left v.1 := by
    intro v
    rw [← lt_zero_iff_left]
    refine ⟨fun h h' => left_ne_right Γ v.1 (((lt_zero_iff_left l v).1 h').symm.trans h),
      fun h => ?_⟩
    rw [next_of_nonneg l (not_lt.1 h)]
    rfl
  have h1 : ({s ∈ l.switches | ∃ v, l.next v = s ∧
      s.1 = d ∧ d = Γ.left v.1 ∧ (l.next s).1 = Γ.right d} : Finset _) =
      (Finset.Ico 0 (l.coord d.1)).image (Prod.mk d) := by
    ext s
    simp only [Finset.mem_filter, mem_switches, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨-, v, rfl, rfl, h3, h4⟩
      rw [← lt_coord_iff_left] at h3
      rw [hr, ← lt_zero_iff_left] at h4
      exact ⟨(l.next v).2, ⟨not_lt.1 h4, h3⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨v, h⟩ := hv (d, j)
      refine ⟨Or.inl hj, v, h, rfl, ?_, ?_⟩
      · have := (lt_coord_iff_left l v).1 (by rw [h]; exact hj.2)
        rwa [h] at this
      · exact (hr (d, j)).2 fun h' => absurd ((lt_zero_iff_left l (d, j)).2 h') (not_lt.2 hj.1)
  have h2 : ({s ∈ l.switches | ∃ v, l.next v = s ∧
      s.1 = d ∧ d = Γ.right v.1 ∧ (l.next s).1 = Γ.left d} : Finset _) =
      (Finset.Ico (l.coord d.1) 0).image (Prod.mk d) := by
    ext s
    simp only [Finset.mem_filter, mem_switches, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨-, v, rfl, rfl, h3, h4⟩
      rw [hr, ← lt_coord_iff_left] at h3
      rw [← lt_zero_iff_left] at h4
      exact ⟨(l.next v).2, ⟨not_lt.1 h3, h4⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨v, h⟩ := hv (d, j)
      refine ⟨Or.inr hj, v, h, rfl, ?_, (lt_zero_iff_left l (d, j)).1 hj.2⟩
      have := (hr v).2 fun h' => absurd ((lt_coord_iff_left l v).2 h') (by
        rw [h]
        exact not_lt.2 hj.1)
      rwa [h] at this
  rw [h1, h2, Finset.card_image_of_injective _ (Prod.mk_right_injective d),
    Finset.card_image_of_injective _ (Prod.mk_right_injective d), Int.card_Ico, Int.card_Ico]
  omega

end Handedness

section Monomials

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- When no coordinate is negative, a leaf that leaves a piece in a non-negative position keeps
turning right and has no diagonal piece afterwards. -/
theorem not_isSwitch_iterate_of_nonneg (h : ∀ e, 0 ≤ l.coord e) {s : (E × Bool) × ℤ}
    (hs : 0 ≤ s.2) (n : ℕ) : ¬ l.IsSwitch (l.next^[n + 1] s) := by
  have key : ∀ n, l.coord (l.next^[n + 1] s).1.1 ≤ (l.next^[n + 1] s).2 := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, Function.iterate_one, next_of_nonneg l hs]
      simp only [walk]
      omega
    | succ n ih =>
      have h0 : 0 ≤ (l.next^[n + 1] s).2 := le_trans (h _) ih
      rw [Function.iterate_succ_apply', next_of_nonneg l h0]
      simp only [walk]
      omega
  have h1 := key n
  have h2 := h (l.next^[n + 1] s).1.1
  unfold XTropicalPoint.IsSwitch
  omega

/-- When no coordinate is positive, a leaf that leaves a piece in a negative position keeps
turning left and has no diagonal piece afterwards. -/
theorem not_isSwitch_iterate_of_nonpos (h : ∀ e, l.coord e ≤ 0) {s : (E × Bool) × ℤ}
    (hs : s.2 < 0) (n : ℕ) : ¬ l.IsSwitch (l.next^[n + 1] s) := by
  have key : ∀ n, (l.next^[n + 1] s).2 < l.coord (l.next^[n + 1] s).1.1 := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, Function.iterate_one, next_of_neg l hs]
      simp only [walk]
      omega
    | succ n ih =>
      have h0 : (l.next^[n + 1] s).2 < 0 := lt_of_lt_of_le ih (h _)
      rw [Function.iterate_succ_apply', next_of_neg l h0]
      simp only [walk]
      omega
  have h1 := key n
  have h2 := h (l.next^[n + 1] s).1.1
  unfold XTropicalPoint.IsSwitch
  omega

variable [Fintype E]

/-- The diagonal pieces along the edge `e` that run in the direction of `e`: one for each
position between `0` and the coordinate of `e`. -/
theorem filter_switches_eq (e : E) :
    (l.switches.filter fun s => s.1.2 = false ∧ s.1.1 = e) =
      (Finset.Ico (min 0 (l.coord e)) (max 0 (l.coord e))).image fun j => ((e, false), j) := by
  ext s
  obtain ⟨⟨e', b⟩, j⟩ := s
  simp only [Finset.mem_filter, mem_switches, XTropicalPoint.IsSwitch, Finset.mem_image,
    Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨hsw, rfl, rfl⟩
    exact ⟨j, by omega, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨j', hj', ⟨rfl, rfl⟩, rfl⟩
    exact ⟨by omega, rfl, rfl⟩

omit [Fintype E] in
/-- When the coordinates are all non-negative or all non-positive, no leaf has two diagonal
pieces. -/
theorem not_isSwitch_iterate_of_sign (h : (∀ e, 0 ≤ l.coord e) ∨ ∀ e, l.coord e ≤ 0)
    {s : (E × Bool) × ℤ} (hs : l.IsSwitch s) (n : ℕ) : ¬ l.IsSwitch (l.next^[n + 1] s) := by
  unfold XTropicalPoint.IsSwitch at hs
  rcases h with h | h
  · exact not_isSwitch_iterate_of_nonneg l h (by have := h s.1.1; omega) n
  · exact not_isSwitch_iterate_of_nonpos l h (by have := h s.1.1; omega) n

/-- **A lamination whose leaves have one diagonal piece each.** When no leaf has two diagonal
pieces, the lamination consists of the edges of the dual triangulation, the edge across `e`
with the weight `|l.coord e|`, and the function of its curves is the monomial in the coordinates
of the `A`-space with these exponents. -/
theorem curveValue_of_forall_not_isSwitch {K : Type*} [Field K]
    (h : ∀ s, l.IsSwitch s → ∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] s)) (a : E → K) :
    l.curveValue a = ∏ e, a e ^ (l.coord e).natAbs := by
  classical
  have hclosed : l.closed = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨P, hP, -⟩ := exists_period_of_mem_closed l hs
    have hsw := ((mem_closed_iff l s).1 hs).1
    have h1 := h s hsw P
    rw [hP] at h1
    exact h1 hsw
  have hinitial : l.initial = l.switches := by
    ext s
    rw [mem_initial_iff, mem_switches]
    exact ⟨fun hs => hs.1, fun hs => ⟨hs, h _ ((isSwitch_rev l s).2 hs)⟩⟩
  have himage : ∀ dec : DecidableEq (Sym2 ((E × Bool) × ℤ) × K),
      @Finset.image _ _ dec (fun s => (s(s, l.rev (l.lastSwitch s)),
        (l.transport a s (l.lastTime s) * XTropicalPoint.aCross a (l.lastSwitch s).1.1) 0 1))
          l.switches =
      @Finset.image _ _ dec (fun s => (s(s, l.rev s), a s.1.1)) l.switches := fun dec => by
    refine Finset.image_congr fun s hs => ?_
    have hsw := (mem_switches l s).1 (Finset.mem_coe.1 hs)
    obtain ⟨e1, e2⟩ := lastTime_eq l (s := s) (T := 0) hsw fun n _ => h s hsw n
    simp [e1, e2, transport_zero, XTropicalPoint.aCross]
  have hrev1 : ∀ s : (E × Bool) × ℤ, (l.rev s).1.1 = s.1.1 := fun s => rfl
  have hrev2 : ∀ s : (E × Bool) × ℤ, (l.rev s).1.2 = !s.1.2 := fun s => rfl
  have hprod := prod_image_pair (M := K) inferInstance (s := l.switches)
    (u := l.switches.filter fun s => s.1.2 = false) (fun s => s(s, l.rev s)) (fun s => a s.1.1)
    (fun s _ t _ hst => by
      rcases Sym2.eq_iff.1 hst with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rfl
      · rw [hrev1])
    (Finset.filter_subset _ _)
    (fun s hs t ht hst => by
      rcases Sym2.eq_iff.1 hst with ⟨hst', -⟩ | ⟨hst', -⟩
      · exact hst'
      · have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
        rw [hst', hrev2, h2] at h1
        exact absurd h1 (by decide))
    (by
      refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.filter_subset _ _)) ?_
      intro c hc
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc
      by_cases hb : s.1.2 = false
      · exact Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨hs, hb⟩, rfl⟩
      · refine Finset.mem_image.2 ⟨l.rev s, Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
        · exact (mem_switches l _).2 ((isSwitch_rev l s).2 ((mem_switches l s).1 hs))
        · rw [hrev2]
          simpa using hb
        · rw [rev_rev]
          exact Sym2.eq_swap)
  unfold XTropicalPoint.curveValue
  rw [hclosed, Finset.image_empty, Finset.prod_empty, one_mul, hinitial, himage]
  have hprod' : ∀ dec : DecidableEq (Sym2 ((E × Bool) × ℤ) × K),
      ∏ p ∈ @Finset.image _ _ dec (fun s => (s(s, l.rev s), a s.1.1)) l.switches, p.2 =
        ∏ s ∈ l.switches.filter (fun s => s.1.2 = false), a s.1.1 := fun dec => by
    convert hprod
  rw [hprod', ← Finset.prod_fiberwise _ (fun s => s.1.1)]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Finset.filter_filter, filter_switches_eq,
    Finset.prod_image fun i _ j _ hij => (Prod.mk.inj hij).2]
  simp only [Finset.prod_const, Int.card_Ico]
  congr 1
  omega

/-- **The laminations with non-negative coordinates give the monomials of the chart.** When no
coordinate of the tropical point is negative, the value of the canonical function is the product
of the powers of the coordinates of the `A`-space with the coordinates of the point as
exponents. -/
theorem value_of_nonneg {K : Type*} [Field K] (h : ∀ e, 0 ≤ l.coord e) (a : E → K) :
    l.value a = ∏ e, a e ^ l.coord e := by
  have hhole : ∀ p : Γ.Hole, 0 ≤ l.holeSum p := fun p => by
    unfold XTropicalPoint.holeSum
    exact Finset.sum_nonneg fun d _ => by
      split_ifs
      · exact h _
      · exact le_rfl
  rw [value_eq_curveValue l a hhole, curveValue_of_forall_not_isSwitch l
    (fun s hs => not_isSwitch_iterate_of_sign l (Or.inl h) hs) a]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← zpow_natCast, Int.natAbs_of_nonneg (h e)]

/-- When no coordinate of the tropical point is negative, its canonical function is the
monomial in the coordinates of the chart of the graph with the coordinates of the point as
exponents. -/
theorem canonicalX_of_nonneg (h : ∀ e, 0 ≤ l.coord e) :
    canonicalX Γ l = ∏ e, coord e ^ l.coord e :=
  value_of_nonneg l h coord

/-- The coordinate `A_e` of the chart of the graph is the canonical function of the tropical
point with the coordinate `1` on the edge `e` and `0` on the others. -/
theorem canonicalX_single (e : E) :
    canonicalX Γ (.ofCoord (Pi.single e 1) : XTropicalPoint Γ) = coord e := by
  rw [canonicalX_of_nonneg _ fun e' => by
    rw [coord_ofCoord]
    by_cases he : e' = e
    · rw [he, Pi.single_eq_same]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne he]]
  rw [Finset.prod_eq_single e]
  · rw [coord_ofCoord, Pi.single_eq_same, zpow_one]
  · intro e' _ he
    rw [coord_ofCoord, Pi.single_eq_of_ne he, zpow_zero]
  · intro he
    exact absurd (Finset.mem_univ e) he

/-- **Equivariance under the involutions of the holes.** When no coordinate of the tropical
point is positive, the value of the canonical function is the monomial, with the opposite
exponents, in the coordinates obtained from `a` by rescaling the decorations at all the holes
by their horocycle lengths. -/
theorem value_of_nonpos {K : Type*} [Field K] (h : ∀ e, l.coord e ≤ 0) (a : E → K) :
    l.value a = ∏ e, twist Γ Finset.univ a e ^ (-l.coord e) := by
  classical
  rw [XTropicalPoint.value, curveValue_of_forall_not_isSwitch l
    (fun s hs => not_isSwitch_iterate_of_sign l (Or.inr h) hs)]
  refine Finset.prod_congr rfl fun e _ => ?_
  rcases eq_or_lt_of_le (h e) with he | he
  · simp [he]
  · have hneg : ∀ b : Bool, Γ.hole (e, b) ∈ l.reversedHoles := by
      intro b
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      unfold XTropicalPoint.holeSum
      refine lt_of_lt_of_eq (Finset.sum_lt_sum
        (f := fun d => if Γ.hole d = Γ.hole (e, b) then l.coord d.1 else 0)
        (g := fun _ => (0 : ℤ)) (fun d _ => ?_)
        ⟨(e, b), Finset.mem_univ _, by rw [if_pos rfl]; exact he⟩) Finset.sum_const_zero
      split_ifs
      · exact h _
      · exact le_rfl
    rw [show -l.coord e = ((l.coord e).natAbs : ℤ) by omega, zpow_natCast]
    simp [twist, hneg]

/-- **Equivariance of the canonical map under the involutions of the holes.** When no
coordinate of the tropical point is positive, its canonical function is the monomial, with the
opposite exponents, in the coordinates of the chart of the atlas of the `A`-space in which the
decorations at all the holes are rescaled: the image, under the involutions of all the holes,
of the canonical function of the point with the opposite coordinates. -/
theorem canonicalX_of_nonpos (h : ∀ e, l.coord e ≤ 0) :
    canonicalX Γ l = ∏ e, extendedChart Γ (Finset.univ, []) e ^ (-l.coord e) := by
  rw [extendedChart_eq]
  exact value_of_nonpos l h coord

end Monomials

section Searches

variable {E : Type*} [DecidableEq E] [Fintype E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- The weight of the closed leaf through the piece `s`, counted by the searches. -/
def multSearch (s : (E × Bool) × ℤ) : ℕ :=
  (l.switches.filter fun t => (returnSearch l t).isSome ∧
    (returnSearch l t).getD [] = (returnSearch l s).getD []).card

/-- The closed path and the weight of a closed leaf are those that the searches find. -/
theorem closed_data {s : (E × Bool) × ℤ} (hs : s ∈ l.closed) :
    s ∈ l.switches.filter (fun t => (returnSearch l t).isSome) ∧
      l.route s = (returnSearch l s).getD [] ∧ l.mult s = multSearch l s := by
  have hsw := ((mem_closed_iff l s).1 hs).1
  exact ⟨closed_eq l ▸ hs, route_eq l hsw, mult_eq l hsw⟩

/-- The last diagonal piece `z` of a leaf, reached after `T` steps, as the searches find it. -/
theorem lastTime_eq_of_search {s z : (E × Bool) × ℤ} {T : ℕ}
    (h : l.next^[T] s = z ∧ l.IsSwitch z ∧ ∀ n < fuel l, ¬ l.IsSwitch (l.next^[n + 1] z)) :
    l.lastTime s = T ∧ l.lastSwitch s = z := by
  obtain ⟨h1, h2⟩ := lastTime_eq l (s := s) (T := T) (by rw [h.1]; exact h.2.1)
    (by rw [h.1]; exact h.2.2)
  exact ⟨h1, h2.trans h.1⟩

end Searches

section Torus

/-- The lamination on the once-punctured torus with the coordinates `(1, 0, 0)`. -/
def arcOne : XTropicalPoint torus := .ofCoord ![1, 0, 0]

set_option maxRecDepth 100000 in
/-- The lamination with the coordinates `(1, 0, 0)` is a single curve from the puncture to
itself: it has one diagonal piece, on the edge `0`, in its two directions, the leaf through it
has no other diagonal piece in either direction, and it is not closed. -/
theorem arcOne_switches : arcOne.switches = {((0, false), 0), ((0, true), 0)} ∧
    arcOne.closed = ∅ ∧ arcOne.initial = arcOne.switches := by
  rw [closed_eq, initial_eq]
  decide

/-- The hole of the torus has the orientation of the surface in the lamination `(1, 0, 0)`:
the sum of the coordinates around it is `2`, the number of ends of the curve. -/
theorem arcOne_holeSum (p : torus.Hole) : arcOne.holeSum p = 2 := by
  revert p
  decide

/-- The canonical function of the lamination `(1, 0, 0)` on the torus is the coordinate of the
edge `0`: the curve is the edge of the dual triangulation that crosses the edge `0` of the
graph, and its `λ`-length is the coordinate. -/
theorem arcOne_value {K : Type*} [Field K] (a : Fin 3 → K) : arcOne.value a = a 0 := by
  rw [value_of_nonneg arcOne (by decide)]
  simp [Fin.prod_univ_three, arcOne]

/-- At the point with the coordinates `(2, 3, 5)` the curve `(1, 0, 0)` on the torus has the
`λ`-length `2`: the upper right entry of the transport, with no factor for the hole, whose
orientation is that of the surface. -/
theorem arcOne_value_at : arcOne.value (![2, 3, 5] : Fin 3 → ℚ) = 2 := by
  rw [arcOne_value]
  rfl

/-- The canonical function of the lamination `(1, 0, 0)` on the torus in the coordinates of the
chart of the theta graph: the coordinate of the edge `0`, a cluster variable. -/
theorem canonicalX_arcOne : canonicalX torus arcOne = coord 0 :=
  arcOne_value coord

/-- The lamination on the once-punctured torus with the coordinates `(1, -1, 0)`. -/
def loopOne : XTropicalPoint torus := .ofCoord ![1, -1, 0]

set_option maxRecDepth 100000 in
/-- The lamination with the coordinates `(1, -1, 0)` is a single closed curve: it has four
diagonal pieces, all on one closed leaf, which runs along the edges `0` and `1`, and after the
diagonal piece on the edge `0` comes the one on the edge `1`. -/
theorem loopOne_route : loopOne.switches.card = 4 ∧ loopOne.closed = loopOne.switches ∧
    loopOne.initial = ∅ ∧ loopOne.route ((0, false), 0) = [(0, false), (1, true)] ∧
    loopOne.mult ((0, false), 0) = 1 ∧ loopOne.next ((0, false), 0) = ((1, true), -1) := by
  rw [closed_eq, initial_eq, route_eq loopOne (by decide), mult_eq loopOne (by decide)]
  decide

/-- The sum of the coordinates around the hole of the torus vanishes for a closed curve. -/
theorem loopOne_holeSum (p : torus.Hole) : loopOne.holeSum p = 0 := by
  revert p
  decide

/-- The canonical function of the closed curve with the coordinates `(1, -1, 0)` on the
once-punctured torus: the trace of its monodromy in the coordinates of the `A`-space. -/
theorem loopOne_value {K : Type*} [Field K] (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) :
    loopOne.value a = (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) / (a 0 * a 1) := by
  obtain ⟨hcard, hc, hi, -⟩ := loopOne_route
  have hs : loopOne.closed.Nonempty := by
    rw [hc]
    exact Finset.card_pos.1 (by rw [hcard]; decide)
  have hdata : ∀ s ∈ loopOne.closed,
      routeClass (loopOne.route s) = routeClass [((0 : Fin 3), false), (1, true)] ∧
      loopOne.mult s = 1 ∧ (loopOne.route s = [(0, false), (1, true)] ∨
        loopOne.route s = [(1, true), (0, false)] ∨ loopOne.route s = [(0, true), (1, false)] ∨
        loopOne.route s = [(1, false), (0, true)]) := by
    intro s hs
    obtain ⟨hs', hr, hm⟩ := closed_data loopOne hs
    rw [hr, hm]
    clear hr hm hs
    revert s
    decide
  have hL := fun s hs => (hdata s hs).2.2
  have key : ∀ s ∈ loopOne.closed,
      (routeClass (loopOne.route s),
        Matrix.trace (loopOne.transport a s (Function.minimalPeriod loopOne.next s) ^
          loopOne.mult s)) =
      (routeClass [((0 : Fin 3), false), (1, true)],
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) / (a 0 * a 1)) := by
    intro s hs
    have ha : ∀ d ∈ loopOne.route s, a d.1 ≠ 0 := by
      rcases hL s hs with h | h | h | h <;> simp [h, h0, h1]
    rw [trace_transport_eq loopOne a ha hs, (hdata s hs).1, (hdata s hs).2.1]
    congr 1
    have e1 : torus.left (0, false) = (2, true) := by decide
    have e2 : torus.right (0, false) = (1, true) := by decide
    have e3 : torus.left (1, true) = (0, false) := by decide
    have e4 : torus.right (1, true) = (2, false) := by decide
    have e5 : torus.left (0, true) = (2, false) := by decide
    have e6 : torus.right (0, true) = (1, false) := by decide
    have e7 : torus.left (1, false) = (0, true) := by decide
    have e8 : torus.right (1, false) = (2, true) := by decide
    rcases hL s hs with h | h | h | h <;> rw [h, loopMatrix_pair]
    · rw [if_neg (by decide), if_pos (by decide)]
      simp only [aLeftStep, aRightStep, e1, e2, e3, e4, pow_one,
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    · rw [if_pos (by decide), if_neg (by decide)]
      simp only [aLeftStep, aRightStep, e1, e2, e3, e4, pow_one,
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    · rw [if_neg (by decide), if_pos (by decide)]
      simp only [aLeftStep, aRightStep, e5, e6, e7, e8, pow_one,
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    · rw [if_pos (by decide), if_neg (by decide)]
      simp only [aLeftStep, aRightStep, e5, e6, e7, e8, pow_one,
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
  have h2 := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ hs key
  rw [value_eq_curveValue loopOne a (fun p => (loopOne_holeSum p).ge)]
  unfold XTropicalPoint.curveValue
  rw [h2, hi]
  simp

/-- The canonical function of the closed curve `(1, -1, 0)` on the torus in the coordinates of
the chart of the theta graph: a Laurent polynomial with positive coefficients. -/
theorem canonicalX_loopOne : canonicalX torus loopOne =
    (coord 0 ^ 2 + coord 1 ^ 2 + coord 2 ^ 2) / (coord 0 * coord 1) :=
  loopOne_value coord (coord_ne_zero 0) (coord_ne_zero 1)

/-- At the point with the coordinates `(1, 2, 3)` the monodromy along the closed curve
`(1, -1, 0)` on the torus has the trace `7`. -/
theorem loopOne_value_at : loopOne.value (![1, 2, 3] : Fin 3 → ℚ) = 7 := by
  rw [loopOne_value _ (by norm_num) (by norm_num)]
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The lamination on the once-punctured torus with the coordinates `(2, -2, 0)`: the closed
curve along the edges `0` and `1` with weight two. -/
def loopTwo : XTropicalPoint torus := .ofCoord ![2, -2, 0]

set_option maxRecDepth 100000 in
/-- The lamination with the coordinates `(2, -2, 0)` is the closed curve along the edges `0` and
`1` taken twice. -/
theorem loopTwo_route : loopTwo.switches.card = 8 ∧ loopTwo.closed = loopTwo.switches ∧
    loopTwo.initial = ∅ ∧ loopTwo.route ((0, false), 1) = [(0, false), (1, true)] ∧
    loopTwo.mult ((0, false), 1) = 2 := by
  rw [closed_eq, initial_eq, route_eq loopTwo (by decide), mult_eq loopTwo (by decide)]
  decide

/-- The canonical function of the closed curve `(1, -1, 0)` on the once-punctured torus with
weight two, at the point with coordinates `a` of any field: the square of the function of the
curve with weight one, minus two, since the monodromy has determinant one. -/
theorem loopTwo_value {K : Type*} [Field K] (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) :
    loopTwo.value a = loopOne.value a ^ 2 - 2 := by
  obtain ⟨hcard, hc, hi, -⟩ := loopTwo_route
  have hs : loopTwo.closed.Nonempty := by
    rw [hc]
    exact Finset.card_pos.1 (by rw [hcard]; decide)
  have hdata : ∀ s ∈ loopTwo.closed,
      routeClass (loopTwo.route s) = routeClass [((0 : Fin 3), false), (1, true)] ∧
      loopTwo.mult s = 2 ∧ (loopTwo.route s = [(0, false), (1, true)] ∨
        loopTwo.route s = [(1, true), (0, false)] ∨ loopTwo.route s = [(0, true), (1, false)] ∨
        loopTwo.route s = [(1, false), (0, true)]) := by
    intro s hs
    obtain ⟨hs', hr, hm⟩ := closed_data loopTwo hs
    rw [hr, hm]
    clear hr hm hs
    revert s
    decide
  have hL := fun s hs => (hdata s hs).2.2
  have key : ∀ s ∈ loopTwo.closed,
      (routeClass (loopTwo.route s),
        Matrix.trace (loopTwo.transport a s (Function.minimalPeriod loopTwo.next s) ^
          loopTwo.mult s)) =
      (routeClass [((0 : Fin 3), false), (1, true)],
        ((a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) / (a 0 * a 1)) ^ 2 - 2) := by
    intro s hs
    have ha : ∀ d ∈ loopTwo.route s, a d.1 ≠ 0 := by
      rcases hL s hs with h | h | h | h <;> simp [h, h0, h1]
    rw [trace_transport_eq loopTwo a ha hs, (hdata s hs).1, (hdata s hs).2.1]
    congr 1
    have e1 : torus.left (0, false) = (2, true) := by decide
    have e2 : torus.right (0, false) = (1, true) := by decide
    have e3 : torus.left (1, true) = (0, false) := by decide
    have e4 : torus.right (1, true) = (2, false) := by decide
    have e5 : torus.left (0, true) = (2, false) := by decide
    have e6 : torus.right (0, true) = (1, false) := by decide
    have e7 : torus.left (1, false) = (0, true) := by decide
    have e8 : torus.right (1, false) = (2, true) := by decide
    rcases hL s hs with h | h | h | h <;> rw [h, loopMatrix_pair]
    · rw [if_neg (by decide), if_pos (by decide)]
      simp only [aLeftStep, aRightStep, e1, e2, e3, e4, pow_two,
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    · rw [if_pos (by decide), if_neg (by decide)]
      simp only [aLeftStep, aRightStep, e1, e2, e3, e4, pow_two,
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    · rw [if_neg (by decide), if_pos (by decide)]
      simp only [aLeftStep, aRightStep, e5, e6, e7, e8, pow_two,
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    · rw [if_pos (by decide), if_neg (by decide)]
      simp only [aLeftStep, aRightStep, e5, e6, e7, e8, pow_two,
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
  have h2 := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ hs key
  rw [loopOne_value a h0 h1,
    value_eq_curveValue loopTwo a (fun p => (show loopTwo.holeSum p = 0 by revert p; decide).ge)]
  unfold XTropicalPoint.curveValue
  rw [h2, hi]
  simp

/-- A closed curve of weight two gives the trace of the square of the monodromy, and not the
square of the trace: at the point with the coordinates `(1, 2, 3)` the monodromy has trace `7`
and determinant `1`, and its square has trace `47`. -/
theorem loopTwo_value_at : loopTwo.value (![1, 2, 3] : Fin 3 → ℚ) = 47 := by
  rw [loopTwo_value _ (by norm_num) (by norm_num), loopOne_value_at]
  norm_num

/-- **A product of two canonical functions is a combination of canonical functions with
coefficients in `ℕ`**, on an example: on the once-punctured torus the square of the canonical
function of the closed curve `(1, -1, 0)` is the canonical function of the same curve with
weight two plus twice the canonical function of the empty lamination. -/
theorem canonicalX_loopOne_sq : canonicalX torus loopOne ^ 2 =
    canonicalX torus loopTwo + 2 * canonicalX torus (.ofCoord 0 : XTropicalPoint torus) := by
  rw [canonicalX_zero]
  unfold canonicalX
  rw [loopTwo_value coord (coord_ne_zero 0) (coord_ne_zero 1)]
  ring

/-- The two canonical maps correspond under the map `p` from the `A`-space to the `X`-space,
on the once-punctured torus: the point of the `A`-space with coordinates `a` is sent by `p` to
the point of the `X`-space with coordinates `(a 1 / a 2) ^ 2`, `(a 2 / a 0) ^ 2` and
`(a 0 / a 1) ^ 2`, and there the closed curve along the edges `0` and `1` with weight two, as an
`A`-lamination, has the value that the same curve has at `a` as an `X`-lamination: the trace of
the square of a monodromy of determinant one whose trace is the value of the curve with weight
one. -/
theorem weightTwo_value_p {K : Type*} [Field K] (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (h2 : a 2 ≠ 0) :
    CanonicalASanity.weightTwo.value ![(a 1 / a 2) ^ 2, (a 2 / a 0) ^ 2, (a 0 / a 1) ^ 2] =
      loopOne.value a ^ 2 - 2 := by
  rw [CanonicalASanity.weightTwo_value _ (by simp [h1, h2]) (by simp [h0, h2]),
    loopOne_value a h0 h1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The same correspondence at the point `(1, 2, 3)` of the `A`-space, which `p` sends to the
point `(4 / 9, 9, 1 / 4)` of the `X`-space: the closed curve with weight two has the value `47`
there, as an `A`-lamination and as an `X`-lamination. -/
theorem weightTwo_value_p_at :
    CanonicalASanity.weightTwo.value (![(2 / 3) ^ 2, (3 / 1) ^ 2, (1 / 2) ^ 2] : Fin 3 → ℚ) =
      loopTwo.value (![1, 2, 3] : Fin 3 → ℚ) := by
  rw [loopTwo_value_at, CanonicalASanity.weightTwo_value _ (by norm_num) (by norm_num)]
  norm_num

/-- The lamination on the once-punctured torus with the coordinate `1` on the edge `e` and `0`
on the two others. -/
def single (e : Fin 3) : XTropicalPoint torus := .ofCoord (Pi.single e 1)

set_option maxRecDepth 100000 in
/-- On the once-punctured torus the lamination with the coordinate `1` on one edge and `0` on
the two others is a single curve from the puncture to itself with one diagonal piece. -/
theorem single_switches (e : Fin 3) :
    (single e).switches = {((e, false), 0), ((e, true), 0)} ∧
    (single e).closed = ∅ ∧
    (single e).initial = {((e, false), 0), ((e, true), 0)} ∧
    ∀ p, (single e).holeSum p = 2 := by
  rw [closed_eq, initial_eq]
  revert e
  decide

/-- The canonical function of the lamination on the once-punctured torus with the coordinate
`1` on the edge `e` and `0` on the two others is the coordinate of the edge `e`: the three
curves are the edges of the dual triangulation. -/
theorem single_value {K : Type*} [Field K] (e : Fin 3) (a : Fin 3 → K) :
    (single e).value a = a e := by
  rw [value_of_nonneg (single e) (by revert e; decide)]
  fin_cases e <;> simp [Fin.prod_univ_three, single]

/-- The lamination on the once-punctured torus with the coordinates `(-1, 0, 2)`. -/
def flipArc : XTropicalPoint torus := .ofCoord ![-1, 0, 2]

set_option maxRecDepth 100000 in
/-- The lamination with the coordinates `(-1, 0, 2)` on the once-punctured torus is a single
curve from the puncture to itself with three diagonal pieces, on the edges `2`, `0` and `2`:
the leaf passes one corner between two consecutive diagonal pieces. -/
theorem flipArc_switches : flipArc.switches.card = 6 ∧ flipArc.closed = ∅ ∧
    flipArc.initial = {((2, true), 0), ((2, false), 0)} ∧
    flipArc.next ((2, true), 0) = ((0, false), -1) ∧
    flipArc.next ((0, false), -1) = ((2, true), 1) ∧
    flipArc.next ((2, false), 0) = ((0, true), -1) ∧
    flipArc.next ((0, true), -1) = ((2, false), 1) := by
  rw [closed_eq, initial_eq]
  decide

set_option maxRecDepth 100000 in
/-- The curve of the lamination `(-1, 0, 2)` ends, in either direction, two pieces after its
first diagonal piece. -/
theorem flipArc_lastSwitch :
    (flipArc.lastTime ((2, true), 0) = 2 ∧ flipArc.lastSwitch ((2, true), 0) = ((2, true), 1)) ∧
      flipArc.lastTime ((2, false), 0) = 2 ∧
        flipArc.lastSwitch ((2, false), 0) = ((2, false), 1) :=
  ⟨lastTime_eq_of_search flipArc (by decide), lastTime_eq_of_search flipArc (by decide)⟩

/-- The hole of the torus has the orientation of the surface in the lamination `(-1, 0, 2)`. -/
theorem flipArc_holeSum (p : torus.Hole) : flipArc.holeSum p = 2 := by
  revert p
  decide

/-- The `λ`-length of the curve of the lamination `(-1, 0, 2)` on the once-punctured torus,
read in either direction. -/
theorem flipArc_transport {K : Type*} [Field K] (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h2 : a 2 ≠ 0) :
    (flipArc.transport a ((2, true), 0) 2 * XTropicalPoint.aCross a 2) 0 1 =
        (a 1 ^ 2 + a 2 ^ 2) / a 0 ∧
      (flipArc.transport a ((2, false), 0) 2 * XTropicalPoint.aCross a 2) 0 1 =
        (a 1 ^ 2 + a 2 ^ 2) / a 0 := by
  obtain ⟨-, -, -, n1, -, n2, -⟩ := flipArc_switches
  have l0f : torus.left (0, false) = (2, true) := by decide
  have r0f : torus.right (0, false) = (1, true) := by decide
  have l0t : torus.left (0, true) = (2, false) := by decide
  have r0t : torus.right (0, true) = (1, false) := by decide
  have l2f : torus.left (2, false) = (1, true) := by decide
  have r2f : torus.right (2, false) = (0, true) := by decide
  have l2t : torus.left (2, true) = (1, false) := by decide
  have r2t : torus.right (2, true) = (0, false) := by decide
  have s1 : flipArc.IsSwitch ((2, true), 0) := by decide
  have s2 : flipArc.IsSwitch ((0, false), -1) := by decide
  have s3 : flipArc.IsSwitch ((2, false), 0) := by decide
  have s4 : flipArc.IsSwitch ((0, true), -1) := by decide
  constructor <;>
  · simp [XTropicalPoint.transport, List.range_succ, XTropicalPoint.stepMatrix, n1, n2, s1, s2,
      s3, s4, XTropicalPoint.cornerTerm, l0f, r0f, l0t, r0t, l2f, r2f, l2t, r2t,
      XTropicalPoint.aCross, XTropicalPoint.aCorner, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp

/-- The canonical function of the lamination `(-1, 0, 2)` on the once-punctured torus. Its curve
is the other diagonal of the quadrilateral of the dual triangulation of which the curve of
`(1, 0, 0)` is a diagonal, and its `λ`-length is the new coordinate after the flip of the edge
`0`. -/
theorem flipArc_value {K : Type*} [Field K] (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h2 : a 2 ≠ 0) :
    flipArc.value a = (a 1 ^ 2 + a 2 ^ 2) / a 0 := by
  obtain ⟨-, hc, hi, -⟩ := flipArc_switches
  obtain ⟨⟨t1, z1⟩, t2, z2⟩ := flipArc_lastSwitch
  obtain ⟨hm1, hm2⟩ := flipArc_transport a h0 h2
  have hne : flipArc.initial.Nonempty := by
    rw [hi]
    exact ⟨_, Finset.mem_insert_self _ _⟩
  have key : ∀ s ∈ flipArc.initial,
      (s(s, flipArc.rev (flipArc.lastSwitch s)),
        (flipArc.transport a s (flipArc.lastTime s) *
          XTropicalPoint.aCross a (flipArc.lastSwitch s).1.1) 0 1) =
      (s((((2 : Fin 3), true), (0 : ℤ)), ((2, false), 0)), (a 1 ^ 2 + a 2 ^ 2) / a 0) := by
    intro s hs
    rw [hi] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [t1, z1]
      exact Prod.mk.injEq .. ▸ ⟨by decide, hm1⟩
    · rw [t2, z2]
      exact Prod.mk.injEq .. ▸ ⟨by decide, hm2⟩
  have hv := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ hne key
  rw [value_eq_curveValue flipArc a (fun p => by rw [flipArc_holeSum]; decide)]
  unfold XTropicalPoint.curveValue
  rw [hv, hc]
  simp

/-- **The exchange relation.** On the once-punctured torus the product of the canonical
functions of the laminations `(1, 0, 0)` and `(-1, 0, 2)`, the two diagonals of a quadrilateral
of the dual triangulation, is the sum of the products of the `λ`-lengths of its opposite sides.
The sides are the curves of the laminations with the coordinate `1` on the edge `1` or on the
edge `2` and `0` on the others, and both pairs of opposite sides consist of two copies of one
curve. -/
theorem arcOne_mul_flipArc {K : Type*} [Field K] (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h2 : a 2 ≠ 0) :
    arcOne.value a * flipArc.value a = (single 1).value a ^ 2 + (single 2).value a ^ 2 := by
  rw [arcOne_value, flipArc_value a h0 h2, single_value, single_value]
  field_simp

/-- The value of the canonical function of the lamination `(-1, 0, 2)` on the once-punctured
torus at the point with the coordinates `(2, 3, 5)`. -/
theorem flipArc_value_at : flipArc.value (![2, 3, 5] : Fin 3 → ℚ) = 17 := by
  rw [flipArc_value _ (by norm_num)
    (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])]
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The lamination on the once-punctured torus with the coordinates `(2, 0, 0)`. -/
def arcTwo : XTropicalPoint torus := .ofCoord ![2, 0, 0]

set_option maxRecDepth 100000 in
/-- The lamination with the coordinates `(2, 0, 0)` on the once-punctured torus has two leaves,
each with one diagonal piece on the edge `0`: the curve of the lamination `(1, 0, 0)` with
weight two. -/
theorem arcTwo_switches : arcTwo.closed = ∅ ∧
    arcTwo.initial = {((0, true), 0), ((0, true), 1), ((0, false), 0), ((0, false), 1)} ∧
    ∀ p, arcTwo.holeSum p = 4 := by
  rw [closed_eq, initial_eq]
  decide

/-- A curve of weight two between holes gives the square of its `λ`-length: the canonical
function of the lamination `(2, 0, 0)` on the once-punctured torus is the square of that of the
lamination `(1, 0, 0)`, the coordinate of the edge `0`. -/
theorem arcTwo_value {K : Type*} [Field K] (a : Fin 3 → K) :
    arcTwo.value a = arcOne.value a ^ 2 := by
  rw [arcOne_value, value_of_nonneg arcTwo (by decide)]
  simp [Fin.prod_univ_three, arcTwo]

/-- The lamination on the once-punctured torus with the coordinates `(1, 1, 0)`. -/
def arcPair : XTropicalPoint torus := .ofCoord ![1, 1, 0]

set_option maxRecDepth 100000 in
/-- The lamination with the coordinates `(1, 1, 0)` on the once-punctured torus has two leaves,
one with its diagonal piece on the edge `0` and one with its diagonal piece on the edge `1`:
the union of the curves of the laminations `(1, 0, 0)` and `(0, 1, 0)`, which are not
isotopic. -/
theorem arcPair_switches : arcPair.closed = ∅ ∧
    arcPair.initial = {((0, true), 0), ((0, false), 0), ((1, true), 0), ((1, false), 0)} ∧
    ∀ p, arcPair.holeSum p = 4 := by
  rw [closed_eq, initial_eq]
  decide

/-- The canonical function of a union of two curves that are not isotopic is the product of
their functions: the canonical function of the lamination `(1, 1, 0)` on the once-punctured
torus is the product of the coordinates of the edges `0` and `1`. -/
theorem arcPair_value {K : Type*} [Field K] (a : Fin 3 → K) :
    arcPair.value a = (single 0).value a * (single 1).value a := by
  rw [single_value, single_value, value_of_nonneg arcPair (by decide)]
  simp [Fin.prod_univ_three, arcPair]

end Torus

section Pants

/-- The lamination on the sphere with three punctures with the coordinates `(1, -1, 0)`. -/
def arcTwist : XTropicalPoint pants := .ofCoord ![1, -1, 0]

set_option maxRecDepth 100000 in
/-- The lamination with the coordinates `(1, -1, 0)` on the sphere with three punctures is a
single curve between two punctures with two diagonal pieces, on the edges `0` and `1`, which
follow one another after one corner. -/
theorem arcTwist_switches : arcTwist.switches.card = 4 ∧ arcTwist.closed = ∅ ∧
    arcTwist.initial = {((0, true), 0), ((1, true), -1)} ∧
    arcTwist.next ((0, true), 0) = ((1, false), -1) ∧
    arcTwist.next ((1, true), -1) = ((0, false), 0) := by
  rw [closed_eq, initial_eq]
  decide

set_option maxRecDepth 100000 in
/-- The curve of the lamination `(1, -1, 0)` ends, in either direction, one piece after its first
diagonal piece. -/
theorem arcTwist_lastSwitch :
    (arcTwist.lastTime ((0, true), 0) = 1 ∧ arcTwist.lastSwitch ((0, true), 0) = ((1, false), -1)) ∧
      arcTwist.lastTime ((1, true), -1) = 1 ∧
        arcTwist.lastSwitch ((1, true), -1) = ((0, false), 0) :=
  ⟨lastTime_eq_of_search arcTwist (by decide), lastTime_eq_of_search arcTwist (by decide)⟩

/-- The three holes of the sphere with three punctures in the lamination `(1, -1, 0)`: the hole
between the edges `0` and `1` is not met, the hole between the edges `0` and `2` is met by the
curve once and has the orientation of the surface, and the hole between the edges `1` and `2`
is met by the curve once and has the opposite orientation. -/
theorem arcTwist_holeSum : arcTwist.holeSum (pants.hole (0, false)) = 0 ∧
    arcTwist.holeSum (pants.hole (0, true)) = 1 ∧
    arcTwist.holeSum (pants.hole (1, false)) = -1 := by
  decide

/-- The hole between the edges `1` and `2` is the one with the orientation opposite to that of
the surface in the lamination `(1, -1, 0)`. -/
theorem arcTwist_reversedHoles : arcTwist.reversedHoles = {pants.hole (1, false)} := by
  decide

/-- The horocycle length of the hole between the edges `1` and `2` of the sphere with three
punctures. -/
theorem pants_horocycleLength {K : Type*} [Field K] (a : Fin 3 → K) :
    horocycleLength pants a (pants.hole (1, false)) = a 0 / (a 1 * a 2) + a 0 / (a 2 * a 1) := by
  have h : ∀ d : Fin 3 × Bool, pants.hole d = pants.hole (1, false) ↔
      d = (1, false) ∨ d = (2, true) := by
    decide
  have e1 : pants.left (1, false) = (2, true) := by decide
  have e2 : pants.right (1, false) = (0, true) := by decide
  have e3 : pants.left (2, true) = (1, false) := by decide
  have e4 : pants.right (2, true) = (0, false) := by decide
  unfold horocycleLength
  simp only [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hf : (Finset.univ.filter fun d : Fin 3 × Bool => d = (1, false) ∨ d = (2, true)) =
      {(1, false), (2, true)} := by
    decide
  rw [hf, Finset.sum_pair (by decide), e1, e2, e3, e4]

/-- The `λ`-length of the curve of the lamination `(1, -1, 0)` on the sphere with three
punctures is the coordinate of the edge `2`, whichever of its two directions the curve is read
in: the curve is the edge of the dual triangulation across the edge `2` of the graph, and the
transport along it passes one corner between the edges `0` and `1`. -/
theorem arcTwist_transport {K : Type*} [Field K] (a : Fin 3 → K) :
    (arcTwist.transport a ((0, true), 0) 1 * XTropicalPoint.aCross a 1) 0 1 =
        a 0 * a 1 * (a 2 / (a 0 * a 1)) ∧
      (arcTwist.transport a ((1, true), -1) 1 * XTropicalPoint.aCross a 0) 0 1 =
        a 0 * a 1 * (a 2 / (a 0 * a 1)) := by
  have e1 : pants.left (0, true) = (2, false) := by decide
  have e2 : pants.right (0, true) = (1, false) := by decide
  have e3 : pants.left (1, true) = (0, false) := by decide
  have e4 : pants.right (1, true) = (2, false) := by decide
  have s1 : arcTwist.IsSwitch ((0, true), 0) := by decide
  have s2 : arcTwist.IsSwitch ((1, true), -1) := by decide
  constructor <;>
  · simp [XTropicalPoint.transport, List.range_succ, XTropicalPoint.stepMatrix, s1, s2,
      XTropicalPoint.cornerTerm, e1, e2, e3, e4, XTropicalPoint.aCross, XTropicalPoint.aCorner,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The canonical function of the lamination `(1, -1, 0)` on the sphere with three punctures:
the `λ`-length `a 2` of its curve times the horocycle length `2 * a 0 / (a 1 * a 2)` of the
hole with the orientation opposite to that of the surface, at which the curve has one end. -/
theorem arcTwist_value {K : Type*} [Field K] (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (h2 : a 2 ≠ 0) : arcTwist.value a = 2 * a 0 / a 1 := by
  obtain ⟨-, hc, hi, -⟩ := arcTwist_switches
  obtain ⟨⟨t1, z1⟩, t2, z2⟩ := arcTwist_lastSwitch
  obtain ⟨p, hp⟩ : ∃ p, p = pants.hole (1, false) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = horocycleLength pants a p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = twist pants arcTwist.reversedHoles a := ⟨_, rfl⟩
  have hrev : arcTwist.reversedHoles = {pants.hole (1, false)} := by decide
  have hb0 : b 0 = a 0 := by
    have e : pants.hole (0, false) ≠ pants.hole (1, false) ∧
        pants.hole (0, true) ≠ pants.hole (1, false) := by decide
    simp [hb, twist, hrev, e.1, e.2]
  have hb1 : b 1 = a 1 * α := by
    have e : pants.hole (1, true) ≠ pants.hole (1, false) := by decide
    simp [hb, hα, hp, twist, hrev, e]
  have hb2 : b 2 = a 2 * α := by
    have e : pants.hole (2, false) ≠ pants.hole (1, false) ∧
        pants.hole (2, true) = pants.hole (1, false) := by decide
    simp [hb, hα, hp, twist, hrev, e.1, e.2]
  obtain ⟨hm1, hm2⟩ := arcTwist_transport b
  have hne : arcTwist.initial.Nonempty := by
    rw [hi]
    exact ⟨_, Finset.mem_insert_self _ _⟩
  have key : ∀ s ∈ arcTwist.initial,
      (s(s, arcTwist.rev (arcTwist.lastSwitch s)),
        (arcTwist.transport b s (arcTwist.lastTime s) *
          XTropicalPoint.aCross b (arcTwist.lastSwitch s).1.1) 0 1) =
      (s((((0 : Fin 3), true), (0 : ℤ)), ((1, true), -1)), b 0 * b 1 * (b 2 / (b 0 * b 1))) := by
    intro s hs
    rw [hi] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [t1, z1]
      exact Prod.mk.injEq .. ▸ ⟨by decide, hm1⟩
    · rw [t2, z2]
      exact Prod.mk.injEq .. ▸ ⟨by decide, hm2⟩
  have hv := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ hne key
  rw [XTropicalPoint.value, ← hb]
  unfold XTropicalPoint.curveValue
  rw [hv, hc]
  simp only [Finset.image_empty, Finset.prod_empty, one_mul, hb0, hb1, hb2]
  have e : a 2 * α = 2 * a 0 / a 1 := by
    rw [hα, hp, pants_horocycleLength]
    field_simp
    ring
  rw [← e]
  rcases eq_or_ne α 0 with h | h
  · simp [h]
  · field_simp

/-- The canonical function of the lamination `(1, -1, 0)` on the sphere with three punctures in
the coordinates of the chart of the theta graph. -/
theorem canonicalX_arcTwist : canonicalX pants arcTwist = 2 * coord 0 / coord 1 :=
  arcTwist_value coord (coord_ne_zero 0) (coord_ne_zero 1) (coord_ne_zero 2)

/-- An instance of the duality conjecture: the canonical function of the lamination
`(1, -1, 0)` on the sphere with three punctures is an extremal element of the good positive
Laurent polynomials on the `A`-space. It is a coordinate of the chart of the theta graph
rescaled at the hole with the opposite orientation, and its half is not a good positive
Laurent polynomial. -/
theorem canonicalX_arcTwist_mem_extremal :
    canonicalX pants arcTwist ∈ extremal (extendedChart pants) ∧
      canonicalX pants arcTwist / 2 ∉ goodPositive (extendedChart pants) := by
  rw [canonicalX_arcTwist]
  refine ⟨PositiveSpaceSanity.pants_twist_mem_extremal.1, fun h => ?_⟩
  have h2 : (2 : FractionRing (MvPolynomial (Fin 3) ℤ)) ≠ 0 := by
    have h := (hasTropicalValue_one (E := Fin 3) (n := 0)).add hasTropicalValue_one
    rw [one_add_one_eq_two] at h
    exact h.ne_zero
  have e : (2 * coord 0 / coord 1 / 2 : FractionRing (MvPolynomial (Fin 3) ℤ)) =
      coord 0 / coord 1 := by
    field_simp
  rw [e] at h
  exact PositiveSpaceSanity.pants_twist_mem_extremal.2 h

/-- The value of the canonical function of the lamination `(1, -1, 0)` on the sphere with three
punctures at the point with the coordinates `(1, 2, 3)`. -/
theorem arcTwist_value_at : arcTwist.value (![1, 2, 3] : Fin 3 → ℚ) = 1 := by
  rw [arcTwist_value _ (by norm_num) (by norm_num)
    (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])]
  norm_num

/-- The coordinates of a lamination may be negative, and every hole may have the orientation
opposite to that of the surface: on the sphere with three punctures there is a lamination for
which the sum of the coordinates around each of the three holes is `-2`. -/
theorem exists_holeSum_neg : ∃ l : XTropicalPoint pants, ∀ p, l.holeSum p = -2 :=
  ⟨.ofCoord ![-1, -1, -1], by decide⟩

end Pants

section Dumbbell

/-- The lamination with the coordinates `(-1, 0, 1)` on the sphere with three punctures, drawn
as the dumbbell graph: two loops, the edges `0` and `2`, joined by the bridge `1`. -/
def bridgeArc : XTropicalPoint dumbbell := .ofCoord ![-1, 0, 1]

set_option maxRecDepth 100000 in
/-- The lamination with the coordinates `(-1, 0, 1)` on the dumbbell graph is a single curve
from the puncture inside one loop to the puncture inside the other, with two diagonal pieces, on
the edges `0` and `2`: between them the leaf runs along the bridge and passes two corners. -/
theorem bridgeArc_switches : bridgeArc.switches.card = 4 ∧ bridgeArc.closed = ∅ ∧
    bridgeArc.initial = {((0, true), -1), ((2, false), 0)} ∧
    bridgeArc.next ((0, true), -1) = ((1, false), -1) ∧
    bridgeArc.next ((2, false), 0) = ((1, true), 0) := by
  rw [closed_eq, initial_eq]
  decide

set_option maxRecDepth 100000 in
/-- The curve of the lamination `(-1, 0, 1)` on the dumbbell graph ends, in either direction, two
pieces after its first diagonal piece. -/
theorem bridgeArc_lastSwitch :
    (bridgeArc.lastTime ((0, true), -1) = 2 ∧
      bridgeArc.lastSwitch ((0, true), -1) = ((2, true), 0)) ∧
      bridgeArc.lastTime ((2, false), 0) = 2 ∧
        bridgeArc.lastSwitch ((2, false), 0) = ((0, false), -1) :=
  ⟨lastTime_eq_of_search bridgeArc (by decide), lastTime_eq_of_search bridgeArc (by decide)⟩

/-- The three holes of the dumbbell graph in the lamination `(-1, 0, 1)`: the hole inside the
loop `0` is met by the curve once and has the orientation opposite to that of the surface, the
hole inside the loop `2` is met once and has the orientation of the surface, and the outer hole
is not met. -/
theorem bridgeArc_holeSum : bridgeArc.holeSum (dumbbell.hole (0, false)) = -1 ∧
    bridgeArc.holeSum (dumbbell.hole (2, false)) = 1 ∧
    bridgeArc.holeSum (dumbbell.hole (1, false)) = 0 := by
  decide

/-- The horocycle length of the hole inside the loop `0` of the dumbbell graph: the hole has
one corner, opposite to the bridge. -/
theorem dumbbell_horocycleLength {K : Type*} [Field K] (a : Fin 3 → K) :
    horocycleLength dumbbell a (dumbbell.hole (0, false)) = a 1 / (a 0 * a 0) := by
  have h : ∀ d : Fin 3 × Bool, dumbbell.hole d = dumbbell.hole (0, false) ↔ d = (0, false) := by
    decide
  have e1 : dumbbell.left (0, false) = (0, false) := by decide
  have e2 : dumbbell.right (0, false) = (1, false) := by decide
  unfold horocycleLength
  simp only [h]
  rw [Finset.sum_ite_eq' Finset.univ ((0 : Fin 3), false), if_pos (Finset.mem_univ _), e1, e2]

/-- **Two corners between two diagonal pieces.** The transport along the curve of the lamination
`(-1, 0, 1)` on the dumbbell graph, read in either direction: between its two diagonal pieces
the leaf passes the two corners at the ends of the bridge, each with the corner term
`1 / a 1`, and the upper right entry of the transport is `2 * a 0 * a 2 / a 1`. -/
theorem bridgeArc_transport {K : Type*} [Field K] (a : Fin 3 → K) (h0 : a 0 ≠ 0)
    (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) :
    (bridgeArc.transport a ((0, true), -1) 2 * XTropicalPoint.aCross a 2) 0 1 =
        2 * a 0 * a 2 / a 1 ∧
      (bridgeArc.transport a ((2, false), 0) 2 * XTropicalPoint.aCross a 0) 0 1 =
        2 * a 0 * a 2 / a 1 := by
  obtain ⟨-, -, -, n1, n2⟩ := bridgeArc_switches
  have e1 : dumbbell.left (0, true) = (1, false) := by decide
  have e2 : dumbbell.right (0, true) = (0, true) := by decide
  have e3 : dumbbell.left (1, false) = (2, true) := by decide
  have e4 : dumbbell.right (1, false) = (2, false) := by decide
  have e5 : dumbbell.left (2, false) = (2, false) := by decide
  have e6 : dumbbell.right (2, false) = (1, true) := by decide
  have e7 : dumbbell.left (1, true) = (0, true) := by decide
  have e8 : dumbbell.right (1, true) = (0, false) := by decide
  have s1 : bridgeArc.IsSwitch ((0, true), -1) := by decide
  have s2 : ¬ bridgeArc.IsSwitch ((1, false), -1) := by decide
  have s3 : bridgeArc.IsSwitch ((2, false), 0) := by decide
  have s4 : ¬ bridgeArc.IsSwitch ((1, true), 0) := by decide
  constructor <;>
  · simp [XTropicalPoint.transport, List.range_succ, XTropicalPoint.stepMatrix, n1, n2, s1, s2,
      s3, s4, XTropicalPoint.cornerTerm, e1, e2, e3, e4, e5, e6, e7, e8, XTropicalPoint.aCross,
      XTropicalPoint.aCorner, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring

/-- The canonical function of the lamination `(-1, 0, 1)` on the dumbbell graph: the
`λ`-length `2 * a 0 * a 2 / a 1` of its curve times the horocycle length `a 1 / a 0 ^ 2` of the
hole with the orientation opposite to that of the surface, at which the curve has one end. -/
theorem bridgeArc_value {K : Type*} [Field K] (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (h2 : a 2 ≠ 0) : bridgeArc.value a = 2 * a 2 / a 0 := by
  obtain ⟨-, hc, hi, -⟩ := bridgeArc_switches
  obtain ⟨⟨t1, z1⟩, t2, z2⟩ := bridgeArc_lastSwitch
  obtain ⟨b, hb⟩ : ∃ b, b = twist dumbbell bridgeArc.reversedHoles a := ⟨_, rfl⟩
  have hrev : bridgeArc.reversedHoles = {dumbbell.hole (0, false)} := by decide
  have hb0 : b 0 = a 0 * (a 1 / (a 0 * a 0)) := by
    have e : dumbbell.hole (0, true) ≠ dumbbell.hole (0, false) := by decide
    simp [hb, twist, hrev, e, dumbbell_horocycleLength]
  have hb1 : b 1 = a 1 := by
    have e : dumbbell.hole (1, false) ≠ dumbbell.hole (0, false) ∧
        dumbbell.hole (1, true) ≠ dumbbell.hole (0, false) := by decide
    simp [hb, twist, hrev, e.1, e.2]
  have hb2 : b 2 = a 2 := by
    have e : dumbbell.hole (2, false) ≠ dumbbell.hole (0, false) ∧
        dumbbell.hole (2, true) ≠ dumbbell.hole (0, false) := by decide
    simp [hb, twist, hrev, e.1, e.2]
  obtain ⟨hm1, hm2⟩ := bridgeArc_transport b
    (by rw [hb0]; exact mul_ne_zero h0 (div_ne_zero h1 (mul_ne_zero h0 h0)))
    (by rw [hb1]; exact h1) (by rw [hb2]; exact h2)
  have hne : bridgeArc.initial.Nonempty := by
    rw [hi]
    exact ⟨_, Finset.mem_insert_self _ _⟩
  have key : ∀ s ∈ bridgeArc.initial,
      (s(s, bridgeArc.rev (bridgeArc.lastSwitch s)),
        (bridgeArc.transport b s (bridgeArc.lastTime s) *
          XTropicalPoint.aCross b (bridgeArc.lastSwitch s).1.1) 0 1) =
      (s((((0 : Fin 3), true), (-1 : ℤ)), ((2, false), 0)), 2 * b 0 * b 2 / b 1) := by
    intro s hs
    rw [hi] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [t1, z1]
      exact Prod.mk.injEq .. ▸ ⟨by decide, hm1⟩
    · rw [t2, z2]
      exact Prod.mk.injEq .. ▸ ⟨by decide, hm2⟩
  have hv := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ hne key
  rw [XTropicalPoint.value, ← hb]
  unfold XTropicalPoint.curveValue
  rw [hv, hc]
  simp only [Finset.image_empty, Finset.prod_empty, one_mul, hb0, hb1, hb2]
  field_simp

/-- The canonical function of the lamination `(-1, 0, 1)` on the dumbbell graph in the
coordinates of the chart of the graph. -/
theorem canonicalX_bridgeArc : canonicalX dumbbell bridgeArc = 2 * coord 2 / coord 0 :=
  bridgeArc_value coord (coord_ne_zero 0) (coord_ne_zero 1) (coord_ne_zero 2)

end Dumbbell

section Flip

/-- The lamination `arcOne` of the once-punctured torus in the chart of the theta graph flipped
at the edge `0`: its coordinates there are `(-1, 2, 0)`, by the rule for the flip of
laminations (the coordinate of the flipped edge changes its sign, and `max 0 1 = 1` is added to
the coordinate of the edge `1` once for each of its two ends that follow an end of the edge
`0`). -/
def arcOneFlip : XTropicalPoint (torus.flip 0) := .ofCoord ![-1, 2, 0]

set_option maxRecDepth 100000 in
/-- On the flipped graph the curve of `arcOne` has three diagonal pieces, on the edges `1`, `0`
and `1`, which follow one another after one corner each, and it is not closed. -/
theorem arcOneFlip_switches : arcOneFlip.switches.card = 6 ∧ arcOneFlip.closed = ∅ ∧
    arcOneFlip.initial = {((1, false), 0), ((1, true), 0)} ∧
    arcOneFlip.next ((1, false), 0) = ((0, false), -1) ∧
    arcOneFlip.next ((0, false), -1) = ((1, false), 1) ∧
    arcOneFlip.next ((1, true), 0) = ((0, true), -1) ∧
    arcOneFlip.next ((0, true), -1) = ((1, true), 1) := by
  rw [closed_eq, initial_eq]
  decide

set_option maxRecDepth 100000 in
/-- The curve of `arcOne` on the flipped graph ends, in either direction, two pieces after its
first diagonal piece. -/
theorem arcOneFlip_lastSwitch :
    (arcOneFlip.lastTime ((1, false), 0) = 2 ∧
      arcOneFlip.lastSwitch ((1, false), 0) = ((1, false), 1)) ∧
      arcOneFlip.lastTime ((1, true), 0) = 2 ∧
        arcOneFlip.lastSwitch ((1, true), 0) = ((1, true), 1) :=
  ⟨lastTime_eq_of_search arcOneFlip (by decide), lastTime_eq_of_search arcOneFlip (by decide)⟩

set_option maxRecDepth 100000 in
/-- The hole of the torus has the orientation of the surface in the flipped lamination too. -/
theorem arcOneFlip_holeSum (p : (torus.flip 0).Hole) : arcOneFlip.holeSum p = 2 := by
  revert p
  decide

/-- The transport along the curve of the flipped lamination, read in either direction: with
the coordinates `b` of the flipped chart its upper right entry is `(b 1 ^ 2 + b 2 ^ 2) / b 0`,
the `λ`-length of the other diagonal of the quadrilateral given by the Ptolemy relation. -/
theorem arcOneFlip_transport {K : Type*} [Field K] (b : Fin 3 → K) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) :
    (arcOneFlip.transport b ((1, false), 0) 2 * XTropicalPoint.aCross b 1) 0 1 =
        (b 1 ^ 2 + b 2 ^ 2) / b 0 ∧
      (arcOneFlip.transport b ((1, true), 0) 2 * XTropicalPoint.aCross b 1) 0 1 =
        (b 1 ^ 2 + b 2 ^ 2) / b 0 := by
  obtain ⟨-, -, -, n1, -, n2, -⟩ := arcOneFlip_switches
  have e1 : (torus.flip 0).left (1, false) = (2, false) := by decide
  have e2 : (torus.flip 0).right (1, false) = (0, false) := by decide
  have e3 : (torus.flip 0).left (0, false) = (1, false) := by decide
  have e4 : (torus.flip 0).right (0, false) = (2, true) := by decide
  have e5 : (torus.flip 0).left (1, true) = (2, true) := by decide
  have e6 : (torus.flip 0).right (1, true) = (0, true) := by decide
  have e7 : (torus.flip 0).left (0, true) = (1, true) := by decide
  have e8 : (torus.flip 0).right (0, true) = (2, false) := by decide
  have s1 : arcOneFlip.IsSwitch ((1, false), 0) := by decide
  have s2 : arcOneFlip.IsSwitch ((0, false), -1) := by decide
  have s3 : arcOneFlip.IsSwitch ((1, true), 0) := by decide
  have s4 : arcOneFlip.IsSwitch ((0, true), -1) := by decide
  constructor <;>
  · simp [XTropicalPoint.transport, List.range_succ, XTropicalPoint.stepMatrix, n1, n2, s1, s2,
      s3, s4, XTropicalPoint.cornerTerm, e1, e2, e3, e4, e5, e6, e7, e8, XTropicalPoint.aCross,
      XTropicalPoint.aCorner, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring

/-- The canonical function of the lamination `(-1, 2, 0)` on the flipped theta graph of the
torus, at the point with the coordinates `b` in the flipped chart. -/
theorem arcOneFlip_value {K : Type*} [Field K] (b : Fin 3 → K) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0) :
    arcOneFlip.value b = (b 1 ^ 2 + b 2 ^ 2) / b 0 := by
  obtain ⟨-, hc, hi, -⟩ := arcOneFlip_switches
  obtain ⟨⟨t1, z1⟩, t2, z2⟩ := arcOneFlip_lastSwitch
  obtain ⟨hm1, hm2⟩ := arcOneFlip_transport b h0 h1
  have hne : arcOneFlip.initial.Nonempty := by
    rw [hi]
    exact ⟨_, Finset.mem_insert_self _ _⟩
  have key : ∀ s ∈ arcOneFlip.initial,
      (s(s, arcOneFlip.rev (arcOneFlip.lastSwitch s)),
        (arcOneFlip.transport b s (arcOneFlip.lastTime s) *
          XTropicalPoint.aCross b (arcOneFlip.lastSwitch s).1.1) 0 1) =
      (s((((1 : Fin 3), false), (0 : ℤ)), ((1, true), 0)), (b 1 ^ 2 + b 2 ^ 2) / b 0) := by
    intro s hs
    rw [hi] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [t1, z1]
      exact Prod.mk.injEq .. ▸ ⟨by decide, hm1⟩
    · rw [t2, z2]
      exact Prod.mk.injEq .. ▸ ⟨by decide, hm2⟩
  have hv := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ hne key
  rw [value_eq_curveValue arcOneFlip b (fun p => by rw [arcOneFlip_holeSum]; decide)]
  unfold XTropicalPoint.curveValue
  rw [hv, hc]
  simp

/-- The coordinates of the chart of the theta graph of the torus flipped at the edge `0`: the
Ptolemy relation for the edge `0`. -/
theorem aFlip_torus_zero {K : Type*} [Field K] (a : Fin 3 → K) :
    aFlip torus 0 a 0 = (a 1 * a 1 + a 2 * a 2) / a 0 ∧ aFlip torus 0 a 1 = a 1 ∧
      aFlip torus 0 a 2 = a 2 := by
  have hl : ¬ torus.IsLoop 0 := by decide
  have hp : torus.rot (0, false) = (1, false) := by decide
  have hr : torus.rot (0, true) = (1, true) := by decide
  have hq : torus.rot (1, false) = (2, false) := by decide
  have hs : torus.rot (1, true) = (2, true) := by decide
  refine ⟨?_, ?_, ?_⟩ <;> rw [aFlip, if_neg hl] <;> simp [hp, hr, hq, hs]

/-- **The canonical function does not depend on the graph**, on an example: the lamination
`arcOne` of the once-punctured torus has the coordinates `(-1, 2, 0)` on the theta graph flipped
at the edge `0`, and its canonical function computed there, at the coordinates of the flipped
chart, is the canonical function computed on the theta graph, the coordinate of the edge `0`. -/
theorem arcOne_flip {K : Type*} [Field K] (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (h : a 1 ^ 2 + a 2 ^ 2 ≠ 0) : arcOneFlip.value (aFlip torus 0 a) = arcOne.value a := by
  obtain ⟨e0, e1, e2⟩ := aFlip_torus_zero a
  have h' : a 1 * a 1 + a 2 * a 2 ≠ 0 := by rwa [← pow_two, ← pow_two]
  rw [arcOneFlip_value _ (by rw [e0]; exact div_ne_zero h' h0) (by rw [e1]; exact h1),
    arcOne_value, e0, e1, e2]
  field_simp

/-- The same at a rational point: both sides are `2`. -/
theorem arcOne_flip_at :
    arcOneFlip.value (aFlip torus 0 (![2, 3, 5] : Fin 3 → ℚ)) = 2 ∧
      arcOne.value (![2, 3, 5] : Fin 3 → ℚ) = 2 := by
  have hv : arcOne.value (![2, 3, 5] : Fin 3 → ℚ) = 2 := by
    rw [arcOne_value]
    rfl
  refine ⟨(arcOne_flip _ (by norm_num) (by norm_num) ?_).trans hv, hv⟩
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- **The canonical function `I_X` does not depend on the chart**, on an example: the canonical
function of the lamination `arcOne`, computed on the theta graph flipped at the edge `0` and
read in the chart `aAtlas torus [0]` of the flipped graph, is `canonicalX torus arcOne`,
the coordinate of the edge `0`. -/
theorem canonicalX_arcOne_flip :
    arcOneFlip.value (aAtlas torus [0]) = canonicalX torus arcOne := by
  have h : (coord 1 : FractionRing (MvPolynomial (Fin 3) ℤ)) ^ 2 + coord 2 ^ 2 ≠ 0 := by
    rw [pow_two, pow_two]
    exact (AtlasSanity.SubtractionFree.add (.mul (.coord 1) (.coord 1))
      (.mul (.coord 2) (.coord 2))).ne_zero
  have e : aAtlas torus [0] = aFlip torus 0 coord := rfl
  rw [e]
  exact arcOne_flip coord (coord_ne_zero 0) (coord_ne_zero 1) h

end Flip

section Twist

/-- The lamination on the once-punctured torus with the coordinates `(-1, 0, 0)`: the curve of
`arcOne` with the orientation of the hole opposite to that of the surface. -/
def arcOneOpp : XTropicalPoint torus := .ofCoord ![-1, 0, 0]

set_option maxRecDepth 100000 in
/-- The lamination with the coordinates `(-1, 0, 0)` is a single curve from the puncture to
itself, with one diagonal piece, on the edge `0`, as for `arcOne`. -/
theorem arcOneOpp_switches : arcOneOpp.switches = {((0, false), -1), ((0, true), -1)} ∧
    arcOneOpp.closed = ∅ ∧ arcOneOpp.initial = arcOneOpp.switches := by
  rw [closed_eq, initial_eq]
  decide

/-- The hole of the torus has the orientation opposite to that of the surface in the lamination
`(-1, 0, 0)`: the sum of the coordinates around it is `-2`, minus the number of ends of the
curve. -/
theorem arcOneOpp_holeSum (p : torus.Hole) : arcOneOpp.holeSum p = -2 := by
  revert p
  decide

/-- **Every end of a curve at a hole with the opposite orientation contributes the horocycle
length of the hole.** The canonical function of the lamination `(-1, 0, 0)` on the torus is the
`λ`-length `a 0` of its curve times the square of the horocycle length of the hole, at which the
curve has its two ends. -/
theorem arcOneOpp_value {K : Type*} [Field K] (a : Fin 3 → K) (p : torus.Hole) :
    arcOneOpp.value a = a 0 * horocycleLength torus a p ^ 2 := by
  rw [value_of_nonpos arcOneOpp (by decide)]
  obtain ⟨d, rfl⟩ := hole_surjective torus p
  simp [Fin.prod_univ_three, arcOneOpp, twist, AtlasSanity.torus_hole_eq _ d]
  ring

/-- **The canonical map `I_X` is equivariant under the involution of a hole**, on an example:
the canonical function of the curve of `arcOne` with the opposite orientation of the hole is the
canonical function of `arcOne` after the decoration at the hole has been rescaled by its
horocycle length. -/
theorem arcOneOpp_value_eq_twist {K : Type*} [Field K] (a : Fin 3 → K) (p : torus.Hole) :
    arcOneOpp.value a = arcOne.value (twist torus {p} a) := by
  rw [arcOneOpp_value a p, arcOne_value]
  obtain ⟨d, rfl⟩ := hole_surjective torus p
  simp only [twist, Finset.mem_singleton, AtlasSanity.torus_hole_eq _ d, if_true]
  ring

/-- The same for the canonical function in the coordinates of the chart of the theta graph: the
curve with the opposite orientation of the hole gives the coordinate of the edge `0` in the chart
of the atlas of the `A`-space rescaled at the hole. -/
theorem canonicalX_arcOneOpp (p : torus.Hole) :
    canonicalX torus arcOneOpp = extendedChart torus ({p}, []) 0 := by
  rw [AtlasSanity.extendedChart_torus_twist]
  exact arcOneOpp_value coord p

end Twist

section TropicalFlip

open FlipSanity AtlasSanity

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- At a loop the coordinates of a tropical point do not change. -/
theorem tropXFlip_of_isLoop (h : Γ.IsLoop k) (x : E → ℤ) : tropXFlip Γ k x = x :=
  if_pos h

/-- The coordinate of the flipped edge changes its sign. -/
theorem tropXFlip_self (h : ¬ Γ.IsLoop k) (x : E → ℤ) : tropXFlip Γ k x k = - x k := by
  simp [tropXFlip, h]

/-- The coordinate of an edge without an end at the two vertices of the flipped edge does not
change. -/
theorem tropXFlip_of_ne (x : E → ℤ) (e : E) (he : e ≠ k) (hp : (Γ.rot (k, false)).1 ≠ e)
    (hq : (Γ.rot (Γ.rot (k, false))).1 ≠ e) (hr : (Γ.rot (k, true)).1 ≠ e)
    (hs : (Γ.rot (Γ.rot (k, true))).1 ≠ e) : tropXFlip Γ k x e = x e := by
  by_cases h : Γ.IsLoop k
  · rw [tropXFlip_of_isLoop Γ k h]
  · simp [tropXFlip, h, he, hp, hq, hr, hs]

/-- The formula (12.9) of the source. When the four edges around the flipped edge `k` are
different, `max 0 (x k)` is added to the coordinates of the two that follow the ends of `k`
counterclockwise and `max 0 (- x k)` is subtracted from the coordinates of the other two. Here
the ends at the two vertices of `k` are `(k, false), p, q` and `(k, true), r, s`
counterclockwise. -/
theorem tropXFlip_generic (h : ¬ Γ.IsLoop k) (x : E → ℤ) {p q r s : E × Bool}
    (hp : Γ.rot (k, false) = p) (hq : Γ.rot p = q) (hr : Γ.rot (k, true) = r) (hs : Γ.rot r = s)
    (hne : [p.1, q.1, r.1, s.1].Nodup) :
    tropXFlip Γ k x p.1 = x p.1 + max 0 (x k) ∧ tropXFlip Γ k x q.1 = x q.1 - max 0 (- x k) ∧
      tropXFlip Γ k x r.1 = x r.1 + max 0 (x k) ∧
      tropXFlip Γ k x s.1 = x s.1 - max 0 (- x k) := by
  obtain ⟨h1, h2, h3, h4⟩ := fst_ne_of_not_isLoop Γ k h
  subst hp hq hr hs
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hne
  obtain ⟨⟨hpq, hpr, hps⟩, ⟨hqr, hqs⟩, hrs⟩ := hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [tropXFlip, h, h1, Ne.symm hpq, Ne.symm hpr, Ne.symm hps]
  · simp [tropXFlip, h, h2, hpq, Ne.symm hqr, Ne.symm hqs]
  · simp [tropXFlip, h, h3, hpr, hqr, Ne.symm hrs]
  · simp [tropXFlip, h, h4, hps, hqs, hrs]

/-- The coordinates after a flip at an edge that is not a loop, for the other edges. -/
theorem tropXFlip_apply (h : ¬ Γ.IsLoop k) (x : E → ℤ) (e : E) (he : e ≠ k) :
    tropXFlip Γ k x e = x e +
      ((if (Γ.rot (k, false)).1 = e then max 0 (x k) else 0) +
        (if (Γ.rot (k, true)).1 = e then max 0 (x k) else 0)) -
      ((if (Γ.rot (Γ.rot (k, false))).1 = e then max 0 (- x k) else 0) +
        (if (Γ.rot (Γ.rot (k, true))).1 = e then max 0 (- x k) else 0)) := by
  rw [tropXFlip, if_neg h]
  simp only [if_neg he]

/-- The degree of `1 + T ^ n` in the rational functions over `ℚ` is `max 0 n`: the sum becomes
the maximum. -/
theorem intDegree_one_add_X_zpow (n : ℤ) :
    (1 + RatFunc.X ^ n : RatFunc ℚ) ≠ 0 ∧
      (1 + RatFunc.X ^ n : RatFunc ℚ).intDegree = max 0 n := by
  have hpow : ∀ m : ℕ, (RatFunc.X : RatFunc ℚ) ^ m + 1 =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ m + 1) := fun m => by
    simp [RatFunc.algebraMap_X]
  have hne : ∀ m : ℕ, (Polynomial.X ^ m + 1 : Polynomial ℚ) ≠ 0 := fun m h => by
    have h' := congrArg (Polynomial.eval 1) h
    norm_num at h'
  have hnz : ∀ m : ℕ, (RatFunc.X : RatFunc ℚ) ^ m + 1 ≠ 0 := fun m => by
    rw [hpow]
    exact RatFunc.algebraMap_ne_zero (hne m)
  have hdeg : ∀ m : ℕ, ((RatFunc.X : RatFunc ℚ) ^ m + 1).intDegree = m := fun m => by
    rw [hpow, RatFunc.intDegree_polynomial]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, add_comm, max_eq_right (Int.natCast_nonneg m)]
    exact ⟨hnz m, hdeg m⟩
  · have hXm : (RatFunc.X : RatFunc ℚ) ^ m ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    have he : (1 + RatFunc.X ^ (-(m : ℤ)) : RatFunc ℚ) =
        ((RatFunc.X : RatFunc ℚ) ^ m + 1) / RatFunc.X ^ m := by
      rw [zpow_neg, zpow_natCast]
      field_simp
    have hX : ((RatFunc.X : RatFunc ℚ) ^ m).intDegree = m := by
      rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial,
        Polynomial.natDegree_X_pow]
    rw [he]
    refine ⟨div_ne_zero (hnz m) hXm, ?_⟩
    rw [RatFunc.intDegree_div (hnz m) hXm, hdeg, hX, sub_self, max_eq_left (by omega)]

/-- **The tropical flip is the tropical limit of the flip (12.11) of the `X`-space**, also when
some of the four edges around the flipped edge coincide: it is the degree in `T` of the
transition map at the point with the coordinates `T ^ (x e)`, for which a product becomes a sum
and `1 +` becomes `max 0`. -/
theorem tropXFlip_eq_intDegree_xFlip (x : E → ℤ) (e : E) :
    tropXFlip Γ k x e =
      (xFlip Γ k (fun e => (RatFunc.X : RatFunc ℚ) ^ x e) e).intDegree := by
  have hmon : ∀ n : ℤ, ((RatFunc.X : RatFunc ℚ) ^ n) ≠ 0 ∧
      ((RatFunc.X : RatFunc ℚ) ^ n).intDegree = n := fun n => by
    refine ⟨zpow_ne_zero _ RatFunc.X_ne_zero, ?_⟩
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;>
      simp only [zpow_neg, zpow_natCast, RatFunc.intDegree_inv] <;>
      rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial,
        Polynomial.natDegree_X_pow]
  have hplus : (1 + RatFunc.X ^ x k : RatFunc ℚ) ≠ 0 ∧
      (1 + RatFunc.X ^ x k : RatFunc ℚ).intDegree = max 0 (x k) :=
    intDegree_one_add_X_zpow (x k)
  have hminus : ((1 + ((RatFunc.X : RatFunc ℚ) ^ x k)⁻¹)⁻¹ : RatFunc ℚ) ≠ 0 ∧
      ((1 + ((RatFunc.X : RatFunc ℚ) ^ x k)⁻¹)⁻¹ : RatFunc ℚ).intDegree = - max 0 (- x k) := by
    rw [← zpow_neg]
    exact ⟨inv_ne_zero (intDegree_one_add_X_zpow _).1, by
      rw [RatFunc.intDegree_inv, (intDegree_one_add_X_zpow _).2]⟩
  have hite : ∀ (c : Prop) [Decidable c] (f : RatFunc ℚ), f ≠ 0 →
      (if c then f else 1) ≠ 0 ∧
        (if c then f else 1).intDegree = if c then f.intDegree else 0 := by
    intro c _ f hf
    split_ifs <;> simp [hf]
  by_cases h : Γ.IsLoop k
  · rw [tropXFlip_of_isLoop Γ k h, xFlip, if_pos h, (hmon _).2]
  by_cases he : e = k
  · subst he
    rw [tropXFlip_self Γ e h, xFlip, if_neg h]
    simp only [if_true]
    rw [RatFunc.intDegree_inv, (hmon _).2]
  rw [tropXFlip_apply Γ k h x e he, xFlip, if_neg h]
  simp only [if_neg he]
  have h1 := hite ((Γ.rot (k, false)).1 = e) _ hplus.1
  have h2 := hite ((Γ.rot (k, true)).1 = e) _ hplus.1
  have h3 := hite ((Γ.rot (Γ.rot (k, false))).1 = e) _ hminus.1
  have h4 := hite ((Γ.rot (Γ.rot (k, true))).1 = e) _ hminus.1
  rw [RatFunc.intDegree_mul (mul_ne_zero (hmon _).1 (mul_ne_zero h1.1 h2.1))
      (mul_ne_zero h3.1 h4.1),
    RatFunc.intDegree_mul (hmon _).1 (mul_ne_zero h1.1 h2.1),
    RatFunc.intDegree_mul h1.1 h2.1, RatFunc.intDegree_mul h3.1 h4.1,
    h1.2, h2.2, h3.2, h4.2, hplus.2, hminus.2, (hmon _).2]
  split_ifs <;> ring

/-- A second flip at the same edge gives the first coordinates back. -/
theorem tropXFlip_tropXFlip (x : E → ℤ) : tropXFlip (Γ.flip k) k (tropXFlip Γ k x) = x := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h, tropXFlip_of_isLoop Γ k h, tropXFlip_of_isLoop Γ k h]
  have h' := not_isLoop_flip Γ k h
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := flip_rot Γ k h
  funext e
  by_cases he : e = k
  · subst he
    rw [tropXFlip_self _ _ h', tropXFlip_self _ _ h, neg_neg]
  · rw [tropXFlip_apply _ _ h' _ _ he, tropXFlip_apply _ _ h _ _ he, tropXFlip_self _ _ h, r1,
      r2, r4, r5, neg_neg]
    split_ifs <;> ring

/-- The sum of all the coordinates of a tropical point does not change under a flip: the
coordinate of the flipped edge changes its sign, and the terms of the four ends around it add
up to twice its value. -/
theorem sum_tropXFlip [Fintype E] (x : E → ℤ) : ∑ e, tropXFlip Γ k x e = ∑ e, x e := by
  by_cases h : Γ.IsLoop k
  · rw [tropXFlip_of_isLoop Γ k h]
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ k), tropXFlip_self Γ k h]
  rw [Finset.sum_congr rfl fun e he =>
    tropXFlip_apply Γ k h x e (Finset.ne_of_mem_erase he)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_erase,
    Finset.mem_univ, and_true, if_pos hp, if_pos hq, if_pos hr, if_pos hs]
  rcases le_total 0 (x k) with h0 | h0
  · rw [max_eq_right h0, max_eq_left (by omega : - x k ≤ 0)]
    ring
  · rw [max_eq_left h0, max_eq_right (by omega : 0 ≤ - x k)]
    ring

/-- The coordinates in the chart after one more flip are obtained from those in the chart before
by the tropical rule for the flip of the graph that was reached. -/
theorem tropXChart_concat (x : E → ℤ) (w : List E) :
    tropXChart Γ x (w ++ [k]) = tropXFlip (flips Γ w) k (tropXChart Γ x w) := by
  induction w generalizing Γ x with
  | nil => rfl
  | cons j w ih => exact ih (Γ.flip j) (tropXFlip Γ j x)

/-- A sum over the oriented edges of the terms of the two orientations of one edge. -/
theorem sum_ite_fst_eq [Fintype E] (c : E × Bool) (f : E × Bool → ℤ) :
    ∑ d : E × Bool, (if c.1 = d.1 then f d else 0) = f c + f (otherEnd c) := by
  obtain ⟨e, b⟩ := c
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  cases b
  · exact add_comm _ _
  · rfl

/-- **A flip keeps the sums of the coordinates around the holes.** The sum (12.13) of the
source around a hole, whose absolute value is the total weight of the curves that enter the
hole and whose sign is the orientation of the hole, is the same for the coordinates of a
tropical point in the chart of the graph and for its coordinates in the chart of the flipped
graph, around the same hole. The terms of the tropical flip have to be added once for each end
of an edge around the flipped edge for this to hold. -/
theorem holeSum_tropXFlip [Fintype E] (x : E → ℤ) (p : Γ.Hole) :
    (XTropicalPoint.ofCoord (tropXFlip Γ k x) : XTropicalPoint (Γ.flip k)).holeSum
        (flipHole Γ k p) =
      (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p := by
  unfold XTropicalPoint.holeSum
  simp only [coord_ofCoord]
  by_cases h : Γ.IsLoop k
  · rw [tropXFlip_of_isLoop Γ k h]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd : (Γ.flip k).hole d = flipHole Γ k p ↔ Γ.hole d = p := by
      rw [← flipHole_hole_of_isLoop Γ k h d, (flipHole Γ k).apply_eq_iff_eq]
    simp only [hd]
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨la, lb⟩ := left_ends Γ k
  obtain ⟨la', lb'⟩ := flip_left_ends Γ k h
  -- the holes on the left of the two orientations of the new edge
  have hkf : (Γ.flip k).hole (k, false) = flipHole Γ k p ↔ Γ.hole (Γ.rot (k, false)) = p := by
    rw [← hole_left (Γ.flip k) (k, false), la', ← flipHole_hole Γ k _ hp,
      (flipHole Γ k).apply_eq_iff_eq]
  have hkt : (Γ.flip k).hole (k, true) = flipHole Γ k p ↔ Γ.hole (Γ.rot (k, true)) = p := by
    rw [← hole_left (Γ.flip k) (k, true), lb', ← flipHole_hole Γ k _ hr,
      (flipHole Γ k).apply_eq_iff_eq]
  -- the holes on the left of the oriented edges around the flipped edge
  have e1 : Γ.hole (otherEnd (Γ.rot (k, false))) = Γ.hole (k, false) := by
    rw [← hole_left Γ (otherEnd (Γ.rot (k, false))),
      (left_eq_iff Γ _ _).2 (otherEnd_otherEnd _).symm]
  have e2 : Γ.hole (otherEnd (Γ.rot (k, true))) = Γ.hole (k, true) := by
    rw [← hole_left Γ (otherEnd (Γ.rot (k, true))),
      (left_eq_iff Γ _ _).2 (otherEnd_otherEnd _).symm]
  have e3 : Γ.hole (otherEnd (Γ.rot (Γ.rot (k, false)))) = Γ.hole (Γ.rot (k, false)) := by
    rw [← hole_left Γ (otherEnd (Γ.rot (Γ.rot (k, false)))),
      (left_eq_iff Γ _ _).2 (otherEnd_otherEnd _).symm]
  have e4 : Γ.hole (otherEnd (Γ.rot (Γ.rot (k, true)))) = Γ.hole (Γ.rot (k, true)) := by
    rw [← hole_left Γ (otherEnd (Γ.rot (Γ.rot (k, true)))),
      (left_eq_iff Γ _ _).2 (otherEnd_otherEnd _).symm]
  have e5 : Γ.hole (Γ.rot (Γ.rot (k, true))) = Γ.hole (k, false) := by
    rw [← la, hole_left]
  have e6 : Γ.hole (Γ.rot (Γ.rot (k, false))) = Γ.hole (k, true) := by
    rw [← lb, hole_left]
  -- the terms of the sum after the flip
  have key : ∀ d : E × Bool,
      (if (Γ.flip k).hole d = flipHole Γ k p then tropXFlip Γ k x d.1 else 0) =
        (if Γ.hole d = p then x d.1 else 0) +
        ((if (k, false) = d then (if Γ.hole (Γ.rot (k, false)) = p then - x k else 0) -
              (if Γ.hole (k, false) = p then x k else 0) else 0) +
          (if (k, true) = d then (if Γ.hole (Γ.rot (k, true)) = p then - x k else 0) -
              (if Γ.hole (k, true) = p then x k else 0) else 0)) +
        (max 0 (x k) * ((if (Γ.rot (k, false)).1 = d.1 then (if Γ.hole d = p then 1 else 0)
              else 0) +
            (if (Γ.rot (k, true)).1 = d.1 then (if Γ.hole d = p then 1 else 0) else 0)) -
          max 0 (- x k) * ((if (Γ.rot (Γ.rot (k, false))).1 = d.1 then
              (if Γ.hole d = p then 1 else 0) else 0) +
            (if (Γ.rot (Γ.rot (k, true))).1 = d.1 then (if Γ.hole d = p then 1 else 0)
              else 0))) := by
    rintro ⟨e, b⟩
    by_cases he : e = k
    · subst he
      cases b
      · simp only [hkf, tropXFlip_self Γ e h, if_neg hp, if_neg hq, if_neg hr, if_neg hs]
        simp
      · simp only [hkt, tropXFlip_self Γ e h, if_neg hp, if_neg hq, if_neg hr, if_neg hs]
        simp
    · have hd : (Γ.flip k).hole (e, b) = flipHole Γ k p ↔ Γ.hole (e, b) = p := by
        rw [← flipHole_hole Γ k (e, b) he, (flipHole Γ k).apply_eq_iff_eq]
      simp only [hd, tropXFlip_apply Γ k h x e he]
      have n1 : ((k, false) : E × Bool) ≠ (e, b) := fun h' => he (congrArg Prod.fst h').symm
      have n2 : ((k, true) : E × Bool) ≠ (e, b) := fun h' => he (congrArg Prod.fst h').symm
      simp only [if_neg n1, if_neg n2]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl fun d _ => key d]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ite_fst_eq, Finset.sum_ite_eq, Finset.mem_univ, if_true, e1, e2, e3, e4, e5, e6]
  rcases le_total 0 (x k) with h0 | h0
  · rw [max_eq_right h0, max_eq_left (by omega : - x k ≤ 0)]
    split_ifs <;> ring
  · rw [max_eq_left h0, max_eq_right (by omega : 0 ≤ - x k)]
    split_ifs <;> ring

/-- The sums of the coordinates around the holes are the same in the chart reached by a sequence
of flips, around the same holes. -/
theorem holeSum_tropXChart [Fintype E] (x : E → ℤ) (w : List E) (p : Γ.Hole) :
    (XTropicalPoint.ofCoord (tropXChart Γ x w) : XTropicalPoint (flips Γ w)).holeSum
        (flipsHole Γ w p) =
      (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p := by
  induction w generalizing Γ x with
  | nil => rfl
  | cons k w ih =>
    exact (ih (Γ.flip k) (tropXFlip Γ k x) (flipHole Γ k p)).trans (holeSum_tropXFlip Γ k x p)

end TropicalFlip

section TropicalPoint

open AtlasSanity

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- A tropical point is determined by its coordinates in the chart of `Γ`. -/
theorem ofCoord_coord : XTropicalPoint.ofCoord l.coord = l := by
  have h : tropXChart Γ l.coord = l.chart := funext fun w => (l.chart_eq w).symm
  obtain ⟨x, ch, hv⟩ := l
  simp only at h
  subst h
  rfl

/-- The coordinates in the chart of `Γ` identify the tropical points with the families of
integers on the edges, as the coordinates of any chart of a positive space do for its points
with values in a semifield. -/
theorem coord_bijective :
    Function.Bijective (XTropicalPoint.coord : XTropicalPoint Γ → E → ℤ) :=
  ⟨fun l l' h => by rw [← ofCoord_coord l, ← ofCoord_coord l', h], fun x => ⟨.ofCoord x, rfl⟩⟩

/-- The first chart of the atlas is the chart of `Γ`. -/
theorem chart_nil : l.chart [] = l.coord :=
  l.chart_eq []

/-- **The coordinates of a tropical point in two charts that differ by a flip are related by the
tropical flip**, the formula (12.9) of the source, for the graph of the first of the two
charts. -/
theorem chart_concat (w : List E) (k : E) :
    l.chart (w ++ [k]) = tropXFlip (flips Γ w) k (l.chart w) := by
  rw [l.chart_eq, l.chart_eq]
  exact tropXChart_concat Γ k _ w

/-- The picture (12.9) of the source, with the signs of its displayed formula. When the four
edges around an edge `k` are different, the coordinates of a tropical point in the chart
flipped at `k` are: minus the coordinate for `k`, the coordinate plus `max 0 (l.coord k)` for
the two edges that follow the ends of `k` counterclockwise, and the coordinate minus
`max 0 (- l.coord k)` for the other two. Here the ends at the two vertices of `k` are
`(k, false), p, q` and `(k, true), r, s` counterclockwise. -/
theorem chart_flip_generic (k : E) (h : ¬ Γ.IsLoop k) {p q r s : E × Bool}
    (hp : Γ.rot (k, false) = p) (hq : Γ.rot p = q) (hr : Γ.rot (k, true) = r) (hs : Γ.rot r = s)
    (hne : [p.1, q.1, r.1, s.1].Nodup) :
    l.chart [k] k = - l.coord k ∧
      l.chart [k] p.1 = l.coord p.1 + max 0 (l.coord k) ∧
      l.chart [k] q.1 = l.coord q.1 - max 0 (- l.coord k) ∧
      l.chart [k] r.1 = l.coord r.1 + max 0 (l.coord k) ∧
      l.chart [k] s.1 = l.coord s.1 - max 0 (- l.coord k) := by
  have hc : l.chart [k] = tropXFlip Γ k l.coord := l.chart_eq [k]
  rw [hc]
  exact ⟨tropXFlip_self Γ k h l.coord, tropXFlip_generic Γ k h l.coord hp hq hr hs hne⟩

/-- Two flips at the same edge, one after the other, lead back to the same coordinates. -/
theorem chart_flip_flip (w : List E) (k : E) : l.chart (w ++ [k, k]) = l.chart w := by
  have h1 : w ++ [k, k] = (w ++ [k]) ++ [k] := by simp
  have h2 : flips Γ (w ++ [k]) = (flips Γ w).flip k := by simp [flips]
  rw [h1, chart_concat, chart_concat, h2, tropXFlip_tropXFlip]

/-- The sum of the coordinates of a tropical point is the same in all the charts. -/
theorem sum_chart [Fintype E] (w : List E) : ∑ e, l.chart w e = ∑ e, l.coord e := by
  induction w using List.reverseRecOn with
  | nil => rw [chart_nil]
  | append_singleton w k ih => rw [chart_concat, sum_tropXFlip, ih]

/-- **The orientations of the holes and the weights of the curves that enter them do not depend
on the chart**: the sum (12.13) of the coordinates of a tropical point around a hole is the same
in all the charts of the atlas, each taken on the graph of its chart. -/
theorem holeSum_chart [Fintype E] (w : List E) (p : Γ.Hole) :
    (XTropicalPoint.ofCoord (l.chart w) : XTropicalPoint (flips Γ w)).holeSum
        (flipsHole Γ w p) = l.holeSum p := by
  rw [l.chart_eq]
  exact holeSum_tropXChart Γ l.coord w p

end TropicalPoint

section TropicalExamples

/-- The formula (12.9) of the source on the once-punctured torus, where the flip at the edge `0`
changes the coordinates `(x₀, x₁, x₂)` to `(- x₀, x₁ + 2 max (0, x₀), x₂ - 2 max (0, - x₀))`: in
the chart of the graph flipped at the edge `0` the arc `(1, 0, 0)` has the coordinates
`(-1, 2, 0)`, those of the point `arcOneFlip` with which the canonical function is computed on
the flipped graph, and the arc `(-1, 0, 0)` has the coordinates `(1, 0, -2)`. -/
theorem arcOne_chart : arcOne.chart [0] = arcOneFlip.coord ∧
    arcOneOpp.chart [0] = ![1, 0, -2] := by
  decide

/-- In the chart of the graph flipped at the edge `0` the arc with the coordinates `(-1, 0, 2)`
has the coordinates `(1, 0, 0)`: it is the edge of the flipped triangulation dual to the edge
`0`, and its canonical function is the coordinate of that edge in the flipped chart. -/
theorem flipArc_chart : flipArc.chart [0] = ![1, 0, 0] := by
  decide

/-- The coordinates of the closed curve `(1, -1, 0)` of the once-punctured torus in the charts
reached by flipping the edge `0` and then the edge `1`. -/
theorem loopOne_chart : loopOne.chart [0] = ![-1, 1, 0] ∧ loopOne.chart [0, 1] = ![1, -1, 0] := by
  decide

/-- A family of coordinate vectors that the tropical transition maps do not carry into one
another is not a tropical point: no point of the `X`-space of the once-punctured torus has the
coordinates `(1, 0, 0)` both in the chart of the graph and in the chart flipped at the
edge `0`. -/
theorem not_exists_chart_eq_coord :
    ¬ ∃ l : XTropicalPoint torus, l.coord = ![1, 0, 0] ∧ l.chart [0] = ![1, 0, 0] := by
  rintro ⟨l, h1, h2⟩
  rw [l.chart_eq, h1] at h2
  revert h2
  decide

/-- On the dumbbell graph each circle has one end after and one end before an end of the bridge,
and in the chart flipped at the bridge the coordinate of the bridge is added to the coordinates
of both circles: the tropical form of `AtlasSanity.xAtlas_dumbbell_flip`, where the coordinates
of the circles are multiplied by the coordinate of the bridge. -/
theorem dumbbell_chart (x : Fin 3 → ℤ) :
    (XTropicalPoint.ofCoord x : XTropicalPoint dumbbell).chart [1] =
      ![x 0 + x 1, - x 1, x 2 + x 1] := by
  change tropXFlip dumbbell 1 x = _
  have hl : ¬ dumbbell.IsLoop 1 := by decide
  have h1 : dumbbell.rot (1, false) = (0, false) := by decide
  have h2 : dumbbell.rot (1, true) = (2, false) := by decide
  have h3 : dumbbell.rot (0, false) = (0, true) := by decide
  have h4 : dumbbell.rot (2, false) = (2, true) := by decide
  funext e
  fin_cases e
  · simp only [tropXFlip, if_neg hl, h1, h2, h3, h4]
    simp (config := {decide := true}) only [if_true, if_false]
    change x 0 + (max 0 (x 1) + 0) - (max 0 (-x 1) + 0) = x 0 + x 1
    omega
  · simp [tropXFlip, hl]
  · simp only [tropXFlip, if_neg hl, h1, h2, h3, h4]
    simp (config := {decide := true}) only [if_true, if_false]
    change x 2 + (0 + max 0 (x 1)) - (0 + max 0 (-x 1)) = x 2 + x 1
    omega

end TropicalExamples

section TropicalLimit

open FlipSanity AtlasSanity

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E) {n : E → ℤ}
  {x : E → FractionRing (MvPolynomial E ℤ)} {m : E → ℤ}

/-- **The tropical flip is the tropicalization of the flip of the `X`-space.** If the rational
functions `x e` have the tropical values `m e` at a point, then the functions obtained from
them by the flip (12.11) have the tropical values obtained from `m` by the flip (12.9). -/
theorem hasTropicalValue_tropXFlip (hx : ∀ e, HasTropicalValue n (x e) (m e)) (e : E) :
    HasTropicalValue n (xFlip Γ k x e) (tropXFlip Γ k m e) :=
  hasTropicalValue_xFlip_tropXFlip Γ k hx e

/-- The tropical transition map along a sequence of flips is the tropicalization of the
transition map of the `X`-space along it. -/
theorem hasTropicalValue_tropXChart (hx : ∀ e, HasTropicalValue n (x e) (m e)) (w : List E)
    (e : E) : HasTropicalValue n (xChart Γ x w e) (tropXChart Γ m w e) :=
  hasTropicalValue_xChart_tropXChart Γ w hx e

variable {Γ}

/-- **A tropical point is the family of the tropical values of the coordinates of the
`X`-space**: the coordinate of the edge `e` in the chart `w` of the atlas, a rational function
without subtraction of the coordinates of the chart of `Γ`, has at the point `l.coord` the
tropical value `l.chart w e`. So the transition maps of the tropical points are the
tropicalizations of the transition maps of the atlas `xAtlas Γ`. -/
theorem hasTropicalValue_chart (l : XTropicalPoint Γ) (w : List E) (e : E) :
    HasTropicalValue l.coord (xAtlas Γ w e) (l.chart w e) := by
  rw [l.chart_eq]
  exact hasTropicalValue_tropXChart Γ (fun e => hasTropicalValue_coord e) w e

/-- The coordinates of a tropical point in a chart are the only tropical values of the
coordinates of the chart at the point. -/
theorem hasTropicalValue_iff_eq_chart (l : XTropicalPoint Γ) (w : List E) (e : E) (t : ℤ) :
    HasTropicalValue l.coord (xAtlas Γ w e) t ↔ t = l.chart w e :=
  ⟨fun h => h.unique (hasTropicalValue_chart l w e), fun h => h ▸ hasTropicalValue_chart l w e⟩

end TropicalLimit

section Positivity

open XTropicalPoint

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {K : Type*} [Field K]

omit [DecidableEq E] in
/-- The term of a corner is a Laurent monomial in the coordinates. -/
theorem cornerTerm_mem_closure (a : E → K) (s : (E × Bool) × ℤ) :
    cornerTerm Γ a s ∈ Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹) := by
  have h : ∀ e f g : E, a e / (a f * a g) ∈
      Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹) := fun e f g => by
    rw [div_eq_mul_inv, mul_inv]
    exact mul_mem (Subsemiring.subset_closure (Or.inl ⟨e, rfl⟩))
      (mul_mem (Subsemiring.subset_closure (Or.inr ⟨f, rfl⟩))
        (Subsemiring.subset_closure (Or.inr ⟨g, rfl⟩)))
  unfold cornerTerm
  split_ifs
  · exact h _ _ _
  · exact h _ _ _

/-- The transport along the pieces of a leaf has its entries in the semiring generated by the
coordinates and their inverses, and so has a crossing. -/
theorem transport_mem (l : XTropicalPoint Γ) (a : E → K) (s : (E × Bool) × ℤ) (n : ℕ) :
    l.transport a s n ∈
        (Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹)).matrix ∧
      ∀ e, aCross a e ∈
        (Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹)).matrix := by
  have hX : ∀ e : E, aCross a e ∈
      (Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹)).matrix := fun e =>
    mem_matrix_of _ (zero_mem _) (Subsemiring.subset_closure (Or.inl ⟨e, rfl⟩))
      (Subsemiring.subset_closure (Or.inr ⟨e, rfl⟩)) (zero_mem _)
  refine ⟨list_prod_mem fun M hM => ?_, hX⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hM
  refine mul_mem ?_ (mem_matrix_of _ (one_mem _) (zero_mem _) (cornerTerm_mem_closure a _)
    (one_mem _))
  split_ifs
  · exact hX _
  · exact one_mem _

variable [Fintype E] (l : XTropicalPoint Γ)

/-- The function of the curves of a tropical point is a sum of Laurent monomials in the
coordinates of the point of the `A`-space at which it is taken. -/
theorem curveValue_mem_closure (a : E → K) :
    l.curveValue a ∈ Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹) := by
  classical
  refine mul_mem (prod_mem fun p hp => ?_) (prod_mem fun p hp => ?_)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hp
    exact trace_mem _ (pow_mem (transport_mem l a _ _).1 _)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hp
    exact mul_mem (transport_mem l a _ _).1 ((transport_mem l a s 0).2 _) 0 1

/-- **Theorem 12.2 of the source, statement 2, in the chart of the graph.** For every ribbon
graph and every tropical point of the `X`-space, the canonical function is a Laurent polynomial
with natural coefficients in the coordinates of the chart of the graph: a good positive Laurent
polynomial for the atlas that has this chart alone. -/
theorem canonicalX_mem_goodPositive :
    canonicalX Γ l ∈ goodPositive fun _ : Unit => aAtlas Γ [] := by
  unfold goodPositive
  split_ifs
  · rw [Subsemiring.mem_iInf]
    intro _
    rw [AtlasSanity.aAtlas_nil, canonicalX_eq_curveValue_mul]
    exact mul_mem (curveValue_mem_closure l coord) (prod_mem fun p _ =>
      pow_mem (PositiveSpaceSanity.horocycleLength_mem_closure Γ coord p) _)
  · exact Subsemiring.mem_top _

end Positivity

section Values

open XTropicalPoint

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {v : E → ℚ}

omit [DecidableEq E] in
/-- The term of a corner at a point with positive coordinates. -/
theorem hasPositiveValue_cornerTerm (hv : ∀ e, 0 < v e) (s : (E × Bool) × ℤ) :
    HasPositiveValue v (cornerTerm Γ coord s) (cornerTerm Γ v s) := by
  have h := fun e => hasPositiveValue_X e (hv e)
  unfold cornerTerm
  split_ifs
  · exact (h _).div ((h _).mul (h _))
  · exact (h _).div ((h _).mul (h _))

variable (l : XTropicalPoint Γ)

/-- The transport along pieces of a leaf closed by a crossing, at a point with positive
coordinates: its entries are zero or have positive values, and its second column is not zero. -/
theorem transport_value (hv : ∀ e, 0 < v e) (n : ℕ) :
    ∀ s : (E × Bool) × ℤ,
      (∀ i j, ZeroOrValue v ((l.transport coord s n * aCross coord (l.next^[n] s).1.1) i j)
        ((l.transport v s n * aCross v (l.next^[n] s).1.1) i j)) ∧
      (0 < (l.transport v s n * aCross v (l.next^[n] s).1.1) 0 1 ∨
        0 < (l.transport v s n * aCross v (l.next^[n] s).1.1) 1 1) ∧
      (l.IsSwitch s → 0 < (l.transport v s n * aCross v (l.next^[n] s).1.1) 0 1) := by
  have h := fun e => hasPositiveValue_X e (hv e)
  have hX : ∀ (e : E) i j, ZeroOrValue v (aCross coord e i j) (aCross v e i j) := fun e i j => by
    fin_cases i <;> fin_cases j
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (h e)
    · exact Or.inr (h e).inv
    · exact Or.inl ⟨rfl, rfl⟩
  have hmul : ∀ {M M' : Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial E ℤ))}
      {N N' : Matrix (Fin 2) (Fin 2) ℚ}, (∀ i j, ZeroOrValue v (M i j) (N i j)) →
      (∀ i j, ZeroOrValue v (M' i j) (N' i j)) →
      ∀ i j, ZeroOrValue v ((M * M') i j) ((N * N') i j) := fun hM hM' i j => by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    exact ((hM i 0).mul (hM' 0 j)).add ((hM i 1).mul (hM' 1 j))
  induction n with
  | zero =>
    intro s
    simp only [transport_zero, one_mul, Function.iterate_zero, id_eq]
    exact ⟨hX _, Or.inl (hv _), fun _ => hv _⟩
  | succ n ih =>
    intro s
    obtain ⟨e1, e2, -⟩ := ih (l.next s)
    simp only [transport_succ', Function.iterate_succ_apply]
    rw [mul_assoc, mul_assoc]
    have hC : ∀ i j, ZeroOrValue v (aCorner (cornerTerm Γ coord s) i j)
        (aCorner (cornerTerm Γ v s) i j) := fun i j => by
      fin_cases i <;> fin_cases j
      · exact Or.inr hasPositiveValue_one
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (hasPositiveValue_cornerTerm hv s)
      · exact Or.inr hasPositiveValue_one
    have hc := (hasPositiveValue_cornerTerm (Γ := Γ) hv s).pos
    generalize l.transport coord (l.next s) n * aCross coord (l.next^[n] (l.next s)).1.1 = M
      at e1 ⊢
    generalize l.transport v (l.next s) n * aCross v (l.next^[n] (l.next s)).1.1 = N at e1 e2 ⊢
    have n0 := (e1 0 1).nonneg
    have n1 := (e1 1 1).nonneg
    have hlow : 0 < cornerTerm Γ v s * N 0 1 + N 1 1 := by
      rcases e2 with e2 | e2
      · exact add_pos_of_pos_of_nonneg (mul_pos hc e2) n1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le n0) e2
    unfold XTropicalPoint.stepMatrix
    by_cases hs : l.IsSwitch s
    · rw [if_pos hs, if_pos hs]
      have h01 : 0 < (aCross v s.1.1 * aCorner (cornerTerm Γ v s) * N) 0 1 := by
        have := mul_pos (hv s.1.1) hlow
        simpa [Matrix.mul_apply, Fin.sum_univ_two, aCross, aCorner, mul_add, mul_assoc] using this
      exact ⟨hmul (hmul (hX _) hC) e1, Or.inl h01, fun _ => h01⟩
    · rw [if_neg hs, if_neg hs, one_mul, one_mul]
      refine ⟨hmul hC e1, Or.inr ?_, fun h' => absurd h' hs⟩
      simpa [Matrix.mul_apply, Fin.sum_univ_two, aCorner] using hlow

/-- The transport along pieces of a leaf at a point with positive coordinates, with the values of
its diagonal positive. -/
theorem matrixValue_pathMatrix_turns (hv : ∀ e, 0 < v e) (r : List (E × Bool)) :
    MatrixValue v (pathMatrix Γ (aLeftStep Γ coord) (aRightStep Γ coord) r)
      (pathMatrix Γ (aLeftStep Γ v) (aRightStep Γ v) r) := by
  have h := fun e => hasPositiveValue_X e (hv e)
  exact matrixValue_pathMatrix Γ
    (fun d => MatrixValue.of hasPositiveValue_one (Or.inl ⟨rfl, rfl⟩)
      (Or.inr ((h _).div ((h _).mul (h _)))) hasPositiveValue_one)
    (fun d => MatrixValue.of ((h _).div (h _)) (Or.inr (h _)) (Or.inl ⟨rfl, rfl⟩) ((h _).div (h _)))
    r

variable [Fintype E]

/-- **The canonical function is defined and positive on the positive part of the `A`-space.**
At every point with positive rational coordinates in the chart of the graph, the rational
function `canonicalX Γ l` has a value, this value is given by the same products of matrices of
numbers, and it is positive. -/
theorem hasPositiveValue_canonicalX (hv : ∀ e, 0 < v e) :
    HasPositiveValue v (canonicalX Γ l) (l.value v) := by
  classical
  have h := fun e => hasPositiveValue_X e (hv e)
  obtain ⟨u, hu, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun s => routeClass (l.route s)) (l.closed : Set ((E × Bool) × ℤ))
    (l.closed.image fun s => routeClass (l.route s)) (by
      rw [Finset.coe_image]
      exact Set.surjOn_image _ _)
  obtain ⟨w, hw, hwinj, hwimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun s => s(s, l.rev (l.lastSwitch s))) (l.initial : Set ((E × Bool) × ℤ))
    (l.initial.image fun s => s(s, l.rev (l.lastSwitch s))) (by
      rw [Finset.coe_image]
      exact Set.surjOn_image _ _)
  have hu' : u ⊆ l.closed := fun s hs => hu hs
  have hw' : w ⊆ l.initial := fun s hs => hw hs
  have c1 := fun dec => prod_image_pair dec (s := l.closed) (u := u)
    (fun s => routeClass (l.route s))
    (fun s => Matrix.trace
      (l.transport coord s (Function.minimalPeriod l.next s) ^ l.mult s))
    (fun x hx y hy hxy => by
      obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l coord coord_ne_zero hx hy hxy
      rw [h1]
      exact h2 _) hu' hinj himg
  have c2 := fun dec => prod_image_pair dec (s := l.closed) (u := u)
    (fun s => routeClass (l.route s))
    (fun s => Matrix.trace (l.transport v s (Function.minimalPeriod l.next s) ^ l.mult s))
    (fun x hx y hy hxy => by
      obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l v (fun e => (hv e).ne') hx hy hxy
      rw [h1]
      exact h2 _) hu' hinj himg
  have c3 := fun dec => prod_image_pair dec (s := l.initial) (u := w)
    (fun s => s(s, l.rev (l.lastSwitch s)))
    (fun s => (l.transport coord s (l.lastTime s) * aCross coord (l.lastSwitch s).1.1) 0 1)
    (fun _ _ _ hy hxy => arc_eq_of_name_eq l coord hy hxy) hw' hwinj hwimg
  have c4 := fun dec => prod_image_pair dec (s := l.initial) (u := w)
    (fun s => s(s, l.rev (l.lastSwitch s)))
    (fun s => (l.transport v s (l.lastTime s) * aCross v (l.lastSwitch s).1.1) 0 1)
    (fun _ _ _ hy hxy => arc_eq_of_name_eq l v hy hxy) hw' hwinj hwimg
  have hα := PositiveSpaceSanity.hasPositiveValue_horocycleLength Γ h
  rw [canonicalX_eq_curveValue_mul,
    value_eq_curveValue_mul l v (fun e => (hv e).ne') (fun p => (hα p).pos.ne')]
  refine HasPositiveValue.mul ?_ (HasPositiveValue.prod fun p _ => (hα p).pow _)
  unfold XTropicalPoint.curveValue
  rw [c1, c2, c3, c4]
  refine (HasPositiveValue.prod fun s hs => ?_).mul (HasPositiveValue.prod fun s hs => ?_)
  · rw [trace_transport_eq l coord (fun d _ => coord_ne_zero _) (hu' hs),
      trace_transport_eq l v (fun d _ => (hv d.1).ne') (hu' hs)]
    exact ((matrixValue_pathMatrix_turns hv _).pow _).hasPositiveValue_trace
  · obtain ⟨e1, -, e3⟩ := transport_value l hv (l.lastTime s) s
    exact (e1 0 1).value (e3 ((mem_initial_iff l s).1 (hw' hs)).1)

/-- The canonical function of a tropical point of the `X`-space is not zero. -/
theorem canonicalX_ne_zero : canonicalX Γ l ≠ 0 :=
  (hasPositiveValue_canonicalX l (v := fun _ => 1) fun _ => one_pos).ne_zero

/-- The value of the canonical function at a point with positive rational coordinates is
positive. -/
theorem value_pos (hv : ∀ e, 0 < v e) : 0 < l.value v :=
  (hasPositiveValue_canonicalX l hv).pos

end Values

section Projection

open AtlasSanity XTropicalPoint

variable {E K : Type*} [Field K] (Γ : TrivalentRibbonGraph E) (a : E → K)

/-- After a right turn, the next edge end at the vertex is the one of the left turn. -/
theorem rot_right (d : E × Bool) : Γ.rot (Γ.right d) = Γ.left d := by
  apply Γ.rot.injective
  rw [rot_left, right_apply, Γ.rot_rot_rot]

/-- The projection of the edge of an oriented edge `d`, in terms of the edges around its two
ends. -/
theorem toX_fst (d : E × Bool) :
    toX Γ a d.1 = a (Γ.rot d).1 * a (Γ.right d).1 /
      (a (Γ.rot (Γ.rot d)).1 * a (Γ.left d).1) := by
  have hl : Γ.left d = Γ.rot (Γ.rot (otherEnd d)) := by
    rw [← right_apply, rot_right]
  rw [hl, right_apply]
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · simp only [toX, otherEnd]
    change _ = a (Γ.rot (e, true)).1 * a (Γ.rot (e, false)).1 /
      (a (Γ.rot (Γ.rot (e, true))).1 * a (Γ.rot (Γ.rot (e, false))).1)
    ring

/-- The change of frames at the oriented edge `d` between the transport of the `A`-space and
the monodromy of the `X`-space at the image point. -/
def gauge (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; a (Γ.rot (Γ.rot d)).1 / (a (Γ.rot d).1 * a d.1), 0]

/-- The matrix of a left turn of the `A`-space is, in the changed frames, the matrix of a left
turn of the `X`-space at the image point. -/
theorem gauge_mul_aLeftStep (ha : ∀ e, a e ≠ 0) (d : E × Bool) :
    gauge Γ a d * aLeftStep Γ a d = xLeftStep (toX Γ a) d * gauge Γ a (Γ.left d) := by
  have h1 : Γ.rot (Γ.left d) = otherEnd d := rot_left Γ d
  have h2 : Γ.rot (otherEnd d) = Γ.right d := rfl
  have h3 : (otherEnd d).1 = d.1 := rfl
  have h0 := ha d.1
  have hl := ha (Γ.left d).1
  have hr := ha (Γ.right d).1
  have hp := ha (Γ.rot d).1
  have hq := ha (Γ.rot (Γ.rot d)).1
  unfold gauge aLeftStep xLeftStep
  rw [h1, h2, h3, toX_fst]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp
    field_simp
  · simp

/-- The matrix of a right turn of the `A`-space is, in the changed frames, a multiple of the
matrix of a right turn of the `X`-space at the image point. -/
theorem gauge_mul_aRightStep (ha : ∀ e, a e ≠ 0) (d : E × Bool) :
    gauge Γ a d * aRightStep Γ a d =
      (a (Γ.right d).1 / a d.1) • (xRightStep (toX Γ a) d * gauge Γ a (Γ.right d)) := by
  have h1 : Γ.rot (Γ.right d) = Γ.left d := rot_right Γ d
  have h2 : Γ.rot (Γ.left d) = otherEnd d := rot_left Γ d
  have h3 : (otherEnd d).1 = d.1 := rfl
  have h0 := ha d.1
  have hl := ha (Γ.left d).1
  have hr := ha (Γ.right d).1
  have hp := ha (Γ.rot d).1
  have hq := ha (Γ.rot (Γ.rot d)).1
  unfold gauge aRightStep xRightStep
  rw [h1, h2, h3, toX_fst]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp
    field_simp
  · simp
    field_simp

variable [DecidableEq E]

/-- The transport of the `A`-space along a path without backtracking is, in the changed frames
at its two ends, a multiple of the monodromy of the `X`-space at the image point. -/
theorem gauge_mul_pathMatrix (ha : ∀ e, a e ≠ 0) (d : E × Bool) (p : List (E × Bool))
    (hp : List.IsChain (IsTurn Γ) (d :: p)) :
    ∃ c : K, gauge Γ a d * pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: p) =
      c • (pathMatrix Γ (xLeftStep (toX Γ a)) (xRightStep (toX Γ a)) (d :: p) *
        gauge Γ a ((d :: p).getLast (List.cons_ne_nil d p))) := by
  induction p generalizing d with
  | nil => exact ⟨1, by simp [pathMatrix]⟩
  | cons d' p ih =>
    obtain ⟨hdd', hp'⟩ := List.isChain_cons_cons.1 hp
    obtain ⟨c, hc⟩ := ih d' hp'
    rw [List.getLast_cons (List.cons_ne_nil d' p)]
    rcases hdd' with rfl | rfl
    · refine ⟨c, ?_⟩
      rw [pathMatrix, pathMatrix, if_pos rfl, if_pos rfl, ← mul_assoc, gauge_mul_aLeftStep Γ a ha,
        mul_assoc, hc, Matrix.mul_smul, mul_assoc]
    · refine ⟨a (Γ.right d).1 / a d.1 * c, ?_⟩
      rw [pathMatrix, pathMatrix, if_neg (left_ne_right Γ d).symm,
        if_neg (left_ne_right Γ d).symm, ← mul_assoc, gauge_mul_aRightStep Γ a ha,
        Matrix.smul_mul, mul_assoc, hc, Matrix.mul_smul, smul_smul, mul_assoc]

/-- The transport of the `A`-space along a path has determinant one. -/
theorem det_aPathMatrix (ha : ∀ e, a e ≠ 0) (p : List (E × Bool)) :
    (pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) p).det = 1 := by
  induction p with
  | nil => simp [pathMatrix]
  | cons d p ih =>
    cases p with
    | nil => simp [pathMatrix]
    | cons d' p =>
      have h0 := ha d.1
      have hr := ha (Γ.right d).1
      rw [pathMatrix, Matrix.det_mul, ih, mul_one]
      split_ifs
      · simp [aLeftStep, Matrix.det_fin_two]
      · simp [aRightStep, Matrix.det_fin_two]
        field_simp

/-- The determinant of the monodromy of the `X`-space along a path is the product of the
inverses of the coordinates of the edges that the path runs along before its turns. -/
theorem det_xPathMatrix (x : E → K) (p : List (E × Bool)) :
    (pathMatrix Γ (xLeftStep x) (xRightStep x) p).det =
      (p.dropLast.map fun d => (x d.1)⁻¹).prod := by
  induction p with
  | nil => simp [pathMatrix]
  | cons d p ih =>
    cases p with
    | nil => simp [pathMatrix]
    | cons d' p =>
      rw [pathMatrix, Matrix.det_mul, ih, List.dropLast_cons_cons, List.map_cons, List.prod_cons]
      congr 1
      split_ifs <;> simp [xLeftStep, xRightStep, Matrix.det_fin_two]

/-- **Theorem 12.2 of the source, statement 4, along a closed path.** For every closed path
without backtracking on a ribbon graph and every point `a` of the `A`-space with non-zero
coordinates, the transport of the `A`-space along the path and the monodromy of the `X`-space
along the path at the image of `a` under the projection are the same up to a change of frames
and a factor `c`: the traces of their `k`-th powers differ by the factor `c ^ k`, and `c ^ 2` is
the product of the `X`-coordinates of the image along the path, so that `c ^ k` is the value at
the image of the monomial of the curve with weight `k` as an `A`-lamination. -/
theorem trace_aLoopMatrix_eq (ha : ∀ e, a e ≠ 0) (r : List (E × Bool))
    (hr : List.IsChain (IsTurn Γ) (r ++ r.take 1)) :
    ∃ c : K, c ^ 2 = (r.map fun d => toX Γ a d.1).prod ∧ ∀ k : ℕ,
      Matrix.trace (loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) r ^ k) =
        c ^ k * Matrix.trace
          (loopMatrix Γ (xLeftStep (toX Γ a)) (xRightStep (toX Γ a)) r ^ k) := by
  cases r with
  | nil => exact ⟨1, by simp, fun k => by simp [loopMatrix, pathMatrix]⟩
  | cons d r =>
    have hloop : ∀ L R : E × Bool → Matrix (Fin 2) (Fin 2) K,
        loopMatrix Γ L R (d :: r) = pathMatrix Γ L R (d :: (r ++ [d])) := fun L R => by
      unfold loopMatrix
      simp
    obtain ⟨c, hc⟩ := gauge_mul_pathMatrix Γ a ha d (r ++ [d]) (by simpa using hr)
    have hlast : (d :: (r ++ [d])).getLast (List.cons_ne_nil _ _) = d := by simp
    rw [hlast, ← hloop, ← hloop] at hc
    obtain ⟨ρ, hρ, hg⟩ : ∃ ρ : K, ρ ≠ 0 ∧ gauge Γ a d = !![0, 1; ρ, 0] :=
      ⟨_, div_ne_zero (ha _) (mul_ne_zero (ha _) (ha _)), rfl⟩
    let u : (Matrix (Fin 2) (Fin 2) K)ˣ :=
      ⟨!![0, 1; ρ, 0], !![0, ρ⁻¹; 1, 0],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [hρ],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [hρ]⟩
    have hu : (u : Matrix (Fin 2) (Fin 2) K) = gauge Γ a d := hg.symm
    have hA : loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: r) =
        c • (((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) *
          loopMatrix Γ (xLeftStep (toX Γ a)) (xRightStep (toX Γ a)) (d :: r) * u) := by
      rw [hu, mul_assoc, ← Matrix.mul_smul, ← hc, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    refine ⟨c, ?_, fun k => ?_⟩
    · have hdet := congrArg Matrix.det hc
      have hx : ∀ e, toX Γ a e ≠ 0 := fun e =>
        div_ne_zero (mul_ne_zero (ha _) (ha _)) (mul_ne_zero (ha _) (ha _))
      have hprod : (List.map (fun d => toX Γ a d.1) (d :: r)).prod ≠ 0 :=
        List.prod_ne_zero fun h => by
          obtain ⟨d', -, hd'⟩ := List.mem_map.1 h
          exact hx _ hd'
      have hdg : (gauge Γ a d).det ≠ 0 := by
        rw [hg]
        simp [Matrix.det_fin_two, hρ]
      have h1 : (d :: (r ++ [d])).dropLast = d :: r := by
        rw [← List.cons_append, List.dropLast_concat]
      have h2 : (List.map (fun d => (toX Γ a d.1)⁻¹) (d :: r)).prod =
          ((List.map (fun d => toX Γ a d.1) (d :: r)).prod)⁻¹ := by
        rw [List.prod_inv, List.map_map]
        rfl
      rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin, hloop, hloop,
        det_aPathMatrix Γ a ha, det_xPathMatrix, mul_one, h1, h2] at hdet
      field_simp at hdet
      exact hdet.symm
    · rw [hA, smul_pow, Units.conj_pow', Matrix.trace_smul, Matrix.trace_units_conj',
        smul_eq_mul]

/-- **Theorem 12.2 of the source, statement 4, for a closed curve of even weight.** Along every
closed path without backtracking, the trace of the `2 k`-th power of the transport of the
`A`-space at `a` is the trace of the `2 k`-th power of the monodromy of the `X`-space at the
image of `a` times the `k`-th power of the product of the `X`-coordinates along the path. For
the path of a closed curve these are the factor of the curve with weight `2 k` in the value of
`canonicalX` at `a` and, with the monomial of the curve, in the value of `canonicalA` at the
image of `a`. -/
theorem trace_aLoopMatrix_pow_two_mul (ha : ∀ e, a e ≠ 0) (r : List (E × Bool))
    (hr : List.IsChain (IsTurn Γ) (r ++ r.take 1)) (k : ℕ) :
    Matrix.trace (loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) r ^ (2 * k)) =
      (r.map fun d => toX Γ a d.1).prod ^ k * Matrix.trace
        (loopMatrix Γ (xLeftStep (toX Γ a)) (xRightStep (toX Γ a)) r ^ (2 * k)) := by
  obtain ⟨c, hc, h⟩ := trace_aLoopMatrix_eq Γ a ha r hr
  rw [h, pow_mul, hc]

end Projection

section TropicalProjection

open AtlasSanity

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The tropical form of the projection `toX` of the `A`-space to the `X`-space in the chart
of `Γ`: the sum of the coordinates of the two edges whose ends follow the two ends of the edge
minus the sum of the coordinates of the two edges whose ends precede them. -/
def tropToX (a : E → ℤ) : E → ℤ := fun e =>
  a (Γ.rot (e, false)).1 + a (Γ.rot (e, true)).1 -
    (a (Γ.rot (Γ.rot (e, false))).1 + a (Γ.rot (Γ.rot (e, true))).1)

omit [DecidableEq E] in
/-- The tropical projection is the tropicalization of the projection. -/
theorem hasTropicalValue_toX {n : E → ℤ} {a : E → FractionRing (MvPolynomial E ℤ)} {m : E → ℤ}
    (ha : ∀ e, HasTropicalValue n (a e) (m e)) (e : E) :
    HasTropicalValue n (toX Γ a e) (tropToX Γ m e) :=
  ((ha _).mul (ha _)).div ((ha _).mul (ha _))

variable [Fintype E]

/-- The image of a tropical point of the `A`-space under the projection to the `X`-space: the
tropical point of the `X`-space whose coordinates in the chart of `Γ` are the tropical
projection of the coordinates of the point. -/
def proj (l : ATropicalPoint Γ) : XTropicalPoint Γ :=
  .ofCoord (tropToX Γ l.coord)

/-- **The projection of the tropical points is the same in all the charts.** In every chart of
the atlas of the `X`-space, the coordinates of the image of a tropical point of the `A`-space
are the tropical projection of the coordinates of the point in the corresponding charts of the
atlas of the `A`-space, whatever the set of holes at which the decorations are rescaled. -/
theorem proj_chart (l : ATropicalPoint Γ) (σ : Finset Γ.Hole) (w : List E) :
    (proj Γ l).chart w = tropToX (flips Γ w) (l.chart (σ, w)) := by
  funext e
  have h1 : HasTropicalValue l.coord (toX (flips Γ w) (extendedChart Γ (σ, w)) e)
      (tropToX (flips Γ w) (l.chart (σ, w)) e) :=
    hasTropicalValue_toX (flips Γ w)
      (fun e => CanonicalASanity.hasTropicalValue_chart l (σ, w) e) e
  have h2 : HasTropicalValue l.coord (xChart Γ (toX Γ coord) w e)
      (tropXChart Γ (tropToX Γ l.coord) w e) :=
    hasTropicalValue_tropXChart Γ
      (fun e => hasTropicalValue_toX Γ (fun e => hasTropicalValue_coord e) e) w e
  rw [toX_extendedChart] at h1
  rw [(proj Γ l).chart_eq]
  exact h2.unique h1

omit [DecidableEq E] [Fintype E] in
/-- The tropical projection of the edge of an oriented edge `d`, in terms of the edges around
its two ends. -/
theorem tropToX_fst (a : E → ℤ) (d : E × Bool) :
    tropToX Γ a d.1 = a (Γ.rot d).1 - a (Γ.rot (Γ.rot d)).1 +
      (a (Γ.right d).1 - a (Γ.left d).1) := by
  have hl : Γ.left d = Γ.rot (Γ.rot (otherEnd d)) := by
    rw [← right_apply, rot_right]
  rw [hl, right_apply]
  obtain ⟨e, b⟩ := d
  cases b
  · change tropToX Γ a e = a (Γ.rot (e, false)).1 - a (Γ.rot (Γ.rot (e, false))).1 +
      (a (Γ.rot (e, true)).1 - a (Γ.rot (Γ.rot (e, true))).1)
    unfold tropToX
    ring
  · change tropToX Γ a e = a (Γ.rot (e, true)).1 - a (Γ.rot (Γ.rot (e, true))).1 +
      (a (Γ.rot (e, false)).1 - a (Γ.rot (Γ.rot (e, false))).1)
    unfold tropToX
    ring

/-- **The image of the projection has no curve that enters a hole.** The sum of the coordinates
of the image of a tropical point of the `A`-space around every hole is zero, so the lamination
of the image consists of closed curves: the tropical form of the fact that the monodromy around
a hole is unipotent on the image of the `A`-space. -/
theorem holeSum_proj (l : ATropicalPoint Γ) (p : Γ.Hole) : (proj Γ l).holeSum p = 0 := by
  have h1 : ∑ d : E × Bool, (if Γ.hole d = p then
      l.coord (Γ.rot d).1 - l.coord (Γ.rot (Γ.rot d)).1 else 0) =
      ∑ d : E × Bool, if Γ.hole d = p then l.coord d.1 - l.coord (Γ.right d).1 else 0 := by
    rw [← Equiv.sum_comp Γ.left]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hole_left, rot_left, ← right_apply]
    rfl
  have h2 : ∑ d : E × Bool, (if Γ.hole d = p then l.coord (Γ.left d).1 else 0) =
      ∑ d : E × Bool, if Γ.hole d = p then l.coord d.1 else 0 := by
    rw [← Equiv.sum_comp Γ.left (fun d => if Γ.hole d = p then l.coord d.1 else 0)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hole_left]
  have h3 : (proj Γ l).holeSum p =
      ∑ d : E × Bool, (if Γ.hole d = p then
        l.coord (Γ.rot d).1 - l.coord (Γ.rot (Γ.rot d)).1 else 0) +
      (∑ d : E × Bool, (if Γ.hole d = p then l.coord (Γ.right d).1 else 0) -
        ∑ d : E × Bool, if Γ.hole d = p then l.coord (Γ.left d).1 else 0) := by
    unfold XTropicalPoint.holeSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    change (if Γ.hole d = p then tropToX Γ l.coord d.1 else 0) = _
    rw [tropToX_fst]
    split_ifs <;> ring
  have h4 : ∑ d : E × Bool, (if Γ.hole d = p then l.coord d.1 - l.coord (Γ.right d).1 else 0) =
      ∑ d : E × Bool, (if Γ.hole d = p then l.coord d.1 else 0) -
        ∑ d : E × Bool, if Γ.hole d = p then l.coord (Γ.right d).1 else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  rw [h3, h1, h4, h2]
  ring

variable {K : Type*} [Field K]

/-- **Theorem 12.2 of the source, statement 4, for the loops around the holes**, on every
ribbon graph: the value of the loops of weight `t` around all the holes, as an `A`-lamination,
at the image of a point `a` of the `A`-space is the value at `a` of their image under the
projection of the tropical points. Both are `1`: the image is the empty lamination, and the
monodromy around a hole is unipotent on the image of the `A`-space. -/
theorem value_toX_const (t : ℤ) (a : E → K) (ha : ∀ e, a e ≠ 0) :
    (.ofCoord fun _ => t : ATropicalPoint Γ).value (toX Γ a) =
      (proj Γ (.ofCoord fun _ => t)).value a := by
  have h1 : proj Γ (.ofCoord fun _ => t) = (.ofCoord 0 : XTropicalPoint Γ) := by
    unfold proj
    congr 1
    funext e
    simp [tropToX, ATropicalPoint.ofCoord]
  rw [h1, value_of_nonneg _ (fun e => le_rfl) a]
  unfold ATropicalPoint.value
  rw [strands_const]
  simp only [Finset.image_empty, Finset.prod_empty, mul_one, XTropicalPoint.ofCoord,
    Pi.zero_apply, zpow_zero, Finset.prod_const_one, ATropicalPoint.ofCoord]
  rw [Finset.prod_zpow, prod_toX Γ a ha, one_zpow]

/-- **Theorem 12.2 of the source, statement 4, on the once-punctured torus**, for the closed
curve along the edges `0` and `1` with weight two: its value as an `A`-lamination at the image
of a point `a` of the `A`-space is the value at `a` of its image under the projection of the
tropical points, the same curve as an `X`-lamination. -/
theorem weightTwo_value_toX (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) :
    CanonicalASanity.weightTwo.value (toX torus a) =
      (proj torus CanonicalASanity.weightTwo).value a := by
  have hp : proj torus CanonicalASanity.weightTwo = loopTwo := by
    unfold proj loopTwo
    congr 1
    funext e
    fin_cases e <;> rfl
  have hx : toX torus a = ![(a 1 / a 2) ^ 2, (a 2 / a 0) ^ 2, (a 0 / a 1) ^ 2] := by
    funext e
    rw [toX_torus]
    fin_cases e <;> rfl
  rw [hp, hx, weightTwo_value_p a h0 h1 h2, loopTwo_value a h0 h1]

end TropicalProjection

section HoleInvolutions

open XTropicalPoint

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- A homomorphism of fields commutes with the transport along a leaf. -/
theorem map_transport {K L : Type*} [Field K] [Field L] (f : K →+* L) (a : E → K)
    (s : (E × Bool) × ℤ) (n : ℕ) :
    f.mapMatrix (l.transport a s n) = l.transport (f ∘ a) s n := by
  unfold XTropicalPoint.transport
  rw [map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  obtain ⟨v, hv⟩ : ∃ v, v = l.next^[i] s := ⟨_, rfl⟩
  rw [Function.comp_apply, ← hv]
  unfold XTropicalPoint.stepMatrix
  rw [map_mul]
  congr 1
  · split_ifs
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [XTropicalPoint.aCross]
    · exact map_one _
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [XTropicalPoint.aCorner, XTropicalPoint.cornerTerm, apply_ite f]

variable [Fintype E]

/-- A homomorphism of fields commutes with the function of the curves. -/
theorem map_curveValue {K L : Type*} [Field K] [Field L] (f : K →+* L) (a : E → K) :
    f (l.curveValue a) = l.curveValue (f ∘ a) := by
  classical
  have himage : ∀ {N : Type _} (S : Finset ((E × Bool) × ℤ)) (name : (E × Bool) × ℤ → N)
      (v : (E × Bool) × ℤ → K) (v' : (E × Bool) × ℤ → L), (∀ s, v' s = f (v s)) →
      f (∏ p ∈ S.image fun s => (name s, v s), p.2) =
        ∏ p ∈ S.image fun s => (name s, v' s), p.2 := by
    intro N S name v v' hv
    have e : (S.image fun s => (name s, v' s)) =
        (S.image fun s => (name s, v s)).image (Prod.map id f) := by
      simp [Finset.image_image, Function.comp_def, hv]
    rw [e, map_prod]
    exact (Finset.prod_image (f := Prod.snd) (g := Prod.map id f) fun x _ y _ h =>
      Prod.ext (congrArg Prod.fst h :) (f.injective (congrArg Prod.snd h :))).symm
  unfold XTropicalPoint.curveValue
  rw [map_mul]
  congr 1
  · convert himage _ _ _ _ fun s => ?_
    rw [← map_transport, ← map_pow]
    exact (AddMonoidHom.map_trace f _).symm
  · convert himage _ _ _ _ fun s => ?_
    have h : XTropicalPoint.aCross (f ∘ a) (l.lastSwitch s).1.1 =
        f.mapMatrix (XTropicalPoint.aCross a (l.lastSwitch s).1.1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [XTropicalPoint.aCross]
    rw [← map_transport, h, ← map_mul]
    rfl

/-- **The canonical map is defined by equivariance under the involutions of the holes.** The
canonical function of every lamination is the image, under the involutions of the `A`-space at the
holes with the orientation opposite to that of the surface, of the function of its curves. -/
theorem canonicalX_eq_decorationInvolution :
    canonicalX Γ l = decorationInvolution Γ l.reversedHoles (l.curveValue coord) := by
  refine Eq.trans ?_ (map_curveValue l (rescaleSubst Γ l.reversedHoles) coord).symm
  exact congrArg l.curveValue (funext fun e => (rescaleSubst_coord Γ l.reversedHoles e).symm)

end HoleInvolutions

section ReversedArc

open XTropicalPoint

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- An oriented edge along the edge of `x` is `x` if the hole on its left is not the one on the
right of `x`. -/
theorem eq_of_fst_eq_of_hole_ne {c x : E × Bool} (h : c.1 = x.1)
    (hne : Γ.hole c ≠ Γ.hole (otherEnd x)) : c = x := by
  obtain ⟨e, b⟩ := c
  obtain ⟨e', b'⟩ := x
  obtain rfl : e = e' := h
  cases b <;> cases b' <;> first | rfl | exact absurd rfl hne

/-- The left turn after running backwards along the edge to the left leads to the edge to the
right. -/
theorem left_otherEnd_left (d : E × Bool) : Γ.left (otherEnd (Γ.left d)) = Γ.right d := by
  refine Γ.rot.injective ?_
  rw [rot_left, otherEnd_otherEnd, rot_right]

/-- The two other edges at the vertex to which an edge with different holes on its two sides
runs are different. -/
theorem right_fst_ne_left_fst {d : E × Bool} (hd : Γ.hole d ≠ Γ.hole (otherEnd d)) :
    (Γ.right d).1 ≠ (Γ.left d).1 := fun h =>
  left_ne_right Γ d (eq_of_fst_eq_of_hole_ne (Γ := Γ) h.symm (by
    rw [hole_left, hole_otherEnd_right]
    exact hd))

variable [DecidableEq E]

variable (Γ) in
/-- The lamination that consists of the edge of the dual triangulation across the edge `d`, with
the orientation opposite to that of the surface at the hole on the left of `d`: its coordinates
are `1` and `-1` on the edges to the right and to the left at the vertex to which `d` runs. -/
def reversedArc (d : E × Bool) : XTropicalPoint Γ :=
  .ofCoord (Pi.single (Γ.right d).1 1 - Pi.single (Γ.left d).1 1)

variable {d : E × Bool} (hd : Γ.hole d ≠ Γ.hole (otherEnd d))
include hd

/-- The coordinates of the curve with one reversed end. -/
theorem reversedArc_coord (e : E) : (reversedArc Γ d).coord e =
    if e = (Γ.right d).1 then 1 else if e = (Γ.left d).1 then -1 else 0 := by
  have h := right_fst_ne_left_fst hd
  rw [reversedArc, coord_ofCoord, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2 <;> first | rfl | exact absurd (h1.symm.trans h2) h

/-- After the passage along the edge to the left the curve winds around the hole on the left. -/
theorem reversedArc_left (n : ℕ) :
    ¬ (reversedArc Γ d).IsSwitch ((reversedArc Γ d).next^[n + 1] (Γ.left d, -1)) := by
  have hc := reversedArc_coord hd
  have step : ∀ v : (E × Bool) × ℤ, Γ.hole v.1 = Γ.hole d → v.2 < 0 →
      (v.1 = otherEnd (Γ.left d) → v.2 < -1) →
      Γ.hole ((reversedArc Γ d).next v).1 = Γ.hole d ∧ ((reversedArc Γ d).next v).2 < 0 ∧
        (((reversedArc Γ d).next v).1.1 = (Γ.left d).1 → ((reversedArc Γ d).next v).2 < -1) := by
    intro v h1 h2 h3
    rw [next_of_neg _ h2]
    simp only [walk, hole_left, h1, hc, true_and]
    by_cases hf : (Γ.left v.1).1 = (Γ.right d).1
    · have h4 := eq_of_fst_eq_of_hole_ne (Γ := Γ) hf (by
        rw [hole_left, h1, hole_otherEnd_right]
        exact hd)
      rw [← left_otherEnd_left, Γ.left.injective.eq_iff] at h4
      have := h3 h4
      rw [if_pos hf]
      exact ⟨by omega, fun h => absurd (hf.symm.trans h) (right_fst_ne_left_fst hd)⟩
    · rw [if_neg hf]
      split_ifs with hg
      · exact ⟨by omega, fun _ => by omega⟩
      · exact ⟨by omega, fun h => absurd h hg⟩
  have key : ∀ n, Γ.hole ((reversedArc Γ d).next^[n + 1] (Γ.left d, -1)).1 = Γ.hole d ∧
      ((reversedArc Γ d).next^[n + 1] (Γ.left d, -1)).2 < 0 ∧
      (((reversedArc Γ d).next^[n + 1] (Γ.left d, -1)).1.1 = (Γ.left d).1 →
        ((reversedArc Γ d).next^[n + 1] (Γ.left d, -1)).2 < -1) := by
    intro n
    induction n with
    | zero =>
      exact step (Γ.left d, -1) (hole_left Γ d) neg_one_lt_zero fun h =>
        absurd h.symm (otherEnd_ne _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih.1 ih.2.1 fun h => ih.2.2 (congrArg Prod.fst h :)
  obtain ⟨-, h2, h3⟩ := key n
  unfold XTropicalPoint.IsSwitch
  rw [hc]
  split_ifs with h4 h5
  · omega
  · have := h3 h5
    omega
  · omega

/-- After the passage along the edge to the right the curve, run in the opposite direction, winds
around the hole on the right. -/
theorem reversedArc_right (n : ℕ) :
    ¬ (reversedArc Γ d).IsSwitch ((reversedArc Γ d).next^[n + 1] (Γ.right d, 0)) := by
  have hc := reversedArc_coord hd
  have step : ∀ v : (E × Bool) × ℤ, Γ.hole (otherEnd v.1) = Γ.hole (otherEnd d) → 0 ≤ v.2 →
      (v.1 = otherEnd (Γ.right d) → 0 < v.2) →
      Γ.hole (otherEnd ((reversedArc Γ d).next v).1) = Γ.hole (otherEnd d) ∧
        0 ≤ ((reversedArc Γ d).next v).2 ∧
        (((reversedArc Γ d).next v).1.1 = (Γ.right d).1 → 0 < ((reversedArc Γ d).next v).2) := by
    intro v h1 h2 h3
    rw [next_of_nonneg _ h2]
    simp only [walk, hole_otherEnd_right, h1, hc, true_and]
    by_cases hf : (Γ.right v.1).1 = (Γ.right d).1
    · rw [if_pos hf]
      exact ⟨by omega, fun _ => by omega⟩
    · rw [if_neg hf]
      split_ifs with hg
      · have h4 : otherEnd (Γ.right v.1) = otherEnd (Γ.left d) :=
          eq_of_fst_eq_of_hole_ne (Γ := Γ) hg (by
            rw [hole_otherEnd_right, h1, otherEnd_otherEnd, hole_left]
            exact hd.symm)
        rw [otherEnd.injective.eq_iff, ← right_otherEnd_right, Γ.right.injective.eq_iff] at h4
        have := h3 h4
        exact ⟨by omega, fun h => absurd h hf⟩
      · exact ⟨by omega, fun h => absurd h hf⟩
  have key : ∀ n, Γ.hole (otherEnd ((reversedArc Γ d).next^[n + 1] (Γ.right d, 0)).1) =
        Γ.hole (otherEnd d) ∧
      0 ≤ ((reversedArc Γ d).next^[n + 1] (Γ.right d, 0)).2 ∧
      (((reversedArc Γ d).next^[n + 1] (Γ.right d, 0)).1.1 = (Γ.right d).1 →
        0 < ((reversedArc Γ d).next^[n + 1] (Γ.right d, 0)).2) := by
    intro n
    induction n with
    | zero =>
      exact step (Γ.right d, 0) (hole_otherEnd_right Γ d) le_rfl fun h =>
        absurd h.symm (otherEnd_ne _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih.1 ih.2.1 fun h => ih.2.2 (congrArg Prod.fst h :)
  obtain ⟨-, h2, h3⟩ := key n
  unfold XTropicalPoint.IsSwitch
  rw [hc]
  split_ifs with h4 h5
  · have := h3 h4
    omega
  · omega
  · omega

/-- The curve with one reversed end, followed from its end at the hole on the right: it passes
diagonally along the edge to the right, then along the edge to the left. -/
theorem next_reversedArc : (reversedArc Γ d).next (otherEnd (Γ.right d), 0) = (Γ.left d, -1) ∧
    (reversedArc Γ d).next (otherEnd (Γ.left d), -1) = (Γ.right d, 0) := by
  have hc := reversedArc_coord hd
  have hne := right_fst_ne_left_fst hd
  rw [next_of_nonneg _ le_rfl, next_of_neg _ (by norm_num)]
  simp only [walk, right_otherEnd_right, left_otherEnd_left, hc, if_neg hne.symm, if_true]
  exact ⟨rfl, rfl⟩

variable [Fintype E]

/-- The diagonal pieces of the lamination: one along each of the two edges. -/
theorem mem_switches_reversedArc (s : (E × Bool) × ℤ) : s ∈ (reversedArc Γ d).switches ↔
    s = (otherEnd (Γ.right d), 0) ∨ s = (Γ.right d, 0) ∨ s = (otherEnd (Γ.left d), -1) ∨
      s = (Γ.left d, -1) := by
  have hends : ∀ x y : E × Bool, y.1 = x.1 ↔ y = otherEnd x ∨ y = x := by
    rintro ⟨e, b⟩ ⟨e', b'⟩
    cases b <;> cases b' <;> simp [otherEnd]
  obtain ⟨c, j⟩ := s
  have h := right_fst_ne_left_fst hd
  have h1 := hends (Γ.right d) c
  have h2 := hends (Γ.left d) c
  rw [mem_switches]
  unfold XTropicalPoint.IsSwitch
  rw [reversedArc_coord hd]
  simp only [Prod.mk.injEq]
  split_ifs with h3 h4
  · have h5 : ¬ (c = otherEnd (Γ.left d) ∨ c = Γ.left d) := fun h6 => h (h3.symm.trans (h2.2 h6))
    have h6 := h1.1 h3
    constructor
    · intro h7
      obtain rfl : j = 0 := by omega
      tauto
    · intro h7
      have : j = 0 := by tauto
      omega
  · have h5 : ¬ (c = otherEnd (Γ.right d) ∨ c = Γ.right d) := fun h6 => h3 (h1.2 h6)
    have h6 := h2.1 h4
    constructor
    · intro h7
      obtain rfl : j = -1 := by omega
      tauto
    · intro h7
      have : j = -1 := by tauto
      omega
  · have h5 : ¬ (c = otherEnd (Γ.left d) ∨ c = Γ.left d) := fun h6 => h4 (h2.2 h6)
    have h6 : ¬ (c = otherEnd (Γ.right d) ∨ c = Γ.right d) := fun h6 => h3 (h1.2 h6)
    constructor
    · intro h7
      omega
    · intro h7
      tauto

/-- The lamination is a single curve that joins two holes: it has no closed leaves, and its first
diagonal pieces are those from its two ends. -/
theorem reversedArc_initial : (reversedArc Γ d).closed = ∅ ∧ ∀ s, s ∈ (reversedArc Γ d).initial ↔
    s = (otherEnd (Γ.right d), 0) ∨ s = (otherEnd (Γ.left d), -1) := by
  obtain ⟨n1, n2⟩ := next_reversedArc hd
  have hc := reversedArc_coord hd
  have hne := right_fst_ne_left_fst hd
  have r1 : (reversedArc Γ d).rev (Γ.right d, 0) = (otherEnd (Γ.right d), 0) := by
    simp [XTropicalPoint.rev, hc]
  have r2 : (reversedArc Γ d).rev (Γ.left d, -1) = (otherEnd (Γ.left d), -1) := by
    simp [XTropicalPoint.rev, hc, hne.symm]
  have r3 := rev_rev (reversedArc Γ d) (Γ.right d, 0)
  have r4 := rev_rev (reversedArc Γ d) (Γ.left d, -1)
  rw [r1] at r3
  rw [r2] at r4
  have hsw := fun s => (mem_switches (reversedArc Γ d) s).symm.trans (mem_switches_reversedArc hd s)
  constructor
  · refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨P, hP, -⟩ := exists_period_of_mem_closed _ hs
    have hP' : (reversedArc Γ d).next^[P + 1] ((reversedArc Γ d).next s) =
        (reversedArc Γ d).next s := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hP]
    have h1 := reversedArc_left hd P
    have h2 := reversedArc_right hd P
    rcases (hsw s).1 ((mem_closed_iff _ s).1 hs).1 with rfl | rfl | rfl | rfl
    · rw [n1] at hP'
      rw [hP', hsw] at h1
      simp at h1
    · rw [hP, hsw] at h2
      simp at h2
    · rw [n2] at hP'
      rw [hP', hsw] at h2
      simp at h2
    · rw [hP, hsw] at h1
      simp at h1
  · intro s
    rw [mem_initial_iff, hsw]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩
      · exact Or.inl rfl
      · refine absurd ((hsw _).2 ?_) (h 0)
        rw [r1, zero_add, Function.iterate_one, n1]
        simp
      · exact Or.inr rfl
      · refine absurd ((hsw _).2 ?_) (h 0)
        rw [r2, zero_add, Function.iterate_one, n2]
        simp
    · rintro (rfl | rfl)
      · exact ⟨by simp, fun n => r3 ▸ reversedArc_right hd n⟩
      · exact ⟨by simp, fun n => r4 ▸ reversedArc_left hd n⟩

/-- The function of the curve is the coordinate of the edge that the curve crosses, which does not
depend on the orientations of the holes. -/
theorem curveValue_reversedArc {K : Type*} [Field K] (a : E → K) (ha : ∀ e, a e ≠ 0) :
    (reversedArc Γ d).curveValue a = a d.1 := by
  obtain ⟨hclosed, hinitial⟩ := reversedArc_initial hd
  obtain ⟨n1, n2⟩ := next_reversedArc hd
  have hsw := fun s => (mem_switches (reversedArc Γ d) s).symm.trans (mem_switches_reversedArc hd s)
  have t1 := lastTime_eq (reversedArc Γ d) (s := (otherEnd (Γ.right d), 0)) (T := 1)
    (by rw [Function.iterate_one, n1, hsw]; simp)
    (fun n _ => by rw [Function.iterate_one, n1]; exact reversedArc_left hd n)
  have t2 := lastTime_eq (reversedArc Γ d) (s := (otherEnd (Γ.left d), -1)) (T := 1)
    (by rw [Function.iterate_one, n2, hsw]; simp)
    (fun n _ => by rw [Function.iterate_one, n2]; exact reversedArc_right hd n)
  rw [Function.iterate_one, n1] at t1
  rw [Function.iterate_one, n2] at t2
  have key : ∀ s ∈ (reversedArc Γ d).initial,
      (s(s, (reversedArc Γ d).rev ((reversedArc Γ d).lastSwitch s)),
        ((reversedArc Γ d).transport a s ((reversedArc Γ d).lastTime s) *
          XTropicalPoint.aCross a ((reversedArc Γ d).lastSwitch s).1.1) 0 1) =
      (s((otherEnd (Γ.right d), 0), (otherEnd (Γ.left d), -1)), a d.1) := by
    have hc := reversedArc_coord hd
    have hf := right_fst_ne_left_fst hd
    have o : ∀ c : E × Bool, (otherEnd c).1 = c.1 := fun c => rfl
    have h0 := ha (Γ.right d).1
    have h1 := ha (Γ.left d).1
    intro s hs
    rcases (hinitial s).1 hs with rfl | rfl
    · rw [t1.1, t1.2, Prod.mk.injEq]
      refine ⟨by simp [XTropicalPoint.rev, hc, hf.symm], ?_⟩
      simp [transport_succ', transport_zero, XTropicalPoint.stepMatrix, hsw,
        XTropicalPoint.cornerTerm, XTropicalPoint.aCross, XTropicalPoint.aCorner,
        right_otherEnd_right, left_otherEnd_right, o, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
    · rw [t2.1, t2.2, Prod.mk.injEq]
      refine ⟨by simp [XTropicalPoint.rev, hc, Sym2.eq_swap], ?_⟩
      simp [transport_succ', transport_zero, XTropicalPoint.stepMatrix, hsw,
        XTropicalPoint.cornerTerm, XTropicalPoint.aCross, XTropicalPoint.aCorner,
        right_otherEnd_left, left_otherEnd_left, o, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
  have hne : (reversedArc Γ d).initial.Nonempty := ⟨_, (hinitial _).2 (Or.inl rfl)⟩
  have hv := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ hne key
  unfold XTropicalPoint.curveValue
  rw [hv, hclosed]
  simp

/-- The curve has the orientation of the surface at the hole on the right of the edge that it
crosses and the opposite one at the hole on the left. -/
theorem holeSum_reversedArc (p : Γ.Hole) : (reversedArc Γ d).holeSum p =
    (if Γ.hole (otherEnd d) = p then 1 else 0) - (if Γ.hole d = p then 1 else 0) := by
  have hf := right_fst_ne_left_fst hd
  have e : ∀ c : E × Bool, (if Γ.hole c = p then (reversedArc Γ d).coord c.1 else 0) =
      (if (Γ.right d).1 = c.1 then (if Γ.hole c = p then 1 else 0) else 0) -
        (if (Γ.left d).1 = c.1 then (if Γ.hole c = p then 1 else 0) else 0) := fun c => by
    rw [reversedArc_coord hd]
    by_cases h1 : (Γ.right d).1 = c.1
    · have h2 : ¬ (Γ.left d).1 = c.1 := fun h2 => hf (h1.trans h2.symm)
      rw [if_pos h1.symm, if_pos h1, if_neg h2, sub_zero]
    · rw [if_neg (Ne.symm h1), if_neg h1]
      by_cases h2 : (Γ.left d).1 = c.1
      · rw [if_pos h2.symm, if_pos h2]
        split_ifs <;> rfl
      · rw [if_neg (Ne.symm h2), if_neg h2]
        split_ifs <;> rfl
  unfold XTropicalPoint.holeSum
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, sum_ite_fst_eq, sum_ite_fst_eq,
    hole_left, hole_otherEnd_left, hole_otherEnd_right]
  ring

/-- **The canonical map is equivariant under the involution of one hole.** The edge of the dual
triangulation across an edge `d` with different holes on its two sides gives the coordinate of `d`
as its canonical function; with the opposite orientation of the hole on the left of `d` it gives
the image of this coordinate under the involution of the `A`-space at this hole. -/
theorem canonicalX_reversedArc : canonicalX Γ (reversedArc Γ d) =
    decorationInvolution Γ {Γ.hole d} (canonicalX Γ (.ofCoord (Pi.single d.1 1))) := by
  have h : (reversedArc Γ d).reversedHoles = {Γ.hole d} := by
    ext p
    simp only [XTropicalPoint.reversedHoles, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, holeSum_reversedArc hd]
    by_cases h1 : Γ.hole d = p
    · subst h1
      simp [hd.symm]
    · rw [if_neg h1]
      have : p ≠ Γ.hole d := Ne.symm h1
      split_ifs <;> simp [this]
  rw [canonicalX_eq_decorationInvolution, h, curveValue_reversedArc hd coord coord_ne_zero,
    canonicalX_single]

end ReversedArc

section ThreeHoles

open AtlasSanity PositiveSpaceSanity

variable (Γ : TrivalentRibbonGraph (Fin 3))

/-- **A case of Conjecture 12.2 of the source on the sphere with three holes.** For a graph
with three holes and without loops, the canonical functions of the six tropical points with one
coordinate `1` or `-1` and the others `0` are extremal elements of the `A`-space, for its whole
atlas: the coordinate of the edge in the chart of the graph and in the chart rescaled at all
the holes. -/
theorem canonicalX_single_mem_extremal (hΓ : Nat.card Γ.Hole = 3) (hno : ∀ e, ¬ Γ.IsLoop e)
    (e : Fin 3) :
    canonicalX Γ (.ofCoord (Pi.single e 1)) ∈ extremal (extendedChart Γ) ∧
      canonicalX Γ (.ofCoord (Pi.single e (-1))) ∈ extremal (extendedChart Γ) := by
  constructor
  · rw [canonicalX_single, ← extendedChart_empty_nil Γ]
    exact extendedChart_nil_mem_extremal Γ hΓ hno ∅ e
  · have h : canonicalX Γ (.ofCoord (Pi.single e (-1))) = extendedChart Γ (Finset.univ, []) e := by
      rw [canonicalX_of_nonpos _ fun e' => by
        rw [coord_ofCoord]
        by_cases he : e' = e
        · rw [he, Pi.single_eq_same]
          decide
        · rw [Pi.single_eq_of_ne he]]
      rw [Finset.prod_eq_single e]
      · rw [coord_ofCoord, Pi.single_eq_same, neg_neg, zpow_one]
      · intro e' _ he
        rw [coord_ofCoord, Pi.single_eq_of_ne he, neg_zero, zpow_zero]
      · intro he
        exact absurd (Finset.mem_univ e) he
    rw [h]
    exact extendedChart_nil_mem_extremal Γ hΓ hno Finset.univ e

end ThreeHoles

end CanonicalXSanity

end FockGoncharov
