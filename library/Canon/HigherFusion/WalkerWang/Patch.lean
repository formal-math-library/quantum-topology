/-
A closed ribbon graph around one plaquette of a lattice.
-/
import Canon.LatticeConjectures.WalkerWang
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The patch of a plaquette

The Walker–Wang operator of a plaquette only sees the trivalent vertices on the boundary of the
plaquette and the edges at them. Such a neighbourhood is completed here to a finite trivalent
ribbon graph, the prism: the boundary cycle with `k` vertices, a copy of it, and one rung for
each leg. At the vertex `i` of the cycle the slot `0` is the edge back to `i - 1`, the slot `1`
the edge on to `i + 1` and the slot `2` the leg; `ori i` says that these three follow each other
counterclockwise as seen by the viewer. On the copy they follow each other the other way round, so
that the prism lies on a sphere when all legs are on one side of the cycle.

The string that is laid just inside the plaquette runs in the upper sheet, except where it
passes under some of the three edges at a vertex: it then goes down through the corner before
them and up through the corner after them.

## Main definitions

* `HigherFusion.WalkerWang.Patch.prism`: the ribbon graph.
* `HigherFusion.WalkerWang.Patch.prismBranching`: its orientation from those of the edges.
* `HigherFusion.WalkerWang.Patch.loopCurves`: the loop of the plaquette on its thickening.
-/

open CombinatorialMapB LatticeConjectures

attribute [-simp] finRotate_apply finRotate_symm_apply

namespace HigherFusion.WalkerWang.Patch

variable {k : ℕ} [NeZero k]

/-- The darts: the copy (`false` for the boundary cycle itself), the vertex and the slot. -/
abbrev Dart (k : ℕ) : Type := Bool × Fin k × Fin 3

/-- The edges: the edge from the vertex `i` to `i + 1` of either copy, and the rungs. -/
abbrev Edge (k : ℕ) : Type := (Bool × Fin k) ⊕ Fin k

/-- The slot that follows another counterclockwise. -/
def succSlot (ccw : Bool) (j : Fin 3) : Fin 3 := if ccw then j + 1 else j + 2

/-- The slot that precedes another counterclockwise. -/
def predSlot (ccw : Bool) (j : Fin 3) : Fin 3 := succSlot (!ccw) j

/-- The next dart counterclockwise at the same vertex; the copy turns the other way round than the
cycle. -/
def rot (ori : Fin k → Bool) : Equiv.Perm (Dart k) where
  toFun d := (d.1, d.2.1, succSlot (bif d.1 then !ori d.2.1 else ori d.2.1) d.2.2)
  invFun d := (d.1, d.2.1, predSlot (bif d.1 then !ori d.2.1 else ori d.2.1) d.2.2)
  left_inv d := by
    have h : ∀ c j, predSlot c (succSlot c j) = j := by decide
    exact Prod.ext rfl (Prod.ext rfl (h _ _))
  right_inv d := by
    have h : ∀ c j, succSlot c (predSlot c j) = j := by decide
    exact Prod.ext rfl (Prod.ext rfl (h _ _))

/-- The other end of the edge of a dart, as a function. -/
def flipFun (d : Dart k) : Dart k :=
  if d.2.2 = 0 then (d.1, (finRotate k).symm d.2.1, 1)
  else if d.2.2 = 1 then (d.1, finRotate k d.2.1, 0)
  else (!d.1, d.2.1, 2)

omit [NeZero k] in
/-- Going to the other end twice gives back the dart. -/
theorem flipFun_flipFun : Function.Involutive (flipFun (k := k)) := by
  intro d
  obtain ⟨s, i, j⟩ := d
  fin_cases j <;> simp [flipFun]

/-- The edge of a dart. -/
def edgeOf (d : Dart k) : Edge k :=
  if d.2.2 = 0 then Sum.inl (d.1, (finRotate k).symm d.2.1)
  else if d.2.2 = 1 then Sum.inl (d.1, d.2.1)
  else Sum.inr d.2.1

omit [NeZero k] in
/-- Turning keeps the vertex and the copy. -/
theorem vert_eq_iff (ori : Fin k → Bool) (d d' : Dart k) :
    (d.1, d.2.1) = (d'.1, d'.2.1) ↔ (rot ori).SameCycle d d' := by
  constructor
  · intro h
    obtain ⟨s, i, j⟩ := d
    obtain ⟨s', i', j'⟩ := d'
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
    have hj : ∀ c j j', j' = j ∨ j' = succSlot c j ∨ j' = succSlot c (succSlot c j) := by decide
    rcases hj (bif s then !ori i else ori i) j j' with rfl | rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨n, rfl⟩
    have h : ∀ (m : ℤ) (x : Dart k), (((rot ori ^ m) x).1, ((rot ori ^ m) x).2.1) = (x.1, x.2.1) := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ a ha =>
        intro x
        rw [zpow_add_one, Equiv.Perm.mul_apply, ha]
        rfl
      | pred a ha =>
        intro x
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ha]
        rfl
    exact (h n d).symm

omit [NeZero k] in
/-- The darts of one edge are its two ends. -/
theorem edge_eq_iff (d d' : Dart k) : edgeOf d = edgeOf d' ↔ d' = d ∨ d' = flipFun d := by
  obtain ⟨s, i, j⟩ := d
  obtain ⟨s', i', j'⟩ := d'
  fin_cases j <;> fin_cases j' <;> simp [edgeOf, flipFun, Prod.ext_iff]
  · grind
  · constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h.symm⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h.symm⟩
  · constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, by simp [h]⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, by simp [h]⟩
  · grind
  · cases s <;> cases s' <;> simp [eq_comm]

/-- The prism on the boundary cycle of a plaquette with `k` vertices and their legs; at the
vertex `i` of the cycle the slots follow each other counterclockwise when `ori i`, at its copy when
not. -/
def prism (ori : Fin k → Bool) :
    CombinatorialMapB (Dart k) (Bool × Fin k) (Edge k)
      (Quotient (Equiv.Perm.SameCycle.setoid
        ((rot ori)⁻¹ * Function.Involutive.toPerm flipFun flipFun_flipFun))) where
  rot := rot ori
  flip := Function.Involutive.toPerm flipFun flipFun_flipFun
  vert d := (d.1, d.2.1)
  edge := edgeOf
  face := Quotient.mk _
  flip_flip := flipFun_flipFun
  flip_ne := by
    rintro ⟨s, i, j⟩
    fin_cases j <;> simp [Function.Involutive.toPerm, flipFun]
  vert_surjective v := ⟨(v.1, v.2, 0), rfl⟩
  edge_surjective e := by
    rcases e with ⟨s, i⟩ | i
    · exact ⟨(s, i, 1), rfl⟩
    · exact ⟨(false, i, 2), rfl⟩
  face_surjective := Quotient.mk_surjective
  vert_eq_iff := vert_eq_iff ori
  edge_eq_iff := edge_eq_iff
  face_eq_iff _ _ := Quotient.eq

/-- The tail of each edge: the cycle runs on from `i` when `fwd i`, the rung leaves the cycle
when `out i`, and the copy of the cycle runs forwards. -/
def tail (fwd out : Fin k → Bool) : Edge k → Dart k
  | Sum.inl (false, i) => if fwd i then (false, i, 1) else (false, finRotate k i, 0)
  | Sum.inl (true, i) => (true, i, 1)
  | Sum.inr i => (!out i, i, 2)

/-- The orientation of the prism given by the orientations of the edges of the plaquette and of
its legs, for which no vertex of the cycle is a source or a sink. -/
def prismBranching (ori fwd out : Fin k → Bool)
    (h : ∀ i, ¬ (fwd ((finRotate k).symm i) = !fwd i ∧ out i = fwd i)) :
    {dir : Edge k → Dart k // (prism ori).IsBranching dir} :=
  ⟨tail fwd out, by
    constructor
    · rintro (⟨_ | _, i⟩ | i) <;> simp only [prism, tail, edgeOf]
      · split_ifs <;> simp_all
      · simp
      · cases out i <;> simp
    · rintro ⟨_ | _, i⟩
      · have h' := h i
        refine ⟨?_, ?_⟩
        · cases hi : fwd i
          · cases hp : fwd ((finRotate k).symm i)
            · exact ⟨(false, i, 0), rfl, by simp [prism, edgeOf, tail, hp]⟩
            · exact ⟨(false, i, 2), rfl, by simp_all [prism, edgeOf, tail]⟩
          · exact ⟨(false, i, 1), rfl, by simp [prism, edgeOf, tail, hi]⟩
        · cases hi : fwd i
          · exact ⟨(false, i, 1), rfl, by simp [prism, edgeOf, tail, hi]⟩
          · cases hp : fwd ((finRotate k).symm i)
            · exact ⟨(false, i, 2), rfl, by simp_all [prism, edgeOf, tail]⟩
            · exact ⟨(false, i, 0), rfl, by simp [prism, edgeOf, tail, hp]⟩
      · exact ⟨⟨(true, i, 1), rfl, by simp [prism, edgeOf, tail]⟩,
          ⟨(true, i, 0), rfl, by simp [prism, edgeOf, tail]⟩⟩⟩

/-- The slots before and after the edges that the string passes under at a vertex: for
`some (q, c)` it passes under the slot `q`, counterclockwise when `c`; under the leg the sense is
the only one that leaves the string simple. -/
def dips (ori : Bool) : Option (Fin 3 × Bool) → Option (Fin 3 × Fin 3)
  | none => none
  | some (q, c) =>
    if bif decide (q = 2) then !ori else c then some (predSlot ori q, q)
    else some (q, predSlot ori q)

/-- The number of points of the loop on a corner. -/
def cornerCount (ori : Fin k → Bool) (route : Fin k → Option (Fin 3 × Bool)) (d : Dart k) : ℕ :=
  if d.1 = false then
    match dips (ori d.2.1) (route d.2.1) with
    | none => 0
    | some (x, y) => if d.2.2 = x ∨ d.2.2 = y then 1 else 0
  else 0

/-- The number of points of the loop on the middle of an edge in a sheet. -/
def midCount : Edge k → Bool → ℕ
  | Sum.inl (false, _), true => 1
  | _, _ => 0

/-- A side of a hexagon at a vertex of the cycle: slot, corner or middle, sheet. -/
abbrev Side : Type := Fin 3 × Bool × Bool

/-- Whether the loop has a point on a side, in terms of the dips of its vertex. -/
def onSide : Option (Fin 3 × Fin 3) → Side → Bool
  | _, (j, false, top) => top && decide (j ≠ 2)
  | none, (_, true, _) => false
  | some (x, y), (j, true, _) => decide (j = x ∨ j = y)

/-- The side to which the chord at a side leads. -/
def partner : Option (Fin 3 × Fin 3) → Side → Side
  | none, (j, c, top) => (if j = 0 then 1 else 0, c, top)
  | some (x, y), (j, c, top) =>
    if top then
      if c then (if j = x then (0, false, true) else (1, false, true))
      else if j = 0 then (x, true, true) else (y, true, true)
    else (if j = x then y else x, c, top)

/-- The position of a side counted counterclockwise from another one. -/
def position (ori : Bool) (x y : Side) : ℕ :=
  2 * (if x.1 = y.1 then if y.2.1 = false ∧ x.2.1 = true then 3 else 0
    else if succSlot ori x.1 = y.1 then 1 else 2) + if y.2.1 then 1 else 0

set_option synthInstance.maxSize 2000 in
/-- The chords of one vertex pair its points in its sheet, without fixed points or crossings. -/
theorem partner_spec : ∀ (o : Bool) (r : Option (Fin 3 × Bool)) (x : Side),
    onSide (dips o r) x = true →
      onSide (dips o r) (partner (dips o r) x) = true ∧
      partner (dips o r) (partner (dips o r) x) = x ∧ partner (dips o r) x ≠ x ∧
      (partner (dips o r) x).2.2 = x.2.2 ∧
      ∀ z : Side, onSide (dips o r) z = true → z.2.2 = x.2.2 → z ≠ x →
        position o x z < position o x (partner (dips o r) x) →
          position o x (partner (dips o r) z) < position o x (partner (dips o r) x) := by
  decide

variable (ori : Fin k → Bool) (route : Fin k → Option (Fin 3 × Bool))

omit [NeZero k] in
/-- The loop has at most one point on each side of each hexagon, and none off the cycle. -/
theorem sidePoints_eq (d : Dart k) (c top : Bool) :
    (prism ori).sidePoints midCount (cornerCount ori route) d c top =
      if d.1 = false ∧ onSide (dips (ori d.2.1) (route d.2.1)) (d.2.2, c, top) then 1 else 0 := by
  obtain ⟨s, i, j⟩ := d
  cases c
  · cases s <;> cases top <;> fin_cases j <;>
      simp [sidePoints, prism, edgeOf, midCount, onSide]
  · cases s
    · simp [sidePoints, cornerCount]
      cases dips (ori i) (route i) <;> simp [onSide]
    · simp [sidePoints, cornerCount]

/-- The chord at a point of the loop. -/
def chordFun (x : (prism ori).SidePoint midCount (cornerCount ori route)) :
    (prism ori).SidePoint midCount (cornerCount ori route) :=
  let y := partner (dips (ori x.1.2.1) (route x.1.2.1)) (x.1.2.2, x.2.1, x.2.2.1)
  ⟨(x.1.1, x.1.2.1, y.1), y.2.1, y.2.2, ⟨0, by
    have h := lt_of_lt_of_eq x.2.2.2.isLt (sidePoints_eq ori route _ _ _)
    rw [sidePoints_eq]
    split_ifs at h with hx
    · rw [if_pos ⟨hx.1, (partner_spec _ _ _ hx.2).1⟩]
      exact Nat.one_pos
    · exact absurd h (Nat.not_lt_zero _)⟩⟩

omit [NeZero k] in
/-- A point of the loop is determined by its side. -/
theorem sidePoint_ext {x y : (prism ori).SidePoint midCount (cornerCount ori route)}
    (h₁ : x.1 = y.1) (h₂ : x.2.1 = y.2.1) (h₃ : x.2.2.1 = y.2.2.1) : x = y := by
  obtain ⟨d, c, t, i⟩ := x
  obtain ⟨d', c', t', i'⟩ := y
  subst h₁ h₂ h₃
  have : (prism ori).sidePoints midCount (cornerCount ori route) d c t ≤ 1 := by
    rw [sidePoints_eq]; split_ifs <;> simp
  rw [show i = i' from Fin.ext (by
    have := i.isLt.trans_le this
    have := i'.isLt.trans_le ‹_ ≤ 1›
    omega)]

omit [NeZero k] in
/-- A point of the loop lies at a vertex of the cycle and on one of its sides. -/
theorem onSide_point (x : (prism ori).SidePoint midCount (cornerCount ori route)) :
    x.1.1 = false ∧
      onSide (dips (ori x.1.2.1) (route x.1.2.1)) (x.1.2.2, x.2.1, x.2.2.1) = true := by
  have h := lt_of_lt_of_eq x.2.2.2.isLt (sidePoints_eq ori route _ _ _)
  split_ifs at h with hx
  · exact hx
  · exact absurd h (Nat.not_lt_zero _)

/-- The chords, as a permutation. -/
def chord : Equiv.Perm ((prism ori).SidePoint midCount (cornerCount ori route)) :=
  Function.Involutive.toPerm (chordFun ori route) fun x => by
    have h := (partner_spec _ _ _ (onSide_point ori route x).2).2.1
    refine sidePoint_ext ori route ?_ ?_ ?_
    · exact Prod.ext rfl (Prod.ext rfl (congrArg Prod.fst h))
    · exact congrArg (fun s : Side => s.2.1) h
    · exact congrArg (fun s : Side => s.2.2) h

omit [NeZero k] in
/-- The side to which the chord at a point leads. -/
theorem chord_sides (x : (prism ori).SidePoint midCount (cornerCount ori route)) :
    let y := partner (dips (ori x.1.2.1) (route x.1.2.1)) (x.1.2.2, x.2.1, x.2.2.1)
    (chord ori route x).1 = (x.1.1, x.1.2.1, y.1) ∧ (chord ori route x).2.1 = y.2.1 ∧
      (chord ori route x).2.2.1 = y.2.2 :=
  ⟨rfl, rfl, rfl⟩

omit [NeZero k] in
/-- The sides of the next point of the loop: across the side to which the chord leads. -/
theorem next_sides (x : (prism ori).SidePoint midCount (cornerCount ori route)) :
    let y := partner (dips (ori x.1.2.1) (route x.1.2.1)) (x.1.2.2, x.2.1, x.2.2.1)
    (joinPoint (chord ori route x)).1 =
        (if y.2.1 then (x.1.1, x.1.2.1, y.1) else flipFun (x.1.1, x.1.2.1, y.1)) ∧
      (joinPoint (chord ori route x)).2.1 = y.2.1 ∧
      (joinPoint (chord ori route x)).2.2.1 = if y.2.1 then !y.2.2 else y.2.2 := by
  have key : ∀ z : (prism ori).SidePoint midCount (cornerCount ori route),
      (joinPoint z).1 = (if z.2.1 then z.1 else flipFun z.1) ∧ (joinPoint z).2.1 = z.2.1 ∧
        (joinPoint z).2.2.1 = if z.2.1 then !z.2.2.1 else z.2.2.1 := by
    rintro ⟨d, c, t, i⟩
    cases c <;> exact ⟨rfl, rfl, rfl⟩
  exact key (chord ori route x)

/-- The loop starts where it enters the vertex `0` from the edge before it. -/
def startPoint : (prism ori).SidePoint midCount (cornerCount ori route) :=
  ⟨(false, 0, 0), false, true, ⟨0, by simp [sidePoints, prism, edgeOf, midCount]⟩⟩

/-- Every point of the loop is met on the way from the start. -/
theorem loop_cover (x : (prism ori).SidePoint midCount (cornerCount ori route)) :
    ∃ n, (fun y => joinPoint (chord ori route y))^[n] (startPoint ori route) = x ∨
      (fun y => joinPoint (chord ori route y))^[n] (startPoint ori route) = chord ori route x := by
  set g := fun y => joinPoint (chord ori route y) with hg
  have hb : ∀ i : Fin k, 0 < (prism ori).sidePoints midCount (cornerCount ori route)
      (false, i, 1) false true := fun i => by simp [sidePoints, prism, edgeOf, midCount]
  have ha : ∀ i : Fin k, 0 < (prism ori).sidePoints midCount (cornerCount ori route)
      (false, i, 0) false true := fun i => by simp [sidePoints, prism, edgeOf, midCount]
  -- from the entry of a vertex the loop comes, in one or two steps, to the next one
  have hstep : ∀ i : Fin k, ∃ m, g^[m] ⟨(false, i, 0), false, true, ⟨0, ha i⟩⟩ =
      ⟨(false, finRotate k i, 0), false, true, ⟨0, ha _⟩⟩ := by
    intro i
    cases hd : dips (ori i) (route i) with
    | none =>
      refine ⟨1, sidePoint_ext ori route ?_ ?_ ?_⟩ <;>
        simp [g, next_sides, hd, partner, flipFun]
    | some p =>
      obtain ⟨a, b⟩ := p
      have hne : a ≠ b := by
        rintro rfl
        have : ∀ o r c, dips o r ≠ some (c, c) := by decide
        exact this _ _ _ hd
      refine ⟨3, sidePoint_ext ori route ?_ ?_ ?_⟩ <;>
        simp [g, next_sides, hd, partner, flipFun, hne.symm]
  have hreach : ∀ (m : ℕ) (hm : m < k), ∃ n, g^[n] (startPoint ori route) =
      ⟨(false, ⟨m, hm⟩, 0), false, true, ⟨0, ha _⟩⟩ := by
    intro m
    induction m with
    | zero => exact fun hm => ⟨0, sidePoint_ext ori route rfl rfl rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨n, hn⟩ := ih (Nat.lt_of_succ_lt hm)
      obtain ⟨l, hl⟩ := hstep ⟨m, Nat.lt_of_succ_lt hm⟩
      refine ⟨l + n, ?_⟩
      rw [Function.iterate_add_apply, hn, hl]
      refine sidePoint_ext ori route ?_ rfl rfl
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne k)
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
      rw [coe_finRotate_of_ne_last (by simp [Fin.ext_iff]; omega)]
  obtain ⟨⟨s, i, j⟩, c, t, l⟩ := x
  obtain ⟨hs, hon⟩ := onSide_point ori route ⟨(s, i, j), c, t, l⟩
  obtain rfl : s = false := hs
  obtain ⟨n, hn⟩ := hreach i i.isLt
  have key : ∃ m, g^[m] ⟨(false, i, 0), false, true, ⟨0, ha i⟩⟩ = ⟨(false, i, j), c, t, l⟩ ∨
      g^[m] ⟨(false, i, 0), false, true, ⟨0, ha i⟩⟩ = chord ori route ⟨(false, i, j), c, t, l⟩ := by
    cases hd : dips (ori i) (route i) with
    | none =>
      simp only [hd] at hon
      refine ⟨0, ?_⟩
      cases c <;> cases t <;> fin_cases j <;> simp [onSide] at hon
      · exact Or.inl (sidePoint_ext ori route rfl rfl rfl)
      · refine Or.inr (sidePoint_ext ori route ?_ ?_ ?_) <;>
          simp [chord_sides, hd, partner]
    | some p =>
      obtain ⟨a, b⟩ := p
      have hne : a ≠ b := by
        rintro rfl
        have : ∀ o r c, dips o r ≠ some (c, c) := by decide
        exact this _ _ _ hd
      simp only [hd] at hon
      cases c
      · cases t <;> fin_cases j <;> simp [onSide] at hon
        · exact ⟨0, Or.inl (sidePoint_ext ori route rfl rfl rfl)⟩
        · refine ⟨2, Or.inr (sidePoint_ext ori route ?_ ?_ ?_)⟩ <;>
            simp [g, next_sides, chord_sides, hd, partner]
      · simp [onSide] at hon
        rcases hon with rfl | rfl <;> cases t
        · refine ⟨1, Or.inl (sidePoint_ext ori route ?_ ?_ ?_)⟩ <;>
            simp [g, next_sides, hd, partner]
        · refine ⟨0, Or.inr (sidePoint_ext ori route ?_ ?_ ?_)⟩ <;>
            simp [chord_sides, hd, partner]
        · refine ⟨1, Or.inr (sidePoint_ext ori route ?_ ?_ ?_)⟩ <;>
            simp [g, next_sides, chord_sides, hd, partner, hne.symm]
        · refine ⟨2, Or.inl (sidePoint_ext ori route ?_ ?_ ?_)⟩ <;>
            simp [g, next_sides, hd, partner]
  obtain ⟨m, hm⟩ := key
  exact ⟨m + n, by simpa only [Function.iterate_add_apply, hn] using hm⟩

/-- The loop of the plaquette on the boundary of the thickened prism: over the edges of the
cycle, and under at each vertex what `route` names. -/
def loopCurves : PlaquetteCurves (prism ori) Unit where
  trivalent := by
    rintro ⟨s, i, j⟩
    have h : ∀ c j, succSlot c (succSlot c (succSlot c j)) = j ∧ succSlot c j ≠ j := by decide
    exact ⟨Prod.ext rfl (Prod.ext rfl (h _ j).1),
      fun e => (h _ j).2 (congrArg (fun d : Dart k => d.2.2) e)⟩
  mid := midCount
  corner := cornerCount ori route
  chord := chord ori route
  start _ := startPoint ori route
  chord_chord x := (chord ori route).left_inv x
  chord_ne x e := (partner_spec _ _ _ (onSide_point ori route x).2).2.2.1
    (Prod.ext (congrArg (fun y => y.1.2.2) e)
      (Prod.ext (congrArg (fun y => y.2.1) e) (congrArg (fun y => y.2.2.1) e)))
  chord_vert x := rfl
  chord_sheet x := (partner_spec _ _ _ (onSide_point ori route x).2).2.2.2.1
  noncrossing x z hv ht hne hlt := by
    obtain ⟨hxs, hx⟩ := onSide_point ori route x
    obtain ⟨hzs, hz⟩ := onSide_point ori route z
    have hi : z.1.2.1 = x.1.2.1 := congrArg Prod.snd hv
    rw [hi] at hz
    -- the positions only depend on the sides, as there is one point on each
    have pos : ∀ y : (prism ori).SidePoint midCount (cornerCount ori route), y.1.1 = false →
        y.1.2.1 = x.1.2.1 → arcPosition x y = toLex
          (position (ori x.1.2.1) (x.1.2.2, x.2.1, x.2.2.1) (y.1.2.2, y.2.1, y.2.2.1) / 2,
            toLex (y.2.1, 0)) := by
      intro y hys hyi
      obtain ⟨⟨s, i, j⟩, c, t, l⟩ := y
      obtain ⟨⟨s', i', j'⟩, c', t', l'⟩ := x
      simp only at hxs hys hyi
      subst hxs hys hyi
      have hl : (l : ℕ) = 0 := by
        have := lt_of_lt_of_eq l.isLt (sidePoints_eq ori route _ _ _)
        split_ifs at this <;> omega
      have hl' : (l' : ℕ) = 0 := by
        have := lt_of_lt_of_eq l'.isLt (sidePoints_eq ori route _ _ _)
        split_ifs at this <;> omega
      cases c <;> cases c' <;>
        simp [arcPosition, legsPassed, position, prism, rot, hl, hl', Prod.ext_iff,
          Prod.Lex.toLex_lt_toLex, Bool.lt_iff] <;> split_ifs <;> simp_all
    have hzc : (chord ori route z).1.2.1 = x.1.2.1 := hi
    have hne' : (z.1.2.2, z.2.1, z.2.2.1) ≠ (x.1.2.2, x.2.1, x.2.2.1) := fun e => hne <| by
      simp only [Prod.ext_iff] at e
      exact sidePoint_ext ori route (Prod.ext (hzs.trans hxs.symm) (Prod.ext hi e.1)) e.2.1 e.2.2
    have lex : ∀ a b : ℕ, ∀ c d : Bool, a % 2 = (bif c then 1 else 0) →
        b % 2 = (bif d then 1 else 0) →
        (toLex (a / 2, toLex (c, (0 : ℕ))) < toLex (b / 2, toLex (d, 0)) ↔ a < b) := by
      intro a b c d ha hb
      cases c <;> cases d <;> simp only [cond_true, cond_false] at ha hb <;>
        simp [Prod.Lex.toLex_lt_toLex, Bool.lt_iff] <;> omega
    have par : ∀ o (a b : Side), position o a b % 2 = bif b.2.1 then 1 else 0 := by decide
    rw [pos z hzs hi, pos _ (show (chord ori route x).1.1 = false from hxs) rfl,
      lex _ _ _ _ (par _ _ _) (par _ _ _)] at hlt
    rw [pos _ (show (chord ori route z).1.1 = false from hzs) hzc,
      pos _ (show (chord ori route x).1.1 = false from hxs) rfl, lex _ _ _ _ (par _ _ _) (par _ _ _)]
    have hcz : ((chord ori route z).1.2.2, (chord ori route z).2.1, (chord ori route z).2.2.1) =
        partner (dips (ori x.1.2.1) (route x.1.2.1)) (z.1.2.2, z.2.1, z.2.2.1) := by
      simp [chord_sides, hi]
    rw [hcz]
    exact (partner_spec _ _ _ hx).2.2.2.2 _ hz ht hne' hlt
  start_mid _ := rfl
  cover x := ⟨(), loop_cover ori route x, fun _ _ => rfl⟩

end HigherFusion.WalkerWang.Patch
