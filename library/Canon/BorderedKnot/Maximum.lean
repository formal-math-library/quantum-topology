/-
The type DA bimodule of a maximum.
-/
import Canon.BorderedKnot.Bimodule

/-!
# The bimodule of a maximum

A maximum joins the outgoing points `c` and `c + 1`; the other points go straight through.  The
bimodule has one generator for each allowed state below it, a differential, and operations with
one input, which push the input forward.

## Main definitions

* `BorderedKnot.shiftUp`, `BorderedKnot.mergeInterval`: the points and intervals on the two sides
  of an extremum.
* `BorderedKnot.maximum`: the bimodule.
* `BorderedKnot.maximumArcs`: its one-manifold.
-/

namespace BorderedKnot

/-- The position, on the side of an extremum at `c` that has its two ends, of the point `t` of
the other side. -/
def shiftUp (c t : ℕ) : ℕ :=
  if t < c then t else t + 2

/-- The interval, on the side of an extremum at `c` without ends, that continues the interval
`t` of the side with the two ends; `c - 1` and `c + 1` continue to the same interval. -/
def mergeInterval (c t : ℕ) : ℕ :=
  if t < c - 1 then t else if t ≤ c + 1 then c - 1 else t - 2

theorem mergeInterval_le {m c t : ℕ} (hc : c ≤ m + 1) (ht : t ≤ m + 2) :
    mergeInterval c t ≤ m := by
  unfold mergeInterval; split_ifs <;> omega

theorem mergeInterval_injOn {c : ℕ} (hc : 1 ≤ c) {y : Finset ℕ}
    (h : ¬ (c - 1 ∈ y ∧ c + 1 ∈ y)) (hy : c ∉ y) : Set.InjOn (mergeInterval c) y := by
  intro a ha b hb e
  have hac : a ≠ c := fun e => hy (e ▸ ha)
  have hbc : b ≠ c := fun e => hy (e ▸ hb)
  by_contra hne
  have key : (a = c - 1 ∧ b = c + 1) ∨ (b = c - 1 ∧ a = c + 1) := by
    unfold mergeInterval at e
    split_ifs at e <;> omega
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h ⟨ha, hb⟩
  · exact h ⟨hb, ha⟩

/-- An allowed state below a maximum at `c`: the interval `c` is occupied, and not both of its
two neighbours.

See more: ozsvath-szabo-kauffman-states-bordered p.83
Convention: there are none unless `1 ≤ c` and `c ≤ m + 1`. -/
def IsAllowedBelowMax (m c : ℕ) (y : Finset ℕ) : Prop :=
  (1 ≤ c ∧ c ≤ m + 1) ∧ c ∈ y ∧ ¬ (c - 1 ∈ y ∧ c + 1 ∈ y)

/-- The state above a maximum that an allowed state below it determines.

See more: ozsvath-szabo-kauffman-states-bordered p.83 -/
def aboveMaximum {m k c : ℕ} (y : IdemState (m + 2) (k + 1)) (h : IsAllowedBelowMax m c y.1) :
    IdemState m k :=
  ⟨(y.1.erase c).image (mergeInterval c), by
    refine Finset.mem_powersetCard.2 ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_range.2 (Nat.lt_succ_of_le
        (mergeInterval_le h.1.2 (y.le a (Finset.mem_of_mem_erase ha))))
    · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem h.2.1, y.card]
      · omega
      · refine mergeInterval_injOn h.1.1 (fun e => h.2.2 ?_) (Finset.notMem_erase c y.1)
        exact ⟨Finset.mem_of_mem_erase e.1, Finset.mem_of_mem_erase e.2⟩⟩

/-- The upward points below a maximum at `c`: those above it, moved, and the left end `c` if
`leftUp`, otherwise the right end `c + 1`.

See more: ozsvath-szabo-kauffman-states-bordered p.82 -/
def maximumPoints (c : ℕ) (leftUp : Bool) (S : Finset ℕ) : Finset ℕ :=
  insert (if leftUp then c else c + 1) (S.image (shiftUp c))

open SliceAlgebra in
open Classical in
/-- The type DA bimodule of a maximum whose ends are the outgoing points `c` and `c + 1`, with
upward points `S` above it and the left end upward exactly when `leftUp`.  The generators are
the allowed states below it.  The differential takes a generator to itself with coefficient
`U C`, for the exterior generator at the upward end and the variable of the other, and, by
`R_{c+1} R_c + L_c L_{c+1}`, to the other generator with the same state above; an input is
pushed forward.

See more: ozsvath-szabo-kauffman-states-bordered p.83
See more: ozsvath-szabo-kauffman-states-bordered p.88
Convention: there are no generators unless `1 ≤ c` and `c ≤ m + 1`; the global maximum, with `m = k = 0` and `c = 1`, is the type D structure. -/
noncomputable def maximum (m k : ℕ) (S : Finset ℕ) (c : ℕ) (leftUp : Bool) :
    DAOperations (m + 2) (k + 1) (maximumPoints c leftUp S) m k S where
  Gen := {y : IdemState (m + 2) (k + 1) // IsAllowedBelowMax m c y.1}
  fintype := Subtype.fintype _
  left y := y.1
  right y := aboveMaximum y.1 y.2
  maslov _ := 0
  alexander _ := 0
  op y as z :=
    if DAOperations.Composable (aboveMaximum y.1 y.2) as (aboveMaximum z.1 z.2) then
      match as with
      | [] =>
        if y = z then
          pureOf y.1 z.1 (fun t => if t = c ∨ t = c + 1 then 2 else 0)
            {if leftUp then c else c + 1}
        else pureOf y.1 z.1 (fun t => if t = c ∨ t = c + 1 then 1 else 0) ∅
      | [a] =>
        pureOf y.1 z.1
          (fun t => if t < c then (a.totalWeight t : ℤ) else if t ≤ c + 1 then 0
            else (a.totalWeight (t - 2) : ℤ))
          (a.gens.image (shiftUp c))
      | _ => 0
    else 0

/-- The one-manifold of a maximum at `c`: its two ends are joined, every other outgoing point is
joined to the point above it.

See more: ozsvath-szabo-kauffman-states-bordered p.88 -/
def maximumArcs (c : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim (fun t => if t = c then Sum.inl (c + 1) else if t = c + 1 then Sum.inl c
    else Sum.inr (if t < c then t else t - 2)) fun t => Sum.inl (shiftUp c t)

end BorderedKnot
