/-
Arcs over a disc of which one has a tail that can be tucked away.
-/
import Canon.Lemmas.FloerLinks.EventValues.Proofs.RimArcs
import Mathlib.Topology.Connected.PathConnected

/-!
# Tuckable arcs

Arcs over a disc are tuckable if one of them has a tail that runs under everything it meets, if
the other points are ranked, and if from a place of the tail before its first crossing a path in
the disc leads to its end and meets neither another arc nor the head.  Tucking the tail along the
path makes such arcs descend.

## Main definitions

* `Canon.Link.tailParams`: the parameters of an arc beyond one of them in a direction;
* `Canon.Link.IsTuckable`: arcs with a tail that can be tucked.

This file contains helper definitions only.
-/

noncomputable section

open Set

namespace Canon.Link

variable {m : ℕ}

/-- The sign of the direction towards the last end for `true`, towards the first for `false`. -/
def tailSign (e : Bool) : ℝ := if e then 1 else -1

/-- The parameters from `a` to `b` strictly beyond `t` in the direction `e`. -/
def tailParams (a b t : ℝ) (e : Bool) : Set ℝ :=
  {s ∈ Icc a b | tailSign e * t < tailSign e * s}

/-- The points under which a path may not pass: the other arcs and the arc of the tail up to the
place `t`. -/
def tuckObstacle (L : Link) (comp : Fin m → Fin L.numComponents) (lo hi : Fin m → ℝ) (j₀ : Fin m)
    (t : ℝ) (e : Bool) : Set (ℝ × ℝ) :=
  (⋃ (j) (_ : j ≠ j₀), L.shadow (comp j) '' Icc (lo j) (hi j)) ∪
    L.shadow (comp j₀) '' (Icc (lo j₀) (hi j₀) \ tailParams (lo j₀) (hi j₀) t e)

/-- The arcs over the disc have a tail on the arc `j₀`, beyond `t` towards the end `e`: it is
under everything; the other points are ranked; and a path in the disc joins a place `p` of the
tail, before any crossing on it, to its end off the obstacle. -/
structure IsTuckable (L : Link) (c : ℝ × ℝ) (r : ℝ) (comp : Fin m → Fin L.numComponents)
    (lo hi : Fin m → ℝ) (j₀ : Fin m) (t : ℝ) (e : Bool) (p : ℝ) : Prop where
  radius_pos : 0 < r
  isRimArcs : L.IsRimArcs c r comp lo hi
  rim : L.HasCleanRim c r
  leaves : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r
  isGeneric : L.IsGeneric
  mem_arc : t ∈ Ioo (lo j₀) (hi j₀)
  /-- The points that are not on the tail are ranked. -/
  exists_rank : ∃ rk : Fin m → ℕ, ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'),
    ¬ (j = j₀ ∧ s ∈ tailParams (lo j₀) (hi j₀) t e) →
    ¬ (j' = j₀ ∧ u ∈ tailParams (lo j₀) (hi j₀) t e) →
      L.shadow (comp j) s = L.shadow (comp j') u →
        L.curve (comp j) s 2 < L.curve (comp j') u 2 → rk j < rk j'
  /-- The tail is under whatever it meets. -/
  tail_under : ∀ s ∈ tailParams (lo j₀) (hi j₀) t e, ∀ j, ∀ u ∈ Icc (lo j) (hi j),
    L.shadow (comp j₀) s = L.shadow (comp j) u → ¬ (j₀ = j ∧ s = u) →
      L.curve (comp j₀) s 2 < L.curve (comp j) u 2
  place_mem : p ∈ tailParams (lo j₀) (hi j₀) t e
  /-- Up to the place the tail meets no obstacle. -/
  free : ∀ s ∈ tailParams (lo j₀) (hi j₀) t e, tailSign e * s ≤ tailSign e * p →
    L.shadow (comp j₀) s ∉ L.tuckObstacle comp lo hi j₀ t e
  /-- The path. -/
  joined : JoinedIn (roundDisc c r \ L.tuckObstacle comp lo hi j₀ t e)
    (L.shadow (comp j₀) p) (L.shadow (comp j₀) (if e then hi j₀ else lo j₀))

end Canon.Link

end
