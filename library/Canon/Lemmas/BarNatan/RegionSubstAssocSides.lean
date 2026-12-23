/-
The two sides of the arcs of a system of curves whose points name regions.
-/
import Canon.Lemmas.BarNatan.ThroughClass

/-!
# The two sides of an arc along a curve

Two involutions `a` and `b` of a type describe a system of curves: `a` joins the two ends of each
arc and `b` joins the two sides of each seam point.  Let every point name a region `N z`, on one
side of its arc, so that the other end of the arc names the region on the other side.  If
crossing the seam exchanges the two sides, then the two sides of an arc, and the side on its left
when the arcs are directed, do not change along a curve.

## Main definitions

* `BarNatan.sidesAt`: the two sides of the arc at a point.
* `BarNatan.leftAt`: the side on the left of the arc at a point.

## Main results

* `BarNatan.sidesAt_arc`, `BarNatan.sidesAt_seam`: the two sides of an arc are those of the arcs
  that continue it.
* `BarNatan.leftAt_arc`, `BarNatan.leftAt_seam`: the side on the left of an arc is that of the
  arcs that continue it.
* `BarNatan.apply_through_of_seam`: the region named by the far end of a curve.
-/

namespace BarNatan

section Sides

variable {Z : Type*} {a b : Z → Z} {α : Type*}

/-- The two sides of the arc at a point, when every point names the region `N z` on one side of
its arc: the other side is the region named by the other end of the arc. -/
def sidesAt (a : Z → Z) (N : Z → α) (z : Z) : Sym2 α :=
  s(N z, N (a z))

/-- The side on the left of the arc at a point, when `T z` says that the arc starts at `z`: the
region named by the other end of the arc if the arc starts at the point, and the region named by
the point otherwise. -/
def leftAt (a : Z → Z) (N : Z → α) (T : Z → Bool) (z : Z) : α :=
  if T z = true then N (a z) else N z

/-- The two ends of an arc have the same two sides. -/
theorem sidesAt_arc (ha : Function.Involutive a) (N : Z → α) (z : Z) :
    sidesAt a N (a z) = sidesAt a N z := by
  rw [sidesAt, ha z, Sym2.eq_swap]
  rfl

/-- If crossing the seam exchanges the two sides, then crossing the seam and following the next
arc returns to the side named by the point. -/
theorem apply_arc_seam (hb : Function.Involutive b) {N : Z → α}
    (hN : ∀ z, b z ≠ z → N (b z) = N (a z)) {z : Z} (hz : b z ≠ z) : N (a (b z)) = N z := by
  have h := hN (b z) (by
    rw [hb z]
    exact fun h => hz h.symm)
  rw [hb z] at h
  exact h.symm

/-- If crossing the seam exchanges the two sides, then the arcs on the two sides of a seam point
have the same two sides. -/
theorem sidesAt_seam (hb : Function.Involutive b) {N : Z → α}
    (hN : ∀ z, b z ≠ z → N (b z) = N (a z)) (z : Z) : sidesAt a N (b z) = sidesAt a N z := by
  by_cases hz : b z = z
  · rw [hz]
  · rw [sidesAt, hN z hz, apply_arc_seam hb hN hz, sidesAt, Sym2.eq_swap]

/-- The region on the left of an arc is one of its two sides. -/
theorem leftAt_mem_sidesAt (a : Z → Z) (N : Z → α) (T : Z → Bool) (z : Z) :
    leftAt a N T z ∈ sidesAt a N z := by
  unfold leftAt sidesAt
  split_ifs
  · exact Sym2.mem_mk_right _ _
  · exact Sym2.mem_mk_left _ _

/-- The two ends of an arc, which starts at one of them, have the same region on the left. -/
theorem leftAt_arc (ha : Function.Involutive a) (N : Z → α) {T : Z → Bool}
    (hT : ∀ z, T (a z) = !T z) (z : Z) : leftAt a N T (a z) = leftAt a N T z := by
  unfold leftAt
  rw [hT, ha z]
  cases T z <;> rfl

/-- If crossing the seam exchanges the two sides, and an arc that stops at a seam point is
continued by an arc that starts there, then the arcs on the two sides of a seam point have the
same region on the left. -/
theorem leftAt_seam (hb : Function.Involutive b) {N : Z → α}
    (hN : ∀ z, b z ≠ z → N (b z) = N (a z)) {T : Z → Bool}
    (hT : ∀ z, b z ≠ z → T (b z) = !T z) (z : Z) : leftAt a N T (b z) = leftAt a N T z := by
  by_cases hz : b z = z
  · rw [hz]
  · unfold leftAt
    rw [hT z hz, hN z hz, apply_arc_seam hb hN hz]
    cases T z <;> rfl

/-- If crossing the seam exchanges the two sides, then the far end of the curve that starts at
a point names the same region as the other end of the arc at the point. -/
theorem apply_through_of_seam [Fintype Z] [DecidableEq Z] (hb : Function.Involutive b)
    {N : Z → α} (hN : ∀ z, b z ≠ z → N (b z) = N (a z)) (z : Z) :
    N (through a b z) = N (a z) :=
  apply_through_eq N (fun _ hw => apply_arc_seam hb hN hw) z

end Sides

end BarNatan
