/-
Spheres made of horizontal pieces and straight tubes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Polygon
import Mathlib.Order.SymmDiff

/-!
# Layered surfaces

Levels cut space into gaps.  In a gap finitely many simple polygons move linearly with the height,
each side in a fixed direction, and sweep out tubes.  At a height the horizontal pieces fill the
places that an odd number of the tubes ending there from above and from below enclose.

## Main definitions

* `LowDimensionalTopology.Tower.tubeSet`, `LowDimensionalTopology.Tower.levelFill`.
* `LowDimensionalTopology.Tower.Layering`: levels, tubes and, at each level, a window outside which the
  polygons from above and from below make up the same set.
* `LowDimensionalTopology.Tower.Layering.body`: the surface of a choice of parts of the tubes.
-/

open Set Jordan

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The points swept out by a moving polygon between two heights. -/
def tubeSet (m : ℕ) (p : ℕ → ℝ →ᵃ[ℝ] ℂ) (a b : ℝ) : Set Space3 :=
  {x | ∃ t ∈ Icc a b, ∃ z ∈ Plane.chain (fun j => p j t) 0 m, atLevel t z = x}

/-- The points inside an odd number of finitely many curves. -/
def oddInside {ι : Type*} (s : Finset ι) (J : ι → Set ℂ) : Set ℂ := by
  classical
  exact {z | Odd (s.filter fun i => z ∈ inside (J i)).card}

/-- The horizontal piece between two families of curves: the closure of the points off both that
an odd number of all the curves enclose. -/
def levelFill {ι : Type*} (up down : Finset ι) (J : ι → Set ℂ) : Set ℂ :=
  closure (symmDiff (oddInside up J) (oddInside down J) \ ⋃ i, ⋃ (_ : i ∈ up ∨ i ∈ down), J i)

/-- Levels, moving polygons in the gaps, and windows at the levels. -/
structure Layering where
  /-- One less than the number of levels. -/
  gapCount : ℕ
  /-- The levels. -/
  level : ℕ → ℝ
  strictMono_level : StrictMono level
  /-- The number of tubes. -/
  tubeCount : ℕ
  /-- The gap of a tube. -/
  gap : Fin tubeCount → Fin gapCount
  /-- The number of corners of a tube. -/
  cornerCount : Fin tubeCount → ℕ
  /-- The corners of a tube, moving with the height. -/
  corner : Fin tubeCount → ℕ → ℝ →ᵃ[ℝ] ℂ
  isSimple : ∀ e, ∀ t ∈ Icc (level (gap e)) (level (gap e + 1)),
    Plane.IsSimple (cornerCount e) fun j => corner e j t
  parallel : ∀ e j, ∃ d : ℂ, ∀ t, ∃ c : ℝ, corner e (j + 1) t - corner e j t = c • d
  disjoint : ∀ e e', e ≠ e' → gap e = gap e' →
    ∀ t ∈ Icc (level (gap e)) (level (gap e + 1)),
      Disjoint (Plane.chain (fun j => corner e j t) 0 (cornerCount e))
        (Plane.chain (fun j => corner e' j t) 0 (cornerCount e'))
  /-- The window at a level. -/
  window : ℕ → Set ℂ
  /-- Whether the polygons from above are the ones outside the open window at a level. -/
  upperFree : ℕ → Bool
  convex_window : ∀ i, Convex ℝ (window i)
  isCompact_window : ∀ i, IsCompact (window i)
  interior_window_nonempty : ∀ i, (interior (window i)).Nonempty
  avoid_window : ∀ e (i : ℕ), (if upperFree i then (gap e : ℕ) = i else (gap e : ℕ) + 1 = i) →
    Disjoint (Plane.chain (fun j => corner e j (level i)) 0 (cornerCount e))
      (interior (window i))
  eq_off_window : ∀ i, ∀ z ∉ window i,
    ((∃ e, (gap e : ℕ) = i ∧
        z ∈ Plane.chain (fun j => corner e j (level i)) 0 (cornerCount e)) ↔
      ∃ e, (gap e : ℕ) + 1 = i ∧
        z ∈ Plane.chain (fun j => corner e j (level i)) 0 (cornerCount e))

namespace Layering

variable (D : Layering)

/-- The polygon of a tube at a height. -/
def polygon (e : Fin D.tubeCount) (t : ℝ) : Set ℂ :=
  Plane.chain (fun j => D.corner e j t) 0 (D.cornerCount e)

/-- The whole of each tube. -/
def fullSpan (e : Fin D.tubeCount) : Option (ℝ × ℝ) :=
  some (D.level (D.gap e), D.level (D.gap e + 1))

/-- The surface of a choice of parts of the tubes: the parts with the horizontal pieces between
those that start and those that end at each height. -/
def body (span : Fin D.tubeCount → Option (ℝ × ℝ)) : Set Space3 := by
  classical
  exact (⋃ e, ⋃ q ∈ span e, tubeSet (D.cornerCount e) (D.corner e) q.1 q.2) ∪
    ⋃ t : ℝ, atLevel t '' levelFill
      (Finset.univ.filter fun e => ∃ q ∈ span e, q.1 = t)
      (Finset.univ.filter fun e => ∃ q ∈ span e, q.2 = t)
      fun e => D.polygon e t

/-- The size of a layering. -/
def size : ℕ :=
  D.gapCount + D.tubeCount + ∑ e, D.cornerCount e

end Layering

end LowDimensionalTopology.Tower
