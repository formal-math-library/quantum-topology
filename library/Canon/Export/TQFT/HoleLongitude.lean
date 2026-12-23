/-
Longitudes around the holes of the standard handlebodies.
-/
import Canon.Export.TQFT.StandardHandlebodies
import Canon.Skein.FramedLink

/-!
# Longitudes around the holes of standard handlebodies

A handlebody `D(g) × (2k, 2k + 1)` has one longitude for each hole of `D(g)`.  Here it is a round
band that stands vertically, and adding it to a link means putting it on top of the link.

## Main definitions

* `Export.IsHoleLongitude C k j h w`: `C` is the longitude around the hole `j` of the `k`-th
  handlebody at the heights between `h - w` and `h + w`.
* `Export.IsLongitudeAddition k j L W`: the link `W` is `L` with such a longitude added above it.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {genera : List ℕ}

/-- The framed link `C` is a **longitude around the hole** `j` of the `k`-th standard handlebody:
one vertically framed band, the round circle of radius `5/4` about the centre of the hole times
the interval `[h - w, h + w]` of heights, `w > 0`, which lies in the slab of that handlebody.

See more: standard textbooks
Convention: longitudes are taken round and vertically framed, of radius 5/4, between the wall of the hole at radius 1 and the next holes; height and width are free. -/
def IsHoleLongitude (C : Skein.FramedLink (𝓡 3) (standardHandlebodies genera))
    (k : Fin genera.length) (j : Fin (genera.get k)) (h w : ℝ) : Prop :=
  0 < w ∧ 2 * (k : ℕ) < h - w ∧ h + w < 2 * (k : ℕ) + 1 ∧
    Subtype.val '' (C : Set (standardHandlebodies genera)) =
      {p : EuclideanSpace ℝ (Fin 3) | p 2 ∈ Set.Icc (h - w) (h + w) ∧
        ‖(⟨p 0, p 1⟩ : ℂ) - 3 * ((j : ℕ) + 1)‖ = 5 / 4}

/-- The framed link `W` is obtained from `L` by **adding a longitude around the hole** `j` of the
`k`-th standard handlebody: it is the union of `L` with a longitude of this hole that lies above
every point of `L` in that handlebody, as in the product of a skein of the handlebody, a thickened
planar surface, with the skein of the longitude.

See more: standard textbooks
Convention: the new curve is put on top, at larger heights; the parts of the link in the other handlebodies are not restricted. -/
def IsLongitudeAddition (k : Fin genera.length) (j : Fin (genera.get k))
    (L W : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)) : Prop :=
  ∃ (C : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)) (h w : ℝ),
    IsHoleLongitude C k j h w ∧
    (∀ x ∈ L, (x : EuclideanSpace ℝ (Fin 3)) 2 ∈ Set.Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) →
      (x : EuclideanSpace ℝ (Fin 3)) 2 < h - w) ∧
    (W : Set (standardHandlebodies genera)) =
      (L : Set (standardHandlebodies genera)) ∪ (C : Set (standardHandlebodies genera))

end Export

end
