import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard oriented 1-manifold of a 0-1 sequence

The objects of the category of open-closed cobordisms are modelled on chosen compact oriented
1-dimensional submanifolds of the plane: to a finite sequence of zeros and ones belongs the union
of a circle of radius `1/4` for every `0` and a closed interval of length `1/2` for every `1`,
placed along the horizontal axis at the integer points `1, 2, …`, each with the orientation that
the plane induces.

## Main definition

* `stdOrientedOneManifold a n`: the subset of the plane for the sequence `n`, moved `a` units to
  the right, together with the unit tangent field of its orientation.
-/

open Set

/-- The standard oriented 1-manifold `C_n` of a sequence `n = (n_0, …, n_{k-1})` of zeros and
ones, moved `a` units to the right: the pair of a subset of the plane and a vector field.

The subset is the union over `j` of `I(j, n_j)`, where `I(j, 0)` is the circle of radius `1/4`
with centre `(a + j + 1, 0)` and `I(j, 1)` is the closed interval
`[a + j + 1 - 1/4, a + j + 1 + 1/4] × {0}`; it is empty for the empty sequence.  The vector field
is the unit tangent field of the orientation induced from the plane: on a circle of the sequence
it is the counterclockwise unit tangent `4 · (-p₁, p₀ - c)` at the point `p`, where `c`, the
integer nearest to `p₀`, is the first coordinate of the centre, and on the intervals it is
`(1, 0)`.

See more: lauda-pfeiffer-open-closed-strings p.15; lauda-pfeiffer-open-closed-strings p.15
Convention: a shift `a : ℕ` to the right is added, the source's `C_n` is `a = 0` and its disjoint union of `C_n` and `C_m` is the union of the sets for `(0, n)` and `(|n|, m)`; the orientation is given by its unit tangent field, with the value `(1, 0)` off the circles; indices start at `0`. -/
noncomputable def stdOrientedOneManifold (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) :
    Set (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
  (⋃ j : Fin k, if n j = 0 then Metric.sphere !₂[(a + (j : ℕ) + 1 : ℝ), 0] (1 / 4)
      else {p | p 1 = 0 ∧ p 0 ∈ Icc ((a + (j : ℕ) + 1 : ℝ) - 1 / 4) (a + (j : ℕ) + 1 + 1 / 4)},
    fun p => open Classical in
      if ∃ j : Fin k, n j = 0 ∧ p ∈ Metric.sphere !₂[(a + (j : ℕ) + 1 : ℝ), 0] (1 / 4) then
        !₂[-(4 * p 1), 4 * (p 0 - round (p 0))]
      else !₂[1, 0])
