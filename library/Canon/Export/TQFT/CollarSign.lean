/-
The sign modulo two of a system of curves of a Heegaard surface pushed into the first
handlebody.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Topology.CircleDegree
import Canon.WRT.HeegaardSplitting

/-!
# Collar signs of curves on a Heegaard surface

A system of curves on a Heegaard surface, pushed along the collar into the first handlebody, has
a class in the first homology modulo two of that handlebody.  It is recorded by its values on
the maps of the handlebody to the circle.

## Main definitions

* `Export.collarSign s C f`: `(-1)` to the total degree of `f` on the pushed curves.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The `i`-th curve of a link of the Heegaard surface, moved to the middle height `-1/2` of the
collar in the first handlebody, as a loop of that handlebody. -/
def pushedLoop (s : WRT.HeegaardSplitting oF g) {n : ℕ} (C : Knot.Link J F n) (i : Fin n) :
    C(Circle, s.lower) :=
  Knot.curveLoop (fun t => ⟨s.bicollar (C i t, -1 / 2), s.mem_lower _ _ (by norm_num)⟩)
    ((s.isLocalDiffeomorph.contMDiff.continuous.comp
      ((C.contMDiff i).continuous.prodMk continuous_const)).subtype_mk _)
    fun t => Subtype.ext (by simp [C.periodic i t])

/-- The sign of a system `C` of disjoint curves of a Heegaard surface, pushed along the collar
into the first handlebody, at a map `f` of the handlebody to the circle: `(-1)` to the sum of the
degrees of `f` on the pushed curves.  It is the value of the class of the curves in `H₁(·; ℤ/2)`
of the handlebody on the class of `f` modulo two; for a standard handlebody the maps that turn
about one hole give the signs round the holes.

See more: gilmer-masbaum-skein-surface-times-circle p.3
Convention: the class modulo two is given by its values on the maps to the circle, whose classes modulo two exhaust the first cohomology modulo two of a handlebody; the values lie in `{1, -1}`; the push is to the height `-1/2` of the two-sided collar. -/
def collarSign (s : WRT.HeegaardSplitting oF g) {n : ℕ} (C : Knot.Link J F n)
    (f : C(s.lower, Circle)) : ℤˣ :=
  (-1) ^ ∑ i, Circle.degree (f.comp (pushedLoop s C i))

end Export

end
