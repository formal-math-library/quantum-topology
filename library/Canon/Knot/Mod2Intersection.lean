/-
The mod 2 intersection number of an isotopy of knots with a knot.
-/
import Canon.Knot.KnotIsotopy

/-!
# The mod 2 intersection number of an isotopy and a knot

Let `F` be an isotopy between two knots `K₁` and `K₂` in a manifold `M`, a map of the circle
times the interval of times `[1, 2]` to `M` (`Knot.IsKnotIsotopy`), and let `K` be a knot in `M`
that is disjoint from `K₁ ∪ K₂`.  The mod 2 intersection number of `F` and `K` counts, modulo 2,
the points of the annulus that a smooth map `F'` sends into `K`, where `F'` is homotopic to `F`
with the two boundary circles held fixed and crosses `K` transversally.

## Main definitions

* `Knot.IsMod2IntersectionNumber I F K n`: the map `F` is an isotopy between two knots disjoint
  from the knot `K`, and the residue `n` modulo 2 is the number of points sent into `K` by some
  smooth map that is transversal to `K` and homotopic to `F` relative to the two boundary
  circles.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The residue `n` modulo 2 is a mod 2 intersection number of the isotopy `F` with the knot
`K`.  The circle is the real line modulo `2π`, as for `Knot.Link` and `Knot.IsKnotIsotopy`, so
`F x t` is given for a real number `x`, the point of the circle, and a real number `t`, the time;
only the times `t` with `1 ≤ t ≤ 2` enter.  Two things are asked.

First, `F` is an isotopy between two knots `K₁` and `K₂`, two subsets of `M`, and the knot `K`
is disjoint from `K₁ ∪ K₂`.

Second, there are a map `F'`, a homotopy `G` and a finite set `S` as follows.  The map `F'` and
the maps `G s`, for `0 ≤ s ≤ 1`, have period `2π` in `x`: they are maps of the annulus, the
product of the circle with the interval of times.  The map `(x, t) ↦ F' x t` is smooth on the
strip of all `(x, t)` with `1 ≤ t ≤ 2`.  The maps `G s` are jointly continuous in `(s, x, t)`,
start at `G 0 = F` and end at `G 1 = F'`, and at the two boundary times `1` and `2` they all
agree with `F`: this is a homotopy from `F` to `F'` relative to the boundary of the annulus.  The
map `F'` is transversal to `K`: wherever `F' x t = K 0 θ`, every tangent vector of `M` there is
the sum of a vector in the image of the differential of `F'` at `(x, t)`, taken within the strip,
and a vector in the image of the differential of `K` at `θ`.  The set `S` consists of the points
`(x, t)` with `0 ≤ x < 2π` and `1 ≤ t ≤ 2` that `F'` sends into `K`, one for each point of the
annulus sent into `K`; and `n` is the number of elements of `S` modulo 2.

That such an `F'` exists, and that the residue does not depend on `F'`, are theorems of the
source; they are not part of this relation between `F`, `K` and `n`.

See more: le-roots-of-unity p.7
Convention: the number is given as a relation, `n` being a mod 2 intersection number of `F` and `K`; the circle is the real line modulo `2π` and only the times from `1` to `2` enter; the ambient manifold of the knot `K` is a Hausdorff smooth manifold of any dimension, where the source has a 3-manifold. -/
def IsMod2IntersectionNumber (I : ModelWithCorners ℝ E H) (F : ℝ → ℝ → M) (K : Link I M 1)
    (n : ZMod 2) : Prop :=
  (∃ K₁ K₂ : Set M, IsKnotIsotopy I K₁ K₂ F ∧ Disjoint (Set.range (K 0)) (K₁ ∪ K₂)) ∧
  ∃ (F' : ℝ → ℝ → M) (G : ℝ → ℝ → ℝ → M) (S : Finset (ℝ × ℝ)),
    (∀ x, ∀ t ∈ Set.Icc (1 : ℝ) 2, F' (x + 2 * Real.pi) t = F' x t) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, ∀ t ∈ Set.Icc (1 : ℝ) 2,
      G s (x + 2 * Real.pi) t = G s x t) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => F' p.1 p.2) (Set.univ ×ˢ Set.Icc 1 2) ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2)
      (Set.Icc 0 1 ×ˢ Set.univ ×ˢ Set.Icc 1 2) ∧
    (∀ x, ∀ t ∈ Set.Icc (1 : ℝ) 2, G 0 x t = F x t ∧ G 1 x t = F' x t) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, G s x 1 = F x 1 ∧ G s x 2 = F x 2) ∧
    (∀ x, ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ θ, F' x t = K 0 θ → ∀ v : E, ∃ (a : ℝ × ℝ) (c : ℝ),
      (show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F' p.1 p.2)
        (Set.univ ×ˢ Set.Icc 1 2) (x, t) a) + (show E from mfderiv 𝓘(ℝ, ℝ) I (K 0) θ c) = v) ∧
    (∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ p.2 ∈ Set.Icc (1 : ℝ) 2 ∧
      F' p.1 p.2 ∈ Set.range (K 0)) ∧
    (S.card : ZMod 2) = n

end Knot
