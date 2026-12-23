/-
Annular Temperley–Lieb tangles as curves in the plane, after V. F. R. Jones, Planar algebras I.
-/
import Canon.Bordism.Higher.Submanifold
import Canon.PlanarAlgebra.AnnularTL.SubfactorAction
import Canon.Skein.Planar.AnnularNetwork

/-!
# Annular Temperley–Lieb tangles as curves in the plane

The annular Temperley–Lieb tangles of the library, `PlanarAlgebraB.AnnularTLTangle`, are words:
lists of cups and caps above and below a hole, compared by moves on such words.  Here are the
objects that the words stand for: smooth curves in the annulus `A_{j,k}` between two rectangles,
compared by isotopies of the annulus that fix both rectangles.

## Main definitions

* `ComparisonTheorems.AnnularIsotopy.GeometricTangle`: annular Temperley–Lieb tangles as curves.
* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.IsIsotopic`: isotopy fixing both rectangles.

## See more

* V. F. R. Jones, *Planar algebras, I*.
-/

open Set AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

/-- The function `s`, with `true` for shaded, is a checkerboard shading of what the curve `T`
leaves of the region `A`: it is locally constant there, and both values occur near every point of
`T`, so that the shading changes across the curve. -/
def IsShading (A T : Set ℂ) (s : ℂ → Bool) : Prop :=
  ContinuousOn s (A \ T) ∧ ∀ p ∈ T, ∀ c, p ∈ closure {q ∈ A \ T | s q = c}

/-- An annular Temperley–Lieb tangle with inner boundary `a` and outer boundary `b`, as a subset
of the plane: the part in the annulus `A_{j,k}` of a smooth curve `M`, where `a` has `2 j` and `b`
has `2 k` marked points.  This part is compact.  The curve `M` meets the boundary of the annulus
exactly in the marked points; these lie on horizontal edges of the two rectangles, and `M` is not
horizontal there, so it crosses the edges.  What the tangle leaves of the annulus has a
checkerboard shading in which the regions at the lower left corners of the inner and of the outer
rectangle are shaded as `a` and `b` prescribe: they are unshaded if there are marked points.

See more: jones-planar-algebras-i p.16
See more: jones-planar-algebras-i p.17
Convention: the set of labels is empty, so there are no boxes and nothing is labelled; the unshaded regions are the positively oriented ones of the source; next to a rectangle without marked points either shading may be prescribed. -/
structure GeometricTangle (a b : ShadedObj) where
  /-- The set of the points on the arcs and circles. -/
  curve : Set ℂ
  smooth : ∃ M, IsSubmanifold 1 M ∧ M ∩ annulus a.weight b.weight = curve ∧
    M ∩ frontier (annulus a.weight b.weight) = annulusMarks a.weight b.weight ∧
    ∀ p ∈ annulusMarks a.weight b.weight, IsSubmersiveOnAt 1 M Complex.imLm ⊤ p
  shaded : ∃ s, IsShading (annulus a.weight b.weight) curve s ∧
    s 0 = markShade a ∧ s ⟨-1/2, -1/2⟩ = markShade b
  isCompact : IsCompact curve

/-- The maps `H t`, for `t` in `[0, 1]`, are a smooth isotopy of the region `A` that fixes its
boundary: they depend smoothly on `t` and the point together, `H 0` is the identity, and every
`H t` is a diffeomorphism of `A` that fixes all boundary points of `A`. -/
def IsIsotopyRelBoundary (A : Set ℂ) (H : ℝ → ℂ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry H) (Icc 0 1 ×ˢ A) ∧ EqOn (H 0) id A ∧
    ∀ t ∈ Icc (0 : ℝ) 1, BijOn (H t) A A ∧ (∃ K, ContDiffOn ℝ ∞ K A ∧ LeftInvOn K (H t) A) ∧
      EqOn (H t) id (frontier A)

/-- Two annular Temperley–Lieb tangles with the same boundaries are isotopic when some smooth
isotopy of the annulus that fixes both boundary rectangles pointwise at every time carries the
first curve onto the second.

See more: jones-planar-algebras-i p.17
Convention: the set of labels is empty; on the closed annulus, corners included, smooth means `ContDiffOn`. -/
def GeometricTangle.IsIsotopic {a b : ShadedObj} (T T' : GeometricTangle a b) : Prop :=
  ∃ H, IsIsotopyRelBoundary (annulus a.weight b.weight) H ∧ H 1 '' T.curve = T'.curve

end ComparisonTheorems.AnnularIsotopy
