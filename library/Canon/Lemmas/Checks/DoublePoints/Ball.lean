/-
Double points of a singular link replaced by crossings, in balls around them.
-/
import Canon.Clasper.SingularLink
import Canon.Lemmas.Clasper.UnfoldingChange

/-!
# Crossings in place of double points

A singular link of curves in an oriented `3`-manifold is, in a ball around a double point, the union
of two lines that cross.  The double point is replaced by a positive crossing when one line is
lifted over the other, in the direction in which the two lines and the direction of the lift form a
positive frame, and by a negative crossing when the line passes on the other side.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Clasper

noncomputable section

namespace Checks.DoublePoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ} {P : Fin a × Bool → M}

variable (I) in
/-- The `i`-th coordinate vector of the coordinates `φ`, at the point with the coordinates `v`. -/
def coordVector (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (i : Fin 3)
    (v : EuclideanSpace ℝ (Fin 3)) : E :=
  mfderiv (𝓡 3) I φ.symm v (EuclideanSpace.single i (1 : ℝ))

/-- An open ball around the point `p`, with positively oriented coordinates `coord`, in which the
singular link `γ` consists of two lines: the strand `first` runs along the first coordinate axis and
the strand `second` along the second one, both in the direction in which the coordinate grows. -/
structure CrossingBall (o : Manifold.Orientation I M) (γ : SingularLink I M P c) (p : M) where
  /-- The coordinates, a diffeomorphism of the ball onto `ℝ³`. -/
  coord : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))
  /-- The points of the parametrising curves that the first strand consists of. -/
  first : Set (CurveParam a c)
  /-- The points of the parametrising curves that the second strand consists of. -/
  second : Set (CurveParam a c)
  target_eq : coord.target = univ
  contMDiffOn_coord : ContMDiffOn I (𝓡 3) ∞ coord coord.source
  contMDiff_symm : ContMDiff (𝓡 3) I ∞ coord.symm
  mem_source : p ∈ coord.source
  coord_self : coord p = 0
  isPositiveFrame : IsPositiveFrame o p fun i => coordVector I coord i 0
  isOpen_first : IsOpen first
  isOpen_second : IsOpen second
  disjoint : Disjoint first second
  union_eq : first ∪ second = γ.curves ⁻¹' coord.source
  along_first : ∀ x ∈ first, ∃ s r : ℝ, coord (γ.curves x) = !₂[s, 0, 0] ∧ 0 < r ∧
    velocity I γ.curves x = r • coordVector I coord 0 !₂[s, 0, 0]
  along_second : ∀ x ∈ second, ∃ s r : ℝ, coord (γ.curves x) = !₂[0, s, 0] ∧ 0 < r ∧
    velocity I γ.curves x = r • coordVector I coord 1 !₂[0, s, 0]

/-- The link `L` is obtained from the singular link `γ` by replacing every double point `p` with a
crossing, a positive one if `ε p` is true and a negative one otherwise.

There are disjoint balls around the double points in which `γ` consists of two coordinate axes.  The
link `L` is `γ`, except that in each ball the first axis is lifted over the second one by a function
`h ≥ 0` that is positive at the double point and zero far from it, or lowered beneath it by the same
amount.

See more: habiro-claspers p.46 -/
def IsResolution (o : Manifold.Orientation I M) (γ : SingularLink I M P c)
    (ε : γ.doublePoints → Bool) (L : Link I M P c) : Prop :=
  ∃ (b : ∀ p : γ.doublePoints, CrossingBall o γ (p : M)) (h : ℝ → ℝ),
    (Pairwise fun p q => Disjoint (b p).coord.source (b q).coord.source) ∧
    ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ (∀ s, 0 ≤ h s) ∧ 0 < h 0 ∧
    (∀ x, (∀ p, x ∉ (b p).first) → L.curves x = γ.curves x) ∧
    ∀ p, ∀ x ∈ (b p).first, ∀ s, (b p).coord (γ.curves x) = !₂[s, 0, 0] →
      L.curves x = (b p).coord.symm !₂[s, 0, if ε p then h s else -h s]

end Checks.DoublePoints
