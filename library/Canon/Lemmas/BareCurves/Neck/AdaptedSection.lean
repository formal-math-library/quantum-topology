/-
Rotations adapted to frames, with the section that shows it.
-/
import Canon.Lemmas.BareCurves.Neck.Turns

/-!
# Adapted rotations with their section

A rotation of the normal planes of a curve is adapted to frames along its boundary if a section
without zeros has the right values there.  At a node the section is continued to the nearby curves,
and for this it has standard values near the node.

## Main definitions

* `BareCurves.IsAdaptedWith J u i Z I f n`: the rotation `I` is adapted to `f` by the section `n`.
* `BareCurves.Band.IsStandard B f n`, `BareCurves.Hole.IsStandard B n`: the values near the node.

## Main results

* `BareCurves.IsAdaptedWith.isAdapted`, `BareCurves.IsAdaptedWith.isAdaptedAt`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The rotation `I` of the normal planes of `u` is adapted to the frames `f` along the boundary by
the section `n`, where components that meet `Z` are treated as components with boundary. -/
structure IsAdaptedWith (J : EndoField E X) (u : S → X) (i : M → X) (Z : Set S)
    (I : S → E →L[ℝ] E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)) (n : S → E) : Prop where
  closed : ∀ p, Disjoint (connectedComponent p) ((𝓡∂ 2).boundary S ∪ Z) →
    ∀ v, I p v = -I p (I p (structureAt J (u p) v))
  turn_frame : ∀ p : (𝓡∂ 2).boundary S,
    I p (frameVector i (f p) 1) = -I p (I p (frameVector i (f p) 2))
  isSmoothAlong : IsSmoothAlong u n
  turn_section : ∀ p, n p ≠ 0 ∧ I p (n p) = structureAt J (u p) (n p)
  boundary : ∀ p : (𝓡∂ 2).boundary S,
    n p = -I p (I p (frameVector i (f p) 1 - structureAt J (u p) (frameVector i (f p) 2)))

variable {J : EndoField E X} {u : S → X} {i : M → X} {Z : Set S} {I : S → E →L[ℝ] E}
  {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} {n : S → E}

/-- At boundary points this is an adapted rotation. -/
theorem IsAdaptedWith.isAdapted (h : IsAdaptedWith J u i Z I f n) (hZ : Z ⊆ (𝓡∂ 2).boundary S) :
    IsAdapted J u i I f := by
  refine ⟨fun p hp => h.closed p ?_, h.turn_frame, n, h.isSmoothAlong, h.turn_section, h.boundary⟩
  rwa [union_eq_self_of_subset_right hZ]

/-- The rotation is adapted for a node at one point. -/
theorem IsAdaptedWith.isAdaptedAt {p₀ : S} (h : IsAdaptedWith J u i {p₀} I f n) :
    IsAdaptedAt J u i p₀ I f :=
  ⟨h.closed, h.turn_frame, n, h.isSmoothAlong, h.turn_section, h.boundary⟩

end

variable {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)}

/-- Near the node of a band the frames `f` along the boundary contain the vectors with the
coordinates `(-1, 1, 0)` and `(0, 0, 1)`, and the section `n` has the coordinates `(-1, 1, -i)`. -/
def Band.IsStandard (B : Band J' i t₀ u) (f : C((𝓡∂ 2).boundary u.carrier, OrientedFrameBundle o))
    (n : u.carrier → E) : Prop :=
  ∀ᶠ p in 𝓝ˢ {B.left 0, B.right 0},
    chartVector (B.chart 0) (u.toFun p) (n p) = ![-1, 1, -Complex.I] ∧ ∀ h,
      chartVector (E := E) (B.chart 0) (u.toFun p) (frameVector i (f ⟨p, h⟩) 1) = ![-1, 1, 0] ∧
      chartVector (E := E) (B.chart 0) (u.toFun p) (frameVector i (f ⟨p, h⟩) 2) = ![0, 0, 1]

/-- Near the node of a hole the section `n` has the coordinates `(1, i, -i)`. -/
def Hole.IsStandard (B : Hole J' i t₀ u) (n : u.carrier → E) : Prop :=
  ∀ᶠ p in 𝓝 (B.disc 0),
    chartVector (B.chart 0) (u.toFun p) (n p) = ![1, Complex.I, -Complex.I]

end BareCurves

end
