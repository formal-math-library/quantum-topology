/-
Lemmas only: the shifted conormal of a knot in the flat part of the resolved conifold.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Brane
import Canon.Lemmas.BareCurves.ConifoldPath
import Canon.Lemmas.BareCurves.PhaseBrane

/-!
# The shifted conormal in the flat part of the resolved conifold

In the resolved conifold the curves with boundary on the shifted conormal of a knot are counted for
an almost complex structure that is flat near the threefold.

## Main definitions

* `BareCurves.IsFlatConormal E K b g N N' R h e i`: the threefold.
* `BareCurves.IsFlatBrane K b g N N' R h r κ e B`: the structure and the brane data.

This file contains definitions for lemmas only.
-/

open ConifoldTransition KnotContact Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] (K : SpaceKnot) (b g : ℝ → ℝ)
  (N N' : ℝ → Space) (R h : ℝ)

variable (E) in
/-- In the resolved conifold `e` the threefold `i` is the shifted conormal of the knot `K`, which
lies over the ball of radius `R` and has covectors of length at least `4 h`. -/
structure IsFlatConormal (e : X → Coord) (i : thickening Annulus.region → X) : Prop
    extends IsConormalFrame K b g N N' where
  height_pos : 0 < h
  norm_lt : ∀ t, ‖K 0 t‖ < R
  le_norm : ∀ q ∈ knotConormal K b, 4 * h ≤ ‖q.2‖
  isSmoothEmbedding : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e
  range_eq : range e = resolvedConifold
  apply_eq : ∀ m, e (i m) = flatPoint (conormalPoint K b g N N' 0 0 0 (torusCoord 0 m))

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]

/-- In the resolved conifold `e` the almost complex structure `J` is flat over the ball of radius
`R`, with the slope `κ`, and its closed curves lie in the zero section.  The brane data `B` at the
shifted conormal are the vertical field and a chain of two sheets, in the directions `± r`, which
does not meet the zero section. -/
structure IsFlatBrane (r κ : ℝ) (e : X → Coord) {i : thickening Annulus.region → X}
    {J : EndoField E X} {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)}
    {𝔰 : SpinStructureB _ p₀} (B : Brane J i 𝔰) : Prop where
  isFlatOn : IsFlatOn e J κ {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖}
  coneForm_nonneg : ∀ x v, 0 ≤ coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v)]
  coneForm_pos : ∀ x, (e x).2 ≠ 0 → ∀ v, v ≠ 0 → 0 < coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v)]
  field_eq : ∀ m, B.field m = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  chain_ne_zero : ∀ w, (e (B.chain.toFun w)).2 ≠ 0
  linkingNumber_eq : ∀ (hJ : IsAlmostComplexStructure J) (u : BareMap (range i))
    (v : u.carrier → Phase), (∀ p, (v p).2 ≠ 0 ∧ e (u.toFun p) = flatPoint (v p)) →
    IsEdgeHolomorphic J u.toFun → B.chain.IsTransverse u.toFun →
      B.chain.linkingNumber hJ u.toFun = sheetHits (U := thickening Annulus.region)
        (conormalSheet K b g N N' r 0) (conormalSheet K b g N N' (-r) 0) v

end BareCurves
