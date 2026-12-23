import Canon.Lemmas.Bordism.HalationPointChain

/-!
# The positive and the negative point

The objects of the oriented 2-dimensional bordism bicategory are the compact haloed `0`-manifolds
whose 2-dimensional halo is oriented. Over one point the halo is the germ of a disc at its centre,
which has two orientations: the one that the 2-halo itself gives, and the opposite one. An oriented
point of each of the two kinds is fixed: the positive point `pt₊` and the negative point `pt₋`.

## Main definitions

* `ProManifold.positivePoint`, `ProManifold.negativePoint`: the two fixed oriented points, in
  the type `ProManifold.OrientedZeroBordism` of the compact haloed `0`-manifolds with an orientation
  of the 2-dimensional halo.
-/

open CategoryTheory Manifold Module

noncomputable section

namespace ProManifold

variable {X : SmoothManifoldCat}

/-- The largest halation `X ⊆ X̂₂` of a 2-halo over `X`, the one of dimension `2`. -/
def TwoHalo.outer : TwoHalo X → Under (ProManifold.of X)
  | .ofLt _ _ _ i₁ i₂ _ _ _ _ _ => Under.mk (i₁ ≫ i₂)
  | .ofEq _ _ i₂ _ _ => Under.mk i₂

/-- The manifold under `M` is a finite set of points: it has dimension `0` and is compact. -/
abbrev _root_.ComplementaryLemmas.IsFinitePoints (M : HaloedManifold) : Prop :=
  finrank ℝ M.X.E = 0 ∧ CompactSpace M.X.M

/-- The *oriented 0-bordisms*, the objects of the oriented 2-dimensional bordism bicategory: the
compact haloed manifolds of dimension `0`, so finite sets of haloed points, together with an
orientation of their 2-dimensional halo `X̂₂`. The orientation is given as a coorientation of the
halation `X ⊆ X̂₂`: over a `0`-manifold the normal spaces of this halation are the tangent planes of
the halo at the points of `X`. It is a second coorientation, free of the one in the 2-halo. -/
def OrientedZeroBordism : Type 1 :=
  Σ M : {M : HaloedManifold // ComplementaryLemmas.IsFinitePoints M},
    TwoHalo.Coorientation (TwoHalo.outer M.1.halo).hom

open HalationModels

/-- The 2-halo `pt ⊆ (ℝ, 0) ⊆ (ℝ², 0)` over the point: the germ of the line at its origin inside
the germ of the plane at its origin, along the `x`-axis; the first halation is cooriented by the
vector `1` and the second by the frame `((1, 0), (0, 1))`. -/
def originHalo : TwoHalo point :=
  .ofLt (by simp) origin.nbhd originPlane.nbhd origin.toNbhd pointToPlane
    isHalationOfDim_toNbhd_origin isHalationOfDim_toNbhd_origin_comp_pointToPlane
    isInclusion_toNbhd_origin_pointToPlane
    (Quot.mk _ ⟨line, origin, Iso.refl _, originCoorientation 1 one_ne_zero⟩)
    (Quot.mk _ ⟨plane, originPlane, eqToIso (congrArg Under.mk pointToPlane_spec),
      originPlaneCoorientation 1 one_ne_zero⟩)

/-- The orientation of the halo of `originHalo`, the germ of the plane at its origin, by the frame
`((1, 0), (0, s))` with `s ≠ 0`. -/
def originOrientation (s : ℝ) (hs : s ≠ 0) : TwoHalo.Coorientation (TwoHalo.outer originHalo).hom :=
  Quot.mk _ ⟨plane, originPlane, eqToIso (congrArg Under.mk pointToPlane_spec),
    originPlaneCoorientation s hs⟩

/-- The *positive point* `pt₊`: the fixed oriented 0-bordism over one point in which the
orientation of the halo is the one that the 2-halo itself gives. An orientation of the halo `X̂₂`
of a haloed `0`-manifold `X` is an orientation of the tangent planes of `X̂₂` at the points of `X`:
a coorientation of the halation `X ⊆ X̂₂`, whose normal spaces are these planes.

Convention: the representative is the origin of the line in the plane, `pt ⊆ (ℝ, 0) ⊆ (ℝ², 0)`, whose 2-halo is cooriented by the vector `1` and the frame `((1, 0), (0, 1))`; the halo of `pt₊` is oriented by this frame, that of `pt₋` by `((1, 0), (0, -1))`. Which class is called positive is a choice.
See more: standard textbooks -/
def positivePoint : OrientedZeroBordism :=
  ⟨⟨⟨point, originHalo⟩, by simp, inferInstance⟩, originOrientation 1 one_ne_zero⟩

/-- The *negative point* `pt₋`: the fixed oriented 0-bordism over one point in which the
orientation of the halo is opposite to the one that the 2-halo itself gives. An orientation of the
halo `X̂₂` of a haloed `0`-manifold `X` is an orientation of the tangent planes of `X̂₂` at the
points of `X`: a coorientation of the halation `X ⊆ X̂₂`, whose normal spaces are these planes.

Convention: the representative is the origin of the line in the plane, `pt ⊆ (ℝ, 0) ⊆ (ℝ², 0)`, whose 2-halo is cooriented by the vector `1` and the frame `((1, 0), (0, 1))`; the halo of `pt₊` is oriented by this frame, that of `pt₋` by `((1, 0), (0, -1))`. Which class is called negative is a choice.
See more: standard textbooks -/
def negativePoint : OrientedZeroBordism :=
  ⟨⟨⟨point, originHalo⟩, by simp, inferInstance⟩, originOrientation (-1) (by norm_num)⟩

end ProManifold

end
