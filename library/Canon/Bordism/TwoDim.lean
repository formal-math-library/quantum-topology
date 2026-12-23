/-
The elementary bordisms of dimension two: the disc and the pair of pants.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.PlanarElementary

/-!
# The disc and the pair of pants

The four elementary bordisms from which, with cylinders and braidings, every oriented surface is
composed.

## Main definitions

* `BordismB.disc`: the disc, a bordism from the empty manifold to the circle.
* `BordismB.cap`: the disc as a bordism from the circle to the empty manifold.
* `BordismB.pants`: the pair of pants, a bordism from two circles to one circle.
* `BordismB.copants`: the pair of pants as a bordism from one circle to two circles.

## Implementation notes

The disc and the pair of pants are taken with their standard planar models: the closed unit disc
of the complex plane, and the closed unit disc with two open round discs removed, oriented by
the plane, with radial collars.  The unit circle is the outgoing end and the circles of the
holes are the incoming ends.  A bordism is determined by such a model up to equivalence
(`BordismB.Equiv`), so each definition picks a bordism that has the model; that one exists is
`BordismB.exists_isStandardDisc` and `BordismB.exists_isStandardPants`.  The cap and the reversed
pair of pants are the reverses of these two bordisms.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- The map `ι` embeds the bordism `W` of dimension two in the complex plane: it is injective and
smooth, a map from a manifold into `W` is smooth at a point as soon as its composite with `ι`
is, and `ι` preserves orientation, the plane having its standard orientation. -/
def IsPlanarEmbedding (W : BordismB M N) (ι : W.carrier → ℂ) : Prop :=
  Function.Injective ι ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ ι ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
      (J : ModelWithCorners ℝ E H) {X : Type} [TopologicalSpace X] [ChartedSpace H X]
      (f : X → W.carrier) (x : X),
      ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (ι ∘ f) x → ContMDiffAt J (𝓡∂ 2) ∞ f x) ∧
    W.orientation.Preserves PlanarDomain.planeOrientation ι

/-- The map `ι` identifies the bordism `W` from the empty manifold to the circle with the
standard disc: it embeds `W` in the plane, its image is the closed unit disc, and the collar of
the circle is radial, the point at height `t` over `w` going to `(1 - arctan t / π) w`. -/
def IsStandardDisc (W : BordismB (ClosedOrientedManifold.empty 1) circle) (ι : W.carrier → ℂ) :
    Prop :=
  W.IsPlanarEmbedding ι ∧ Set.range ι = Metric.closedBall 0 1 ∧
    ∀ p : EuclideanHalfSpace 1 × Circle,
      ι (W.outCollar p) = ((1 - Real.arctan (p.1.1 0) / Real.pi : ℝ) : ℂ) * (p.2 : ℂ)

/-- A bordism from the empty manifold to the circle with a standard disc model exists. -/
theorem exists_isStandardDisc :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 1) circle) (ι : W.carrier → ℂ),
      IsStandardDisc W ι :=
  ⟨planarDisc, planarDiscVal,
    ⟨injective_planarDiscVal, contMDiff_planarDiscVal, contMDiffAt_of_planarDiscVal_comp,
      preserves_planarDiscVal⟩,
    range_planarDiscVal, planarDiscVal_outCollar⟩

/-- The disc as a bordism from the empty manifold to the circle: a bordism with the standard
disc model, namely the closed unit disc of the complex plane with the orientation of the plane,
the unit circle being the outgoing end with a radial collar.  A field theory sends it to the
unit of the algebra of the circle.

See more: carqueville-runkel-introductory-lectures-tqft p.27
Convention: the model is fixed by `BordismB.IsStandardDisc`; two bordisms with this model are equivalent. -/
def disc : BordismB (ClosedOrientedManifold.empty 1) circle :=
  Classical.choose exists_isStandardDisc

/-- The disc as a bordism from the circle to the empty manifold: the reverse of the bordism with
the standard disc model that `BordismB.disc` is, namely the closed unit disc of the complex plane
with the orientation opposite to that of the plane, the unit circle being the incoming end with
its radial collar.  A field theory sends it to the counit of the algebra of the circle.

See more: carqueville-runkel-introductory-lectures-tqft p.27
Convention: the model is fixed by `BordismB.IsStandardDisc`; two bordisms with this model are equivalent, and so are their reverses. -/
def cap : BordismB circle (ClosedOrientedManifold.empty 1) :=
  (Classical.choose exists_isStandardDisc).reverse

/-- The map `ι` identifies the bordism `W` from two circles to one circle with the standard pair
of pants: it embeds `W` in the plane, its image is the closed unit disc with the open discs of
radius `1 / 12` about `-1 / 4` and `1 / 4` removed, and the collars are radial: the point at
height `t` over `w` goes to `-1 / 4 + (1 + arctan t / π) w / 12` for the first incoming circle,
to `1 / 4 + (1 + arctan t / π) w / 12` for the second, and to `(1 - arctan t / π) w` for the
outgoing circle. -/
def IsStandardPants (W : BordismB (circle.sum circle) circle) (ι : W.carrier → ℂ) : Prop :=
  W.IsPlanarEmbedding ι ∧
    Set.range ι = {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} ∧
    (∀ p : EuclideanHalfSpace 1 × Circle, ι (W.inCollar (p.1, Sum.inl p.2)) =
      -1 / 4 + (((1 + Real.arctan (p.1.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (p.2 : ℂ)) ∧
    (∀ p : EuclideanHalfSpace 1 × Circle, ι (W.inCollar (p.1, Sum.inr p.2)) =
      1 / 4 + (((1 + Real.arctan (p.1.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (p.2 : ℂ)) ∧
    ∀ p : EuclideanHalfSpace 1 × Circle,
      ι (W.outCollar p) = ((1 - Real.arctan (p.1.1 0) / Real.pi : ℝ) : ℂ) * (p.2 : ℂ)

/-- A bordism from two circles to one circle with a standard pair of pants model exists. -/
theorem exists_isStandardPants :
    ∃ (W : BordismB (circle.sum circle) circle) (ι : W.carrier → ℂ), IsStandardPants W ι :=
  ⟨planarPants, planarPantsVal,
    ⟨injective_planarPantsVal, contMDiff_planarPantsVal, contMDiffAt_of_planarPantsVal_comp,
      preserves_planarPantsVal⟩,
    range_planarPantsVal, planarPantsVal_inCollar_inl, planarPantsVal_inCollar_inr,
    planarPantsVal_outCollar⟩

/-- The pair of pants as a bordism from two circles to one circle: a bordism with the standard
pair of pants model, namely the closed unit disc of the complex plane with two open round discs
removed, with the orientation of the plane; the circles of the two holes are the first and the
second incoming end and the unit circle is the outgoing end, all with radial collars.  A field
theory sends it to the multiplication of the algebra of the circle.

See more: carqueville-runkel-introductory-lectures-tqft p.27
Convention: the model is fixed by `BordismB.IsStandardPants`; two bordisms with this model are equivalent. -/
def pants : BordismB (circle.sum circle) circle :=
  Classical.choose exists_isStandardPants

/-- The pair of pants as a bordism from one circle to two circles: the reverse of the bordism
with the standard pair of pants model that `BordismB.pants` is, namely the closed unit disc of the
complex plane with two open round discs removed, with the orientation opposite to that of the
plane; the unit circle is the incoming end and the circles of the two holes are the first and
the second outgoing end, all with their radial collars.  A field theory sends it to the
comultiplication of the algebra of the circle.

See more: carqueville-runkel-introductory-lectures-tqft p.27
Convention: the model is fixed by `BordismB.IsStandardPants`; two bordisms with this model are equivalent, and so are their reverses. -/
def copants : BordismB circle (circle.sum circle) :=
  (Classical.choose exists_isStandardPants).reverse

end BordismB
