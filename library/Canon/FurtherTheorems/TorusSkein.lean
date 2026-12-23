/-
The two resolutions of the crossing of two curves of an oriented surface.
-/
import Canon.Skein.CurveClass
import Canon.Surface.CrossOnce

/-!
# Resolutions of the crossing of two curves

Two simple closed curves of an oriented surface that cross once give a link of the thickened surface
with a single crossing, the first curve above the second.  The skein relation resolves the crossing
into two simple closed curves.

## Main definition

* `FurtherTheorems.TorusSkein.IsResolutionPair o K₁ K₂ K₃ K₄`: the curves `K₃` and `K₄` are the two
  resolutions of the crossing of `K₁` with `K₂`.
-/

open scoped Manifold ContDiff

namespace FurtherTheorems.TorusSkein

open Skein

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [T2Space F]

/-- The simple closed curve `K` of the surface `F` with its vertical framing: the framed link of the
thickened surface `F × ℝ` whose band consists of the heights from `-1` to `1` over `K`, or over a
copy of `K` pushed into the interior if `K` meets the boundary of `F`.  Its class in the skein
algebra is `Skein.curveClass`. -/
noncomputable def verticalLink (K : Knot.Link I F 1) : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
  FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (inwardCopy I K.carrier ×ˢ Set.Icc (-1 : ℝ) 1)

/-- The simple closed curves `K₃` and `K₄` are *the two resolutions of the crossing* of the simple
closed curves `K₁` and `K₂` of the oriented surface `F`, which cross once.  The link that consists
of `K₁` and, below it, `K₂` has a single crossing; the skein relation replaces it by `A` times the
curve `K₃` plus `A⁻¹` times the curve `K₄`.  So this link and the two curves, all framed vertically,
are up to isotopy the three links `L₊`, `L₀` and `L∞` of a skein triple of the thickened surface.

See more: bullock-przytycki-multiplicative p.2
Convention: the curves lie on any oriented surface, in the source on a torus with one hole; the first resolution has the coefficient `A` in the skein relation, the second one `A⁻¹`. -/
def IsResolutionPair [FiniteDimensional ℝ E] (o : Manifold.Orientation I F)
    (K₁ K₂ K₃ K₄ : Knot.Link I F 1) : Prop :=
  Surface.CrossOnce K₁.carrier K₂.carrier ∧
    ∃ Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      IsSkeinTriple (thickenedOrientation o) Lp L0 Li ∧
        ((verticalLink K₁).stack (verticalLink K₂)).IsotopicB Lp ∧
        (verticalLink K₃).IsotopicB L0 ∧ (verticalLink K₄).IsotopicB Li

end FurtherTheorems.TorusSkein
