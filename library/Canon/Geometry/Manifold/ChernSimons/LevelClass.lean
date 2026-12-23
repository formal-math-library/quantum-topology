/-
Levels of classical Chern–Simons theory, and the real characteristic class attached to them.
-/
import Canon.ChernSimons.Classical.UniversalData

/-!
# Degree-four classes on `BG` and Chern–Simons levels

Let `G` be a compact Lie group, `Tr` an invariant symmetric bilinear form on its Lie algebra and
`k` a real number. Every bundle with connection then carries on its base the closed four-form
`Ω(F) = (k / 8π²) Tr(F ∧ F)`. The classes of all these forms are pulled back from a single real
class on `BG`. A level is an integral class of degree four for which the form matched to it by
this correspondence is nondegenerate.

## Main definitions

* `UniversalPrincipalBundle.IsDegreeFourClass`: a real class on `BG` is the one given by `Tr`
  and `k`.
* `UniversalPrincipalBundle.ChernSimonsLevel`: an integral class of degree four together with its
  nondegenerate invariant form.
-/

open Bundle MulOpposite
open CategoryTheory Simplicial
open scoped Manifold ContDiff Real

noncomputable section

namespace UniversalPrincipalBundle

variable {L : Type}
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [FiniteDimensional ℝ L]
variable {N : Type} [TopologicalSpace N]
variable (mK : ModelWithCorners ℝ L N)
variable (K : Type)
  [TopologicalSpace K] [ChartedSpace N K]
  [Group K] [LieGroup mK ∞ K] [IsTopologicalGroup K]
variable {T : Type} {B : Type}
  [TopologicalSpace T] [TopologicalSpace B]
  [MulAction K T]
variable (pr : T → B)

/-- Let `K` be a compact Lie group with universal bundle `pr` over `B`. The real degree-four class
`κ` on `B` is required to be the Chern–Weil class of the quadratic function
`x ↦ (lev / 8π²) β(x, x)`, in other words the Chern–Simons characteristic class of the invariant
symmetric bilinear form `β`, also written `Tr`, at the level `lev`. The test objects are principal
bundles with connection over closed oriented four-manifolds. Whenever `Ω` is a four-form on the
base whose pull-back is `Tr(F ∧ F)`, `f` is a classifying map and `z` is a fundamental cycle,
integrating `(lev / 8π²) Ω` over `z` gives the value of `κ` on `f_* z`.

See more: freed-remarks-chern-simons p.29
See more: freed-remarks-chern-simons p.29
Convention: as `H_4(BG; ℝ)` is spanned by images of closed oriented four-manifolds, the class is characterised by its periods on these; `Tr(F ∧ F)` is the form on the total space, of which `Ω` is the descent to the base. -/
def IsDegreeFourClass
    [CompactSpace K]
    (β : LieGroup.InvariantQuadraticForm mK K)
    (lev : ℝ) (κ : AlgebraicTopology.singularCohomologyB ℝ B ℝ 4) :
    Prop :=
  IsUniversalPrincipalBundle K pr ∧
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
      [IsManifold (𝓡 4) ∞ X] [CompactSpace X] [T2Space X]
      (o : Manifold.Orientation (𝓡 4) X)
      {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Y]
      (mP : ModelWithCorners ℝ W Y)
      (P : PrincipalBundle.{0} K X) [ChartedSpace Y P.E] [IsManifold mP ∞ P.E]
      (hP : P.IsSmooth (𝓡 4) mK mP)
      (θ : ∀ p : P.E, TangentSpace mP p →L[ℝ] GroupLieAlgebra mK K),
      P.IsConnection mK mP hP θ →
      ∀ Ω : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ,
        Manifold.pullback mP (𝓡 4) P.proj Ω =
          LieGroup.invariantForms.chernWeilForm mK mP β θ →
      ∀ f : C(X, B),
        letI : MulAction K P.E := MulAction.compHom P.E (MulEquiv.inv' K).toMonoidHom
        IsPrincipalBundle.IsClassifyingMap K pr P.proj f →
      ∀ z : Manifold.SmoothSimplex (𝓡 4) X 4 →₀ ℤ,
        Manifold.IsFundamentalCycle o (Manifold.toSingularChain 4 z) →
      ∀ b : AlgebraicTopology.singularCocyclesB ℝ B ℝ 4,
        (Submodule.Quotient.mk b : AlgebraicTopology.singularCohomologyB ℝ B ℝ 4) = κ →
          Manifold.chainIntegral (𝓡 4) ((lev / (8 * π ^ 2)) • Ω) z =
            z.sum fun t m =>
              (m : ℝ) * AlgebraicTopology.singularCochainMap ℝ ℝ 4 f b.1 t.toSingular

/-- The levels of Chern–Simons theory with compact gauge group `K`. Such a level consists of an
integral degree-four class `cls` on the base `B` of the universal bundle `pr`, subject to the
requirement that the invariant symmetric bilinear form it determines on the Lie algebra be
nondegenerate.

See more: freed-remarks-chern-simons p.7
See more: freed-remarks-chern-simons p.7
Convention: the isomorphism between real classes of degree four on `BG` and invariant forms is read as the Chern–Weil correspondence of `ChernSimons.IsFormOfLevel`, by periods over closed oriented four-manifolds, which determines the form. -/
structure ChernSimonsLevel
    [CompactSpace K] where
  /-- The underlying degree-four class with integer coefficients. -/
  cls :
    AlgebraicTopology.singularCohomologyB ℤ B ℤ 4
  /-- The invariant symmetric bilinear form attached to `cls`. -/
  form :
    LieGroup.InvariantQuadraticForm mK K
  /-- `form` is matched with the image of `cls` in real cohomology. -/
  isFormOfLevel :
    ChernSimons.IsFormOfLevel mK K pr cls form
  /-- Only the zero vector pairs to zero with everything under `form`. -/
  nondegenerate : ∀ u,
    (∀ v, form.tr u v = 0) → u = 0

end UniversalPrincipalBundle

end
