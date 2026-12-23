/-
Parallel transport of a one-form with values in a Lie algebra, the instanton number of a
connection over a closed four-manifold and the Chern–Simons class computed on a filling.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Geometry.Manifold.ChernSimons.Action
import Canon.Geometry.Manifold.ChernSimons.PhaseSpace
import Canon.Geometry.Manifold.FlatConnection.Torsion
import Canon.Manifold.Integral
import Canon.Manifold.OrientedBoundary
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Topology.Homotopy.Lifting

/-!
# Parallel transport, the instanton number and the Chern–Simons class of a filling

For the Chern–Simons functional of a connection on a trivial bundle see
`Gauge.chernSimonsFunctional`.

* `LieGroup.IsParallelTransport`: a path in a Lie group solving the transport equation of a
  one-form along a path in the manifold.
* `PrincipalBundle.wedgeSquare`: the wedge square `κ (F ∧ F)` of a two-form on four vectors.
* `PrincipalBundle.instantonNumber`: the normalised integral of the square of the curvature of a
  connection with three-dimensional structure algebra `so(3)`.
* `PrincipalBundle.chernSimonsViaBounding`: the Chern–Simons class of a connection on a closed
  three-manifold, computed on a bounding four-manifold over which bundle and connection extend.
-/

open MeasureTheory
open scoped Manifold ContDiff Real

noncomputable section

namespace LieGroup

/-- The path `g` in `G` transports along the path `γ` for the one-form `A`: it starts at the
identity and its velocity at time `t` is the left translate by `g t` of `A` evaluated on the
velocity of `γ` at `t`. -/
structure IsParallelTransport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M]
    (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G)
    (γ : ℝ → M) (g : ℝ → G) : Prop where
  /-- Transport starts at the identity. -/
  apply_zero : g 0 = 1
  /-- The differential equation of parallel transport. -/
  hasMFDerivAt (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I g t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mfderiv I I (g t * ·) 1 (A (γ t) (mfderiv 𝓘(ℝ, ℝ) I' γ t (1 : ℝ)))))

end LieGroup

namespace PrincipalBundle

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {H₄ : Type*} [TopologicalSpace H₄] (J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H₄)
  {X : Type*} [TopologicalSpace X] [ChartedSpace H₄ X] [IsManifold J ∞ X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') (P : PrincipalBundle.{u} G X) [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth J I I'}

/-- The four-form `κ (F ∧ F)` of a two-form `F` with values paired by `κ`, on the vectors `w`:
the alternating sum over all permutations divided by `2! · 2!`. -/
def wedgeSquare {V W : Type*} (κ : W → W → ℝ) (F : V → V → W) (w : Fin 4 → V) : ℝ :=
  (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    κ (F (w (σ 0)) (w (σ 1))) (F (w (σ 2)) (w (σ 3)))) / 4

/-- The four-form `κ (F ∧ F)` at the point `p` of the total space, for `F` the curvature of
`Θ`. -/
def curvatureSquare (κ : GroupLieAlgebra I G → GroupLieAlgebra I G → ℝ)
    (Θ : P.connections I I' hP) (p : P.E) (w : Fin 4 → TangentSpace I' p) : ℝ :=
  wedgeSquare κ (fun a b ↦ LieGroup.curvatureForm I I' Θ.1 p a b) w

/-- The four-form on the base that pulls back to `κ (F ∧ F)`: at `x`, the alternating form `η`
with `curvatureSquare p w = η (dπ w)` for all `p` over `x` and all tangent vectors `w` at `p`,
chosen by `Classical.epsilon`. The differential of the projection of a smooth bundle is
surjective, so there is at most one such `η`. -/
def curvatureSquareForm (κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (Θ : P.connections I I' hP) (x : X) : TangentSpace J x [⋀^Fin 4]→L[ℝ] ℝ :=
  Classical.epsilon fun η : TangentSpace J x [⋀^Fin 4]→L[ℝ] ℝ ↦
    ∀ p : P.E, P.proj p = x → ∀ w : Fin 4 → TangentSpace I' p,
      P.curvatureSquare I J I' (fun a b ↦ κ a b) Θ p w = η fun i ↦
        (mfderiv I' J P.proj p (w i) : EuclideanSpace ℝ (Fin 4))

/-- The characteristic number `(1/8π²) ∫_X η` of a four-form `η` on an oriented four-manifold. -/
def characteristicNumber [T2Space X] [SigmaCompactSpace X] (o : Manifold.Orientation J X)
    (η : ∀ x : X, TangentSpace J x [⋀^Fin 4]→L[ℝ] ℝ) : ℝ :=
  Manifold.integral J o η / (8 * π ^ 2)

/-- The bilinear form whose characteristic number is the instanton number: `-(1/2)` times the
form for which `e` is orthonormal. For a basis of `so(3)` with `[e_a, e_b] = ε_abc e_c` it is a
quarter of the Killing form. -/
def instantonPairing {W : Type*} [AddCommGroup W] [Module ℝ W] (e : Module.Basis (Fin 3) ℝ W) :
    LinearMap.BilinForm ℝ W :=
  (-(1 / 2) : ℝ) • e.toDual

/-- The instanton number `q = (1/16π²) ∫_X Σ_a F^a ∧ F^a` of a connection on a principal bundle
over a closed oriented four-manifold `X`, where `F = Σ_a F^a λ_a` in a basis of the complexified
structure algebra with `[λ_a, λ_b] = i ε_abc λ_c`. In the real basis `e_a = -i λ_a`, which
satisfies `[e_a, e_b] = ε_abc e_c`, the curvature has the real components `G^a = i F^a`, so
`q = -(1/16π²) ∫_X Σ_a G^a ∧ G^a`: the four-form integrated is the one on `X` that pulls back
to the wedge square of the curvature on the total space, its values paired by
`instantonPairing e`, divided by `8π²`.

See more: kronheimer-mrowka-unknot-detector p.15; kronheimer-mrowka-unknot-detector p.15
Convention: the group is any Lie group with Lie algebra `so(3)`, given through a real basis `e` with `[e_a, e_b] = ε_abc e_c`, that is `λ_a = i e_a`; the value is the same for every such basis. -/
def instantonNumber [T2Space X] [SigmaCompactSpace X] [CompactSpace X]
    [BoundarylessManifold J X] (e : Module.Basis (Fin 3) ℝ (GroupLieAlgebra I G))
    (_he : ⁅e 0, e 1⁆ = e 2 ∧ ⁅e 1, e 2⁆ = e 0 ∧ ⁅e 2, e 0⁆ = e 1)
    (o : Manifold.Orientation J X) (Θ : P.connections I I' hP) : ℝ :=
  characteristicNumber J o (P.curvatureSquareForm I J I' (instantonPairing e) Θ)

end PrincipalBundle

namespace PrincipalBundle

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The form `κ` on the Lie algebra of `G` is symmetric, invariant under the adjoint action and
normalised for levels: on every closed oriented four-manifold, for every smooth bundle and every
connection on it, `(1/8π²) ∫ κ (F ∧ F)` is an integer. -/
structure IsNormalisedForm (κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) : Prop where
  /-- The form is symmetric. -/
  isSymm : κ.IsSymm
  /-- The form is invariant under the adjoint action. -/
  adjoint_invariant (g : G) (a b : GroupLieAlgebra I G) :
    κ (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = κ a b
  /-- The characteristic number of every bundle over a closed oriented four-manifold is an
  integer. -/
  integral_closed (X : Type v) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    [SigmaCompactSpace X] (o : Manifold.Orientation (𝓡 4) X) (Q : PrincipalBundle.{v} G X)
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 4)) H) Q.E]
    [IsManifold ((𝓡 4).prod I) ∞ Q.E] (hQ : Q.IsSmooth (𝓡 4) I ((𝓡 4).prod I))
    (Θ : Q.connections I ((𝓡 4).prod I) hQ) :
    ∃ n : ℤ, characteristicNumber (𝓡 4) o (Q.curvatureSquareForm I (𝓡 4) ((𝓡 4).prod I) κ Θ) = n

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) I I'}

/-- An extension of the connection `A` on the bundle `P` over the oriented three-manifold `M`
to a bounding four-manifold: a compact oriented manifold `X` with oriented boundary `M` (outward
normal first), a smooth bundle over `X` that restricts to `P` along the boundary, and a
connection on it that restricts to `A`. -/
structure BoundingExtension (A : P.connections I I' hP) where
  /-- The bounding four-manifold. -/
  X : Type v
  [topologicalSpace : TopologicalSpace X]
  [t2Space : T2Space X]
  [secondCountable : SecondCountableTopology X]
  [sigmaCompactSpace : SigmaCompactSpace X]
  [compactSpace : CompactSpace X]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 4) X]
  [isManifold : IsManifold (𝓡∂ 4) ∞ X]
  /-- The orientation of `X`. -/
  orientation : Manifold.Orientation (𝓡∂ 4) X
  /-- The inclusion of `M` as the boundary. -/
  incl : M → X
  /-- The inclusion is smooth. -/
  contMDiff_incl : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ incl
  /-- `M` is the oriented boundary of `X`. -/
  isBoundary : oM.IsBoundary incl orientation
  /-- The extended bundle. -/
  bundle : PrincipalBundle.{v} G X
  [chartedSpaceBundle : ChartedSpace (ModelProd (EuclideanHalfSpace 4) H) bundle.E]
  [isManifoldBundle : IsManifold ((𝓡∂ 4).prod I) ∞ bundle.E]
  /-- The extended bundle is smooth. -/
  isSmooth : bundle.IsSmooth (𝓡∂ 4) I ((𝓡∂ 4).prod I)
  /-- The map of total spaces over the inclusion. -/
  lift : P.E → bundle.E
  /-- The map of total spaces is smooth. -/
  contMDiff_lift : ContMDiff I' ((𝓡∂ 4).prod I) ∞ lift
  /-- The map of total spaces covers the inclusion. -/
  proj_lift (p : P.E) : bundle.proj (lift p) = incl (P.proj p)
  /-- The map of total spaces is equivariant. -/
  lift_smul (g : Gᵐᵒᵖ) (p : P.E) : lift (g • p) = g • lift p
  /-- The extended connection. -/
  connection : bundle.connections I ((𝓡∂ 4).prod I) isSmooth
  /-- The extended connection restricts to `A`. -/
  connection_lift (p : P.E) (w : TangentSpace I' p) :
    (connection : ∀ q : bundle.E, TangentSpace ((𝓡∂ 4).prod I) q →L[ℝ] GroupLieAlgebra I G) (lift p)
      (mfderiv I' ((𝓡∂ 4).prod I) lift p w) =
      (A : ∀ q : P.E, TangentSpace I' q →L[ℝ] GroupLieAlgebra I G) p w

variable {I oM}

instance BoundingExtension.instTopologicalSpace {A : P.connections I I' hP}
    (B : BoundingExtension.{u, v} I oM A) : TopologicalSpace B.X := B.topologicalSpace

instance BoundingExtension.instT2Space {A : P.connections I I' hP}
    (B : BoundingExtension.{u, v} I oM A) : T2Space B.X := B.t2Space

instance BoundingExtension.instSecondCountable {A : P.connections I I' hP}
    (B : BoundingExtension.{u, v} I oM A) : SecondCountableTopology B.X := B.secondCountable

instance BoundingExtension.instSigmaCompactSpace {A : P.connections I I' hP}
    (B : BoundingExtension.{u, v} I oM A) : SigmaCompactSpace B.X := B.sigmaCompactSpace

instance BoundingExtension.instCompactSpace {A : P.connections I I' hP}
    (B : BoundingExtension.{u, v} I oM A) : CompactSpace B.X := B.compactSpace

instance BoundingExtension.instChartedSpace {A : P.connections I I' hP}
    (B : BoundingExtension.{u, v} I oM A) : ChartedSpace (EuclideanHalfSpace 4) B.X := B.chartedSpace

instance BoundingExtension.instIsManifold {A : P.connections I I' hP}
    (B : BoundingExtension.{u, v} I oM A) : IsManifold (𝓡∂ 4) ∞ B.X := B.isManifold

instance BoundingExtension.instChartedSpaceBundle {A : P.connections I I' hP}
    (B : BoundingExtension.{u, v} I oM A) : ChartedSpace (ModelProd (EuclideanHalfSpace 4) H) B.bundle.E := B.chartedSpaceBundle

instance BoundingExtension.instIsManifoldBundle {A : P.connections I I' hP}
    (B : BoundingExtension.{u, v} I oM A) : IsManifold ((𝓡∂ 4).prod I) ∞ B.bundle.E := B.isManifoldBundle

/-- The Chern–Simons functional of a connection `A` on a bundle over the closed oriented
three-manifold `M`, for a compact group `G`, a normalised invariant form `κ` and the level `k`,
computed on an extension `B` of `A` to a bounding four-manifold: the class in `ℝ/ℤ` of
`(k/8π²) ∫_X κ(F ∧ F)`, with `X` the four-manifold and `F` the curvature of the extended
connection. That the class does not depend on `B` is the source's assertion and is not proved
here.

See more: standard textbooks
Convention: the extension is an argument, with boundary oriented outward normal first; `κ` is the polarisation of the quadratic form. -/
def chernSimonsViaBounding [CompactSpace M] [T2Space M] [CompactSpace G]
    {A : P.connections I I' hP} (κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (_hκ : IsNormalisedForm.{v} I κ) (k : ℤ) (B : BoundingExtension.{u, v} I oM A) :
    AddCircle (1 : ℝ) :=
  ((k * characteristicNumber (𝓡∂ 4) B.orientation
      (B.bundle.curvatureSquareForm I (𝓡∂ 4) ((𝓡∂ 4).prod I) κ B.connection) : ℝ) :
        AddCircle (1 : ℝ))

end PrincipalBundle
