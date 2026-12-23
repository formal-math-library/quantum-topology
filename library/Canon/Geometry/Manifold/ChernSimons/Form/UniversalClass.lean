/-
Universal bundles with a connection and an integral characteristic class.
-/
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Geometry.Manifold.SmoothSingularChains.IntegralCohomology
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Universal classes of Chern–Simons theory

The Chern–Simons invariant of a connection over a closed manifold of dimension `2k + 1` depends on a
symmetric invariant form `⟨ ⟩` of degree `k + 1` on the Lie algebra, a smooth universal bundle with a
connection, and an integral class of its base that refines the Chern–Weil form of the connection.

## Main definitions

* `PrincipalBundle.smoothMaps`: the smooth maps of principal bundles.
* `ChernSimons.UniversalClass`: a universal bundle with a connection and an integral class.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {G : Type} [Group G] [TopologicalSpace G]
  {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  (IQ : ModelWithCorners ℝ EQ HQ) {X : Type} [TopologicalSpace X] (Q : PrincipalBundle.{0} G X)
  [ChartedSpace HQ Q.E]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  (IP : ModelWithCorners ℝ EP HP) {B : Type} [TopologicalSpace B] (P : PrincipalBundle.{0} G B)
  [ChartedSpace HP P.E]

/-- The smooth maps of principal bundles from `Q` to `P`: the smooth maps of total spaces that
commute with the action of the group. -/
def smoothMaps : Set (Q.E → P.E) :=
  {F | ContMDiff IQ IP ∞ F ∧ ∀ (g : G) q, F (op g • q) = op g • F q}

end PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {k : ℕ} (pol : LieGroup.invariantForms I G (k + 1))

namespace ChernSimons

/-- A smooth universal principal `G`-bundle `EG → BG` with a connection `Θ_univ` and a class
`λ ∈ H²ᵏ⁺²(BG; ℤ)` whose real image is represented by the Chern–Weil form `ω(Θ_univ)` of a
symmetric invariant form of degree `k + 1` on the Lie algebra of `G`.

See more: freed-remarks-chern-simons p.30

Convention: `EG` and `BG` may be modelled on any normed spaces; universal is meant for bundles over closed manifolds of dimension `2k + 1`, with smooth maps and homotopies, so that finite-dimensional approximations of `BG` are allowed; cochains are on chains of smooth simplices; the group may have any number of components. -/
structure UniversalClass where
  /-- The model space of the base. -/
  EB : Type
  /-- The chart space of the base. -/
  HB : Type
  [normedAddCommGroupEB : NormedAddCommGroup EB]
  [normedSpaceEB : NormedSpace ℝ EB]
  [topologicalSpaceHB : TopologicalSpace HB]
  /-- The model of the base. -/
  IB : ModelWithCorners ℝ EB HB
  /-- The base `BG`. -/
  B : Type
  [topologicalSpaceB : TopologicalSpace B]
  [chartedSpaceB : ChartedSpace HB B]
  [isManifoldB : IsManifold IB ∞ B]
  /-- The universal bundle. -/
  bundle : PrincipalBundle.{0} G B
  /-- The model space of the total space. -/
  EP : Type
  /-- The chart space of the total space. -/
  HP : Type
  [normedAddCommGroupEP : NormedAddCommGroup EP]
  [normedSpaceEP : NormedSpace ℝ EP]
  [topologicalSpaceHP : TopologicalSpace HP]
  /-- The model of the total space. -/
  IP : ModelWithCorners ℝ EP HP
  [chartedSpaceE : ChartedSpace HP bundle.E]
  [isManifoldE : IsManifold IP ∞ bundle.E]
  /-- The bundle is smooth. -/
  isSmooth : bundle.IsSmooth IB I IP
  /-- Every smooth bundle over a closed manifold of dimension `2k + 1` has a smooth map to the
  universal bundle, and two such maps are homotopic through such maps. -/
  isUniversal : ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k + 1))) X] [IsManifold (𝓡 (2 * k + 1)) ∞ X]
    {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    (IQ : ModelWithCorners ℝ EQ HQ) (Q : PrincipalBundle.{0} G X) [ChartedSpace HQ Q.E]
    [IsManifold IQ ∞ Q.E], Q.IsSmooth (𝓡 (2 * k + 1)) I IQ →
      (Q.smoothMaps IQ IP bundle).Nonempty ∧
      ∀ F₀ ∈ Q.smoothMaps IQ IP bundle, ∀ F₁ ∈ Q.smoothMaps IQ IP bundle,
        ∃ K : ℝ × Q.E → bundle.E, ContMDiff (𝓘(ℝ, ℝ).prod IQ) IP ∞ K ∧
          (∀ (g : G) t q, K (t, op g • q) = op g • K (t, q)) ∧
          (∀ q, K (0, q) = F₀ q) ∧ ∀ q, K (1, q) = F₁ q
  /-- The connection `Θ_univ`. -/
  connection : bundle.connections I IP isSmooth
  /-- The Chern–Weil form `ω(Θ_univ)`, on the base. -/
  form : (b : B) → TangentSpace IB b [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ
  /-- It pulls back to the Chern–Weil form of the connection. -/
  pullback_form : Manifold.pullback IP IB bundle.proj form =
    LieGroup.invariantForms.chernWeilForm I IP pol connection.1
  /-- The integral class `λ`. -/
  cls : Manifold.smoothCohomology IB B (2 * k + 1)
  /-- Its real image is represented by the Chern–Weil form. -/
  hasRealImage : Manifold.HasRealImage cls form

namespace UniversalClass

variable {pol} (U : UniversalClass pol)

instance : NormedAddCommGroup U.EB := U.normedAddCommGroupEB

instance : NormedSpace ℝ U.EB := U.normedSpaceEB

instance : TopologicalSpace U.HB := U.topologicalSpaceHB

instance : TopologicalSpace U.B := U.topologicalSpaceB

instance : ChartedSpace U.HB U.B := U.chartedSpaceB

instance : IsManifold U.IB ∞ U.B := U.isManifoldB

instance : NormedAddCommGroup U.EP := U.normedAddCommGroupEP

instance : NormedSpace ℝ U.EP := U.normedSpaceEP

instance : TopologicalSpace U.HP := U.topologicalSpaceHP

instance : ChartedSpace U.HP U.bundle.E := U.chartedSpaceE

instance : IsManifold U.IP ∞ U.bundle.E := U.isManifoldE

end UniversalClass

end ChernSimons
