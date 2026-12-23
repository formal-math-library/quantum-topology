/-
The symplectic form of Atiyah, Bott and Goldman on moduli of flat connections with boundary.
-/
import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.Geometry.Manifold.FlatConnection.BoundaryHolonomyModuli
import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.Geometry.Orbifold.SymplecticAtlas
import Canon.Goldman.LiouvilleMeasure
import Canon.Goldman.ParabolicPairing
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Surface.StandardGenerators

/-!
# The form of Atiyah, Bott and Goldman relative to the boundary

Along a family of holonomies the velocities are cocycles twisted by `Ad`. Where they identify
the tangent space with parabolic cohomology, the cup product on the relative fundamental class
gives a two-form.

## Main definitions

* `Goldman.holonomyVelocity`: the velocities of a family of holonomies.
* `Goldman.IsAtiyahBottGoldmanForm`: the form of a family of holonomies of a surface.
* `Goldman.IsAtiyahBottGoldmanAtlas`: orbifolds in the relative moduli space with that form.
-/

open scoped Manifold ContDiff

universe u

noncomputable section

namespace Goldman

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) {W : Type*} [TopologicalSpace W] [ChartedSpace K W]
  {π : Type} [Group π] {g r : ℕ}

section Velocity

variable [LieGroup I ∞ G]

/-- The velocity `d(hol γ) (v) (hol w γ)⁻¹` of the holonomy along `γ`. -/
def holonomyVelocity (hol : W → π →* G) (w : W) (v : TangentSpace J w) (γ : π) :
    GroupLieAlgebra I G :=
  show E from Manifold.pullback J I (fun w' => hol w' γ) (LieGroup.rightMaurerCartan I) w ![v]

/-- The cochain `U` is a cocycle for `Ad ∘ φ` that is a coboundary on each loop `ℓⱼ`. -/
def IsParabolicCocycle (φ : π →* G) (ℓ : Fin r → π) (U : π → GroupLieAlgebra I G) : Prop :=
  (∀ γ δ, U (γ * δ) = U γ + LieGroup.adRepresentation I G (φ γ) (U δ)) ∧
    ∀ j, ∃ ξ, U (ℓ j) = ξ - LieGroup.adRepresentation I G (φ (ℓ j)) ξ

end Velocity

/-- The two-form `β` is the **Atiyah–Bott–Goldman form** of the invariant form `m` on the smooth
family `hol` of holonomies of a compact oriented surface with standard generators `a`, `b` and
boundary loops `ℓ`: at every point the velocities `dhol hol⁻¹` map the tangent space isomorphically
onto parabolic cohomology, and they carry `β` to the cup product paired by `m` on a chain `z` of
the relative fundamental class of the surface.

See more: standard textbooks
Convention: the surface is given by its group, presented by `∏ ⁅aᵢ, bᵢ⁆ ∏ ℓⱼ = 1`, and `z` may be any chain differing by a boundary from the chain of that relation, which is its relative fundamental class in the orientation of the generators; velocities are translated to `1` from the right. -/
structure IsAtiyahBottGoldmanForm [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (m : LieGroup.OrthogonalStructure I G) (a b : Fin g → π) (ℓ : Fin r → π)
    (z : π × π →₀ ℤ) (hol : W → π →* G)
    (β : (w : W) → TangentSpace J w [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  /-- The generators and the boundary loops present the group of the surface, and `z` is its
  relative fundamental class. -/
  isSurfaceData : Surface.IsPresentedBySurfaceRelation a b ℓ ∧
    z - relatorChain a b ℓ ∈ groupHomology.boundaries₂ (Rep.trivial ℤ π ℤ)
  /-- The holonomies vary smoothly and their velocities are parabolic cocycles. -/
  isFamily : (∀ γ, ContMDiff J I ∞ fun w => hol w γ) ∧
    ∀ w v, IsParabolicCocycle I (hol w) ℓ (holonomyVelocity I J hol w v)
  /-- Only the zero vector has a coboundary as velocity. -/
  eq_zero_of_coboundary : ∀ w (v : TangentSpace J w) (z : GroupLieAlgebra I G),
    (∀ γ, holonomyVelocity I J hol w v γ = z - LieGroup.adRepresentation I G (hol w γ) z) → v = 0
  /-- Every parabolic cocycle is a velocity up to a coboundary. -/
  exists_velocity : ∀ w U, IsParabolicCocycle I (hol w) ℓ U → ∃ (v : TangentSpace J w)
    (z : GroupLieAlgebra I G), ∀ γ,
      U γ = holonomyVelocity I J hol w v γ + (z - LieGroup.adRepresentation I G (hol w γ) z)
  /-- The form is the cup product on the relative fundamental class, paired by `m`. -/
  apply_eq : ∀ w (v v' : TangentSpace J w) (ξ : Fin r → GroupLieAlgebra I G),
    (∀ j, holonomyVelocity I J hol w v (ℓ j) =
      ξ j - LieGroup.adRepresentation I G (hol w (ℓ j)) (ξ j)) →
    β w ![v, v'] = parabolicCupPairing I m.form (hol w) z ℓ ξ (holonomyVelocity I J hol w v)
      (holonomyVelocity I J hol w v')

/-- The symplectic orbifold `X` carries the **Atiyah–Bott–Goldman form** of the invariant form
`m`: the map `e` is a homeomorphism of `X` onto an open part of the moduli space of flat
connections on a surface with standard generators `a`, `b`, boundary loops `ℓ` and holonomies in the
classes `C` along the boundary, and over every chart a family of holonomies that lifts `e` has the form of
the chart as its form, computed on the chain `z` of the relative fundamental class.

See more: standard textbooks
Convention: classes of flat connections are holonomies up to conjugation, with the quotient topology of pointwise convergence; `e` need not be onto, so that an open part of the moduli space, such as the irreducible classes, may be taken. -/
structure IsAtiyahBottGoldmanAtlas [FiniteDimensional ℝ E] [LieGroup I ∞ G] {n : ℕ} {X : Type*}
    [TopologicalSpace X] (A : SymplecticOrbifoldAtlas n X)
    (m : LieGroup.OrthogonalStructure I G) (a b : Fin g → π) (ℓ : Fin r → π)
    (z : π × π →₀ ℤ) {C : Fin r → ConjClasses G}
    (e : X → FlatConnection.boundaryHolonomyModuli ℓ C) : Prop where
  /-- `X` is, by `e`, an open subspace of the moduli space. -/
  isOpenEmbedding : letI := homConjTopology π G; Topology.IsOpenEmbedding e
  /-- Over every chart a lift to holonomies has the form of the chart as its form. -/
  exists_holonomy : ∀ c (hc : c ∈ A.charts), ∃ hol : c.cover → π →* G,
    (∀ w, CharacterVariety.HomConj.mk (hol w) = (e (c.proj w)).1) ∧
      IsAtiyahBottGoldmanForm I (𝓡 n) m a b ℓ z hol (A.form c hc).toFun

end Goldman
