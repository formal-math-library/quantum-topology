/-
The Dijkgraaf–Witten state space of a closed oriented surface.
-/
import Canon.Bordism.FundamentalClass
import Canon.FiniteGauge.Cylinder
import Canon.FiniteGauge.HomGroupoid
import Canon.FiniteGauge.InvariantSection
import Canon.FiniteGauge.LineBundle
import Canon.FiniteGauge.SurfaceLine
import Canon.Triangulation.FundamentalClass
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The Dijkgraaf–Witten state space of a closed surface

The image of the normalised state sum of a triangulated cylinder over a closed oriented surface
is the space of the invariant sections of the transgression line bundle over the groupoid of
principal bundles on the surface; for a connected surface with a base point these are the
functions on the homomorphisms from the fundamental group that are invariant under conjugation
up to the twist by the cocycle.
-/

universe v

namespace FiniteGauge

open CategoryTheory

/-- **The Dijkgraaf–Witten state space of a closed surface.** Let `G` be a finite group, `ω` a
`3`-cocycle of `G` with values in the circle group, and `S` a closed oriented surface, not
necessarily connected, with a fundamental cycle `y` and with a triangulation `T` with ordered
vertices and the orientation `o` of `T` that the orientation of `S` induces: the fundamental class
of the oriented triangulation is the fundamental class of `S`.  Transgression of `ω` along `y` gives
a hermitian line bundle over the groupoid of principal `G`-bundles on `S`: every bundle has a
hermitian vector space of dimension one, and the morphisms of bundles act by unitary isomorphisms.
Let `C` be a triangulation of the cylinder over `S` whose two ends carry `T`, with an orientation
`ε` inducing `o` on the top end.  Then the state sum operator of the cylinder, normalised by
`|G| ^ (-(V - v))`, is idempotent, and its image, the state space, is isomorphic to the space of
the sections of the line bundle.  If moreover `S` is connected and `x` is a base point, then the
groupoid of principal `G`-bundles is equivalent to the action groupoid of `G` acting by conjugation
on the homomorphisms `π₁(S, x) →* G`; and for every such equivalence `E` and every trivialisation of
the transported line bundle by vectors `ℓ ρ` of norm one, the line bundle acts along every arrow
`φ : ρ ⟶ ρ'` by a scalar `c φ` of the circle group, sending `ℓ ρ` to `c φ • ℓ ρ'`, and the state
space is isomorphic to the space of the functions `f` on the homomorphisms with
`f ρ' = c φ * f ρ` for every arrow `φ : ρ ⟶ ρ'`, that is, `f (g ρ g⁻¹) = c_ρ(g) * f ρ` for all `ρ`
and `g`.

Catalogue: qt-thm-newst-041
First proved or stated (we believe): Dijkgraaf, Witten (1990), Topological gauge theories and group cohomology; Wakui (1992), On Dijkgraaf-Witten invariant for 3-manifolds [image of the cylinder operator]; Freed, Quinn (1993), Chern-Simons theory with finite gauge group [invariant sections]. -/
theorem range_cylinderStateSum_equiv_sections {G : Type v} [Group G] [Finite G]
    {ω : G → G → G → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (S : BordismB.ClosedOrientedManifold 2) (y : BordismB.FundamentalCycle S)
    (T : TriangulationB S.carrier) (o : T.Orientation 2)
    (ho : S.fundamentalClass = T.fundamentalClass o)
    (C : T.Cylinder) (ε : C.Orientation o) :
    (∀ P : PrincipalBundleB G S.carrier,
        Module.finrank ℂ ((lineBundle ω hω y).obj P) = 1) ∧
      IsIdempotentElem (C.stateSum ε ω) ∧
      Nonempty (LinearMap.range (C.stateSum ε ω) ≃ₗ[ℂ]
        {s : ∀ P : PrincipalBundleB G S.carrier, (lineBundle ω hω y).obj P //
          IsInvariantSection (lineBundle ω hω y) s}) ∧
      ∀ [ConnectedSpace S.carrier] (x : S.carrier),
        Nonempty
            (PrincipalBundleB G S.carrier ≌ HomGroupoid (FundamentalGroup S.carrier x) G) ∧
          ∀ (E : PrincipalBundleB G S.carrier ≌ HomGroupoid (FundamentalGroup S.carrier x) G)
            (ℓ : ∀ ρ, (E.inverse ⋙ lineBundle ω hω y).obj ρ),
            (∀ ρ, ‖ℓ ρ‖ = 1) →
            ∃ c : ∀ ⦃ρ ρ' : HomGroupoid (FundamentalGroup S.carrier x) G⦄,
                (ρ ⟶ ρ') → Circle,
              (∀ ⦃ρ ρ' : HomGroupoid (FundamentalGroup S.carrier x) G⦄ (φ : ρ ⟶ ρ'),
                (E.inverse ⋙ lineBundle ω hω y).map φ (ℓ ρ) = (c φ : ℂ) • ℓ ρ') ∧
              ∃ Φ : LinearMap.range (C.stateSum ε ω) →ₗ[ℂ]
                  (HomGroupoid (FundamentalGroup S.carrier x) G → ℂ),
                Function.Injective Φ ∧
                  Set.range Φ =
                    {f | ∀ ⦃ρ ρ' : HomGroupoid (FundamentalGroup S.carrier x) G⦄
                      (φ : ρ ⟶ ρ'), f ρ' = (c φ : ℂ) * f ρ} :=
  sorry

end FiniteGauge
