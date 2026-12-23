/-
The image of the cylinder state sum over a triangulated surface and the sections of the line
bundle of a cocycle.
-/
import Canon.FiniteGauge.Cylinder
import Canon.FiniteGauge.HomGroupoid
import Canon.FiniteGauge.LineBundle
import Canon.Lemmas.FiniteGauge.ActionGroupoid
import Canon.Lemmas.FiniteGauge.CylinderCount
import Canon.Lemmas.FiniteGauge.LineBundleSections
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The state sum of a cylinder over a triangulated surface

For a compact Hausdorff surface with a triangulation and any orientation of the triangulation,
the normalised state sum of a triangulated cylinder over the surface is idempotent, and its
image is isomorphic to the space of the invariant sections of the line bundle of the cocycle,
for every base cycle to which the cycle of the triangulation is homologous; over a connected
surface these are the functions on the homomorphisms from the fundamental group that the arrows
of the action groupoid multiply by the scalars of a trivialisation.

## Main results

* `FiniteGauge.range_cylinderStateSum_equiv_sections_of_chartedSpace`: the state space of a
  triangulated surface, for any orientation of the triangulation.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

/- The quiver of a category is read through `CategoryStruct.toQuiver`. -/
attribute [local instance 100000] CategoryStruct.toQuiver

/-- **The state space of a triangulated surface.** For a finite group `G`, a `3`-cocycle `ω`, a
compact Hausdorff surface `S` with a triangulation `T`, any orientation `o` of `T`, a
triangulation `C` of the cylinder over `S` with an orientation `ε` inducing `o` on the top end,
and a singular `2`-chain `y₀` of `S` to which the cycle of the oriented triangulation is
homologous: the lines of the line bundle of `ω` for the base cycle `y₀` have dimension one, the
normalised state sum of the cylinder is idempotent, its image is isomorphic to the space of the
sections of the line bundle, and over a connected surface to the space of the functions on the
homomorphisms from the fundamental group that are invariant under conjugation up to the scalars
of a trivialisation of the line bundle. -/
theorem range_cylinderStateSum_equiv_sections_of_chartedSpace {G : Type v} [Group G] [Finite G]
    {ω : G → G → G → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) {S : Type u}
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (T : TriangulationB S) (o : T.Orientation 2) (C : T.Cylinder) (ε : C.Orientation o)
    {y₀ : AlgebraicTopology.singularChain S 2}
    [Fact (AlgebraicTopology.singularChainBoundary S 2 y₀ = 0)]
    (h : o.cycle (ContinuousMap.id S) ∈ AlgebraicTopology.homologousChains y₀) :
    (∀ P : PrincipalBundleB G S, Module.finrank ℂ ((cycleLineBundle ω hω y₀).obj P) = 1) ∧
      IsIdempotentElem (C.stateSum ε ω) ∧
      Nonempty (LinearMap.range (C.stateSum ε ω) ≃ₗ[ℂ]
        ModuleCat.sectionsSubmodule
          (cycleLineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) ∧
      ∀ [ConnectedSpace S] (x : S),
        Nonempty (PrincipalBundleB G S ≌ HomGroupoid (FundamentalGroup S x) G) ∧
          ∀ (E : PrincipalBundleB G S ≌ HomGroupoid (FundamentalGroup S x) G)
            (ℓ : ∀ ρ, (E.inverse ⋙ cycleLineBundle ω hω y₀).obj ρ),
            (∀ ρ, ‖ℓ ρ‖ = 1) →
            ∃ c : ∀ ⦃ρ ρ' : HomGroupoid (FundamentalGroup S x) G⦄, (ρ ⟶ ρ') → Circle,
              (∀ ⦃ρ ρ' : HomGroupoid (FundamentalGroup S x) G⦄ (φ : ρ ⟶ ρ'),
                (E.inverse ⋙ cycleLineBundle ω hω y₀).map φ (ℓ ρ) = (c φ : ℂ) • ℓ ρ') ∧
              ∃ Φ : LinearMap.range (C.stateSum ε ω) →ₗ[ℂ]
                  (HomGroupoid (FundamentalGroup S x) G → ℂ),
                Function.Injective Φ ∧
                  Set.range Φ = {f | ∀ ⦃ρ ρ' : HomGroupoid (FundamentalGroup S x) G⦄
                    (φ : ρ ⟶ ρ'), f ρ' = (c φ : ℂ) * f ρ} := by
  have hT : ∀ s ∈ T.faces, s.card ≤ 3 := fun s hs => T.card_le_of_chartedSpace hs
  have h3 := T.exists_singularChainBoundary_eq_of_card_le (d := 2) hT
  have hZ := C.stateSum_apply_colouring hT ε hω
  exact ⟨fun P => (P.lineRebase ω h).finrank_eq.trans
      (P.finrank_line hω _ (o.singularChainBoundary_cycle (ContinuousMap.id S)) h3),
    (PrincipalBundleB.isIdempotentElem_and_range_of_apply_colouring hω o _ hZ).1,
    PrincipalBundleB.nonempty_range_linearEquiv_sections_lineBundle hω o h3 h _ hZ, fun x =>
    ⟨PrincipalBundleB.nonempty_equivalence_homGroupoid_of_chartedSpace
      (EuclideanSpace ℝ (Fin 2)) x, fun E ℓ hℓ =>
      PrincipalBundleB.exists_circle_linearMap_range_lineBundle hω o h3 h _ hZ E ℓ hℓ⟩⟩

end FiniteGauge
