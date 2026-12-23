/-
The intersection form of a closed oriented manifold and orientation-preserving diffeomorphisms.
-/
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# The intersection form is natural under orientation-preserving diffeomorphisms

An orientation-preserving diffeomorphism `f` from `M` onto `N` carries a fundamental cycle of
`M` to a fundamental cycle of `N`, so the intersection form of `N` on two classes is the
intersection form of `M` on their pull-backs along `f`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

namespace BordismB

namespace ClosedOrientedManifold

variable {k : ℕ} {M N : ClosedOrientedManifold (k + k)} {R : Type*} [CommRing R]

/-- **The intersection form is natural under orientation-preserving diffeomorphisms.**  If `f`
is an orientation-preserving diffeomorphism from `M` onto `N`, the intersection form of `M` on
the pull-backs along `f` of two classes of `N` is the intersection form of `N` on these
classes. -/
theorem IsCupPairing.apply_map_map
    {β : LinearMap.BilinForm R (singularCohomologyB R M.carrier R k)}
    {β' : LinearMap.BilinForm R (singularCohomologyB R N.carrier R k)}
    (hβ : M.IsCupPairing R β) (hβ' : N.IsCupPairing R β')
    (f : M.carrier ≃ₘ^∞⟮𝓡 (k + k), 𝓡 (k + k)⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (a b : singularCohomologyB R N.carrier R k) :
    β (singularCohomologyB.map R R k ⟨f, f.continuous⟩ a)
      (singularCohomologyB.map R R k ⟨f, f.continuous⟩ b) = β' a b := by
  have h : N.IsCupPairing R (β.compl₁₂ (singularCohomologyB.map R R k ⟨f, f.continuous⟩)
      (singularCohomologyB.map R R k ⟨f, f.continuous⟩)) := by
    obtain ⟨z, hz, h⟩ := hβ
    refine ⟨singularChainPush (k + k) ⟨f, f.continuous⟩ z, hz.push_diffeomorph f hf,
      fun φ ψ => ?_⟩
    refine (h (singularCocycleMap R R k ⟨f, f.continuous⟩ φ)
      (singularCocycleMap R R k ⟨f, f.continuous⟩ ψ)).trans ?_
    rw [linearCombination_singularChainPush, coe_singularCocycleMap, coe_singularCocycleMap,
      ← singularCochainMap_cochainCup]
    rfl
  rw [← h.eq hβ']
  rfl

end ClosedOrientedManifold

end BordismB
