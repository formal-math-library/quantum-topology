/-
The first homology of the maximal free abelian cover is a finitely generated module.
-/
import Canon.Lemmas.Alexander.MultiFox
import Canon.Lemmas.Checks.AlexanderNorm
import Canon.Lemmas.FurtherProofs.UniversalPairing.FinitePresentation

/-!
# The homology of the maximal free abelian cover is finitely generated

Let `H` be the first homology modulo torsion of a compact connected 3-manifold `M`.  The first
homology of the cover of `M` that belongs to `π₁(M) → H` is a finitely generated module over `ℤ[H]`,
so it has a presentation matrix and its order, the Alexander polynomial, is read from minors.

* `Alexander.moduleFinite_multiModule`: the statement for a finitely generated group.
* `Checks.AlexanderNorm.moduleFinite_homology`: the statement for a compact connected 3-manifold.
-/

open scoped Manifold

open AlgebraicTopology Manifold3

/-- For a homomorphism `ψ` of a finitely generated group onto a commutative group `A`, the
abelianised kernel of `ψ` is a finitely generated module over `ℤ[A]`. -/
theorem Alexander.moduleFinite_multiModule {G A : Type*} [Group G] [Group.FG G] [AddCommGroup A]
    (ψ : G →* Multiplicative A) (hψ : Function.Surjective ψ) :
    Module.Finite (AddMonoidAlgebra ℤ A) (MultiModule ψ hψ) := by
  classical
  obtain ⟨α, _, π, hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 ‹Group.FG G›
  have := Fintype.ofFinite α
  have : AddGroup.FG A := AddGroup.fg_iff_mul_fg.2 (Group.fg_of_surjective hψ)
  have : AddMonoid.FG A := AddGroup.fg_iff_addMonoid_fg.1 this
  have : IsNoetherianRing (AddMonoidAlgebra ℤ A) := Algebra.FiniteType.isNoetherianRing ℤ _
  have hker : π.ker = Subgroup.normalClosure (Set.range ((↑) : π.ker → FreeGroup α)) := by
    rw [Subtype.range_coe]
    exact (Subgroup.normalClosure_eq_self π.ker).symm
  exact Module.Finite.of_injective (multiModuleToQuot _ π ψ hπ hker hψ)
    (multiModuleToQuot_injective _ π ψ hπ hker hψ)

namespace Checks.AlexanderNorm

/-- **The first homology of the maximal free abelian cover is finitely generated.** Let `H` be the
first homology modulo torsion of a compact connected 3-manifold `M`, possibly with boundary, and
`p : E → M` its maximal free abelian cover: a path-connected quotient covering for an action of `H`,
in which the lift of a loop `γ` from the point `e` ends at the translate of `e` by the class of `γ`.
The first homology `N` of `E`, on which each `h` in `H` acts by its deck transformation, is a
finitely generated module over `ℤ[H]`. -/
theorem moduleFinite_homology {E M : Type} [TopologicalSpace E] [PathConnectedSpace E]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {p : E → M} {e : E}
    [AddAction (FreeFirstHomology M (p e)) E]
    (hp : IsAddQuotientCoveringMap p (FreeFirstHomology M (p e)))
    (he : ∀ γ : FundamentalGroup M (p e),
      (hp.isCoveringMap.monodromy (FundamentalGroup.toPath γ) ⟨e, rfl⟩ : E) = classOf γ +ᵥ e)
    {N : Type*} [AddCommGroup N] [Module (AddMonoidAlgebra ℤ (FreeFirstHomology M (p e))) N]
    (Φ : N ≃+ H₁ E)
    (hΦ : ∀ h m, Φ ((AddMonoidAlgebra.single h 1 :
        AddMonoidAlgebra ℤ (FreeFirstHomology M (p e))) • m) =
      (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => h +ᵥ y, hp.continuous_const_vadd h⟩)).hom (Φ m)) :
    Module.Finite (AddMonoidAlgebra ℤ (FreeFirstHomology M (p e))) N := by
  obtain ⟨_, _, hπ, -⟩ :=
    (FurtherProofs.isFinitelyPresented_fundamentalGroup_of_chartedSpace (𝓡∂ 3) M (p e)).out
  have := Group.fg_of_surjective hπ
  obtain ⟨L⟩ := nonempty_linearEquiv_homology hp he Φ hΦ
  have := Alexander.moduleFinite_multiModule (deckClass M (p e)) deckClass_surjective
  exact Module.Finite.equiv L

end Checks.AlexanderNorm
