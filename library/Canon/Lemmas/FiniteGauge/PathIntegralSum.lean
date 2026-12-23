/-
The path integral of a bordism as a sum over the classes of the bundles with a morphism from
the restriction to the outgoing end.
-/
import Canon.FiniteGauge.PathIntegral
import Canon.Lemmas.CategoryTheory.CostructuredArrowCore
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.CylinderSphere

/-!
# The path integral as a sum over the comma category of the restriction

The path integral of a bordism sums over the classes of `FiniteGauge.RelativeBundle`, the pairs
of a bundle and an isomorphism of its restriction to the outgoing end with a given bundle.
Principal bundles form a groupoid, so these are the classes of the comma category of the
restriction functor, in which the identifications and the morphisms are any morphisms of
bundles; the lemmas on the sums over the bundles with a given boundary value are stated for
that category.

## Main statements

* `FiniteGauge.pathIntegral_eq_finsum_costructuredArrow`: the path integral is the sum, over
  the classes of the comma category of the restriction functor, of the summands of
  representatives.
-/

open CategoryTheory AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

open PrincipalBundleB

section Summand

open Simplicial Opposite

universe u v

variable {Γ : Type v} [Group Γ] {X Y₀ Y₁ : Type u} [TopologicalSpace X] [TopologicalSpace Y₀]
  [TopologicalSpace Y₁] {ι₀ : C(Y₀, X)} {ι₁ : C(Y₁, X)} {y₀ : singularChain Y₀ 2}
  {y₁ : singularChain Y₁ 2} [Fact (singularChainBoundary Y₀ 2 y₀ = 0)]
  [Fact (singularChainBoundary Y₁ 2 y₁ = 0)] {ω : Γ → Γ → Γ → Circle}

/-- **The summand of the path integral depends on the class only.**  An isomorphism between
two bundles on `X` with an identification of the pull-back to `Y₁`, compatible with the
identifications, carries the summand of the one to the summand of the other. -/
theorem map_iso_hom_chainAction_eq_of_hom (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁))
    (v : ModuleCat.sectionsSubmodule (cycleLineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    {Q : PrincipalBundleB Γ Y₁}
    {a b : CostructuredArrow (pullbackFunctor Γ ι₁).core (Core.mk Q)} (f : a ⟶ b) :
    (cycleLineBundle ω hω y₁).map a.hom.iso.hom
        (a.left.of.cycleChainAction ω hω z (v.1 (a.left.of.pullback ι₀))) =
      (cycleLineBundle ω hω y₁).map b.hom.iso.hom
        (b.left.of.cycleChainAction ω hω z (v.1 (b.left.of.pullback ι₀))) := by
  have hv : (cycleLineBundle ω hω y₀).map (f.left.iso.hom.pullback ι₀)
      (v.1 (a.left.of.pullback ι₀)) = v.1 (b.left.of.pullback ι₀) :=
    v.2 (f.left.iso.hom.pullback ι₀)
  have hw : (cycleLineBundle ω hω y₁).map a.hom.iso.hom =
      (cycleLineBundle ω hω y₁).map (f.left.iso.hom.pullback ι₁) ≫
        (cycleLineBundle ω hω y₁).map b.hom.iso.hom :=
    (congrArg (cycleLineBundle ω hω y₁).map (CostructuredArrow.w_core f).symm).trans
      ((cycleLineBundle ω hω y₁).map_comp ((pullbackFunctor Γ ι₁).map f.left.iso.hom) b.hom.iso.hom)
  rw [← hv, chainAction_hom f.left.iso.hom hω z, hw]
  rfl

end Summand

variable {Γ : Type} [Group Γ] [Finite Γ] {ω : Γ → Γ → Γ → Circle}
  {hω : groupCohomology.IsMulCocycle₃B ω} {Y₀ Y₁ : ClosedOrientedManifold 2} {W : BordismB Y₀ Y₁}
  {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁}

/-- **The path integral as a sum over the comma category.**  The path integral of a bordism
`W` is the sum, over the isomorphism classes of the pairs `(P, θ)` of a bundle `P` on `W` and a
morphism `θ` from its restriction to the outgoing end to `Q`, of the inverse of the number of
the automorphisms of a representative times the image under `θ` of the action of `P` on the
value of the section at the restriction of `P` to the incoming end. -/
theorem pathIntegral_eq_finsum_costructuredArrow (z : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (cycleLineBundle ω hω y₀.chain ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y₁.carrier) :
    pathIntegral ω hω z v Q =
      ∑ᶠ c : Quotient (isIsomorphicSetoid (CostructuredArrow (pullbackFunctor Γ W.outEnd) Q)),
        (Nat.card (Aut c.out) : ℂ)⁻¹ • (cycleLineBundle ω hω y₁.chain).map c.out.hom
          (c.out.left.cycleChainAction ω hω z.toChainBetween
            (v.1 (c.out.left.pullback W.inEnd))) := by
  have key := CostructuredArrow.finsum_isoClass_ofCore (pullbackFunctor Γ W.outEnd) Q
    (fun b : CostructuredArrow (pullbackFunctor Γ W.outEnd) Q =>
      (Nat.card (Aut b) : ℂ)⁻¹ • (cycleLineBundle ω hω y₁.chain).map b.hom
        (b.left.cycleChainAction ω hω z.toChainBetween (v.1 (b.left.pullback W.inEnd))))
    fun a b h => by
      obtain ⟨e⟩ := h
      simp only
      rw [Nat.card_congr e.conjAut.toEquiv,
        map_hom_chainAction_eq_of_hom hω z.toChainBetween v e.hom]
  have hcard : ∀ a : CostructuredArrow (pullbackFunctor Γ W.outEnd).core (Core.mk Q),
      Nat.card (Aut a) =
        Nat.card (Aut ((CostructuredArrow.ofCore (pullbackFunctor Γ W.outEnd) Q).obj a)) :=
    fun a => Nat.card_congr
      (CostructuredArrow.autMulEquivOfCore (pullbackFunctor Γ W.outEnd) Q a).toEquiv
  refine Eq.trans (finsum_congr fun c => ?_) key
  exact congrArg (fun n : ℕ => (n : ℂ)⁻¹ • (cycleLineBundle ω hω y₁.chain).map c.out.hom.iso.hom
    (c.out.left.of.cycleChainAction ω hω z.toChainBetween (v.1 (c.out.left.of.pullback W.inEnd))))
    (hcard c.out)

end FiniteGauge
