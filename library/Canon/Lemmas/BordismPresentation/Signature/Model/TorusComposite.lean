/-
Composites of 2-cells of weight zero along a torus.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.GoodCells
import Canon.Lemmas.BordismPresentation.Signature.Model.TorusDefect

/-!
# Composites along a torus

Let the closed-up surface of the middle of a vertical composite of cells of weight zero be a
torus, with maps `q` and `a` to the circle whose classes have the value `1` on `(a, q)`.  If the
class of `a` extends over the bounding 3-manifold and that of `q` outside the middle in both
factors, the composite has weight zero.

## Main results

* `BordismPresentation.Signature.hasZeroSignature_comp_of_torus`.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff
open Set Function AlgebraicTopology Manifold BordismB BordismB.CSig Bordism
open BordismPresentation.SignatureLayer

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory} {c d : B.toSymMonBicat.carrier}

/-- **A composite along a torus has weight zero** when one class comes from both sides. -/
theorem hasZeroSignature_comp_of_torus {f g h : c ⟶ d} {η : f ⟶ g} {θ : g ⟶ h}
    (hη : (B.hom₂ η).HasZeroSignature) (hθ : (B.hom₂ θ).HasZeroSignature)
    (T : (B.hom g).closed.carrier ≃ₜ TorusCup.Torus)
    {q q₁ a : C((B.hom g).closed.carrier, UnitAddCircle)}
    (hq₁ : circleClass q₁ = circleClass q)
    (ha : circleClass a ∈
      LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (boundaryMap (B.hom g))))
    (hval : ∀ {σ : singularChain (B.hom g).closed.carrier 2},
      IsFundamentalCycle (B.hom g).closed.orientation σ →
      singularChainBoundary (B.hom g).closed.carrier 2 σ = 0 →
      ∀ {C : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (B.hom g).closed.carrier ℝ 1)},
        (∀ φ ψ : singularCocyclesB ℝ (B.hom g).closed.carrier ℝ 1,
          C (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) →
        C (circleClass a) (circleClass q) = 1)
    (hX : ∀ x, TwoClass.mk x = B.hom₂ η → ∃ G : C(↥(closure (range x.inclTarget)ᶜ), UnitAddCircle),
      ∀ p hp, G ⟨x.inclTarget ((B.hom g).boundaryIncl p), hp⟩ = q₁ p)
    (hY : ∀ y, TwoClass.mk y = B.hom₂ θ → ∃ G : C(↥(closure (range y.inclSource)ᶜ), UnitAddCircle),
      ∀ p hp, G ⟨y.inclSource ((B.hom g).boundaryIncl p), hp⟩ = q p) :
    (B.hom₂ (η ≫ θ)).HasZeroSignature := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, κ₁, κ₂, -, hg, -⟩ :=
    B.bicategoryCells.isVComp η θ
  obtain ⟨G, hG⟩ := hX x hx
  obtain ⟨G', hG'⟩ := hY y hy
  refine ⟨z, hz, fun U hU => ?_⟩
  simpa using isSignature_add_of_torus hg T hq₁ hG hG' ha hval U hU
    ((TwoClass.hasZeroSignature_mk_iff x).1 (hx.symm ▸ hη) _ (hU.preimage hg.1.1))
    ((TwoClass.hasZeroSignature_mk_iff y).1 (hy.symm ▸ hθ) _ (hU.preimage hg.1.2))

end BordismPresentation.Signature
