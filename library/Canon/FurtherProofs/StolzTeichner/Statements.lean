import Canon.FurtherTheory.StolzTeichner.CohomologyProduct
import Canon.FurtherTheory.StolzTeichner.LocalFieldTheory
import Canon.FurtherTheory.StolzTeichner.TopologicalModularForms

/-!
# Local Euclidean field theories of dimension `2|1` and topological modular forms

The conjecture of Stolz and Teichner that the concordance classes of local supersymmetric Euclidean
field theories of dimension `2|1` and degree `n` over a manifold `X` are `TMFⁿ(X)`.

The source leaves the definition of local theories open. They extend the known field theories to
bordisms with corners, but neither their target nor the extension of the twists is known. So the
conjecture is stated for given data of this kind.

## Main definitions

* `FurtherProofs.StolzTeichnerConjecture`: the conjecture.
-/

open CategoryTheory FurtherTheory
open scoped Manifold ContDiff

namespace FurtherProofs

/-- The **Stolz–Teichner conjecture** in dimension `2|1`, for a given target and given extended
twists: for every integer `n` the concordance classes of local `2|1`-dimensional Euclidean field
theories of degree `n` over smooth manifolds `X` are in bijection with `TMFⁿ(X)`, naturally in `X`
and compatibly with products.

The source leaves open which target and extended twists `D` are the right ones. So this is a
property of `D`, and the library claims it for none.

Catalogue: qt-thm-w-stolzteichner-conjecture-tmf-case
First proved or stated (we believe): Stolz, Teichner (2011), Supersymmetric field theories and generalized cohomology.
See more: stolz-teichner-supersymmetric-field-theories p.11, stolz-teichner-supersymmetric-field-theories p.12
Convention: `TMF` is determined up to equivalence only, so the bijections are asked for every choice that is a positive Ω-spectrum, and there has to be one; products are compared for degrees of the same sign; the addition of concordance classes, which the source does not describe, is left out. -/
def StolzTeichnerConjecture {P : FermionicPowers.{0}} (D : LocalPowers P) : Prop :=
  (∃ M : TopologicalModularForms, IsPositiveOmega M.globalSections) ∧
  ∀ M : TopologicalModularForms, IsPositiveOmega M.globalSections →
    ∃ b : ∀ (n : ℤ) (X : TargetManifold),
        Quot (LocalFieldTheory.IsConcordant (D := D) (n := n) (X := X)) ≃
          CohomologyGroup M.globalSections n (.of X.X),
      (∀ (n : ℤ) (X Y : TargetManifold) (g : Y.Map X) (Φ : LocalFieldTheory D n X),
        b n Y (Quot.mk _ (Φ.pullback g)) = CohomologyGroup.pullback M.globalSections n
          (TopCat.ofHom ⟨g, g.contMDiff.continuous⟩) (b n X (Quot.mk _ Φ))) ∧
      ∀ (m n : ℤ) (h : 0 ≤ m * n) (X : TargetManifold) (Φ : LocalFieldTheory D m X)
        (Ψ : LocalFieldTheory D n X) (Θ : LocalFieldTheory D (m + n) X), Φ.IsProduct h Ψ Θ →
          CohomologyGroup.IsProduct (b m X (Quot.mk _ Φ)) (b n X (Quot.mk _ Ψ))
            (b (m + n) X (Quot.mk _ Θ))

end FurtherProofs
