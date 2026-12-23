/-
The residual fields of two polarised manifolds together.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold

/-!
# Residual fields of two polarised manifolds

Before two manifolds are glued, the residual fields are those of both.

## Main definitions

* `BVBFV.PairResidual P₁ P₂ g`: the residual fields `V₁ × V₂` of degree `g`.
-/

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The residual fields `V₁ × V₂` of the two pieces.

See more: cmr-perturbative-quantum-gauge p.43
Convention: the product taken degree by degree. -/
abbrev PairResidual (P₁ P₂ : PolarisedManifold n) (g : ℤ) : Type :=
  ResidualFields P₁ g × ResidualFields P₂ g

end BVBFV
