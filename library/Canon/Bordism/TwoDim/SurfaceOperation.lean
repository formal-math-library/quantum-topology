/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.TQFT
import Canon.Bordism.TwoDim
import Canon.TensorCat.Coordinate
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The operation of a surface on tensor powers

A two-dimensional theory `Z` sends a surface with `p` incoming and `q` outgoing circles to a linear
map `Z(S¹)^{⊗p} → Z(S¹)^{⊗q}`.

## Main definitions

* `BordismB.TQFT.surfaceOperation`: this linear map.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace BordismB.TQFT

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- The **linear map `Z(S¹)^{⊗p} → Z(S¹)^{⊗q}` induced by a surface** `W` with `p` incoming and `q`
outgoing circles in a two-dimensional theory `Z`: the value `Z(W)`, the values of `Z` on the
circles being read as tensor powers of `Z(S¹)` by the monoidal structure of `Z`.

See more: teleman-five-lectures-tft p.12
See more: teleman-five-lectures-tft p.5 -/
def surfaceOperation {p q : ℕ}
    (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)) :
    (⨂[k]^p (Z.obj circle)) →ₗ[k] (⨂[k]^q (Z.obj circle)) :=
  (TensorCat.coordinate Z.toFunctor (Iso.refl _)).toLinearMap ∘ₗ (Z.map (Hom.mk W)).hom ∘ₗ
    (TensorCat.coordinate Z.toFunctor (Iso.refl _)).symm.toLinearMap

end BordismB.TQFT
