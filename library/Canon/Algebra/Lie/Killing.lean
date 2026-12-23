import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Trace

/-!
# The Killing form of a Lie algebra

`LieAlgebra.killing k g` is the bilinear form `κ(x, y) = tr(ad x ∘ ad y)` on a Lie algebra `g`.
-/

namespace LieAlgebra

variable (k g : Type*) [CommRing k] [LieRing g] [LieAlgebra k g]

/-- The Killing form of a Lie algebra `g` over `k`: the bilinear form on `g` with
`κ(x, y) = tr(ad x ∘ ad y)`, where `ad x` is the endomorphism `y ↦ ⁅x, y⁆` of `g` and the trace is
that of a `k`-linear endomorphism of `g`.

Convention: stated over a commutative ring `k` with no condition on `g`; when `g` has no finite basis over `k`, in particular outside finite dimension over a field, `LinearMap.trace` is zero and so is this form.

See more: frenkel-langlands-loop-groups p.42
See more: cdm-vassiliev-book p.464 -/
noncomputable def killing : LinearMap.BilinForm k g :=
  LinearMap.mk₂ k (fun x y => LinearMap.trace k g (ad k g x ∘ₗ ad k g y))
    (fun x x' y => by rw [map_add, LinearMap.add_comp, map_add])
    (fun c x y => by rw [map_smul, LinearMap.smul_comp, map_smul])
    (fun x y y' => by rw [map_add, LinearMap.comp_add, map_add])
    (fun c x y => by rw [map_smul, LinearMap.comp_smul, map_smul])

end LieAlgebra
