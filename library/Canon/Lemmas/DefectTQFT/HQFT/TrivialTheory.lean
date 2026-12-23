import Canon.AlgebraicTopology.HQFT.Basic

/-!
# The trivial homotopy quantum field theory

Every X-manifold gets the ground ring and every X-cobordism and X-homeomorphism the identity.

## Main definitions

* `DefectTQFT.trivialHQFT`: this theory.
-/

open HQFT
open scoped TensorProduct

universe u v w

noncomputable section

namespace DefectTQFT

variable (X : Type v) [TopologicalSpace X] (x : X) (n : ℕ) (K : Type w) [CommRing K]

/-- The theory that gives every manifold the ground ring and every cobordism the identity. -/
def trivialHQFT : HQFT.{u} X x n K where
  space _ := ModuleCat.of K K
  act _ := LinearEquiv.refl K K
  τ _ := LinearMap.id
  projective _ := inferInstanceAs (Module.Projective K K)
  finite _ := inferInstanceAs (Module.Finite K K)
  act_comp _ _ _ _ := rfl
  act_isotopic _ _ _ := rfl
  tensorIso _ := (TensorProduct.lid K K).symm
  tensorIso_natural _ _ _ _ _ _ _ := LinearMap.ext_ring (by simp)
  tensorIso_swap _ _ _ _ := LinearMap.ext_ring (by simp)
  tensorIso_assoc _ _ _ _ _ _ _ := LinearMap.ext_ring (by simp)
  unitIso _ _ := LinearEquiv.refl K K
  tensorIso_unit_right _ _ _ _ := LinearMap.ext_ring (by simp)
  tensorIso_unit_left _ _ _ _ := LinearMap.ext_ring (by simp)
  τ_natural _ := rfl
  τ_disjointUnion _ := LinearMap.ext_ring (by simp)
  τ_gluing _ _ := rfl
  τ_cylinder _ := rfl
  τ_homotopy _ _ _ _ _ _ _ _ _ := rfl

end DefectTQFT

end
