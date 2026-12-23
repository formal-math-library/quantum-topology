import Canon.Lemmas.ComplementaryLemmas.EtalePush.Finite
import Canon.Lemmas.EtaleDuality.Basic

/-!
# The direct image along an integral morphism is exact

## Main results

* The functor `EtaleDuality.EtaleSheaf.push f` is exact if `f` is integral, for example finite.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleSheaf

variable {κ : Type u} [CommRing κ] {X Y : Scheme.{u}}

instance (f : Y ⟶ X) [IsIntegralHom f] : (push κ f).PreservesEpimorphisms where
  preserves φ _ :=
    have := (Sheaf.isLocallySurjective_iff_epi' _ φ).2 ‹_›
    (Sheaf.isLocallySurjective_iff_epi' _ _).1 (isLocallySurjective_whiskerLeft f φ)

/-- The direct image along an integral morphism is exact. -/
instance (f : Y ⟶ X) [IsIntegralHom f] : PreservesFiniteColimits (push κ f) :=
  (push κ f).preservesFiniteColimits_iff_forall_exact_map_and_epi.2 fun S hS ↦
    have := hS.epi_g
    ⟨((push κ f).preservesFiniteLimits_iff_forall_exact_map_and_mono.1 inferInstance S hS).1,
      inferInstance⟩

end EtaleDuality.EtaleSheaf
