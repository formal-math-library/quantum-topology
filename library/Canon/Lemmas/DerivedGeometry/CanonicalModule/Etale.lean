import Canon.Lemmas.DerivedGeometry.CanonicalModule.Functoriality
import Canon.Lemmas.RingTheory.BaseChangeMapExterior
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Top forms along étale maps

When the differentials are finite projective, the top forms change by base change along a formally
étale map.

## Main results

* `DerivedGeometry.isBaseChangeMap_canonicalModuleMap`.
-/

universe u

noncomputable section

namespace DerivedGeometry

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- Differentials change by base change along a formally étale map. -/
theorem isBaseChangeMap_differentialMap (f : R →ₐ[k] S) (hf : f.toRingHom.FormallyEtale) :
    f.toRingHom.IsBaseChangeMap (differentialMap f).toAddMonoidHom := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have : Algebra.FormallyEtale R S := hf
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale k R S
  refine ⟨(differentialMap f).map_smulₛₗ, fun P _ _ v hv => ?_⟩
  let : Module R P := Module.compHom P f.toRingHom
  have : IsScalarTower R S P := .of_algebraMap_smul fun _ _ => rfl
  let g : Ω[R⁄k] →ₗ[R] P := { v with map_smul' := hv }
  exact ⟨h.lift g, fun x => h.lift_eq g x,
    fun w hw => h.algHom_ext _ _ fun x => (hw x).trans (h.lift_eq g x).symm⟩

/-- **Top forms change by base change along a formally étale map.** -/
theorem isBaseChangeMap_canonicalModuleMap [Module.Finite R Ω[R⁄k]] [Module.Projective R Ω[R⁄k]]
    (f : R →ₐ[k] S) (hf : f.toRingHom.FormallyEtale) (d : ℕ) :
    f.toRingHom.IsBaseChangeMap (canonicalModuleMap f d).toAddMonoidHom :=
  (isBaseChangeMap_differentialMap f hf).exteriorPower (canonicalModuleMap f d).map_smulₛₗ
    (canonicalModuleMap_ιMulti f)

end DerivedGeometry

end
