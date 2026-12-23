import Canon.FurtherTheory.StolzTeichner.UnderlyingSpectrum
import Canon.Lemmas.FurtherTheory.StolzTeichner.Comparison
import Canon.Lemmas.FurtherTheory.StolzTeichner.RingMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereGroups

/-!
# Tests for the underlying spectrum of a commutative ring spectrum
-/

namespace FurtherTheory

open CategoryTheory SequentialSpectrum FurtherNotions

namespace UnderlyingSpectrum

/-- The homotopy groups of the underlying spectrum are the naive homotopy groups of the orthogonal
spectrum. -/
theorem nonempty_addEquiv_naiveHomotopyGroup (A : CommutativeRingSpectrum) (k : ℤ) :
    Nonempty (Additive ((underlyingSpectrum.obj A).homotopyGroup k) ≃+
      OrthogonalSpectrum.naiveHomotopyGroup A.obj.toMatrixGroupSpectrum k) :=
  ⟨homotopyGroupEquiv A k⟩

/-- Example: the sphere ring spectrum has the sphere spectrum as underlying spectrum. -/
theorem nonempty_iso_sphereSpectrum :
    Nonempty (toHomotopyCategory.obj (underlyingSpectrum.obj sphereRing) ≅
      toHomotopyCategory.obj sphereSpectrum.{0}) :=
  ⟨toHomotopyCategory.mapIso (reversalIso sphereRing) ≪≫
    SphereRing.fundamentalLoops.iso sphereFundamentalLoops⟩

/-- Example: the group `π₀` of the sphere is infinite cyclic. -/
theorem nonempty_sphere_zero :
    Nonempty (Additive ((underlyingSpectrum.obj sphereRing).homotopyGroup 0) ≃+ ℤ) :=
  ⟨(homotopyGroupEquiv sphereRing 0).trans sphereZeroEquiv.symm⟩

/-- A map of ring spectra is determined by the map of underlying spectra. -/
theorem map_injective {A B : CommutativeRingSpectrum} {φ ψ : A ⟶ B}
    (h : underlyingSpectrum.map φ = underlyingSpectrum.map ψ) : φ = ψ := by
  exact ringSpectrum_hom_ext fun n x =>
    congrArg (fun f : underlyingSpectrum.obj A ⟶ underlyingSpectrum.obj B => f.app n x) h

/-- Not every map of underlying spectra is a map of ring spectra: the constant map of the sphere
does not preserve the unit. -/
theorem not_full : ¬ underlyingSpectrum.Full := by
  intro h
  let f : underlyingSpectrum.obj sphereRing ⟶ underlyingSpectrum.obj sphereRing :=
    { app n := .const _ (sphereRing.obj.base n)
      app_base n := rfl
      app_structMap n t x := ((sphereRing.obj.μ_base 1 n _ _ _ (sphereRing.obj.base n)).2).symm }
  have h0 : f.app 0 sphereRing.obj.ι = sphereRing.obj.ι :=
    (congrArg (fun g : underlyingSpectrum.obj sphereRing ⟶ underlyingSpectrum.obj sphereRing =>
      g.app 0 sphereRing.obj.ι) (underlyingSpectrum.map_preimage f)).symm.trans
        (underlyingSpectrum.preimage f).hom.f_ι
  exact OnePoint.infty_ne_coe _ h0

end UnderlyingSpectrum

end FurtherTheory
