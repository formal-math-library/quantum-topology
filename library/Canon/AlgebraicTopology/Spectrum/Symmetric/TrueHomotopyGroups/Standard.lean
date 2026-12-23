import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum


open CategoryTheory

universe u

namespace SymmetricSpectrum

namespace HomotopySetting

structure IsStandard (S : HomotopySetting.{u} SSet.SymmetricSpectrum.{u}) : Prop where
  stableEquivalence_iff {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) :
    S.stableEquivalence f ↔ SSet.SymmetricSpectrum.IsStableEquivalence f
  isOmegaSpectrum_iff (X : SSet.SymmetricSpectrum.{u}) :
    S.IsOmegaSpectrum X ↔ SSet.SymmetricSpectrum.IsOmegaSpectrum X
  naive_iso_realization (k : ℤ) {X : SSet.SymmetricSpectrum.{u}} (R : X.Realization) :
    Nonempty ((S.naive k).obj X ≅ R.homotopyGroup k)
  sphere_iso : Nonempty (S.sphere ≅ SSet.SymmetricSpectrum.sphereSpectrum.{u})
  sphereZero : ∃ e : (S.naive ((0 : ℕ) - (0 : ℕ) : ℤ)).obj S.sphere ≃+ ℤ,
    e (S.freeClass 0 0 S.sphere S.sphereIso.hom) = 1

end HomotopySetting

end SymmetricSpectrum
