import Canon.CobordismProgram.BaseChange.Proofs.ThomInvariance
import Canon.CobordismProgram.InfiniteLoop.Proofs.StableInvariance
import Canon.CobordismProgram.NaturalWeakEquivalence

/-!
# Invariance of the Γ-space of the Madsen–Tillmann spectrum in the base

A weak homotopy equivalence of bases induces a levelwise weak equivalence of the Γ-spaces of the
shifted Madsen–Tillmann spectra, so these Γ-spaces are weakly equivalent.

## Main results

* `CobordismProgram.MadsenTillmann.isWeakEquivalence_infiniteLoopGammaMap_pullbackMap`
* `CobordismProgram.MadsenTillmann.areWeaklyEquivalent_infiniteLoopGamma_comp`
-/

open CategoryTheory HigherCat

noncomputable section

namespace CobordismProgram.MadsenTillmann

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (θ : C(X, TopCat.infiniteGrassmannian d)) (j : ℕ) {f : C(Y, X)}

/-- The Γ-spaces of shifted Madsen–Tillmann spectra are invariant under weak homotopy
equivalences of bases, at every pointed set. -/
theorem isWeakEquivalence_infiniteLoopGammaMap_pullbackMap (hf : f.IsWeakHomotopyEquiv)
    (m : SegalGamma) :
    IsWeakEquivalence ((infiniteLoopGammaMap (pullbackMap θ j f)).app m) :=
  isWeakEquivalence_infiniteLoopGammaMap _ (weakEquivalences_pullbackMap θ j hf) m

/-- The Γ-space of a pulled-back Madsen–Tillmann spectrum is weakly equivalent to that of the
spectrum itself. -/
theorem areWeaklyEquivalent_infiniteLoopGamma_comp (hf : f.IsWeakHomotopyEquiv) :
    AreWeaklyEquivalent (infiniteLoopGamma (spectrumShift (madsenTillmann (θ.comp f)) j))
      (infiniteLoopGamma (spectrumShift (madsenTillmann θ) j)) :=
  Relation.EqvGen.rel _ _ ⟨infiniteLoopGammaMap (pullbackMap θ j f),
    isWeakEquivalence_infiniteLoopGammaMap_pullbackMap θ j hf⟩

end CobordismProgram.MadsenTillmann
