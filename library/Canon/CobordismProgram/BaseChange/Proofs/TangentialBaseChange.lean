import Canon.CobordismProgram.TangentialStructure
import Canon.CobordismProgram.BaseChange.Proofs.BundleMap
import Canon.Lemmas.CobordismProgram.Theta.Riemannian

/-!
# Tangential structures under a change of base

The pullback of a tangential structure along a map of bases maps isometrically to it.  Over a
weak homotopy equivalence, bordisms with the pulled-back structure are weakly equivalent to those
with the structure itself.

## Main results

* `CobordismProgram.BaseChange.isWeakEquivalence_tangentialMap`: the invariance.
-/

open CategoryTheory Opposite Set Topology Bundle HigherBord HigherCat

noncomputable section

namespace CobordismProgram

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

namespace BaseChange

variable {Y : Type} [TopologicalSpace Y] (f : C(Y, X))

/-- The fibres of a pulled-back tangential structure are those of the structure itself. -/
def fibreIso (y : Y) : TangentialFibre (θ.comp f) y ≃ₗᵢ[ℝ] TangentialFibre θ (f y) :=
  LinearIsometryEquiv.refl ℝ (TangentialFibre θ (f y))

/-- The identification of fibres is continuous on total spaces. -/
theorem continuous_totalMap_fibreIso : Continuous (totalMap (n := d) f (fibreIso θ f)) :=
  continuous_induced_rng.2 (((f.continuous.comp continuous_fst).prodMk continuous_snd).comp
    (continuous_induced_dom (f := TangentialFibre.incl)))

/-- The map of bordisms with tangential structure along a map of bases. -/
def tangentialMap (k : ℕ) :
    PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre (θ.comp f)) d k ⟶
      PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d k :=
  bundleMap f (fibreIso θ f) (continuous_totalMap_fibreIso θ f) k

/-- **Invariance in the base.** Along a weak homotopy equivalence of bases, bordisms with the
pulled-back tangential structure are weakly equivalent to those with the structure. -/
theorem isWeakEquivalence_tangentialMap (hf : f.IsWeakHomotopyEquiv)
    (i : CobordismLow.Local.Index d) :
    HigherCat.IsWeakEquivalence ((Functor.uncurry.map (tangentialMap θ f d)).app i) :=
  isWeakEquivalence_bundleMap (hι := continuous_totalMap_fibreIso θ f) f (fibreIso θ f) hf i

end BaseChange

end CobordismProgram
