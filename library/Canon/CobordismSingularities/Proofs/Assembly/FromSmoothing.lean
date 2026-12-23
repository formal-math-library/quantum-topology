import Canon.CobordismSingularities.Proofs.Assembly.FromDecode
import Canon.CobordismSingularities.Proofs.Excision.BandTheorem
import Canon.CobordismSingularities.Proofs.Excision.CollarDecode
import Canon.CobordismSingularities.Proofs.Excision.Comparison.Presentation

/-!
# Functors are pairs, from smoothing

The encodings present the bordisms of a datum and of its point datum, collar parts decode to
products with the links, and excision for configurations follows from the band.  So functors out
of the bordisms of a datum are pairs as soon as configurations can be smoothed.

## Main results

* `CobordismSingularities.isWeakEquivalence_evalPairs_of_smoothing`
-/

open CategoryTheory Simplicial HigherCat CobordismLow.Local
open CobordismSingularities.Excision (HasConfigSmoothing encodePresentation
  keepsLabels_encodePresentation)
open CobordismSingularities.Collar (pointDatum)

noncomputable section

namespace CobordismSingularities

variable {n k : ℕ} {X : SingularityDatum n (k + 1)} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Functors are pairs, from smoothing.** -/
theorem isWeakEquivalence_evalPairs_of_smoothing (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) (hs : ∀ m K, HasConfigSmoothing X.toShape m K)
    (hs₀ : ∀ m K, HasConfigSmoothing (pointDatum n k X.length_le).toShape m K) :
    IsWeakEquivalence (X.evalPairs C) :=
  have hk : k < n := X.length_le
  isWeakEquivalence_evalPairs_of_decode hC hD
    (keepsLabels_encodePresentation X.length_le X.isLink) hs
    (keepsLabels_encodePresentation (X := pointDatum n k X.length_le) _
      (pointDatum n k X.length_le).isLink) hs₀
    (Excision.isEquivFor_attached_configSub (isTarget_of_isSymmetricMonoidalComplete hC)
      X.length_le fun x ↦ X.isLink (Fin.last k) x)
    fun x hx {_ _} τ hτ h ↦ by
      obtain ⟨j, hj⟩ : ∃ j, (X.link (Fin.last k) x j).Nonempty :=
        (not_forall.1 hx).imp fun _ hj ↦ Set.nonempty_iff_ne_empty.2 hj
      exact Excision.exists_isProductConfig_of_collarPart (X := X.toShape) hk
        (X.isLink (Fin.last k) x) ⟨j, hj⟩ hτ.1 hτ.2 h

end CobordismSingularities

end
