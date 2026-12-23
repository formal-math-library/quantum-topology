import Canon.CobordismSingularities.Collar.Proofs.Instance
import Canon.CobordismSingularities.Proofs.Excision.EncodeConfig
import Canon.CobordismSingularities.Proofs.Excision.Theorem

/-!
# Functors are pairs, from excision of configurations

For a singularity datum the bordisms of the shorter datum and of the datum are encoded in
configurations. When the configurations without top stratum together with the collar parts of the
labels are an equivalence into all configurations, the encodings are equivalences and each label
has a model, the functors out of the bordisms of the datum are the pairs.

## Main results

* `CobordismSingularities.isWeakEquivalence_evalPairs_of_excision`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities

open Collar (part_le_attached le_attached phiBelow sourcePhi toSource isProductLabel)

variable {n k : ℕ} (X : SingularityDatum n (k + 1)) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Functors are pairs, from excision.** -/
theorem isWeakEquivalence_evalPairs_of_excision (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) {g : Functor.uncurry.obj X.below.bord ⟶
      (Excision.lowerSub X.toShape).toDiagram}
    (hg : IsEquivFor C g)
    (hf : IsEquivFor C (Excision.encodeConfig X.toShape X.length_le X.isLink))
    (wι : Functor.uncurry.map X.inclusion ≫ Excision.encodeConfig X.toShape X.length_le X.isLink =
      g ≫ Sub.homOfLE (Excision.lowerSub_le_configSub X.toShape))
    (he : IsEquivFor C (Sub.homOfLE (Excision.attached_le_configSub X.toShape)))
    (h : ∀ x, Collar.IsLabelModel C g (Excision.encodeConfig X.toShape X.length_le X.isLink)
      ((part_le_attached (Excision.lowerSub X.toShape) (Excision.collarPartSub X.toShape) x).trans
        (Excision.attached_le_configSub X.toShape))
      (phiBelow (isProductLabel X x)) (sourcePhi (isProductLabel X x))
      (toSource (n - (k + 1)) n)) :
    IsWeakEquivalence (X.evalPairs C) :=
  Collar.isWeakEquivalence_evalPairs_of_isLabelModel hC hD hg hf
    (Excision.collarPartSub_inter_le X.toShape) (Excision.attached_le_configSub X.toShape) he wι h

end CobordismSingularities

end
