import Canon.CobordismSingularities.Proofs.Assembly.Final
import Canon.CobordismSingularities.Proofs.Assembly.FromSmoothing
import Canon.CobordismSingularities.Proofs.Excision.Comparison.ConfigSmoothing
import Canon.CobordismSingularities.Statements

/-!
# The cobordism hypothesis with singularities: proofs

Functors out of the bordisms of a framed datum of singularities into a target with duals form an
`∞`-groupoid and are the pairs of a functor out of the bordisms of the shorter datum and values on
the cones.
-/

open CategoryTheory Simplicial HigherCat HigherBord CobordismProgram

namespace CobordismSingularities

/-- Proof of `CobordismSingularities.cobordism_hypothesis_framed_singularities`.

Route: the source deduces the theorem from the cobordism hypothesis with structure (Theorem
2.4.18), from the relative cobordism hypothesis for the cone of a functor (Theorem 4.3.19, its
proof omitted there) and from the observation that the bordisms of the datum are that cone. For
the first, targets with duals see the end and the half cell as equivalences
(`Looping.isEquivFor_cellNat_endCell`, `Looping.isEquivFor_cellNat_halfCell`): looping reduces
them to the framed hypothesis (`HigherBord.cobordism_hypothesis_framed_proved`) and to the
theorem with a domain wall (`cobordism_hypothesis_framed_domain_wall_proved`) in dimension
`n - k`. For the second,
cells attached along their targets to a model compute functors as pairs
(`isWeakEquivalence_lift_evalCells_of_image_eq`,
`Collar.isWeakEquivalence_evalPairs_of_isLabelModel`).
For the observation, bordisms are configurations with collars
(`Excision.encodePresentation`, `Excision.SmoothPresentation.isEquivFor`, by smoothing with
`Excision.hasConfigSmoothing`), the collar part of a label is the product of the point
datum with its link (`Collar.isEquivFor_product`), and these parts with the configurations without
top stratum give all configurations (`Excision.isEquivFor_attached_configSub`). The
`∞`-groupoid, part (a) of Remark 2.4.7 for framed bordisms, is `isEssentiallyConstant_bord`: the
objects come from framed ones, which functors send to dualizable objects. Departures: manifolds of
dimension `n - k - 1` enter as boundaries of framed ones of dimension `n - k`; no cone category
and no general relative hypothesis are formed; the square is cocartesian only as seen by targets
with duals. -/
theorem cobordism_hypothesis_framed_singularities_proved {n k : ℕ} (X : SingularityDatum n (k + 1))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun X.bord C) ∧
      IsWeakEquivalence (X.evalPairs C) :=
  ⟨isEssentiallyConstant_bord X hC, isWeakEquivalence_evalPairs_of_smoothing hC hD
    (fun m K ↦ Excision.hasConfigSmoothing X.length_le X.isLink m K)
    fun m K ↦ Excision.hasConfigSmoothing (Collar.pointDatum n k X.length_le).length_le
      (Collar.pointDatum n k X.length_le).isLink m K⟩

end CobordismSingularities
