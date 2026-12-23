import Canon.CobordismSingularities.LinkEvaluation
import Canon.CobordismSingularities.Test.Proofs.Comparison
import Canon.Lemmas.CobordismSingularities.Test.Cone
import Canon.CobordismSingularities.Test.Proofs.Inclusion
import Canon.Lemmas.CobordismSingularities.Test.PointLink

/-!
# One point as link and free boundaries: assembly

The end of the half-interval gives a datum whose only link is the point.  For such a datum,
forgetting the stratum is a levelwise weak equivalence to the framed bordisms with free boundary,
it carries the inclusion of the framed bordisms to theirs, and the forgotten cone lies in the
component of the half-interval.

## Main results

* `CobordismSingularities.Test.isPointLink_halfIntervalEnd`: the end gives the point as link.
* `CobordismSingularities.Test.exists_comparison`: the comparison.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismProgram

noncomputable section

namespace CobordismSingularities.Test

variable {n : ℕ} (Y : Link (n + 1) 0)

/-- A datum with one kind of singularity has one label of codimension zero. -/
instance uniqueLabelZero : Unique (Y.datum.toShape.Label 0) where
  default := ⟨Or.inl rfl⟩
  uniq := fun ⟨_⟩ => rfl

/-- A datum with one kind of singularity of codimension one has one label of this codimension. -/
instance uniqueLabelOne : Unique (Y.datum.toShape.Label (0 : Fin 1).succ) where
  default := ⟨Or.inr rfl⟩
  uniq := fun ⟨_⟩ => rfl

/-- The only link of the datum of the end of the half-interval is the point. -/
theorem isPointLink_halfIntervalEnd (n : ℕ) : IsPointLink (halfIntervalEnd n).datum.toShape :=
  isPointLink_of_box (halfIntervalEnd n).datum.isLink
    (linkIntervals (n + 1) (0 : Fin (n + 1)).val) _ repr_symm_trans_apply fun _ =>
    ⟨WithTopology.toTopology ⊥ (Link.regularLabel 0), rfl⟩

/-- **Bordisms with a point as link are bordisms with free boundary**: forgetting the stratum is a
levelwise weak equivalence, compatible with the inclusions of the framed bordisms, and the
forgotten cone lies in the component of the half-interval. -/
theorem exists_comparison (hY : IsPointLink Y.datum.toShape) :
    ∃ f : Y.datum.bord ⟶ freeBoundaryBord n,
      (∀ M K, IsWeakEquivalence ((f.app M).app K)) ∧
        Y.frInclusion ≫ f = freeBoundaryInclusion n ∧
          SSet.π₀.mk (((f.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1))).app _
              (Y.datum.cone Y.singularLabel)) =
            SSet.π₀.mk (halfIntervalCell n) :=
  let X : SingularityDatum (n + 1) 1 := Y.datum
  have : Unique (X.toShape.Label 0) := uniqueLabelZero Y
  have : Unique (X.toShape.Label (0 : Fin 1).succ) := uniqueLabelOne Y
  ⟨forgetStratum (X := X.toShape) hY, isWeakEquivalence_forgetStratum (X := X.toShape) hY,
    baseInclusion_forgetStratum X (Link.regularLabel 0) hY,
    π₀_mk_forgetStratum_cone X hY Y.singularLabel⟩

end CobordismSingularities.Test
