import Canon.CobordismSingularities.Datum
import Canon.CobordismSingularities.Reduction.Proofs.EmptyTop
import Canon.CobordismSingularities.Reduction.Proofs.LengthZero

/-!
# Data without labels of the greatest codimension

If a datum of length `k + 1` has no labels of codimension `k + 1`, the inclusion of the bordisms
of the datum of length `k` below it is a weak equivalence at every level; so, for one label in
codimension `0` and none in the others, the framed bordisms are levelwise equivalent to the
bordisms of the datum.
-/

open CategoryTheory HigherBord

namespace CobordismSingularities.SingularityDatum

variable {n k : ℕ}

/-- With no label in the greatest codimension the inclusion of the shorter datum is a weak
equivalence at every level. -/
theorem isWeakEquivalence_inclusion (X : SingularityDatum n (k + 1))
    (h : IsEmpty (X.Label (Fin.last (k + 1)))) (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((X.inclusion.app m).app K) :=
  Reduction.isWeakEquivalence_of_isEmpty_top (X := X.toShape) h ((X.inclusion.app m).app K)
    (fun _ _ => rfl) fun _ q j β => by
      show X.toShape.shiftGraphs q.1.2 _ β = _
      simp only [SingularityShape.shiftGraphs]
      exact congrFun (Fin.lastCases_castSucc (motive := fun j => Fin _ → Set (X.toShape.Graph j _))
        j) β

/-- For one regular label and no singular labels the inclusion of the framed bordisms is a weak
equivalence at every level. -/
theorem isWeakEquivalence_baseInclusion (X : SingularityDatum n k) [Subsingleton (X.Label 0)]
    (h : ∀ i : Fin k, IsEmpty (X.Label i.succ)) (x : X.Label 0) (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((X.baseInclusion x).app m).app K) :=
  isWeakEquivalence_baseInclusion_of isWeakEquivalence_inclusion X inferInstance h x m K

end CobordismSingularities.SingularityDatum
