import Canon.CobordismSingularities.Evaluation
import Canon.CobordismSingularities.LinkEvaluation
import Canon.CobordismSingularities.Reduction.Proofs.Inclusion
import Canon.CobordismSingularities.Reduction.Proofs.SingleLabel

/-!
# One kind of singularity, from data of any length

The datum of a link has one label in codimension `0`, one in the greatest codimension and none
between, so the bordisms of the shorter datum are levelwise equivalent to the framed bordisms. A
classification of functors by the pairs of the datum is one by a functor on the framed bordisms
and one arrow out of the unit.

## Main results

* `CobordismSingularities.Link.isWeakEquivalence_baseInclusion_below`
* `CobordismSingularities.Link.isWeakEquivalence_evalPairs_of_datum`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Link

variable {n : ℕ} {i : Fin n} (Y : Link n i)

/-- There is at most one label in each codimension. -/
theorem subsingleton_label (j : Fin (i.val + 2)) : Subsingleton (Y.datum.Label j) :=
  inferInstanceAs (Subsingleton (PLift (_ ∨ _)))

/-- There is one label in the greatest codimension. -/
instance uniqueSingularLabel : Unique (Y.datum.Label (Fin.last (i.val + 1))) where
  default := Y.singularLabel
  uniq _ := (Y.subsingleton_label _).elim _ _

/-- **Below a link the bordisms are the framed bordisms up to levelwise weak equivalence.** -/
theorem isWeakEquivalence_baseInclusion_below (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((Y.datum.below.baseInclusion (regularLabel i.val)).app m).app K) :=
  have : Subsingleton (Y.datum.below.Label 0) := Y.subsingleton_label _
  Y.datum.below.isWeakEquivalence_baseInclusion (fun d => ⟨fun x => label_elim d.isLt x⟩) _ m K

variable {Y} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **One kind of singularity from data of any length.** If functors out of the bordisms of the
datum of `Y` are classified by its pairs, they are classified by pairs of a functor out of the
framed bordisms and one arrow out of the unit at the value of the functor at `Y`. -/
theorem isWeakEquivalence_evalPairs_of_datum (hC : IsSymmetricMonoidalComplete C)
    (hX : IsWeakEquivalence (Y.datum.evalPairs C)) : IsWeakEquivalence (Y.evalPairs C) :=
  Reduction.isWeakEquivalence_lift_eval_single (ι := Y.datum.inclusion) (i := i)
    (p := fun x => Y.datum.cone x) (hp := fun x => Y.datum.isTrivialOn_cone x)
    (q := fun x => Y.datum.linkObject x) (hq := fun x => Y.datum.isTrivialOn_linkObject x) hC
    (h := fun x => (Y.datum.target_cone x).symm) hX _ (Y.isWeakEquivalence_baseInclusion_below)
    Y.isTrivialOn_object Y.singularLabel Y.linkObject_eq.symm (Y.evalPairs_condition C)

end CobordismSingularities.Link

end
