/-
Substitutions into two pieces, as sums over divisions of lists.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Formal

/-!
# Substitutions into two pieces

For a substitution that sends every vector to two vectors, the composite of a formal functional
is the sum over the divisions of a list of its values on the two images joined.

## Main results

* `BVBFV.comap_eq_sum_splits`.
-/

universe u w u'

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {W' : GradedSpace.{u'}} {R : Type w} [CommRing R] [Algebra ℝ R]

/-- **A substitution with two images is the sum over the divisions of a list.** -/
theorem comap_eq_sum_splits (L : GradedMap W' W 0) (p q : W'.Point → W.Point)
    (hL : ∀ x, L.apply x = [p x, q x]) (hp : ∀ x, W.degree (p x).1 = W'.degree x.1)
    (hq : ∀ x, W.degree (q x).1 = W'.degree x.1) {f : List W.Point → R}
    (hf : f ∈ formalFunctionals W R) (l : List W'.Point) :
    comap L f l =
      ((splits R l).map fun s => s.2.2 * f (s.1.map p ++ s.2.1.map q)).sum := by
  induction l generalizing f with
  | nil => simp [splits]
  | cons x l ih =>
    rw [comap_cons, hL, splits, sum_map_flatMap_pair]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (insertion_mem hf (p x)), ih (insertion_mem hf (q x))]
    refine congrArg₂ (· + ·) rfl (congrArg List.sum (List.map_congr_left fun s _ => ?_))
    show s.2.2 * f (q x :: (s.1.map p ++ s.2.1.map q)) =
      koszulSign R (W'.degree x.1) (W'.listDegree s.1) * s.2.2 *
        f (s.1.map p ++ q x :: s.2.1.map q)
    rw [formalFunctionals_perm_cons hf, listDegree_map p hp, hq,
      koszulSign_comm (W'.listDegree s.1)]
    linear_combination (-s.2.2 * f (q x :: (s.1.map p ++ s.2.1.map q))) *
      koszulSign_mul_self (R := R) (W'.degree x.1) (W'.listDegree s.1)

end BVBFV
