import Canon.CobordismSingularities.Datum
import Canon.Lemmas.CobordismSingularities.InclusionImage
import Canon.Lemmas.CobordismSingularities.LengthZero

/-!
# Facts on the strata of bordisms

The stratum of the greatest codimension of a bordism is by itself a tuple of framed bordisms of
that dimension, it is empty when its codimension has no label, and the inclusions of the framed
bordisms at two labels share no non-empty bordism.

## Main results

* `CobordismSingularities.SingularityDatum.exists_framed_lastStratum`: the deepest stratum.
* `CobordismSingularities.SingularityDatum.lastStratum_eq_empty`: no labels, no such stratum.
* `CobordismSingularities.SingularityDatum.eq_empty_of_baseInclusion_eq`: two labels.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

namespace SingularityDatum

variable {n k : ℕ} (X : SingularityDatum n k) {m : SegalGamma}
  {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The stratum of the greatest codimension, its labels forgotten, is a tuple of disjoint framed
bordisms of dimension `n - k` with the intervals of the bordism. -/
theorem exists_framed_lastStratum (p : ((X.bord.obj m).obj K).obj L) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin (n - k)))
        (Trivial PUnit (EuclideanSpace ℝ (Fin (n - k)))) (n - k) n m
        (fun d => (K.unop d).len) L.unop.len,
      q.1.1 = p.1.1 ∧ ∀ β, q.1.2 β = (fun z => ((z.1, ⟨PUnit.unit, z.2.snd⟩) :
        GraphInf (EuclideanSpace ℝ (Fin (n - k)))
          (Trivial PUnit (EuclideanSpace ℝ (Fin (n - k)))) n L.unop.len)) ''
        p.1.2 (Fin.last k) β := by
  have h := p.2.1 (Fin.last k)
  rw [show k - ((Fin.last k : Fin (k + 1)) : ℕ) = 0 from Nat.sub_self k] at h
  exact relabel_isStratum h

/-- Without labels in the greatest codimension every bordism has an empty deepest stratum. -/
theorem lastStratum_eq_empty [IsEmpty (X.Label (Fin.last k))]
    (p : ((X.bord.obj m).obj K).obj L) (β : Fin m) : p.1.2 (Fin.last k) β = ∅ :=
  Set.eq_empty_of_forall_notMem fun z _ => isEmptyElim (α := X.Label (Fin.last k))
    z.2.proj.ofTopology

/-- A bordism in the images of the framed bordisms at two different labels is empty. -/
theorem eq_empty_of_baseInclusion_eq {x y : X.Label 0} (hxy : x ≠ y)
    {p q : ((PBordFrGamma n n).obj m).obj K |>.obj L}
    (h : ((X.baseInclusion x).app m |>.app K).app L p =
      ((X.baseInclusion y).app m |>.app K).app L q) (j : Fin (k + 1)) (β : Fin m) :
    (((X.baseInclusion x).app m |>.app K).app L p).1.2 j β = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨h0, hx, -⟩ := (X.exists_baseInclusion_eq_iff x _).1 ⟨p, rfl⟩ j β z hz
  obtain ⟨-, hy, -⟩ := (X.exists_baseInclusion_eq_iff y _).1 ⟨q, rfl⟩ j β z (h ▸ hz)
  obtain rfl : j = 0 := Fin.ext h0
  exact hxy ((eq_of_heq hx).symm.trans (eq_of_heq hy))

end SingularityDatum

end CobordismSingularities
