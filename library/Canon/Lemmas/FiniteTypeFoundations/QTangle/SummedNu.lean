import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stack

/-!
# The integral with one more `ν` on some components

For surgery on a part `L` of a q-tangle the series `ν` is summed once more onto every component of
`L`.  A series on one component commutes with everything, so it does not matter in which order this
is done, nor whether the new copies are counted with the exponents of the old ones.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.integralNu_eq_prod_onComponent`: `Z(L^ν ∪ γ)` is
  `Z(L ∪ γ)` with a copy of `ν` summed onto each component of `L`.
-/

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

open StrandChord Jacobi

variable {R : Type*} [CommRing R] [Algebra ℚ R] {X : Type} [DecidableEq X] [Fintype X]

omit [Algebra ℚ R] in
/-- A series on one component commutes with every series. -/
private theorem onComponent_commute (x : X) (a : CompletedChordAlgebra R (Fin 1))
    (u : CompletedChordAlgebra R X) : Commute (onComponent x a) u :=
  commute_completed_pull_single x a u

/-- The factors at the members of a subset split off from a product of central factors. -/
private theorem prod_map_add_indicator (Φ : CompletedChordAlgebra R (Fin 3)) (n : X → ℕ)
    (L : X → Bool) (l : List X) :
    (l.map fun x => onComponent x (nu Φ ^ (n x + if L x then 1 else 0))).prod =
      ((l.filter L).map fun x => onComponent x (nu Φ)).prod *
        (l.map fun x => onComponent x (nu Φ ^ n x)).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h := (onComponent_commute x (nu Φ ^ n x)
      ((l.filter L).map fun x => onComponent x (nu Φ)).prod).left_comm
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    cases hx : L x
    · rw [List.filter_cons_of_neg (by simp [hx])]
      simpa using h _
    · have e : onComponent x (nu Φ ^ (n x + 1)) =
          onComponent x (nu Φ) * onComponent x (nu Φ ^ n x) := by
        rw [pow_succ', onComponent, onComponent, onComponent, map_mul]
      rw [List.filter_cons_of_pos hx, List.map_cons, List.prod_cons, if_pos rfl, e, mul_assoc,
        mul_assoc, h]

/-- **A copy of `ν` summed onto each component of `L`.**  The series `Z(L^ν ∪ γ)` of a q-tangle
diagram with a part `L` is its integral `Z(L ∪ γ)`, the image of the composite value with one `ν`
for each minimum, multiplied before passing to Jacobi diagrams by a copy of `ν` on each component
of `L`. -/
theorem integralNu_eq_prod_onComponent (D : QTangleDecomposition X)
    (Φ : CompletedChordAlgebra R (Fin 3)) (L : X → Bool) :
    D.integralNu Φ L = completedChordsToJacobi R D.closed
      (((Finset.univ.filter fun x => L x).toList.map fun x => onComponent x (nu Φ)).prod *
        D.withNu Φ D.numMinima) := by
  have hperm : ((Finset.univ.filter fun x => L x).toList).Perm (Finset.univ.toList.filter L) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((Finset.nodup_toList _).filter _)).2
      fun x => by simp
  have hcomm : ((Finset.univ.filter fun x => L x).toList.map
      fun x => onComponent x (nu Φ)).Pairwise Commute :=
    List.pairwise_map.2 (List.pairwise_of_forall fun x _ => onComponent_commute x _ _)
  rw [(hperm.map _).prod_eq' hcomm, withNu, ← mul_assoc, ← prod_map_add_indicator]
  rfl

end FiniteTypeFoundations.QTangleDecomposition
