import Canon.AlgebraicTopology.SimplicialSpace.SemiSegal

namespace ChainSimplexWidening

open CategoryTheory

/-- The instance: for `J = [2]`, `i₋ = 0`, `i₊ = 2`, the repeated label `v = (1, 1)` and
`σ = id`, the chain `τ_{I,σ}` is defined and stalls: its vertices `1` and `2` are the same path
`{0, 1, 2}`, so its last edge is an identity (a degenerate simplex, which a labelling strictly
decreasing inside `(i₋, i₊)` never gives). -/
theorem chainSimplex_repeated_obj_one_eq_obj_two :
    ((SimplicialThickening.chainSimplex (J := Fin 3) (i := 0) (j := Fin.last 2)
      (Fin.zero_le _) ![1, 1] (fun _ => ⟨Fin.zero_le _, Fin.le_last _⟩)
      (Equiv.refl (Fin 2))).obj 1).I =
    ((SimplicialThickening.chainSimplex (J := Fin 3) (i := 0) (j := Fin.last 2)
      (Fin.zero_le _) ![1, 1] (fun _ => ⟨Fin.zero_le _, Fin.le_last _⟩)
      (Equiv.refl (Fin 2))).obj 2).I := by
  ext x
  simp [SimplicialThickening.chainSimplex]
  fin_cases x <;> simp

/-- The dropped hypothesis fails at that instance: the labelling `v = (1, 1)` of the chain above
is not strictly decreasing. -/
theorem not_strictAnti_repeated : ¬ StrictAnti (![1, 1] : Fin 2 → Fin 3) := fun h =>
  absurd (h (show (0 : Fin 2) < 1 by decide)) (by decide)

/-- An instance of the printed case: for `J = [3]`, `i₋ = 0`, `i₊ = 3` and the strictly decreasing
labelling `v = (2, 1)` with `σ = id`, the vertices `1` and `2` of `τ_{I,σ}` differ: `1` lies in
the second and not in the first. -/
theorem chainSimplex_strictAnti_obj_one_ne_obj_two :
    StrictAnti (![2, 1] : Fin 2 → Fin 4) ∧
    (1 : Fin 4) ∉ ((SimplicialThickening.chainSimplex (J := Fin 4) (i := 0) (j := Fin.last 3)
      (Fin.zero_le _) ![2, 1] (fun _ => ⟨Fin.zero_le _, Fin.le_last _⟩)
      (Equiv.refl (Fin 2))).obj 1).I ∧
    (1 : Fin 4) ∈ ((SimplicialThickening.chainSimplex (J := Fin 4) (i := 0) (j := Fin.last 3)
      (Fin.zero_le _) ![2, 1] (fun _ => ⟨Fin.zero_le _, Fin.le_last _⟩)
      (Equiv.refl (Fin 2))).obj 2).I := by
  refine ⟨fun a b hab => ?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all
  · simp [SimplicialThickening.chainSimplex]
  · simp [SimplicialThickening.chainSimplex]

end ChainSimplexWidening
