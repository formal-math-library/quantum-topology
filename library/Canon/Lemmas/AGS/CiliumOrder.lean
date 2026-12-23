import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern

/-!
# The handles of a sum of punctured tori

In the gluing pattern of `g` punctured tori the loops of one handle are linked and those of
different handles are unlinked, the earlier first.

## Main results

* `AGS.foot_rep_puncturedTorus`: the feet.
* `AGS.crossing_rep_puncturedTorus`: the crossings.
-/

open CategoryTheory MonoidalCategory GluingPattern

namespace AGS

/-- The feet of the loops of `g` punctured tori: those of the `t`-th torus are `4 t, …, 4 t + 3`,
alternating between its two loops. -/
theorem foot_rep_puncturedTorus : ∀ (g : ℕ) (i : Fin (2 * g)),
    ((GluingPattern.puncturedTorus.rep g).foot (.inl i) : ℕ) = 4 * (i / 2) + i % 2 ∧
      ((GluingPattern.puncturedTorus.rep g).foot (.inr i) : ℕ) = 4 * (i / 2) + i % 2 + 2
  | 0, i => i.elim0
  | g + 1, i => by
    have ih := foot_rep_puncturedTorus g
    revert i
    change ∀ i : Fin (2 * g + 2), _
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [GluingPattern.rep, GluingPattern.sum, GluingPattern.foot, Equiv.sumSumSumComm]
        using ih i
    · fin_cases i <;>
        simp [GluingPattern.rep, GluingPattern.sum, GluingPattern.foot, Equiv.sumSumSumComm,
          GluingPattern.puncturedTorus] <;> omega

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- An earlier loop of `g` punctured tori and a later one cross by the linked crossing in one
torus and by the braiding otherwise. -/
theorem crossing_rep_puncturedTorus {F : C} (L N : F ⊗ F ≅ F ⊗ F) {g i j : ℕ} (hij : i < j)
    (hj : j < 2 * g) :
    (GluingPattern.puncturedTorus.rep g).crossing L N i j =
      if i / 2 = j / 2 then L.hom else (β_ F F).hom := by
  have hi := foot_rep_puncturedTorus g ⟨i, by omega⟩
  have hj' := foot_rep_puncturedTorus g ⟨j, hj⟩
  simp only at hi hj'
  simp only [GluingPattern.crossing, Fin.lt_def]
  rw [dif_pos ⟨by omega, hj⟩]
  simp only [hi.1, hi.2, hj'.1, hj'.2]
  split_ifs <;> first | rfl | omega

end AGS
