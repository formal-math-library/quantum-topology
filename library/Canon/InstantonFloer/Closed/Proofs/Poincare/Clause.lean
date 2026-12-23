/-
The groups of the Poincaré sphere in all admissible data from those in one, and Casson's number.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonClosed.TwoGenerators

/-!
# The clause of the Poincaré sphere

If one choice of admissible data has two generators of the gradings `0` and `4`, and the groups
of all admissible data agree degree by degree, then the groups are `ℤ` in Floer's degrees `1` and
`5` and zero in the others for all of them, so twice Casson's number, the signed sum of the ranks,
is `-2`.

## Main results

* `InstantonFloer.Closed.Poincare.sum_finrank_of_floer_degrees`: the signed sum of the ranks.
* `InstantonFloer.Closed.Poincare.floer_clause_of_twoGenerators`: the clause for every data.
-/

open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Closed.Poincare

/-- Groups `ℤ` in the degrees `1` and `5` and zero in the others have the signed sum `-2` of
ranks. -/
theorem sum_finrank_of_floer_degrees (G : ZMod 8 → AddCommGrpCat)
    (h : ∀ j, ((j = 1 ∨ j = 5) → Nonempty (G j ≃+ ℤ)) ∧ (¬(j = 1 ∨ j = 5) → Subsingleton (G j))) :
    ∑ j : ZMod 8, (-1 : ℤ) ^ j.val * (Module.finrank ℤ (G j) : ℤ) = -2 := by
  have hr : ∀ j, (Module.finrank ℤ (G j) : ℤ) = if j = 1 ∨ j = 5 then 1 else 0 := fun j => by
    split_ifs with hj
    · obtain ⟨f⟩ := (h j).1 hj
      rw [f.toIntLinearEquiv.finrank_eq, Module.finrank_self]
      rfl
    · have := (h j).2 hj
      rw [Module.finrank_zero_of_subsingleton]
      rfl
  simp only [hr]
  decide

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e₀ e : OrientedFrame o}
  {P₀ : PerturbationSpace e₀} {π₀ : P₀.Element} {P : PerturbationSpace e} {π : P.Element}
  {d₀ : OrientationData P₀.toPerturbationFamily π₀} {d : OrientationData P.toPerturbationFamily π}

/-- **The clause from two generators**: if the data `d₀` have two generators of the gradings `0`
and `4` and the groups of `d` are those of `d₀`, then these are `ℤ` in Floer's degrees `1` and
`5` and zero in the others, and a number `n` with twice it their signed sum of ranks is `-1`. -/
theorem floer_clause_of_twoGenerators
    {a b : IrreducibleCriticalClass P₀.toPerturbationFamily π₀} (hab : a ≠ b)
    (hall : ∀ c, c = a ∨ c = b) (ha : HasDegree a 0) (hb : HasDegree b 4)
    (hlower : ∀ j, (degreePart d₀ (j + 1)).map (differential d₀) ≤ degreePart d₀ j)
    (hequiv : ∀ j, Nonempty (gradedHomology d j ≃+ gradedHomology d₀ j)) {n : ℤ}
    (hsum : ∑ j : ZMod 8, (-1) ^ j.val * (Module.finrank ℤ (gradedHomology d (j + 3)) : ℤ) =
      2 * n) :
    n = -1 ∧ ∀ j : ZMod 8,
      ((j = 1 ∨ j = 5) → Nonempty (gradedHomology d (j + 3) ≃+ ℤ)) ∧
        (¬(j = 1 ∨ j = 5) → Subsingleton (gradedHomology d (j + 3))) := by
  have h : ∀ j : ZMod 8, ((j = 1 ∨ j = 5) → Nonempty (gradedHomology d (j + 3) ≃+ ℤ)) ∧
      (¬(j = 1 ∨ j = 5) → Subsingleton (gradedHomology d (j + 3))) := fun j => by
    obtain ⟨f⟩ := hequiv (j + 3)
    have h₀ := gradedHomology_floer_degrees hab hall ha hb hlower j
    exact ⟨fun hj => (h₀.1 hj).map f.trans, fun hj =>
      have := h₀.2 hj
      f.injective.subsingleton⟩
  refine ⟨?_, h⟩
  rw [sum_finrank_of_floer_degrees (fun j => gradedHomology d (j + 3)) h] at hsum
  omega

end InstantonFloer.Closed.Poincare

end
