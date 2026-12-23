/-
The space of framed weight systems is the direct sum of the duals of the parts of the space of
chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.WeightBialgebraLaws
import Canon.Lemmas.ChordDiagram.DegreeComponent

/-!
# The grading of the space of framed weight systems

For each `n` the functionals on the space of chord diagrams that vanish on the parts of all
degrees other than `n` form a subspace of the dual,
`⨅ m ≠ n, (ChordDiagram.Space.degree R k m).dualAnnihilator`.

* `ChordDiagram.Space.existsUnique_dual_extension`: restriction to the part of degree `n`
  identifies this subspace with the dual of the part of degree `n`.
* `ChordDiagram.Space.iSupIndep_iInf_dualAnnihilator_degree`: these subspaces are independent.
* `ChordDiagram.gradedWeightSystems_eq_iSup`: the space of framed weight systems is their sum.
-/

noncomputable section

namespace ChordDiagram

variable {R : Type*} [CommRing R] {k : ℕ}

/-- A linear functional lies in the intersection of the annihilators of the parts of all degrees
other than `n` exactly when it vanishes on each of these parts. -/
theorem Space.mem_iInf_dualAnnihilator_degree {n : ℕ} {w : Module.Dual R (Space R k)} :
    w ∈ ⨅ (m : ℕ) (_ : m ≠ n), (Space.degree R k m).dualAnnihilator
      ↔ ∀ m, m ≠ n → ∀ x ∈ Space.degree R k m, w x = 0 := by
  simp only [Submodule.mem_iInf, Submodule.mem_dualAnnihilator]

/-- A linear functional on the part of degree `n` of the space of chord diagrams extends in
exactly one way to a linear functional on the whole space that vanishes on the parts of all
other degrees. -/
theorem Space.existsUnique_dual_extension (n : ℕ) (f : Module.Dual R (Space.degree R k n)) :
    ∃! w : Module.Dual R (Space R k),
      (∀ m, m ≠ n → ∀ x ∈ Space.degree R k m, w x = 0) ∧ ∀ x : Space.degree R k n, w x = f x := by
  refine ⟨f ∘ₗ (Space.component R k n).codRestrict (Space.degree R k n)
    Space.component_mem_degree, ⟨fun m hm x hx => ?_, fun x => ?_⟩, fun w' hw' => ?_⟩
  · rw [LinearMap.comp_apply]
    convert map_zero f
    exact Subtype.ext (Space.component_of_mem_degree_ne hm hx)
  · rw [LinearMap.comp_apply]
    congr 1
    exact Subtype.ext (Space.component_of_mem_degree x.2)
  · refine Space.hom_ext fun D => ?_
    by_cases hD : D.order = n
    · have hmem : Space.of R D ∈ Space.degree R k n := hD ▸ Space.of_mem_degree R D
      rw [hw'.2 ⟨_, hmem⟩, LinearMap.comp_apply]
      congr 1
      exact Subtype.ext (Space.component_of_mem_degree hmem).symm
    · rw [hw'.1 _ hD _ (Space.of_mem_degree R D), LinearMap.comp_apply]
      convert (map_zero f).symm
      exact Subtype.ext (Space.component_of_of_order_ne hD)

/-- The subspaces of the functionals that vanish on the parts of all degrees other than `n` are
independent. -/
theorem Space.iSupIndep_iInf_dualAnnihilator_degree :
    iSupIndep fun n : ℕ => ⨅ (m : ℕ) (_ : m ≠ n), (Space.degree R k m).dualAnnihilator := by
  intro n
  refine Submodule.disjoint_def.mpr fun w hw hw' => ?_
  have hle : (⨆ (j : ℕ) (_ : j ≠ n), ⨅ (m : ℕ) (_ : m ≠ j),
      (Space.degree R k m).dualAnnihilator) ≤ (Space.degree R k n).dualAnnihilator :=
    iSup₂_le fun j hj w hw => (Submodule.mem_dualAnnihilator w).mpr
      (Space.mem_iInf_dualAnnihilator_degree.mp hw n (Ne.symm hj))
  have h1 := (Submodule.mem_dualAnnihilator _).mp (hle hw')
  refine Space.hom_ext fun D => ?_
  rw [LinearMap.zero_apply]
  by_cases hD : D.order = n
  · exact h1 _ (hD ▸ Space.of_mem_degree R D)
  · exact Space.mem_iInf_dualAnnihilator_degree.mp hw _ hD _ (Space.of_mem_degree R D)

variable (K : Type*) [Field K]

/-- The space of framed weight systems is the sum, inside the dual of the space of chord
diagrams, of the spaces of the functionals that vanish on the parts of all degrees other than
`n`. -/
theorem gradedWeightSystems_eq_iSup :
    gradedWeightSystems K
      = ⨆ n : ℕ, ⨅ (m : ℕ) (_ : m ≠ n), (Space.degree K 1 m).dualAnnihilator := by
  apply le_antisymm
  · intro w hw
    obtain ⟨N, hN⟩ := mem_gradedWeightSystems_iff.mp hw
    have h : w = ∑ n ∈ Finset.range N, w ∘ₗ Space.component K 1 n := by
      refine Space.hom_ext fun D => ?_
      rw [LinearMap.sum_apply]
      by_cases hD : D.order < N
      · rw [Finset.sum_eq_single D.order]
        · rw [LinearMap.comp_apply, Space.component_of_of_order_eq rfl]
        · intro n _ hn
          rw [LinearMap.comp_apply, Space.component_of_of_order_ne (Ne.symm hn), map_zero]
        · intro h
          exact absurd (Finset.mem_range.mpr hD) h
      · rw [hN _ (not_lt.mp hD) _ (Space.of_mem_degree K D)]
        refine (Finset.sum_eq_zero fun n hn => ?_).symm
        rw [LinearMap.comp_apply, Space.component_of_of_order_ne
          (fun h => hD (h ▸ Finset.mem_range.mp hn)), map_zero]
    rw [h]
    refine Submodule.sum_mem _ fun n _ => Submodule.mem_iSup_of_mem n ?_
    refine Space.mem_iInf_dualAnnihilator_degree.mpr fun m hm x hx => ?_
    rw [LinearMap.comp_apply, Space.component_of_mem_degree_ne hm hx, map_zero]
  · refine iSup_le fun n w hw => ?_
    refine (Set.finite_singleton n).subset ?_
    rintro m ⟨x, hx, hne⟩
    exact not_not.mp fun hm => hne (Space.mem_iInf_dualAnnihilator_degree.mp hw m hm x hx)

end ChordDiagram

end
