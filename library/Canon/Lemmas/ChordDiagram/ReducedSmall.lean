/-
Coproducts and functionals of the smallest unframed chord diagrams.
-/
import Canon.ChordDiagram.Algebra
import Canon.Lemmas.ChordDiagram.Coproduct
import Canon.Lemmas.ChordDiagram.CrossWeight
import Canon.Lemmas.ChordDiagram.OrderFunctional

/-!
# The smallest unframed chord diagrams

Two linear functionals on unframed chord diagrams on a circle, the coefficient of the diagram
without chords and that of the diagram of two crossing chords, and the sums `∑ D_J ⊗ D_J̄` of
these two diagrams modulo the one-term relations.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-- The class of the empty word is the unit of the algebra of unframed chord diagrams. -/
theorem ReducedSpace.of_emptyWord :
    ReducedSpace.of R (OnCircles.mk ![[]] (by decide)) = 1 := by
  rw [ReducedSpace.one_eq_of]
  congr 1
  decide

/-- A linear functional on unframed chord diagrams is one at the unit and zero at the crossing
diagram. -/
theorem ReducedSpace.exists_functional_one :
    ∃ φ : ReducedSpace R 1 →ₗ[R] R, φ 1 = 1 ∧
      φ (ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = 0 := by
  let f : (OnCircles 1 →₀ R) →ₗ[R] R :=
    Finsupp.linearCombination R fun D : OnCircles 1 => if D.order = 0 then (1 : R) else 0
  have h1 : oneTerm R 1 ≤ LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul, if_neg]
    intro h0
    obtain rfl : D = OnCircles.mk ![[]] (by decide) := by
      rw [← OnCircles.mem_ofOrder] at h0
      rw [show OnCircles.ofOrder 1 0 = {OnCircles.mk ![[]] (by decide)} by decide] at h0
      exact Finset.mem_singleton.mp h0
    exact absurd hD (by decide)
  refine ⟨(fourTerm R 1 ⊔ oneTerm R 1).liftQ f
    (sup_le (fourTerm_le_ker_linearCombination_order R 1 fun n => if n = 0 then 1 else 0) h1),
    ?_, ?_⟩
  · rw [← ReducedSpace.of_emptyWord]
    change f (Finsupp.single _ 1) = 1
    rw [Finsupp.linearCombination_single, one_smul, if_pos (by decide)]
  · change f (Finsupp.single _ 1) = 0
    rw [Finsupp.linearCombination_single, one_smul, if_neg (by decide)]

/-- A linear functional on unframed chord diagrams is one at the crossing diagram and zero at the
unit. -/
theorem ReducedSpace.exists_functional_cross :
    ∃ φ : ReducedSpace R 1 →ₗ[R] R,
      φ (ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = 1 ∧ φ 1 = 0 := by
  let f : (OnCircles 1 →₀ R) →ₗ[R] R :=
    Finsupp.lapply (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
  have h1 : oneTerm R 1 ≤ LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_apply, if_neg]
    rintro rfl
    exact absurd hD (by decide)
  refine ⟨(fourTerm R 1 ⊔ oneTerm R 1).liftQ f
    (sup_le (fun _ hx => LinearMap.mem_ker.mpr (apply_cross_eq_zero_of_mem_fourTerm R hx)) h1),
    ?_, ?_⟩
  · change f (Finsupp.single _ 1) = 1
    rw [Finsupp.lapply_apply, Finsupp.single_eq_same]
  · rw [← ReducedSpace.of_emptyWord]
    change f (Finsupp.single _ 1) = 0
    rw [Finsupp.lapply_apply, Finsupp.single_apply, if_neg (by decide)]

/-- The sum of the tensors of the diagram without chords is `1 ⊗ 1`. -/
theorem map_toReduced_comulSum_empty :
    TensorProduct.map (Space.toReduced R 1) (Space.toReduced R 1)
        (OnCircles.mk (fun _ => []) isCode_empty : OnCircles 1).comulSum
      = (1 : ReducedSpace R 1) ⊗ₜ[R] (1 : ReducedSpace R 1) := by
  rw [OnCircles.comulSum_mk R isCode_empty, comulWords,
    show (flat fun _ : Fin 1 => ([] : List ℕ)).toFinset = ∅ by simp [flat],
    Finset.powerset_empty, Finset.sum_singleton, TensorProduct.map_tmul,
    Space.toReduced_ofWords, Space.toReduced_ofWords,
    show restrict (fun _ : Fin 1 => ([] : List ℕ)) ∅ = fun _ => [] from rfl,
    show restrict (fun _ : Fin 1 => ([] : List ℕ)) (∅ \ ∅) = fun _ => [] from rfl,
    ReducedSpace.ofWords_of_isCode R isCode_empty, ← ReducedSpace.one_eq_of]

/-- The sum of the tensors of the crossing diagram is `X ⊗ 1 + 1 ⊗ X` modulo the one-term
relations: the two terms with one chord in each factor vanish. -/
theorem map_toReduced_comulSum_cross :
    TensorProduct.map (Space.toReduced R 1) (Space.toReduced R 1)
        (OnCircles.mk ![[0, 1, 0, 1]] (by decide)).comulSum
      = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ⊗ₜ[R] 1
        + 1 ⊗ₜ[R] ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [OnCircles.comulSum_mk R, comulWords,
    show (flat ![[0, 1, 0, 1]]).toFinset = insert 0 (insert 1 ∅) by decide,
    Finset.sum_powerset_insert (by decide), Finset.sum_powerset_insert (by decide),
    Finset.sum_powerset_insert (by decide), Finset.powerset_empty]
  simp only [Finset.sum_singleton, map_add, TensorProduct.map_tmul, Space.toReduced_ofWords]
  rw [show restrict ![[0, 1, 0, 1]] ∅ = ![[]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 0 (insert 1 ∅) \ ∅) = ![[0, 1, 0, 1]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 0 ∅) = ![[0, 0]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 1 ∅) = ![[1, 1]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 0 (insert 1 ∅)) = ![[0, 1, 0, 1]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 0 (insert 1 ∅) \ insert 0 (insert 1 ∅)) = ![[]] by decide]
  rw [ReducedSpace.ofWords_of_isCode R (by decide : IsCode ![[]]),
    ReducedSpace.ofWords_of_isCode R (by decide : IsCode ![[0, 1, 0, 1]]),
    ReducedSpace.ofWords_of_isCode R (by decide : IsCode ![[0, 0]]),
    ReducedSpace.ofWords_of_isCode R (by decide : IsCode ![[1, 1]]),
    ReducedSpace.of_eq_zero_of_hasIsolatedChord R
      (D := OnCircles.mk ![[0, 0]] (by decide)) (by decide),
    ReducedSpace.of_eq_zero_of_hasIsolatedChord R
      (D := OnCircles.mk ![[1, 1]] (by decide)) (by decide),
    ReducedSpace.of_emptyWord]
  simp only [TensorProduct.zero_tmul, add_zero]
  exact add_comm _ _

end ChordDiagram

end
