/-
The coproduct and a functional of the chain of three chords.
-/
import Canon.Lemmas.ChordDiagram.ChainWeight
import Canon.Lemmas.ChordDiagram.ReducedSmall

/-!
# One chord crossing two others

The diagram `0 1 0 2 1 2`, in which one chord crosses the two others, is not zero among the
unframed chord diagrams, and of the sum `∑ D_J ⊗ D_J̄` only the two outer terms are left there.

## Main results

* `ChordDiagram.ReducedSpace.exists_functional_chain`: a functional that is one at the diagram.
* `ChordDiagram.map_toReduced_comulSum_chain`: the sum of the tensors.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-- A linear functional on unframed chord diagrams is one at the diagram in which one chord
crosses the two others. -/
theorem ReducedSpace.exists_functional_chain :
    ∃ φ : ReducedSpace R 1 →ₗ[R] R,
      φ (ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide))) = 1 := by
  have hf := chainIndicator_mem_unframedWeightSystem R
  set f : {D : OnCircles 1 // D.order = 3} → R := fun D =>
    if D.1 = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) then (1 : R)
    else if D.1 = OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide) then 2 else 0 with hdef
  refine ⟨(fourTerm R 1 ⊔ oneTerm R 1).liftQ (Finsupp.linearCombination R (extendByZero R 3 f))
    (sup_le (fun x hx => LinearMap.mem_ker.mpr (hf.1 x hx)) (Submodule.span_le.mpr ?_)), ?_⟩
  · rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul,
      extendByZero]
    split_ifs with h
    · exact hf.2 ⟨D, h⟩ hD
    · rfl
  · change Finsupp.linearCombination R _ (Finsupp.single _ 1) = 1
    rw [Finsupp.linearCombination_single, one_smul, extendByZero, dif_pos (by decide +kernel),
      hdef]
    exact if_pos rfl

/-- Of the sum of the tensors of the diagram in which one chord crosses the two others only the
two outer terms are left. -/
theorem map_toReduced_comulSum_chain :
    TensorProduct.map (Space.toReduced R 1) (Space.toReduced R 1)
        (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)).comulSum
      = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)) ⊗ₜ[R] 1
        + 1 ⊗ₜ[R] ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)) := by
  rw [OnCircles.comulSum_mk R, comulWords,
    show (flat ![[0, 1, 0, 2, 1, 2]]).toFinset = insert 0 (insert 1 (insert 2 ∅)) by decide,
    Finset.sum_powerset_insert (by decide), Finset.sum_powerset_insert (by decide),
    Finset.sum_powerset_insert (by decide), Finset.sum_powerset_insert (by decide),
    Finset.sum_powerset_insert (by decide), Finset.sum_powerset_insert (by decide),
    Finset.sum_powerset_insert (by decide), Finset.powerset_empty]
  simp only [Finset.sum_singleton, map_add, TensorProduct.map_tmul, Space.toReduced_ofWords]
  have hone : ∀ a : Fin 3, ReducedSpace.ofWords R ![[(a : ℕ), a]] = 0 := fun a => by
    have hc : ∀ a : Fin 3, IsCode ![[(a : ℕ), a]] := by decide
    have hi : ∀ a : Fin 3, ∀ h : IsCode ![[(a : ℕ), a]],
        (OnCircles.mk ![[(a : ℕ), a]] h).HasIsolatedChord := by
      decide
    rw [ReducedSpace.ofWords_of_isCode R (hc a)]
    exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R (hi a (hc a))
  rw [show restrict ![[0, 1, 0, 2, 1, 2]] ∅ = ![[]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]] (insert 0 (insert 1 (insert 2 ∅)) \ ∅)
      = ![[0, 1, 0, 2, 1, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]] (insert 0 ∅) = ![[0, 0]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]] (insert 1 ∅) = ![[1, 1]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]] (insert 2 ∅) = ![[2, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
      (insert 0 (insert 1 (insert 2 ∅)) \ insert 0 (insert 1 ∅)) = ![[2, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
      (insert 0 (insert 1 (insert 2 ∅)) \ insert 0 (insert 2 ∅)) = ![[1, 1]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
      (insert 0 (insert 1 (insert 2 ∅)) \ insert 1 (insert 2 ∅)) = ![[0, 0]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]] (insert 0 (insert 1 (insert 2 ∅)))
      = ![[0, 1, 0, 2, 1, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
      (insert 0 (insert 1 (insert 2 ∅)) \ insert 0 (insert 1 (insert 2 ∅))) = ![[]] by decide]
  simp only [show ReducedSpace.ofWords R ![[0, 0]] = 0 from hone 0,
    show ReducedSpace.ofWords R ![[1, 1]] = 0 from hone 1,
    show ReducedSpace.ofWords R ![[2, 2]] = 0 from hone 2, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, add_zero, zero_add]
  rw [ReducedSpace.ofWords_of_isCode R (by decide : IsCode ![[]]),
    ReducedSpace.ofWords_of_isCode R (by decide : IsCode ![[0, 1, 0, 2, 1, 2]]),
    ReducedSpace.of_emptyWord]
  exact add_comm _ _

end ChordDiagram

end
