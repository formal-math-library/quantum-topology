/-
The coproduct of chord diagrams respects the one-term relations.
-/
import Canon.ChordDiagram.Coproduct
import Canon.Lemmas.ChordDiagram.Coproduct
import Canon.Lemmas.ChordDiagram.Deframe

/-!
# The coproduct modulo the one-term relations

If a chord diagram has an isolated chord, then in every term `D_J ⊗ D_J̄` of its coproduct the
factor that retains this chord has an isolated chord, because erasing other chords keeps an arc
closed. So the coproduct, followed by the projection onto unframed chord diagrams in both factors,
vanishes on the four-term and the one-term relations.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable {k : ℕ} (R : Type*) [CommRing R]

/-- Erasing chords other than an isolated chord keeps it isolated: the class of the part that
retains it is zero in the space of unframed chord diagrams. -/
theorem ReducedSpace.ofWords_restrict_eq_zero {w : Fin k → List ℕ} (hw : IsCode w) {c : Fin k}
    {a : ℕ} {s v : List ℕ} (hc : w c = a :: (s ++ a :: v)) (hs : ∀ x ∈ s, s.count x = 2)
    {J : Finset ℕ} (ha : a ∈ J) : ReducedSpace.ofWords R (restrict w J) = 0 := by
  rw [ReducedSpace.ofWords_of_isCode R (hw.restrict J)]
  refine ReducedSpace.of_eq_zero_of_hasIsolatedChord R
    (OnCircles.hasIsolatedChord_mk_of_isRotated (hw.restrict J) (c := c) (a := a)
      (s := s.filter (· ∈ J)) (v := v.filter (· ∈ J)) ?_ ?_)
  · simp [ChordDiagram.restrict, hc, List.filter_append, ha, List.IsRotated.refl]
  · intro x hx
    obtain ⟨hxs, hxJ⟩ := List.mem_filter.mp hx
    rw [List.count_filter (by simpa using hxJ)]
    exact hs x hxs

/-- The coproduct of a diagram with an isolated chord is zero once both factors are projected to
unframed chord diagrams. -/
theorem OnCircles.map_toReduced_comulSum_eq_zero {D : OnCircles k} (h : D.HasIsolatedChord) :
    TensorProduct.map (Space.toReduced R k) (Space.toReduced R k) D.comulSum = 0 := by
  obtain ⟨w, hw, c, a, s, v, hc, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.mp h
  obtain ⟨hcode, rfl⟩ := OnCircles.exists_mk_of_mem hw
  rw [OnCircles.comulSum_mk R hcode, comulWords, map_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [TensorProduct.map_tmul, Space.toReduced_ofWords, Space.toReduced_ofWords]
  by_cases ha : a ∈ J
  · rw [ReducedSpace.ofWords_restrict_eq_zero R hcode hc hs ha, TensorProduct.zero_tmul]
  · have hmem : a ∈ (flat w).toFinset :=
      List.mem_toFinset.mpr (mem_flat.mpr ⟨c, by rw [hc]; exact List.mem_cons_self⟩)
    rw [ReducedSpace.ofWords_restrict_eq_zero R hcode hc hs (Finset.mem_sdiff.mpr ⟨hmem, ha⟩),
      TensorProduct.tmul_zero]

/-- The coproduct of chord diagrams followed by the projection of both factors vanishes on the
four-term and the one-term relations, so it is defined on unframed chord diagrams. -/
theorem OnCircles.fourTerm_sup_oneTerm_le_ker_map_comul :
    fourTerm R k ⊔ oneTerm R k ≤ LinearMap.ker
      (Finsupp.linearCombination R fun D : OnCircles k =>
        TensorProduct.map (Space.toReduced R k) (Space.toReduced R k)
          (ChordDiagram.comul R k (Space.of R D))) := by
  simp only [comul_of]
  refine sup_le (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · rw [LinearMap.mem_ker]
    exact (Finsupp.apply_linearCombination R _ OnCircles.comulSum x).symm.trans
      ((congrArg _ (LinearMap.mem_ker.mp (OnCircles.fourTerm_le_ker_comulSum R hx))).trans
        (map_zero _))
  · rintro x ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
    exact OnCircles.map_toReduced_comulSum_eq_zero R hD

end ChordDiagram

end
