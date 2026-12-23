import Canon.Bridge.Proofs.Subfactor.FiniteDepth.Generating
import Canon.Bridge.Proofs.Subfactor.FiniteDepth.RowExtremal
import Canon.Bridge.Proofs.Subfactor.ModelAlgebra
import Canon.Other.Proofs.Lemmas.Subfactor.AmenableExtremal
import Canon.Other.Proofs.Lemmas.Subfactor.FiniteDepth

/-!
# Subfactors of index below `4` have finite depth

The row `N′ ∩ M_k` of any Jones tower has Markov constant `[M : N]⁻¹ > 1/4`, so by the Jones–Wenzl
recursion its unit falls into the basic ideal at some level: the principal graph is finite, the
subfactor is amenable, hence extremal, and the trace of the row is extreme. With hyperfinite `M`
the classification by standard invariants applies with no further hypothesis.

## Main results

* `Canon.Subfactor.JonesTower.finite_principalGraph_of_index_lt_four`
* `Canon.Subfactor.isExtremal_of_index_lt_four`
* `Canon.Subfactor.JonesTower.isExtremeTracialState_of_index_lt_four`
* `Canon.Subfactor.areConjugate_of_isIsomorphic_of_index_lt_four`
-/

noncomputable section

open scoped ComplexOrder ENNReal

universe u v

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M}

namespace JonesTower

variable (T : N.JonesTower)

/-- In index below `4` some level of the row `N′ ∩ M_k` is all basic ideal. -/
theorem exists_one_mem_basicIdeal_of_index_lt_four (hlt : N.index < 4) :
    ∃ k, (1 : T.evenRow k) ∈
      basicIdeal (A := T.evenRow) (fun k => T.commutantProj (Nat.zero_le k)) k := by
  have := T.finiteDimensional_evenRow
  refine T.isRowData_evenRow.exists_one_mem_basicIdeal ?_
  rw [← ENNReal.ofReal_toReal T.hasFiniteIndex, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hlt
  have hpos : 0 < N.index.toReal :=
    ENNReal.toReal_pos (fun h0 => by simpa [h0] using one_le_index N) T.hasFiniteIndex
  rw [one_div, inv_lt_inv₀ (by norm_num) hpos]
  exact hlt

/-- In index below `4` the principal graph is finite. -/
theorem finite_principalGraph_of_index_lt_four (hlt : N.index < 4) :
    Finite T.principalGraph.V := by
  have := T.finiteDimensional_evenRow
  obtain ⟨k₀, hk₀⟩ := T.exists_one_mem_basicIdeal_of_index_lt_four hlt
  have : ∀ k, Finite (Quotient (equivalenceSetoid (A := T.evenRow)
      (fun k => T.commutantProj (Nat.zero_le k)) k)) := T.isRowData_evenRow.finite_vertices
  show Finite (Σ k, Quotient (equivalenceSetoid (A := T.evenRow)
    (fun k => T.commutantProj (Nat.zero_le k)) k))
  refine Finite.of_surjective (α := Σ k : Fin k₀, Quotient (equivalenceSetoid (A := T.evenRow)
    (fun k => T.commutantProj (Nat.zero_le k)) k)) (fun x => ⟨x.1, x.2⟩) ?_
  rintro ⟨k, x⟩
  have hk : k < k₀ := by
    by_contra hk
    obtain ⟨⟨p, hp, hpI⟩, -⟩ := Quotient.exists_rep x
    refine hpI ?_
    simpa using mul_mem_basicIdeal_left _ p
      (T.isRowData_evenRow.one_mem_basicIdeal_of_le (not_lt.1 hk) hk₀)
  exact ⟨⟨⟨k, hk⟩, x⟩, rfl⟩

/-- In index below `4` the squared norm of the principal graph is the index. -/
theorem graphNorm_sq_eq_of_index_lt_four (hlt : N.index < 4) :
    T.principalGraph.graphNorm ^ 2 = N.index :=
  have := T.finite_principalGraph_of_index_lt_four hlt
  T.graphNorm_principalGraph_sq_eq

/-- In index below `4` the trace of the row `N′ ∩ M_k` is an extreme tracial state. -/
theorem isExtremeTracialState_of_index_lt_four (hlt : N.index < 4) :
    IsExtremeTracialState (A := T.evenRow) (fun k => T.commutantIncl (Nat.zero_le k))
      (fun k => T.commutantTr (Nat.zero_le k)) := by
  have := T.finiteDimensional_evenRow
  have hrow := T.isRowData_evenRow
  have hφ : IsTracialStateOnTower (A := T.evenRow) (fun k => T.commutantIncl (Nat.zero_le k))
      (fun k => T.commutantTr (Nat.zero_le k)) :=
    ⟨hrow.trace_map, fun k => (hrow.trace_one k).trans (tr_one (M := T.obj 0)),
      hrow.trace_mul_comm, fun k x => by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · exact (hrow.trace_pos k x hx).le⟩
  refine isExtremeTracialState_iff.2 ⟨hφ, fun ψ χ hψ hχ t h0 h1 heq => ?_⟩
  have h₀ : ∀ x : T.evenRow 0, ∃ c : ℂ, x = c • 1 := fun x => by
    obtain ⟨c, hc⟩ := (T.isMinimalProjection_one 0).exists_mul_mul_eq_smul (hrow.trace_pos 0) x
    exact ⟨c, by simpa using hc⟩
  obtain ⟨c, hc⟩ := hrow.exists_eq_mul_trace h₀
    (T.exists_one_mem_basicIdeal_of_index_lt_four hlt) (fun k => (t : ℂ) • ψ k)
    (fun k x => by simp [hψ.1 k x]) (fun k x y => by simp [hψ.2.2.1 k x y]) fun k x => by
      have h2 : 0 ≤ ((1 - t : ℝ) : ℂ) * χ k (star x * x) :=
        mul_nonneg (Complex.zero_le_real.2 (by linarith)) (hχ.2.2.2 k x)
      refine ⟨mul_nonneg (Complex.zero_le_real.2 h0.le) (hψ.2.2.2 k x), ?_⟩
      simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [heq k (star x * x)]
      exact le_add_of_nonneg_right (by simpa using h2)
  funext k
  ext x
  have hct : c = t := by simpa [hφ.2.1, hψ.2.1] using (hc 0 1).symm
  have := hc k x
  simp only [LinearMap.smul_apply, smul_eq_mul, hct] at this
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne') this

end JonesTower

/-- A subfactor of index below `4` is amenable. -/
theorem isAmenable_of_index_lt_four (hlt : N.index < 4) : N.IsAmenable := by
  obtain ⟨T⟩ := N.nonempty_jonesTower (ne_top_of_lt hlt)
  exact ⟨ne_top_of_lt hlt, T, T.graphNorm_sq_eq_of_index_lt_four hlt⟩

/-- A subfactor of index below `4` is extremal. -/
theorem isExtremal_of_index_lt_four (hlt : N.index < 4) : N.IsExtremal :=
  IsAmenable.isExtremal (isAmenable_of_index_lt_four hlt)

/-- Subfactors of index below `4` of hyperfinite factors with isomorphic standard invariants are
conjugate. -/
theorem areConjugate_of_isIsomorphic_of_index_lt_four {Q : Type v} [CStarAlgebra Q]
    [FiniteVonNeumannAlgebra Q] [IIOneFactor Q] {P : Subfactor Q} (hM : IsHyperfinite M)
    (hQ : IsHyperfinite Q) (hNlt : N.index < 4) (hPlt : P.index < 4) {L L' : StandardLambdaLattice}
    (hL : N.IsStandardInvariant L) (hL' : P.IsStandardInvariant L') (hiso : L.IsIsomorphic L') :
    N.AreConjugate P := by
  obtain ⟨T⟩ := N.nonempty_jonesTower (ne_top_of_lt hNlt)
  obtain ⟨T'⟩ := P.nonempty_jonesTower (ne_top_of_lt hPlt)
  exact areConjugate_of_isIsomorphic_of_extreme hM
    (isHyperfinite_of_index_lt_four N hM (isExtremal_of_index_lt_four hNlt) hNlt) hQ
    (isHyperfinite_of_index_lt_four P hQ (isExtremal_of_index_lt_four hPlt) hPlt) T T'
    (T.graphNorm_sq_eq_of_index_lt_four hNlt) (T'.graphNorm_sq_eq_of_index_lt_four hPlt)
    (T.isExtremeTracialState_of_index_lt_four hNlt)
    (T'.isExtremeTracialState_of_index_lt_four hPlt) hL hL' hiso

end Canon.Subfactor

end
