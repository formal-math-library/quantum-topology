/-
The least level of the minus complex read at U = 0.
-/
import Canon.KnotFloer.Tau
import Canon.Lemmas.Filtration.NonzeroLevel
import Canon.Lemmas.FloerAnalysis.Grid.MinusTopClass

/-!
# The least level at `U = 0`

`KnotFloer.IsTau.IsLeastLevel δ A n` is stated on the quotient of the free module by the multiples
of `U`.  That quotient is the vector space on the generators with the constant part of `δ`, so the
least level can be read there.

## Main results

* `FloerAnalysis.Grid.isLeastLevel_iff_constantPart`: the least level read at `U = 0`.
* `FloerAnalysis.Grid.isLeastLevel_iff_eq_of_cycle`: a level with a cycle that is no boundary,
  below which all cycles bound, is the least level.
-/

noncomputable section

open HeegaardFloer KnotFloer MvPolynomial

namespace FloerAnalysis.Grid

variable {G : Type*}
  {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2))} {A : G → Fin 1 → ℚ}

/-- The multiples of `U` are the chains with constant terms zero. -/
theorem mem_uMultiples_iff (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    c ∈ IsTau.uMultiples G ↔ constantTerms c = 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨e, rfl⟩
    rw [LinearMap.lsmul_apply, constantTerms_smul, constantCoeff_X, zero_smul]
  · obtain ⟨c₁, rfl⟩ := exists_eq_X_smul h
    exact ⟨c₁, rfl⟩

/-- **The least level, read at `U = 0`**: on the generators with the constant part of the
differential, the chains of level at most `k` are those on generators of grading at most `k`. -/
theorem isLeastLevel_iff_constantPart (n : ℤ) :
    IsTau.IsLeastLevel δ A n ↔
      IsLeast {k : ℤ | ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | A x 0 ≤ k},
        constantPart δ c = 0 ∧ c ∉ LinearMap.range (constantPart δ)} n := by
  classical
  suffices h : ∀ k : ℤ,
      _root_.FilteredComplex.inducedFiltration (IsTau.hatMap δ) (IsTau.level A) k ≠ ⊥ ↔
        ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | A x 0 ≤ k},
          constantPart δ c = 0 ∧ c ∉ LinearMap.range (constantPart δ) by
    unfold IsTau.IsLeastLevel
    simp only [h]
  intro k
  refine (_root_.FilteredComplex.inducedFiltration_mapQ_ne_bot_iff (IsTau.uMultiples G) δ _
    (fun m : ℤ => alexanderLevel id A fun _ => (m : ℚ)) k).trans ⟨?_, ?_⟩
  · rintro ⟨c, hc, hdc, hce⟩
    refine ⟨constantTerms c, (Finsupp.mem_supported _ _).2 fun x hx => ?_, ?_, ?_⟩
    · simpa using level_le_of_constantTerms_ne_zero hc (Finsupp.mem_support_iff.1 hx) 0
    · rw [constantPart_constantTerms]
      exact (mem_uMultiples_iff _).1 hdc
    · rintro ⟨e, he⟩
      refine hce (Finsupp.mapRange MvPolynomial.C (map_zero _) e) ?_
      rw [mem_uMultiples_iff, map_sub, ← constantPart_constantTerms, constantTerms_mapRange_C, he,
        sub_self]
  · rintro ⟨c, hc, hdc, hce⟩
    refine ⟨Finsupp.mapRange MvPolynomial.C (map_zero _) c, ?_, ?_,
      fun e he => hce ⟨constantTerms e, ?_⟩⟩
    · refine MinusLaws.mem_alexanderLevel_iff.2 fun x m hm j => ?_
      rw [Finsupp.mapRange_apply, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
      obtain rfl : m = 0 := by
        by_contra h0
        exact hm (if_neg (Ne.symm h0))
      rw [Subsingleton.elim j 0]
      have hx : A x 0 ≤ k := by
        by_contra hx
        exact hm (by rw [if_pos rfl, (Finsupp.mem_supported' _ _).1 hc x hx])
      simpa using hx
    · rw [mem_uMultiples_iff, ← constantPart_constantTerms, constantTerms_mapRange_C, hdc]
    · rw [mem_uMultiples_iff, map_sub, ← constantPart_constantTerms, constantTerms_mapRange_C,
        sub_eq_zero] at he
      exact he.symm

/-- A level with a cycle that is no boundary, below which every cycle bounds, is the least level,
and the only one. -/
theorem isLeastLevel_iff_eq_of_cycle {n : ℤ} {c : G →₀ ZMod 2}
    (hsupp : ∀ x, (n : ℚ) < A x 0 → c x = 0) (hc : constantPart δ c = 0)
    (hc' : c ∉ LinearMap.range (constantPart δ))
    (hlow : ∀ e, (∀ x, ((n - 1 : ℤ) : ℚ) < A x 0 → e x = 0) → constantPart δ e = 0 →
      e ∈ LinearMap.range (constantPart δ)) (m : ℤ) :
    IsTau.IsLeastLevel δ A m ↔ m = n := by
  have hn : IsTau.IsLeastLevel δ A n := by
    rw [isLeastLevel_iff_constantPart]
    refine ⟨⟨c, (Finsupp.mem_supported' _ _).2 fun x hx => hsupp x (not_le.1 hx), hc, hc'⟩, ?_⟩
    rintro k ⟨e, he, hde, hre⟩
    by_contra hlt
    refine hre (hlow e (fun x hx => (Finsupp.mem_supported' _ _).1 he x fun hle => ?_) hde)
    exact not_le.2 (lt_of_le_of_lt (Int.cast_le.2 (show k ≤ n - 1 by omega)) hx) hle
  exact ⟨fun h => IsLeast.unique h hn, fun h => h ▸ hn⟩

end FloerAnalysis.Grid
