import Canon.AlgebraicGeometry.Perverse.LocalMonodromy.Sanity

universe u

noncomputable section

namespace LocalGaloisGroup.PerverseTraitSheaf

open Module

variable {𝒢 : LocalGaloisGroup.{u}} {E : Type u} [Field E] [TopologicalSpace E]
  (K : 𝒢.PerverseTraitSheaf E)

/-- Not the library's main version. Variant of the rank at `x`:
`r_x(K) = ∑ (-1)^{i+1} r_x(ℋ^i K) = r_x(ℋ⁻¹K) - dim ℋ⁰(K)_x̄`.
It is not the definition `rankAt`; it is the rank at `x` of `ℋ⁻¹K` minus
the dimension of `ℋ⁰K`. -/
def rankAtOld : ℤ := K.cohomologyNegOne.rankAt - finrank E K.cohomologyZero

/-- Not the library's main version. A variant of the total drop in rank:
`a_x(K) = r(K) + s_x(K) - r_x(K)`, `r(K) = r(ℋ⁻¹K)` and `s_x(K) = s_x(ℋ⁻¹K)` (`ℋ⁰` punctual).
It differs from `totalDropInRank`: its `r_x(K)` is
`rankAtOld`. It is computed as the rank of `ℋ⁻¹K`, plus the Swan conductor of `ℋ⁻¹K` at `x`,
minus `rankAtOld`. -/
def totalDropInRankOld : ℝ :=
  K.cohomologyNegOne.rank + K.cohomologyNegOne.swanConductorAt - K.rankAtOld

end LocalGaloisGroup.PerverseTraitSheaf

namespace LocalMonodromyVariantChecks

open Module LocalGaloisGroup LocalMonodromySanity

/-- As it stood:
`δ_x`: `r = 0`, `r_x = 0 - 1 = -1`, `s_x = 0`, so `a_x = 1` (`a_x ≥ r - r_x ≥ 0`). -/
theorem delta_totalDropInRank_old : delta.totalDropInRankOld = 1 := by
  have h1 : delta.cohomologyNegOne.rank = 0 := (rank_shiftAdd _ _ _ _ _).trans finrank_zeroRep
  have h2 : delta.cohomologyNegOne.swanConductorAt = 0 :=
    (swanConductorAt_shiftAdd _ _ _ _ _).trans swanConductor_zeroRep
  have h3 : delta.rankAtOld = -1 := by
    have ha : delta.cohomologyNegOne.rankAt = 0 :=
      (rankAt_shiftAdd _ _ _ _ _).trans finrank_zeroRep
    have hb : finrank ℚ delta.cohomologyZero = 1 :=
      (finrank_cohomologyZero_shiftAdd _ _ _ _ _).trans (Module.finrank_self ℚ)
    rw [PerverseTraitSheaf.rankAtOld, ha, hb]
    norm_num
  rw [PerverseTraitSheaf.totalDropInRankOld, h1, h2, h3]
  norm_num

/-- As it stood:
`Rj_* ℚ[1]`: `r = 1`, `r_x = 1 - 1 = 0`, `s_x = 0`, so `a_x = 1` (`a_x ≥ r - r_x ≥ 0`). -/
theorem rjConstPerverse_totalDropInRank_old :
    rjConstPerverse.rankAtOld = 0 ∧ rjConstPerverse.totalDropInRankOld = 1 := by
  obtain ⟨⟨e, e', he, -⟩, h0⟩ := cohomology_rjConstPerverse
  have h1 : rjConstPerverse.cohomologyNegOne.rank = 1 := e.finrank_eq.trans
    ((rank_shiftAdd _ _ _ _ _).trans (Module.finrank_self _))
  have h2 : rjConstPerverse.cohomologyNegOne.swanConductorAt = 0 :=
    (swanConductor_congr _ e he).trans ((swanConductorAt_shiftAdd _ _ _ _ _).trans
      (swanConductor_of_trivial _ _ fun _ _ => rfl))
  have h3 : rjConstPerverse.rankAtOld = 0 := by
    have ha : rjConstPerverse.cohomologyNegOne.rankAt = 1 := e'.finrank_eq.trans
      ((rankAt_shiftAdd _ _ _ _ _).trans (Module.finrank_self _))
    have hb : finrank ℚ_[3] rjConstPerverse.cohomologyZero = 1 := h0.trans
      ((finrank_cohomologyZero_shiftAdd _ _ _ _ _).trans (Module.finrank_self _))
    rw [PerverseTraitSheaf.rankAtOld, ha, hb]
    norm_num
  refine ⟨h3, ?_⟩
  rw [PerverseTraitSheaf.totalDropInRankOld, h1, h2, h3]
  norm_num

/-- As it stood:
Additivity of `r_x` over `ℋ⁻¹` (sign `+1`) and `ℋ⁰` (sign `-1`). Catches the sign flipped. -/
theorem rankAt_add_finrank_cohomologyZero_old {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (K : 𝒢.PerverseTraitSheaf E) :
    K.rankAtOld + finrank E K.cohomologyZero = K.cohomologyNegOne.rankAt := by
  rw [PerverseTraitSheaf.rankAtOld]
  ring

end LocalMonodromyVariantChecks
