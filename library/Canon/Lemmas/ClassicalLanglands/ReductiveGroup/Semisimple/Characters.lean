/-
Semisimple groups have no characters.
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility

/-!
# Characters of semisimple groups

The differential of a character vanishes on brackets. So a connected reductive group whose Lie
algebra has no centre has no characters.

* `HopfAlgebra.toForm_lie_eq_zero`
* `HopfAlgebra.IsReductive.eq_one_of_isGroupLikeElem`
-/

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {χ : H}

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- A character vanishes on the brackets of tangent vectors. -/
theorem toForm_lie_eq_zero (hχ : IsGroupLikeElem k χ) (ξ η : PointDerivation k H) :
    PointDerivation.toForm k H ⁅ξ, η⁆ χ = 0 := by
  have h := congr(($((PointDerivation.toConvLieHom k H).map_lie ξ η)).ofConv χ)
  refine h.trans ?_
  rw [Ring.lie_def]
  simp [LinearMap.convMul_apply, hχ.comul_eq_tmul_self, mul_comm]

/-- **Semisimple groups have no characters.** -/
theorem IsReductive.eq_one_of_isGroupLikeElem [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (hZ : LieAlgebra.center k (PointDerivation k H) = ⊥) (hχ : IsGroupLikeElem k χ) : χ = 1 := by
  refine HopfAlgebra.eq_one_of_isGroupLikeElem hχ fun ξ ↦ ?_
  have h := (LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center
    hH.radical_eq_center).sup_eq_top
  rw [hZ, bot_sup_eq] at h
  have hξ : ξ ∈ ⁅(⊤ : LieIdeal k (PointDerivation k H)), (⊤ : LieIdeal k (PointDerivation k H))⁆ :=
    h.ge (LieSubmodule.mem_top ξ)
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hξ
  refine (Submodule.span_le (p := LinearMap.ker ((PointDerivation.toForm k H).flip χ))).2 ?_ hξ
  rintro _ ⟨x, -, y, -, rfl⟩
  exact toForm_lie_eq_zero hχ x y

end HopfAlgebra
