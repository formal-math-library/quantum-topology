import Canon.CobordismLow.GeneralFormOne.Statements
import Canon.CobordismLow.DimensionOne.Proofs
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The framed cobordism hypothesis in general form at `n = 1`: proof

The dimension-one theorem, with the dualizable objects identified with the fully dualizable ones.

## Main results

* `CobordismLow.cobordism_hypothesis_framed_general_form_one_proved`: the theorem.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismLow

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis, general form at `n = 1`.**

Route: Lurie sketches Theorem 2.4.6 for every `n` and every target with duals, and his Remark
2.4.8 deduces any target from it by Claim 2.3.19 (the fully dualizable part) and Example 2.3.23
(bordisms have duals). Departures: his general argument is replaced by Harpaz's proof for
`n = 1`, `cobordism_hypothesis_framed_dimension_one_proved`, which holds for any target and
whose part on values takes the place of Example 2.3.23; Claim 2.3.19 becomes
`DualLink.dualizableCore_eq_fullyDualizableCore`, identifying the dualizable objects with the
fully dualizable ones; and targets with duals are deduced from arbitrary ones, the reverse of
his remark, by `DualLink.hasDuals_iff_forall_isDualizable`. -/
theorem cobordism_hypothesis_framed_general_form_one_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 1 1) C) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 1 1) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
        φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint 1 C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 1 1) C) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint 1 C)) := by
  obtain ⟨hconst, -, h⟩ := cobordism_hypothesis_framed_dimension_one_proved C hC
  refine ⟨⟨hconst, DualLink.dualizableCore_eq_fullyDualizableCore hC ▸ h⟩,
    fun hD => ⟨hconst, ?_⟩⟩
  have htop : dualizableCore hC = ⊤ := by
    ext Δ s
    exact iff_of_true
      (fun v => (DualLink.hasDuals_iff_forall_isDualizable hC.1).1 hD _) trivial
  rw [htop] at h
  obtain ⟨φ, hφ, hw⟩ := h
  rw [← hφ, ← SSet.Subcomplex.topIso_hom]
  exact hw.comp (isWeakEquivalence_of_isIso _)

end CobordismLow
