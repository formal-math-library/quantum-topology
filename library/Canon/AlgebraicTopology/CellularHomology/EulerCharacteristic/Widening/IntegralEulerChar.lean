import Canon.AlgebraicTopology.CellularHomology.EulerCharacteristic
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite


open CategoryTheory Limits AlgebraicTopology

namespace EulerCharacteristic.Widening.IntegralEulerChar

theorem rank_homologyZero_nat :
    Module.rank ℤ ((TopCat.singularHomology (ULift.{0} ℤ) 0).obj (TopCat.of ℕ)) =
      Cardinal.aleph0 := by
  have e : ((TopCat.singularHomology (ULift.{0} ℤ) 0).obj (TopCat.of ℕ)) ≃+ (ℕ →₀ ℤ) :=
    ((singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} (ULift.{0} ℤ))
        (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) (TopCat.of ℕ)) ≪≫
        ModuleCat.coprodIsoDirectSum _).toLinearEquiv.toAddEquiv.trans
      ((DFinsupp.mapRange.addEquiv fun (_ : ℕ) ↦ AddEquiv.ulift).trans
        (finsuppLequivDFinsupp (M := ℤ) ℤ).symm.toAddEquiv)
  rw [e.toIntLinearEquiv.rank_eq, rank_finsupp_self', Cardinal.mk_nat]

theorem not_finite_homologyZero_nat :
    ¬ Module.Finite ℤ ((TopCat.singularHomology (ULift.{0} ℤ) 0).obj (TopCat.of ℕ)) := by
  intro h
  exact (Module.rank_lt_aleph0 ℤ _).ne rank_homologyZero_nat

theorem integralHomologyEulerChar_nat : (TopCat.of ℕ).integralHomologyEulerChar = 0 := by
  have h : ∀ q : ℕ, (-1 : ℤ) ^ q *
      (Module.finrank ℤ ((TopCat.singularHomology (ULift.{0} ℤ) q).obj (TopCat.of ℕ)) : ℤ) = 0 :=
      fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq
    · rw [Module.finrank, rank_homologyZero_nat,
        Cardinal.toNat_apply_of_aleph0_le le_rfl]
      simp
    · have hz : IsZero ((TopCat.singularHomology (ULift.{0} ℤ) q).obj (TopCat.of ℕ)) :=
        isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} (ULift.{0} ℤ))
          q (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) (TopCat.of ℕ) hq
      have := ModuleCat.isZero_iff_subsingleton.1 hz
      rw [Module.finrank_zero_of_subsingleton]
      simp
  rw [TopCat.integralHomologyEulerChar, finsum_congr h, finsum_zero]

theorem widening_nat :
    (TopCat.of ℕ).integralHomologyEulerChar = 0 ∧
      ¬ Module.Finite ℤ ((TopCat.singularHomology (ULift.{0} ℤ) 0).obj (TopCat.of ℕ)) :=
  ⟨integralHomologyEulerChar_nat, not_finite_homologyZero_nat⟩

end EulerCharacteristic.Widening.IntegralEulerChar
