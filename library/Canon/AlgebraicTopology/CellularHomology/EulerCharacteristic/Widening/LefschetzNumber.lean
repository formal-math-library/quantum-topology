import Canon.AlgebraicTopology.CellularHomology.EulerCharacteristic
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

open CategoryTheory Limits AlgebraicTopology

namespace EulerCharacteristic.Widening.LefschetzNumber

/-- An abelian group of rank `ℵ₀` has every endomorphism of trace `0`: `A / Torsion(A)` has the
same rank, so it has no finite basis, and `LinearMap.trace` is `0` there.
See more: Friedl, Algebraic Topology I–VI, §65.2, definition before Lemma 65.8; Löh, Group Cohomology
& Bounded Cohomology.

Catalogue: ht-def-lefschetz-number. -/
theorem trace_eq_zero_of_rank_eq_aleph0 {A : Type*} [AddCommGroup A]
    (hA : Module.rank ℤ A = Cardinal.aleph0) (φ : A →+ A) : φ.trace = 0 := by
  have hle : (AddCommGroup.torsion A).toIntSubmodule ≤ Submodule.torsion ℤ A := fun x hx ↦ by
    rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int]
    exact hx
  have hq : Module.rank ℤ (A ⧸ (AddCommGroup.torsion A).toIntSubmodule) = Cardinal.aleph0 := by
    rw [rank_quotient_eq_of_le_torsion hle, hA]
  unfold AddMonoidHom.trace
  rw [LinearMap.trace, dif_neg]
  · rfl
  · rintro ⟨s, ⟨b⟩⟩
    have := Module.Finite.of_basis b
    exact (Module.rank_lt_aleph0 ℤ _).ne hq

/-- Every endomorphism of the zero group has trace `0`.
See more: Friedl, Algebraic Topology I–VI, §65.2, definition before Lemma 65.8; Löh, Group Cohomology
& Bounded Cohomology.

Catalogue: ht-def-lefschetz-number. -/
theorem trace_eq_zero_of_subsingleton {A : Type*} [AddCommGroup A] [Subsingleton A]
    (φ : A →+ A) : φ.trace = 0 := by
  have : Subsingleton (A ⧸ (AddCommGroup.torsion A).toIntSubmodule) :=
    ⟨fun x y ↦ by
      induction x using Submodule.Quotient.induction_on
      induction y using Submodule.Quotient.induction_on
      exact congrArg _ (Subsingleton.elim _ _)⟩
  unfold AddMonoidHom.trace
  exact (congrArg (LinearMap.trace ℤ _) (Subsingleton.elim _ 0)).trans (map_zero _)

/-- `rank H₀(ℕ; ℤ) = ℵ₀` for the discrete space `ℕ`: `H₀(ℕ; ℤ) ≅ ℤ^(ℕ)`.
See more: Friedl, Algebraic Topology I–VI, §65.2, definition before Lemma 65.8; Löh, Group Cohomology
& Bounded Cohomology.

Catalogue: ht-def-lefschetz-number. -/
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

/-- The usual hypothesis fails at the discrete space `ℕ`: its homology is not finitely
generated, since `H₀(ℕ; ℤ) ≅ ℤ^(ℕ)` is free of countably infinite rank.
See more: Friedl, Algebraic Topology I–VI, §65.2, definition before Lemma 65.8; Löh, Group Cohomology
& Bounded Cohomology.
Catalogue: ht-def-lefschetz-number. -/
theorem not_finite_homologyZero_nat :
    ¬ Module.Finite ℤ ((TopCat.singularHomology (ULift.{0} ℤ) 0).obj (TopCat.of ℕ)) := fun _ ↦
  (Module.rank_lt_aleph0 ℤ _).ne rank_homologyZero_nat

/-- The declaration at the excluded instance: the identity of the discrete space `ℕ` has
Lefschetz number `0`. The value is a junk value: the trace of the identity of `H₀(ℕ; ℤ) ≅ ℤ^(ℕ)`
is read as `0`, where the usual `Σ aᵢᵢ` would be a sum of infinitely many `1`s; `Hₙ(ℕ; ℤ) = 0`
for `n > 0`.
See more: Friedl, Algebraic Topology I–VI, §65.2, definition before Lemma 65.8; Löh, Group Cohomology
& Bounded Cohomology.
Catalogue: ht-def-lefschetz-number. -/
theorem lefschetzNumber_id_nat : TopCat.lefschetzNumber (𝟙 (TopCat.of ℕ)) = 0 := by
  have h : ∀ n : ℕ, (-1 : ℤ) ^ n *
      ((TopCat.singularHomology (ULift.{0} ℤ) n).map (𝟙 (TopCat.of ℕ))).hom.toAddMonoidHom.trace =
        0 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [trace_eq_zero_of_rank_eq_aleph0 rank_homologyZero_nat, mul_zero]
    · have hz : IsZero ((TopCat.singularHomology (ULift.{0} ℤ) n).obj (TopCat.of ℕ)) :=
        isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} (ULift.{0} ℤ))
          n (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) (TopCat.of ℕ) hn
      have := ModuleCat.isZero_iff_subsingleton.1 hz
      rw [trace_eq_zero_of_subsingleton, mul_zero]
  rw [TopCat.lefschetzNumber, finsum_congr h, finsum_zero]

/-- The declaration takes the value `0` at the identity of the discrete
space `ℕ`, and the usual hypothesis (finitely generated homology) fails there.
See more: Friedl, Algebraic Topology I–VI, §65.2, definition before Lemma 65.8; Löh, Group Cohomology
& Bounded Cohomology.
Catalogue: ht-def-lefschetz-number. -/
theorem widening_nat :
    TopCat.lefschetzNumber (𝟙 (TopCat.of ℕ)) = 0 ∧
      ¬ Module.Finite ℤ ((TopCat.singularHomology (ULift.{0} ℤ) 0).obj (TopCat.of ℕ)) :=
  ⟨lefschetzNumber_id_nat, not_finite_homologyZero_nat⟩

end EulerCharacteristic.Widening.LefschetzNumber
