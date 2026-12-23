/-
Tests for the vector representations of the classical quantum groups.
-/
import Canon.Hopf.FRT.Classical.VectorRep
import Canon.Lemmas.Hopf.FRT.ClassicalA
import Canon.Lemmas.Hopf.FRT.VectorRep.Classical
import Canon.Lemmas.QuantumGroup.RootLatticePresentation

/-!
# Tests for the vector representations

* There is at most one vector representation, and outside type `A` one exists for every rank.
* The matrices for `sl_2`, `sl_3`, `so_5`, `sp_4` and `so_4` at the parameter `2` over `ℚ`: the
  raising operators lead to the last basis vector, which has the highest weight, and the lowering
  operator of the short root carries the factor `t + t⁻¹`.
* A representation in which a raising operator vanishes is not the vector one.
-/

noncomputable section

open QuantumGroup Matrix

universe u

namespace ClassicalSeries.VectorRepSanity

/-- The parameter `2` is no square root of one. -/
theorem two_sq : (Units.mk0 2 two_ne_zero : ℚˣ) ^ 2 ≠ 1 := fun h => by
  norm_num [Units.ext_iff] at h

/-- The parameter `2` is no fourth root of one. -/
theorem two_pow_four : (Units.mk0 2 two_ne_zero : ℚˣ) ^ 4 ≠ 1 := fun h => by
  norm_num [Units.ext_iff] at h

/-- The generators determine the vector representation. -/
theorem isVectorRepresentation_unique {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ}
    {t : kˣ}
    {π π' : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k}
    (h : S.IsVectorRepresentation n t π) (h' : S.IsVectorRepresentation n t π') : π = π' :=
  Uq.hom_ext_rootLattice (fun i => (h i).2.1.trans (h' i).2.1.symm)
    (fun i => (h i).2.2.trans (h' i).2.2.symm) fun i => (h i).1.trans (h' i).1.symm

/-- The series `B`, `C` and `D` have a vector representation in every rank. -/
theorem exists_vectorRepresentation_BCD {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ}
    (t : kˣ) (hS : S ≠ A) (hn : S.minParam ≤ n) (ht : t ^ 4 ≠ 1) :
    ∃ π, S.IsVectorRepresentation n t π := by
  obtain ⟨π, h, -⟩ := exists_isVectorRepresentation hS hn ht
  exact ⟨π, h⟩

/-- `sl_2`: `K = diag (1/2, 2)`, and `E` leads to the last vector. -/
theorem vector_sl2 :
    ∃ π : Uq ℚ (Units.mk0 2 two_ne_zero : ℚˣ)
        (RootDatum.rootLattice (A.cartanDatum 2)) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      A.IsVectorRepresentation 2 (Units.mk0 2 two_ne_zero : ℚˣ) π ∧
        π (Uq.K ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (A.cartanDatum 2))
          (((RootDatum.rootLattice (A.cartanDatum 2))).root ⟨0, by decide⟩)) = !![1/2, 0; 0, 2] ∧
        π (Uq.E ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (A.cartanDatum 2))
          ⟨0, by decide⟩) = !![0, 0; 1, 0] ∧
        π (Uq.F ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (A.cartanDatum 2))
          ⟨0, by decide⟩) = !![0, 1; 0, 0] := by
  obtain ⟨-, π, h, -⟩ := exists_slRep_A (n := 2) two_sq
  refine ⟨π, h, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ((h ⟨0, by decide⟩).1).trans ?_
    refine Matrix.ext fun (a b : Fin 2) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨0, by decide⟩).2.1).trans ?_
    refine Matrix.ext fun (a b : Fin 2) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨0, by decide⟩).2.2).trans ?_
    refine Matrix.ext fun (a b : Fin 2) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

/-- `sl_3`: the first root leads from the middle vector to the last one. -/
theorem vector_sl3 :
    ∃ π : Uq ℚ (Units.mk0 2 two_ne_zero : ℚˣ)
        (RootDatum.rootLattice (A.cartanDatum 3)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ,
      A.IsVectorRepresentation 3 (Units.mk0 2 two_ne_zero : ℚˣ) π ∧
        π (Uq.E ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (A.cartanDatum 3))
          ⟨0, by decide⟩) = !![0, 0, 0; 0, 0, 0; 0, 1, 0] ∧
        π (Uq.E ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (A.cartanDatum 3))
          ⟨1, by decide⟩) = !![0, 0, 0; 1, 0, 0; 0, 0, 0] ∧
        π (Uq.F ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (A.cartanDatum 3))
          ⟨0, by decide⟩) = !![0, 0, 0; 0, 0, 1; 0, 0, 0] ∧
        π (Uq.K ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (A.cartanDatum 3))
          (((RootDatum.rootLattice (A.cartanDatum 3))).root ⟨1, by decide⟩)) = !![1/2, 0, 0; 0, 2, 0; 0, 0, 1] := by
  obtain ⟨-, π, h, -⟩ := exists_slRep_A (n := 3) two_sq
  refine ⟨π, h, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((h ⟨0, by decide⟩).2.1).trans ?_
    refine Matrix.ext fun (a b : Fin 3) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨1, by decide⟩).2.1).trans ?_
    refine Matrix.ext fun (a b : Fin 3) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨0, by decide⟩).2.2).trans ?_
    refine Matrix.ext fun (a b : Fin 3) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨1, by decide⟩).1).trans ?_
    refine Matrix.ext fun (a b : Fin 3) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

/-- `so_5`: the short root, last, has `E = e₂₁ - t e₃₂` and `F = (t + t⁻¹) (e₁₂ - t⁻¹ e₂₃)`. -/
theorem vector_so5 :
    ∃ π : Uq ℚ (Units.mk0 2 two_ne_zero : ℚˣ)
        (RootDatum.rootLattice (B.cartanDatum 2)) →ₐ[ℚ] Matrix (Fin 5) (Fin 5) ℚ,
      B.IsVectorRepresentation 2 (Units.mk0 2 two_ne_zero : ℚˣ) π ∧
        π (Uq.E ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (B.cartanDatum 2))
          ⟨0, by decide⟩) = !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, -1, 0] ∧
        π (Uq.F ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (B.cartanDatum 2))
          ⟨0, by decide⟩) = !![0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, -1; 0, 0, 0, 0, 0] ∧
        π (Uq.E ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (B.cartanDatum 2))
          ⟨1, by decide⟩) = !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, -2, 0, 0; 0, 0, 0, 0, 0] ∧
        π (Uq.F ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (B.cartanDatum 2))
          ⟨1, by decide⟩) = !![0, 0, 0, 0, 0; 0, 0, 5/2, 0, 0; 0, 0, 0, -5/4, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0] ∧
        π (Uq.K ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (B.cartanDatum 2))
          (((RootDatum.rootLattice (B.cartanDatum 2))).root ⟨1, by decide⟩)) = !![1, 0, 0, 0, 0; 0, 1/4, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 4, 0; 0, 0, 0, 0, 1] := by
  obtain ⟨π, h, -⟩ := exists_isVectorRepresentation (S := B) (n := 2) (by decide) (by decide) two_pow_four
  refine ⟨π, h, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ((h ⟨0, by decide⟩).2.1).trans ?_
    refine Matrix.ext fun (a b : Fin 5) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨0, by decide⟩).2.2).trans ?_
    refine Matrix.ext fun (a b : Fin 5) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨1, by decide⟩).2.1).trans ?_
    refine Matrix.ext fun (a b : Fin 5) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨1, by decide⟩).2.2).trans ?_
    refine Matrix.ext fun (a b : Fin 5) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨1, by decide⟩).1).trans ?_
    refine Matrix.ext fun (a b : Fin 5) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

/-- `sp_4`: the long root, last, joins the two middle vectors. -/
theorem vector_sp4 :
    ∃ π : Uq ℚ (Units.mk0 2 two_ne_zero : ℚˣ)
        (RootDatum.rootLattice (C.cartanDatum 2)) →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ,
      C.IsVectorRepresentation 2 (Units.mk0 2 two_ne_zero : ℚˣ) π ∧
        π (Uq.E ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (C.cartanDatum 2))
          ⟨0, by decide⟩) = !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0] ∧
        π (Uq.E ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (C.cartanDatum 2))
          ⟨1, by decide⟩) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0] ∧
        π (Uq.F ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (C.cartanDatum 2))
          ⟨1, by decide⟩) = !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧
        π (Uq.K ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (C.cartanDatum 2))
          (((RootDatum.rootLattice (C.cartanDatum 2))).root ⟨1, by decide⟩)) = !![1, 0, 0, 0; 0, 1/4, 0, 0; 0, 0, 4, 0; 0, 0, 0, 1] := by
  obtain ⟨π, h, -⟩ := exists_isVectorRepresentation (S := C) (n := 2) (by decide) (by decide) two_pow_four
  refine ⟨π, h, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((h ⟨0, by decide⟩).2.1).trans ?_
    refine Matrix.ext fun (a b : Fin 4) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨1, by decide⟩).2.1).trans ?_
    refine Matrix.ext fun (a b : Fin 4) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨1, by decide⟩).2.2).trans ?_
    refine Matrix.ext fun (a b : Fin 4) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨1, by decide⟩).1).trans ?_
    refine Matrix.ext fun (a b : Fin 4) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

/-- `so_4`: the two roots are the fork. -/
theorem vector_so4 :
    ∃ π : Uq ℚ (Units.mk0 2 two_ne_zero : ℚˣ)
        (RootDatum.rootLattice (D.cartanDatum 2)) →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ,
      D.IsVectorRepresentation 2 (Units.mk0 2 two_ne_zero : ℚˣ) π ∧
        π (Uq.E ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (D.cartanDatum 2))
          ⟨0, by decide⟩) = !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0] ∧
        π (Uq.E ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (D.cartanDatum 2))
          ⟨1, by decide⟩) = !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, -1, 0, 0] ∧
        π (Uq.F ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (D.cartanDatum 2))
          ⟨1, by decide⟩) = !![0, 0, 1, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0] ∧
        π (Uq.K ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (D.cartanDatum 2))
          (((RootDatum.rootLattice (D.cartanDatum 2))).root ⟨1, by decide⟩)) = !![1/2, 0, 0, 0; 0, 1/2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] := by
  obtain ⟨π, h, -⟩ := exists_isVectorRepresentation (S := D) (n := 2) (by decide) (by decide) two_pow_four
  refine ⟨π, h, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((h ⟨0, by decide⟩).2.1).trans ?_
    refine Matrix.ext fun (a b : Fin 4) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨1, by decide⟩).2.1).trans ?_
    refine Matrix.ext fun (a b : Fin 4) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨1, by decide⟩).2.2).trans ?_
    refine Matrix.ext fun (a b : Fin 4) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · refine ((h ⟨1, by decide⟩).1).trans ?_
    refine Matrix.ext fun (a b : Fin 4) => ?_
    revert a b
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

/-- A representation in which the raising operator of `sl_2` vanishes is not the vector one. -/
theorem vectorRep_E_ne_zero (π : Uq ℚ (Units.mk0 2 two_ne_zero : ℚˣ)
        (RootDatum.rootLattice (A.cartanDatum 2)) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
    (h : π (Uq.E ℚ (Units.mk0 2 two_ne_zero : ℚˣ) (RootDatum.rootLattice (A.cartanDatum 2))
          ⟨0, by decide⟩) = 0) : ¬ A.IsVectorRepresentation 2 (Units.mk0 2 two_ne_zero : ℚˣ) π := fun hπ => by
  have h0 := congrFun (congrFun ((hπ ⟨0, by decide⟩).2.1.symm.trans h)
    (⟨1, by decide⟩ : Fin (A.dim 2))) (⟨0, by decide⟩ : Fin (A.dim 2))
  exact absurd h0 (by decide +kernel)

end ClassicalSeries.VectorRepSanity

end
