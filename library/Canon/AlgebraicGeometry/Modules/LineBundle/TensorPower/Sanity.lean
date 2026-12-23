import Canon.AlgebraicGeometry.Modules.LineBundle.TensorPower
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

universe u v

open scoped TensorProduct
open Module.Invertible

namespace Module.Invertible.TensorZPowSanity

variable {R : Type u} {L : Type v} [CommSemiring R] [AddCommMonoid L] [Module R L]
  [Module.Invertible R L]

/-- A natural tensor power of an invertible module is invertible. -/
theorem invertible_tensorPower (k : ℕ) : Module.Invertible R (TensorPower R k L) := by
  induction k with
  | zero => exact .congr (PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 ↦ L) _).symm
  | succ k ih =>
    have := ih
    have : Module.Invertible R (TensorPower R 1 L) :=
      .congr (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 ↦ L) 0).symm
    exact .congr (TensorPower.mulEquiv (R := R) (M := L) (n := k) (m := 1))

attribute [local instance] invertible_tensorPower

/-- The class of `L^{⊗k}`, `k ∈ ℕ`, in the Picard group is the `k`-th power of the class of `L`. -/
theorem pic_mk_tensorPower (k : ℕ) :
    CommRing.Pic.mk R (TensorPower R k L) = CommRing.Pic.mk R L ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, CommRing.Pic.mk_eq_one_iff]
    exact ⟨PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 ↦ L) _⟩
  | succ k ih =>
    have h1 : CommRing.Pic.mk R (TensorPower R 1 L) = CommRing.Pic.mk R L :=
      CommRing.Pic.mk_eq_mk_iff.mpr
        ⟨PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 ↦ L) 0⟩
    rw [pow_succ, ← ih, ← h1, ← CommRing.Pic.mk_tensor]
    exact CommRing.Pic.mk_eq_mk_iff.mpr
      ⟨(TensorPower.mulEquiv (R := R) (M := L) (n := k) (m := 1)).symm⟩

/-- `1 ≠ -1` in `Mat₂(ℤ)`. -/
theorem one_ne_neg_one_mat : (1 : Matrix (Fin 2) (Fin 2) ℤ) ≠ -1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num at h00

/-- Degenerate case: the zeroth tensor power of `L` is the unit `R`. -/
theorem tensorZPow_zero : Nonempty (L ^⊗[R] 0 ≃ₗ[R] R) :=
  ⟨show TensorPower R 0 L ⊗[R] TensorPower R 0 (Module.Dual R L) ≃ₗ[R] R from
    TensorProduct.congr (PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 ↦ L) _)
      (PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 ↦ Module.Dual R L) _) ≪≫ₗ
      TensorProduct.lid R R⟩

/-- The `(-1)`-st tensor power of `L` is its dual `Lᵛ = Hom_R(L, R)`. -/
theorem tensorZPow_neg_one : Nonempty (L ^⊗[R] (-1) ≃ₗ[R] Module.Dual R L) :=
  ⟨show TensorPower R 0 L ⊗[R] TensorPower R 1 (Module.Dual R L) ≃ₗ[R] Module.Dual R L from
    TensorProduct.congr (PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 ↦ L) _)
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 ↦ Module.Dual R L) 0) ≪≫ₗ
      TensorProduct.lid R (Module.Dual R L)⟩

/-- The class of `L^{⊗n}` in the Picard group `Pic R` is `[L]^n`, for every `n ∈ ℤ`: the power
is a group homomorphism `ℤ → Pic R` on classes, with the right sign. -/
theorem pic_mk_tensorZPow (n : ℤ) :
    CommRing.Pic.mk R (L ^⊗[R] n) = CommRing.Pic.mk R L ^ n := by
  rw [CommRing.Pic.mk_tensor, pic_mk_tensorPower, pic_mk_tensorPower, CommRing.Pic.mk_dual]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simp [zpow_neg, inv_pow]

/-- Over `ℚ`, the power `ℚ^{⊗ -1}` of the line `ℚ` is a line (dimension 1, not the
dimension 0 of a junk zero module). -/
theorem tensorZPow_rat_neg_one_finrank : Module.finrank ℚ (ℚ ^⊗[ℚ] (-1)) = 1 :=
  Module.Invertible.finrank_eq_one ℚ _

/-- For `S = {1, -1} ⊆ Mat₂(ℤ)`, the free module `ℚ[S] = S →₀ ℚ` has rank `|S| = 2`. -/
theorem freeModule_pmOne_finrank :
    Module.finrank ℚ (↥({1, -1} : Set (Matrix (Fin 2) (Fin 2) ℤ)) →₀ ℚ) = 2 := by
  rw [Module.finrank_finsupp_self, Fintype.card_eq_nat_card, Nat.card_coe_set_eq,
    Set.ncard_pair one_ne_neg_one_mat]

/-- For `V = ℚ³` and the `ℚ`-algebra `R = ℚ × ℚ`, `V(R) = R ⊗_ℚ V` is an `R`-module of
rank `dim_ℚ V = 3`. -/
theorem scalarExtension_prodRat_finrank :
    Module.finrank (ℚ × ℚ) ((ℚ × ℚ) ⊗[ℚ] (Fin 3 → ℚ)) = 3 := by
  rw [Module.finrank_baseChange, Module.finrank_fin_fun]

end Module.Invertible.TensorZPowSanity

