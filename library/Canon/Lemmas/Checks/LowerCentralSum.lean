import Canon.GroupTheory.LowerCentralGraded
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# The graded Lie algebra of a group as a tensored sum

Lima-Filho and Schenck write the graded Lie algebra of a group as `(⨁ Γ_i / Γ_{i+1}) ⊗ ℚ`, for the
series `Γ_1 = G`, `Γ_k = [Γ_{k-1}, Γ_1]` and with the bracket `[x, y] = x y x⁻¹ y⁻¹`. The library
tensors each quotient. The two agree: the series is the one of the library, and the tensored sum is
`Group.LowerCentralGraded`, by the one linear map that keeps the classes. The bracket is the only
bilinear map with the values of the source.
-/

open scoped TensorProduct DirectSum commutatorElement

namespace Checks.LowerCentral

open Group Group.LowerCentralGraded

attribute [local instance] commGroupQuot

variable {G : Type*} [Group G]

/-- A series of subgroups with `Γ_1 = G` and `Γ_{k+1} = [Γ_k, Γ_1]` is the series of the library. -/
theorem eq_term {Γ : ℕ+ → Subgroup G} (h₁ : Γ 1 = ⊤) (h : ∀ k, Γ (k + 1) = ⁅Γ k, Γ 1⁆) (k : ℕ+) :
    Γ k = term G k := by
  induction k using PNat.recOn with
  | one => exact h₁
  | succ k ih =>
    have e : (k + 1).natPred = k.natPred + 1 := natPred_add k 1
    rw [h, ih, h₁]
    exact (congrArg (⊤ : Subgroup G).lowerCentralSeries e).symm

variable {R : Type*} [CommRing R]

/-- A linear map on the tensored sum is determined by its values at the classes. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f f' : R ⊗[ℤ] (⨁ k : ℕ+, Piece G k) →ₗ[R] M}
    (h : ∀ (k : ℕ+) (g : term G k),
      f (1 ⊗ₜ DirectSum.lof ℤ ℕ+ (fun k => Piece G k) k (Additive.ofMul (QuotientGroup.mk g))) =
      f' (1 ⊗ₜ DirectSum.lof ℤ ℕ+ (fun k => Piece G k) k (Additive.ofMul (QuotientGroup.mk g)))) :
    f = f' := by
  refine TensorProduct.AlgebraTensorModule.ext fun r a => ?_
  have e : r ⊗ₜ[ℤ] a = r • ((1 : R) ⊗ₜ[ℤ] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul]
  clear e
  congr 1
  induction a using DirectSum.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | of k a =>
    induction a using Additive.rec with | _ a => ?_
    induction a using QuotientGroup.induction_on with | H g => ?_
    exact h k g
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]

variable (R)

/-- **The tensored sum.** There is exactly one linear map from `R ⊗ ⨁ Γ_k / Γ_{k+1}` to the graded
Lie algebra that sends the class of an element `g` of `Γ_k` to the class of `g`, and it is an
isomorphism. -/
theorem existsUnique_linearMap :
    ∃! e : R ⊗[ℤ] (⨁ k : ℕ+, Piece G k) →ₗ[R] LowerCentralGraded R G,
      Function.Bijective e ∧ ∀ (k : ℕ+) (g : term G k),
        e (1 ⊗ₜ DirectSum.lof ℤ ℕ+ (fun k => Piece G k) k (Additive.ofMul (QuotientGroup.mk g))) =
          classOf R k g.1 g.2 :=
  ⟨(TensorProduct.directSumRight ℤ R R fun k : ℕ+ => Piece G k).toLinearMap,
    ⟨(TensorProduct.directSumRight ℤ R R fun k : ℕ+ => Piece G k).bijective, fun _ _ =>
      TensorProduct.directSumRight_tmul_lof ..⟩, fun _ hf => linearMap_ext fun k g =>
      (hf.2 k g).trans (TensorProduct.directSumRight_tmul_lof ..).symm⟩

/-- **The bracket.** The bracket of the graded Lie algebra is the only bilinear map whose value at
the classes of `x ∈ Γ_p` and `y ∈ Γ_q` is the class of `x y x⁻¹ y⁻¹` in degree `p + q`. -/
theorem eq_lieBracket
    (B : LowerCentralGraded R G →ₗ[R] LowerCentralGraded R G →ₗ[R] LowerCentralGraded R G)
    (hB : ∀ (p q : ℕ+) (x : term G p) (y : term G q),
      B (classOf R p x.1 x.2) (classOf R q y.1 y.2) = classOf R (p + q) (x * y * x⁻¹ * y⁻¹ : G)
        (commutator_mem x.2 y.2 (natPred_add p q).le)) (a b : LowerCentralGraded R G) :
    B a b = lieBracket R G a b := by
  have h : B = bracketHom R G :=
    hom_ext R fun p x => hom_ext R fun q y => (hB p q x y).trans (bracketHom_cls R p q x y).symm
  rw [h]
  rfl

end Checks.LowerCentral
