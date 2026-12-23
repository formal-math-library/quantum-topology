/-
Primitive and decomposable unframed chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.ReducedPrimitivePart
import Canon.Lemmas.FiniteTypeBound.RegularSpanning
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Primitive and decomposable unframed chord diagrams

The bialgebra of unframed chord diagrams on a circle is cocommutative, and the coproduct of a
class of degree `n` is `x ⊗ 1 + 1 ⊗ x` plus tensors of classes of positive degrees. So over a
field of characteristic zero the part of degree `n ≥ 1` is the direct sum of the primitive part
and the decomposable elements.

## Main results

* `ChordDiagram.finrank_dualAnnihilator_decomposable`: the functionals of degree `n` that vanish
  on the decomposable elements form a space of the dimension of the primitive part.
* `ChordDiagram.decomposable_le_ker_iff`: such a functional is one that vanishes on the products
  of two diagrams with chords.
* `ChordDiagram.primitivePart_zero_eq_bot`: there is no primitive element of degree zero.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-- There is no non-zero primitive element of degree zero. -/
theorem primitivePart_zero_eq_bot : ReducedSpace.primitivePart R 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨hd, hp⟩ := (mem_primitivePart R).1 hx
  have hle : ReducedSpace.degree R 1 0 ≤ Submodule.span R {(1 : ReducedSpace R 1)} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [ReducedSpace.of_eq_one_of_order_eq_zero R hD]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hle hd)
  have h := congrArg (fun t => LinearMap.mul' R R (TensorProduct.map
    (Coalgebra.counit (R := R) (A := ReducedSpace R 1))
    (Coalgebra.counit (R := R) (A := ReducedSpace R 1)) t)) hp
  simp only [map_smul, map_add, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul, Bialgebra.counit_one, LinearMap.mul'_apply, smul_eq_mul,
    mul_one, one_mul] at h
  rw [show c = 0 by linear_combination -h, zero_smul]

section Field

variable (K : Type*) [Field K]

/-- A functional vanishes on the decomposable elements of degree `n` when it vanishes on the
products of two diagrams with chords. -/
theorem decomposable_le_ker_iff (n : ℕ) (φ : ReducedSpace K 1 →ₗ[K] K) :
    Bialgebra.posPower (ReducedSpace.degree K 1) 2 n ≤ LinearMap.ker φ ↔
      ∀ D₁ D₂ : OnCircles 1, 1 ≤ D₁.order → 1 ≤ D₂.order → D₁.order + D₂.order = n →
        φ (ReducedSpace.of K D₁ * ReducedSpace.of K D₂) = 0 := by
  refine ⟨fun h D₁ D₂ h1 h2 hn => h ?_, fun h => ?_⟩
  · rw [← hn]
    exact Bialgebra.mul_mem_posPower_succ _ h1 (ReducedSpace.of_mem_degree K D₁)
      (by rw [Bialgebra.posPower_one _ h2]; exact ReducedSpace.of_mem_degree K D₂)
  · refine Bialgebra.posPower_succ_le _ fun i j y z hi hij hy hz => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [Bialgebra.posPower_eq_bot _ Nat.zero_lt_one, Submodule.mem_bot] at hz
      simp [hz]
    · rw [Bialgebra.posPower_one _ hj] at hz
      have hle : ReducedSpace.degree K 1 i * ReducedSpace.degree K 1 j ≤ LinearMap.ker φ := by
        unfold ReducedSpace.degree
        rw [Submodule.span_mul_span, Submodule.span_le]
        rintro _ ⟨_, ⟨D₁, h1, rfl⟩, _, ⟨D₂, h2, rfl⟩, rfl⟩
        exact h D₁ D₂ (by rw [h1]; exact hi) (by rw [h2]; exact hj) (by rw [h1, h2]; exact hij)
      exact hle (Submodule.mul_mem_mul hy hz)

/-- In positive degree the functionals that vanish on the decomposable elements form a space of
the dimension of the primitive part. -/
theorem finrank_dualAnnihilator_decomposable [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank K (((Bialgebra.posPower (ReducedSpace.degree K 1) 2 n).submoduleOf
      (ReducedSpace.degree K 1 n)).dualAnnihilator)
      = Module.finrank K (ReducedSpace.primitivePart K n) := by
  set 𝒜 := ReducedSpace.degree K 1 with h𝒜
  set P := ReducedSpace.primitivePart K n with hPdef
  set W := Bialgebra.posPower 𝒜 2 n with hW
  have hΔ := comul_sub_mem_posTensor (K := K)
  have hsup : P ⊔ W = 𝒜 n :=
    Bialgebra.primitive_sup_posPower_two 𝒜 hΔ hn P fun x => mem_primitivePart K
  have hinf : P ⊓ W = ⊥ := disjoint_iff.1
    (Bialgebra.disjoint_primitive_posPower_two 𝒜 hΔ hn P fun x => mem_primitivePart K)
  have hfin : Module.Finite K (𝒜 n) := (finrank_reducedDegree_le_regularCount K n).1
  have : Module.Finite K P := Submodule.finiteDimensional_of_le (hsup ▸ le_sup_left : P ≤ 𝒜 n)
  have : Module.Finite K W := Submodule.finiteDimensional_of_le (hsup ▸ le_sup_right : W ≤ 𝒜 n)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P W
  rw [hsup, hinf, finrank_bot, add_zero] at h1
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (W.submoduleOf (𝒜 n))
  rw [(Submodule.submoduleOfEquivOfLe (hsup ▸ le_sup_right : W ≤ 𝒜 n)).finrank_eq, h1] at h2
  omega

end Field

end ChordDiagram

end
