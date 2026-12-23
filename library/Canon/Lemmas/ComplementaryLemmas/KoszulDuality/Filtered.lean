import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.RingTheory.Flat.Basic

/-!
# Differentials on tensor products with a graded module

Let `S` be a graded flat module and `C` a module. A differential on `S ⊗ C` that is, up to terms of
higher degree in `S`, an exact one on the second factor, is exact up to terms of arbitrarily high
degree in `S`.
-/

open TensorProduct

namespace ComplementaryLemmas.KoszulDuality

variable {R S C : Type*} [CommRing R] [AddCommGroup S] [Module R S] [AddCommGroup C] [Module R C]
  (𝒮 : ℕ → Submodule R S)

variable (C) in
/-- The part of `S ⊗ C` of degree at least `p` in the first factor. -/
def degreesGE (p : ℕ) : Submodule R (S ⊗[R] C) :=
  Submodule.span R {t | ∃ (q : ℕ) (s : S) (c : C), p ≤ q ∧ s ∈ 𝒮 q ∧ s ⊗ₜ c = t}

variable {𝒮}

/-- Tensors of high degree in the first factor. -/
theorem tmul_mem_degreesGE {p q : ℕ} (h : p ≤ q) {s : S} (hs : s ∈ 𝒮 q) (c : C) :
    s ⊗ₜ c ∈ degreesGE C 𝒮 p :=
  Submodule.subset_span ⟨q, s, c, h, hs, rfl⟩

/-- A higher bound for the degree is a stronger one. -/
theorem degreesGE_antitone : Antitone (degreesGE C 𝒮) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨q, s, c, hq, hs, ht⟩ => ⟨q, s, c, h.trans hq, hs, ht⟩

/-- There are no tensors above the degrees of the first factor. -/
theorem degreesGE_eq_bot {p : ℕ} (h : ∀ q, p ≤ q → 𝒮 q = ⊥) : degreesGE C 𝒮 p = ⊥ := by
  refine (Submodule.span_eq_bot).2 ?_
  rintro _ ⟨q, s, c, hq, hs, rfl⟩
  rw [h q hq] at hs
  rw [(Submodule.mem_bot R).1 hs, zero_tmul]

/-- Maps that preserve a bound for the degree on pure tensors preserve it. -/
theorem map_mem_of_tmul {N : Type*} [AddCommGroup N] [Module R N] {p : ℕ} {F : Submodule R N}
    {f : S ⊗[R] C →ₗ[R] N} (h : ∀ q, p ≤ q → ∀ s ∈ 𝒮 q, ∀ c, f (s ⊗ₜ c) ∈ F) {x : S ⊗[R] C}
    (hx : x ∈ degreesGE C 𝒮 p) : f x ∈ F := by
  suffices degreesGE C 𝒮 p ≤ F.comap f from this hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨q, s, c, hq, hs, rfl⟩
  exact h q hq s hs c

/-- **Exactness up to terms of high degree.** -/
theorem exists_sub_mem_degreesGE [Module.Flat R S] (hS : DirectSum.IsInternal 𝒮)
    {δ : ℕ → C →ₗ[R] C} (hδ : ∀ p, Function.Exact (δ p) (δ p)) {D : S ⊗[R] C →ₗ[R] S ⊗[R] C}
    (hD : D ∘ₗ D = 0)
    (h : ∀ p, ∀ s ∈ 𝒮 p, ∀ c, D (s ⊗ₜ c) - s ⊗ₜ δ p c ∈ degreesGE C 𝒮 (p + 1)) {x : S ⊗[R] C}
    (hx : D x = 0) (m : ℕ) : ∃ y, x - D y ∈ degreesGE C 𝒮 m := by
  classical
  let := hS.chooseDecomposition
  -- the projection to one degree
  let π (p : ℕ) : S →ₗ[R] S := (𝒮 p).subtype ∘ₗ DirectSum.component R ℕ (fun j => 𝒮 j) p ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒮).toLinearMap
  have hπ (p : ℕ) (s : S) (hs : s ∈ 𝒮 p) : π p s = s := DirectSum.decompose_of_mem_same 𝒮 hs
  have hπ' (p q : ℕ) (hq : q ≠ p) (s : S) (hs : s ∈ 𝒮 q) : π p s = 0 :=
    DirectSum.decompose_of_mem_ne 𝒮 hs hq
  have hπ'' (p : ℕ) (s : S) : π p s ∈ 𝒮 p := Submodule.coe_mem _
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul s c =>
      rw [← DirectSum.sum_support_decompose 𝒮 s, sum_tmul]
      exact sum_mem fun q _ => tmul_mem_degreesGE (Nat.zero_le q) (Submodule.coe_mem _) c
    | add x y hx hy => exact add_mem hx hy
  | succ p ih =>
    obtain ⟨y, hy⟩ := ih
    let P : S ⊗[R] C →ₗ[R] S ⊗[R] C := (π p).rTensor C
    let E : S ⊗[R] C →ₗ[R] S ⊗[R] C := (δ p).lTensor S
    have hPE (z : S ⊗[R] C) : P (E z) = E (P z) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]
    have hPP (z : S ⊗[R] C) : P (P z) = P z := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      exact congrArg (fun f : S →ₗ[R] S => f.rTensor C z)
        (LinearMap.ext fun s => hπ p _ (hπ'' p s))
    have h₁ {z : S ⊗[R] C} (hz : z ∈ degreesGE C 𝒮 p) : z - P z ∈ degreesGE C 𝒮 (p + 1) := by
      refine map_mem_of_tmul (f := LinearMap.id - P) (fun q hq s hs c => ?_) hz
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.rTensor_tmul]
      rcases hq.eq_or_lt with rfl | hq
      · rw [hπ p s hs, sub_self]
        exact zero_mem _
      · rw [hπ' p q hq.ne' s hs, zero_tmul, sub_zero]
        exact tmul_mem_degreesGE hq hs c
    have h₂ (z : S ⊗[R] C) : D (P z) - E (P z) ∈ degreesGE C 𝒮 (p + 1) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s c => exact h p _ (hπ'' p s) c
      | add z w hz hw =>
        simp only [map_add, add_sub_add_comm]
        exact add_mem hz hw
    have h₃ {z : S ⊗[R] C} (hz : z ∈ degreesGE C 𝒮 (p + 1)) : D z ∈ degreesGE C 𝒮 (p + 1) := by
      refine map_mem_of_tmul (fun q hq s hs c => ?_) hz
      exact (Submodule.sub_mem_iff_left _ (tmul_mem_degreesGE hq hs (δ q c))).1
        (degreesGE_antitone (hq.trans (Nat.le_succ q)) (h q s hs c))
    have h₄ {z : S ⊗[R] C} (hz : z ∈ degreesGE C 𝒮 (p + 1)) : P z = 0 :=
      (Submodule.mem_bot R).1 (map_mem_of_tmul (fun q hq s hs c => by
        rw [LinearMap.rTensor_tmul, hπ' p q (Nat.lt_of_succ_le hq).ne' s hs, zero_tmul]
        exact zero_mem _) hz)
    set x' := x - D y
    have hx' : D x' = 0 := by
      rw [map_sub, hx, ← LinearMap.comp_apply, hD, LinearMap.zero_apply, sub_zero]
    have h₅ : E (P x') = 0 := by
      have h₅ : E (P x') = -(D (x' - P x') + (D (P x') - E (P x'))) := by
        rw [map_sub D x' (P x'), hx']
        abel
      rw [← hPP, ← hPE]
      exact h₄ (h₅ ▸ neg_mem (add_mem (h₃ (h₁ hy)) (h₂ x')))
    obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact S (hδ p) _).1 h₅
    refine ⟨y + P z, ?_⟩
    have h₆ : x - D (y + P z) = (x' - P x') - (D (P z) - E (P z)) := by
      rw [← hPE, hz, hPP, map_add]
      simp only [x']
      abel
    exact h₆ ▸ sub_mem (h₁ hy) (h₂ z)

end ComplementaryLemmas.KoszulDuality
