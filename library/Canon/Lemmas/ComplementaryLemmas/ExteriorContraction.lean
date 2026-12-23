import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# Contraction on the exterior algebra, and gradings of tensor products

Contraction with a linear form lowers the degree of the exterior algebra by one and anticommutes
with the parity automorphism.  The tensor product of two graded modules is graded, and the degrees
of the first factor may be counted with a multiplicity.

## Main results

* `ComplementaryLemmas.contractLeft_mem`: contraction lowers the degree.
* `ComplementaryLemmas.isInternal_tmul`: the grading of a tensor product.
* `ComplementaryLemmas.isInternal_pair`: a grading in two degrees.
* `ComplementaryLemmas.sum_sum_eq_zero_of_skew`: a double sum of skew terms is zero.
-/

open TensorProduct

namespace ComplementaryLemmas

/-- A double sum of skew terms is zero. -/
theorem sum_sum_eq_zero_of_skew {ι A : Type*} [Fintype ι] [AddCommGroup A] (F : ι → ι → A)
    (h0 : ∀ i, F i i = 0) (h : ∀ i j, F i j = -F j i) : ∑ i, ∑ j, F i j = 0 := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp hs => hp ?_)
    (fun _ _ => by simp) (fun _ _ => Prod.swap_swap _)
  · rw [h p.1 p.2]
    exact neg_add_cancel _
  · rw [show p.2 = p.1 from congrArg Prod.fst hs]
    exact h0 _

section Exterior

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Contraction anticommutes with the parity automorphism. -/
theorem contractLeft_involute {Q : QuadraticForm R M} (d : Module.Dual R M)
    (x : CliffordAlgebra Q) :
    CliffordAlgebra.contractLeft d (CliffordAlgebra.involute x) =
      -CliffordAlgebra.involute (CliffordAlgebra.contractLeft d x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | ι_mul x m hx =>
    simp only [map_mul, CliffordAlgebra.involute_ι, neg_mul, map_neg,
      CliffordAlgebra.contractLeft_ι_mul, hx, map_sub, map_smul]
    simp [mul_neg, sub_eq_add_neg]

/-- The parity automorphism keeps the degree. -/
theorem involute_mem {n : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) :
    CliffordAlgebra.involute x ∈ ⋀[R]^n M := by
  have h : (⋀[R]^n M).map (CliffordAlgebra.involute (Q := (0 : QuadraticForm R M))).toLinearMap =
      ⋀[R]^n M := by
    rw [ExteriorAlgebra.exteriorPower, Submodule.map_pow]
    exact congrArg (· ^ n) (CliffordAlgebra.ι_range_map_involute (Q := (0 : QuadraticForm R M)))
  rw [← h]
  exact Submodule.mem_map_of_mem hx

/-- Contraction kills the scalars. -/
theorem contractLeft_eq_zero (d : Module.Dual R M) {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^0 M) : CliffordAlgebra.contractLeft d x = 0 := by
  rw [ExteriorAlgebra.exteriorPower, pow_zero] at hx
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
  exact CliffordAlgebra.contractLeft_algebraMap _ d r

/-- Contraction lowers the degree by one. -/
theorem contractLeft_mem (d : Module.Dual R M) {n : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^(n + 1) M) : CliffordAlgebra.contractLeft d x ∈ ⋀[R]^n M := by
  induction n generalizing x with
  | zero =>
    rw [ExteriorAlgebra.exteriorPower, zero_add, pow_one] at hx
    obtain ⟨m, rfl⟩ := hx
    rw [ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι, ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem _
  | succ n ih =>
    rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨m, rfl⟩ := ha
      rw [ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul]
      refine sub_mem (Submodule.smul_mem _ _ hb) ?_
      rw [ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) (ih hb)
    | add x _ y _ hx hy =>
      rw [map_add]
      exact add_mem hx hy

end Exterior

/-- The tensor product of two graded modules is graded; here the degrees of the first factor are
counted `c` times. -/
theorem isInternal_tmul {R S M : Type*} [CommRing R] [AddCommGroup S] [Module R S] [AddCommGroup M]
    [Module R M] (c : ℤ) {𝒜 : ℕ → Submodule R S} {ℳ : ℤ → Submodule R M}
    (hA : DirectSum.IsInternal 𝒜) (hM : DirectSum.IsInternal ℳ) :
    DirectSum.IsInternal (fun n : ℤ => Submodule.span R {t : S ⊗[R] M |
      ∃ (k : ℕ) (s : S) (m : M), s ∈ 𝒜 k ∧ m ∈ ℳ (n - c * k) ∧ s ⊗ₜ m = t}) := by
  classical
  let := hA.chooseDecomposition
  let := hM.chooseDecomposition
  set G := fun n : ℤ => Submodule.span R {t : S ⊗[R] M | ∃ (k : ℕ) (s : S) (m : M),
    s ∈ 𝒜 k ∧ m ∈ ℳ (n - c * k) ∧ s ⊗ₜ m = t}
  let p (n : ℤ) : S ⊗[R] M →ₗ[R] S ⊗[R] M := TensorProduct.lift
    (DirectSum.toModule R ℕ _ (fun k => (TensorProduct.mk R _ M ∘ₗ (𝒜 k).subtype).compl₂
      ((ℳ (n - c * k)).subtype ∘ₗ DirectSum.component R ℤ (fun j => ℳ j) (n - c * k) ∘ₗ
        (DirectSum.decomposeLinearEquiv ℳ).toLinearMap)) ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap)
  have hp (n : ℤ) (k : ℕ) (j : ℤ) s (m : M) (hs : s ∈ 𝒜 k) (hm : m ∈ ℳ j) :
      p n (s ⊗ₜ m) = if j + c * k = n then s ⊗ₜ m else 0 := by
    simp only [p, lift.tmul, LinearMap.comp_apply, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem 𝒜 hs, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof,
      LinearMap.compl₂_apply, mk_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      ← DirectSum.apply_eq_component]
    by_cases h : j + c * k = n
    · rw [if_pos h, DirectSum.decompose_of_mem_same ℳ (by rwa [← h, add_sub_cancel_right])]
    · rw [if_neg h, DirectSum.decompose_of_mem_ne ℳ hm fun h' => h (by rw [h', sub_add_cancel]),
        tmul_zero]
  have hgen (n n' : ℤ) x (hx : x ∈ G n') : p n x = if n' = n then x else 0 := by
    induction hx using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨k, s, m, hs, hm, rfl⟩ := ht
      rw [hp n k _ s m hs hm, sub_add_cancel]
    | zero => simp only [map_zero, ite_self]
    | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp only [add_zero]
    | smul r x _ hx => rw [map_smul, hx]; split_ifs <;> simp only [smul_zero]
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · refine iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun x hx hx' => ?_
    have hle : ⨆ (j : ℤ) (_ : j ≠ n), G j ≤ LinearMap.ker (p n) :=
      iSup₂_le fun j hj y hy => by rw [LinearMap.mem_ker, hgen n j y hy, if_neg hj]
    have h1 := hgen n n x hx
    rw [if_pos rfl] at h1
    rw [← h1]
    exact hle hx'
  · refine eq_top_iff.2 fun x _ => ?_
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul s m =>
      rw [← DirectSum.sum_support_decompose 𝒜 s, ← DirectSum.sum_support_decompose ℳ m,
        sum_tmul]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [tmul_sum]
      refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem (j + c * k) ?_
      exact Submodule.subset_span ⟨k, _, _, (DirectSum.decompose 𝒜 s k).2,
        by rw [add_sub_cancel_right]; exact (DirectSum.decompose ℳ m j).2, rfl⟩
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

/-- A grading by complementary submodules in degrees `0` and `-1`. -/
theorem isInternal_pair {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {A B : Submodule R M} (h : IsCompl A B) :
    DirectSum.IsInternal (fun n : ℤ => if n = 0 then A else if n = -1 then B else ⊥) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · refine iSupIndep_def.2 fun i => ?_
    by_cases h0 : i = 0
    · subst h0
      refine h.disjoint.mono_right (iSup₂_le fun j hj => ?_)
      simp only [hj, ↓reduceIte]; split_ifs <;> simp
    · by_cases h1 : i = -1
      · subst h1
        simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]
        refine h.disjoint.symm.mono_right (iSup₂_le fun j hj => ?_)
        split_ifs <;> simp_all
      · simp [h0, h1]
  · refine eq_top_iff.2 ?_
    rw [← h.sup_eq_top]
    exact sup_le (le_iSup_of_le 0 (by simp)) (le_iSup_of_le (-1) (by simp))

end ComplementaryLemmas
