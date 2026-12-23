/-
The contraction with a kernel is half the sum of second derivatives weighted by the kernel.
-/
import Canon.Lemmas.FieldTheory.BV.FunctionProduct
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Insert
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Contractions as second derivatives

A functional `F` of degree `k` has the value `F (φ ⊗ ⋯ ⊗ φ) / k!` at a field `φ`.  For a kernel
`P = ∑ aᵢ ⊗ bᵢ` the contraction `∂_P F` is, as a function on the fields, half the sum of the
second derivatives of `F` in the directions `aᵢ` and `bᵢ`.

## Main results

* `BVTheory.contract_pow`: the contraction as half the sum of second derivatives.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace BVTheory

/-- The derivative of a multilinear function along a line. -/
theorem hasDerivAt_multilinear {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ∀ {k : ℕ} (f : MultilinearMap ℝ (fun _ : Fin k => V) ℝ) (u v : Fin k → V),
      HasDerivAt (fun t : ℝ => f (u + t • v)) (∑ i, f (Function.update u i (v i))) 0
  | 0, f, u, v => by
    simpa [Subsingleton.elim _ u] using hasDerivAt_const (0 : ℝ) (f u)
  | k + 1, f, u, v => by
    have h0 := hasDerivAt_multilinear (f.curryLeft (u 0)) (Fin.tail u) (Fin.tail v)
    have h1 := hasDerivAt_multilinear (f.curryLeft (v 0)) (Fin.tail u) (Fin.tail v)
    have h := h0.add ((hasDerivAt_id (0 : ℝ)).mul h1)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · rw [Fin.sum_univ_succ, add_comm]
      congr 1
      · simp only [id, one_mul, zero_mul, add_zero, zero_smul, MultilinearMap.curryLeft_apply]
        congr 1
        refine funext fun i => Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp [Fin.tail]
      · refine Finset.sum_congr rfl fun i _ => congrArg f (funext fun j => ?_)
        refine Fin.cases ?_ (fun j => ?_) j
        · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        · by_cases hj : j = i
          · subst hj
            simp [Fin.tail]
          · simp [Fin.tail, Function.update_of_ne hj,
              Function.update_of_ne fun h => hj (Fin.succ_injective _ h)]
    · have e : ∀ w : V, f.curryLeft w (Fin.tail u + t • Fin.tail v) =
          f (Fin.cons w (Fin.tail (u + t • v))) := fun w => rfl
      simp only [Pi.add_apply, Pi.mul_apply, id]
      rw [e, e, ← smul_eq_mul t, ← f.cons_smul, ← f.cons_add]
      exact congrArg f (Fin.cons_self_tail (u + t • v)).symm

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k m : ℕ}

/-- Products of smooth fields are smooth. -/
theorem isSmoothKernel_prod {ψ : Fin k → M → Fin E.size → ℝ}
    (hψ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (ψ i)) :
    IsSmoothKernel (fun x α => ∏ i, ψ i (x i) (α i) : Kernel E k) :=
  contMDiff_pi_space.2 fun α => contMDiff_finsetProd fun i _ =>
    (contMDiff_pi_space.1 (hψ i) (α i)).comp (contMDiff_pow_apply i)

/-- A permutation permutes the factors of a product of fields without components of odd
degree. -/
theorem reindex_prod {ψ : Fin k → M → Fin E.size → ℝ}
    (h : ∀ i x a, Odd (E.degree a) → ψ i x a = 0) (π : Equiv.Perm (Fin k)) :
    reindex π (fun x α => ∏ i, ψ i (x i) (α i) : Kernel E k) =
      fun x α => ∏ i, ψ (π.symm i) (x i) (α i) := by
  funext x α
  rw [reindex, show ∏ i, ψ i ((x ∘ π) i) ((α ∘ π) i) = ∏ i, ψ (π.symm i) (x i) (α i) by
    simpa using Equiv.prod_comp π fun i => ψ (π.symm i) (x i) (α i)]
  by_cases h0 : ∃ i, Odd (E.degree (α i))
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (h _ _ _ hi), mul_zero]
  · have he : ∀ i, Even (E.degree (α i)) := fun i => Int.not_odd_iff_even.1 fun hi => h0 ⟨i, hi⟩
    rw [koszulSign, Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_, one_mul]
    split_ifs
    · exact ((he _).mul_right _).neg_one_zpow
    · rfl

/-- The smooth fields. -/
def smoothFields (E : FieldBundle n M) : Submodule ℝ (M → Fin E.size → ℝ) where
  carrier := {φ | ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ φ}
  add_mem' {φ ψ} (hφ : ContMDiff _ _ _ φ) (hψ : ContMDiff _ _ _ ψ) := hφ.add hψ
  zero_mem' := contMDiff_const
  smul_mem' c φ (hφ : ContMDiff _ _ _ φ) := (contDiff_const_smul (𝕜 := ℝ) c).contMDiff.comp hφ

/-- A functional with compact support as a multilinear function of smooth fields. -/
def onProducts {F : Functional E k} (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) :
    MultilinearMap ℝ (fun _ : Fin k => smoothFields E) ℝ where
  toFun ψ := F fun x α => ∏ i, (ψ i).1 (x i) (α i)
  map_update_add' ψ i u v := by
    have hs : ∀ ψ : Fin k → smoothFields E,
        IsAdmissible F (fun x α => ∏ i, (ψ i).1 (x i) (α i) : Kernel E k) := fun ψ =>
      (isAdmissible_iff hFc).2 (isSmoothKernel_prod fun i => (ψ i).2)
    rw [← hF.map_add _ _ (hs _) (hs _)]
    refine congrArg F (funext fun x => funext fun α => ?_)
    simp only [Pi.add_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have he : ∀ w : smoothFields E, ∏ j ∈ univ.erase i, (Function.update ψ i w j).1 (x j) (α j) =
        ∏ j ∈ univ.erase i, (ψ j).1 (x j) (α j) := fun w =>
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [he, Function.update_self]
    exact add_mul _ _ _
  map_update_smul' ψ i c u := by
    have hs : IsAdmissible F
        (fun x α => ∏ j, (Function.update ψ i u j).1 (x j) (α j) : Kernel E k) :=
      (isAdmissible_iff hFc).2 (isSmoothKernel_prod fun i => (Function.update ψ _ _ i).2)
    rw [smul_eq_mul, ← hF.map_smul c _ hs]
    refine congrArg F (funext fun x => funext fun α => ?_)
    simp only [Pi.smul_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have he : ∀ w : smoothFields E, ∏ j ∈ univ.erase i, (Function.update ψ i w j).1 (x j) (α j) =
        ∏ j ∈ univ.erase i, (ψ j).1 (x j) (α j) := fun w =>
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [he, Function.update_self]
    exact mul_assoc _ _ _

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {F : Functional E (2 + m)}
  {a b φ : M → Fin E.size → ℝ}

/-- The second derivative of a symmetric functional of degree `2 + m` at the field `φ`, in the
directions `a` and `b`. -/
theorem deriv_deriv_pow (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    (hFs : IsSymmetric F) (ha : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ b)
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ φ)
    (ha0 : ∀ x c, Odd (E.degree c) → a x c = 0) (hb0 : ∀ x c, Odd (E.degree c) → b x c = 0)
    (hφ0 : ∀ x c, Odd (E.degree c) → φ x c = 0) :
    deriv (fun s : ℝ => deriv (fun t : ℝ =>
        F (fun x α => ∏ j, (φ + s • a + t • b) (x j) (α j)) / (2 + m).factorial) 0) 0 =
      F (insertKernel (fun x α => a (x 0) (α 0) * b (x 1) (α 1))
        fun x α => ∏ j, φ (x j) (α j)) / m.factorial := by
  set Φ := onProducts hF hFc
  let A : smoothFields E := ⟨a, ha⟩
  let B : smoothFields E := ⟨b, hb⟩
  let P : smoothFields E := ⟨φ, hφ⟩
  have h1 : ∀ s : ℝ, deriv (fun t : ℝ =>
      F (fun x α => ∏ j, (φ + s • a + t • b) (x j) (α j)) / (2 + m).factorial) 0 =
      (∑ i, Φ (Function.update (fun _ => P) i B + s • Function.update (fun _ => A) i 0)) /
        (2 + m).factorial := fun s => by
    refine (((hasDerivAt_multilinear Φ (fun _ => P + s • A) fun _ => B).div_const _).congr_deriv
      ?_).deriv
    refine congrArg (· / _) (Finset.sum_congr rfl fun i _ => congrArg Φ (funext fun j => ?_))
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  have h2 : ∀ i j, Φ (Function.update (Function.update (fun _ => P) i B) j
      (Function.update (fun _ => A) i 0 j)) = if j = i then 0 else
        F (insertKernel (fun x α => a (x 0) (α 0) * b (x 1) (α 1))
          fun x α => ∏ j, φ (x j) (α j)) := fun i j => by
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, Function.update_self]
      exact Φ.map_update_zero _ _
    rw [if_neg hj, Function.update_of_ne hj]
    set ψ : Fin (2 + m) → smoothFields E := Function.update (Function.update (fun _ => P) i B) j A
    obtain ⟨π, h0, h1⟩ : ∃ π : Equiv.Perm (Fin (2 + m)), π j = Fin.castAdd m 0 ∧
        π i = Fin.castAdd m 1 := by
      have hpq : (Fin.castAdd m 0 : Fin (2 + m)) ≠ Fin.castAdd m 1 := by simp
      have hi : Equiv.swap (Fin.castAdd m 0) j i ≠ Fin.castAdd m 0 := fun h => by
        have h := congrArg (Equiv.swap (Fin.castAdd m 0) j) h
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h
        exact hj h.symm
      exact ⟨(Equiv.swap (Fin.castAdd m 0) j).trans
        (Equiv.swap (Equiv.swap (Fin.castAdd m 0) j i) (Fin.castAdd m 1)),
        by simp [Equiv.swap_apply_of_ne_of_ne hi.symm hpq], by simp⟩
    have hψ : ∀ l x c, Odd (E.degree c) → (ψ l).1 x c = 0 := fun l x c hc => by
      by_cases hl : l = j
      · subst hl
        simpa [ψ] using ha0 x c hc
      by_cases hl' : l = i
      · subst hl'
        simpa [ψ, Function.update_of_ne hl] using hb0 x c hc
      · simpa [ψ, Function.update_of_ne hl, Function.update_of_ne hl'] using hφ0 x c hc
    refine (hFs.apply_reindex hF hFc π (isSmoothKernel_prod fun l => (ψ l).2)).symm.trans ?_
    rw [reindex_prod hψ]
    refine congrArg F (funext fun x => funext fun α => ?_)
    have e0 : π.symm (Fin.castAdd m 0) = j := (Equiv.symm_apply_eq π).2 h0.symm
    have e1 : π.symm (Fin.castAdd m 1) = i := (Equiv.symm_apply_eq π).2 h1.symm
    have e2 : ∀ l, ψ (π.symm (Fin.natAdd 2 l)) = P := fun l => by
      have hl : π.symm (Fin.natAdd 2 l) ≠ j := fun h => by
        rw [← e0] at h
        simpa [Fin.ext_iff] using π.symm.injective h
      have hl' : π.symm (Fin.natAdd 2 l) ≠ i := fun h => by
        rw [← e1] at h
        have := π.symm.injective h
        simp [Fin.ext_iff] at this
        omega
      simp [ψ, Function.update_of_ne hl, Function.update_of_ne hl']
    rw [Fin.prod_univ_add, Fin.prod_univ_two, e0, e1]
    simp only [e2]
    simp [ψ, insertKernel, Function.update_of_ne (Ne.symm hj), A, B, P]
  have h3 : HasDerivAt (fun s : ℝ =>
      (∑ i, Φ (Function.update (fun _ => P) i B + s • Function.update (fun _ => A) i 0)) /
        (2 + m).factorial)
      ((∑ i : Fin (2 + m), ∑ j : Fin (2 + m), if j = i then 0 else
        F (insertKernel (fun x α => a (x 0) (α 0) * b (x 1) (α 1))
          fun x α => ∏ j, φ (x j) (α j))) / (2 + m).factorial) 0 :=
    (HasDerivAt.fun_sum fun i _ => (hasDerivAt_multilinear Φ _ _).congr_deriv
      (Finset.sum_congr rfl fun j _ => h2 i j)).div_const _
  rw [funext h1, h3.deriv]
  have hc : ∀ i : Fin (2 + m), #{j | ¬j = i} = 1 + m := fun i => by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hm : ((2 + m).factorial : ℝ) = (2 + m) * ((1 + m) * m.factorial) := by
    rw [add_comm 2 m, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, hc,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hm]
  have h0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  push_cast
  field_simp

/-- **The contraction with a kernel `P = ∑ aᵢ ⊗ bᵢ` is half the sum of the second derivatives in
the directions `aᵢ` and `bᵢ`**, as an operator on functions of the fields without components of
odd degree.  The value of a functional of degree `k` at a field is its value at the `k`-th power of
the field, divided by `k!`. -/
theorem contract_pow (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    (hFs : IsSymmetric F) {ι : Type*} (I : Finset ι) {a b : ι → M → Fin E.size → ℝ}
    (ha : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (a i))
    (hb : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (b i))
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ φ)
    (ha0 : ∀ i x c, Odd (E.degree c) → a i x c = 0)
    (hb0 : ∀ i x c, Odd (E.degree c) → b i x c = 0)
    (hφ0 : ∀ x c, Odd (E.degree c) → φ x c = 0) :
    contract (fun x α => ∑ i ∈ I, a i (x 0) (α 0) * b i (x 1) (α 1)) F
        (fun x α => ∏ j, φ (x j) (α j)) / m.factorial =
      1 / 2 * ∑ i ∈ I, deriv (fun s : ℝ => deriv (fun t : ℝ =>
        F (fun x α => ∏ j, (φ + s • a i + t • b i) (x j) (α j)) / (2 + m).factorial) 0) 0 := by
  have hs : ∀ i, IsSmoothKernel (insertKernel (fun x α => a i (x 0) (α 0) * b i (x 1) (α 1))
      fun x α => ∏ j, φ (x j) (α j) : Kernel E (2 + m)) := fun i => by
    have h := isSmoothKernel_prod (E := E) (ψ := ![a i, b i]) (Fin.forall_fin_two.2 ⟨ha i, hb i⟩)
    simp only [Fin.prod_univ_two] at h
    exact IsSmoothKernel.insertKernel h (isSmoothKernel_pow hφ)
  rw [Finset.sum_congr rfl fun i _ =>
      deriv_deriv_pow hF hFc hFs (ha i) (hb i) hφ (ha0 i) (hb0 i) hφ0, ← Finset.sum_div,
    mul_div_assoc', ← hF.map_sum hFc I fun i _ => hs i, contract]
  congr 3
  funext x α
  simp [insertKernel, Finset.sum_mul]

end BVTheory

end
