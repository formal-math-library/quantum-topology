/-
Infinitesimal deformations of the trace of an irreducible representation of degree two.
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Infinitesimal deformations of an irreducible trace

Let `P` be a homomorphism of an algebra onto the two-by-two matrices over a field in which `2` is
not zero.  A linear functional that satisfies the derivatives of the identities of a trace is the
trace of a derivation along `P`.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_derivation_trace_eq`: the derivation.
-/

open Matrix

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {P : A →ₐ[k] Matrix (Fin 2) (Fin 2) k}

/-- The fundamental trace identity of two-by-two matrices. -/
theorem trace_mul_mul_add (X Y Z : Matrix (Fin 2) (Fin 2) k) :
    (X * Y * Z).trace + (X * Z * Y).trace =
      X.trace * (Y * Z).trace + Y.trace * (X * Z).trace + Z.trace * (X * Y).trace -
        X.trace * Y.trace * Z.trace := by
  simp only [trace_fin_two, mul_apply, Fin.sum_univ_two]
  ring

/-- A linear functional with the derivative of the trace identity vanishes on products of two
elements of the kernel. -/
theorem apply_mul_eq_zero_of_mem_ker (h2 : (2 : k) ≠ 0) (hP : Function.Surjective P) {e : A →ₗ[k] k}
    (h3 : ∀ x y z, P x = 0 → P y = 0 → e (x * y * z) + e (x * z * y) = (P z).trace * e (x * y))
    {x y : A} (hx : P x = 0) (hy : P y = 0) : e (x * y) = 0 := by
  obtain ⟨z, hz⟩ := hP (single 0 1 1)
  obtain ⟨w, hw⟩ := hP (single 1 0 1)
  have hzw : P (z * w) = single 0 0 1 := by
    rw [map_mul, hz, hw, single_mul_single_same, mul_one]
  have hz0 : (P z).trace = 0 := by rw [hz]; simp [trace_fin_two, single]
  have hw0 : (P w).trace = 0 := by rw [hw]; simp [trace_fin_two, single]
  have hzw1 : (P (z * w)).trace = 1 := by rw [hzw]; simp [trace_fin_two, single]
  -- multiplication by `z * w` on either side halves the value
  have hhalf : ∀ y, P y = 0 →
      2 * e (x * (z * w * y)) = e (x * y) ∧ 2 * e (x * (y * (z * w))) = e (x * y) := by
    intro y hy
    have e1 := h3 x y (z * w) hx hy
    have e2 := h3 x (y * z) w hx (by rw [map_mul, hy, zero_mul])
    have e3 := h3 x (w * y) z hx (by rw [map_mul, hy, mul_zero])
    rw [hzw1] at e1
    rw [hw0] at e2
    rw [hz0] at e3
    simp only [← mul_assoc, one_mul, zero_mul] at e1 e2 e3 ⊢
    exact ⟨by linear_combination e1 - e2 + e3, by linear_combination e1 + e2 - e3⟩
  set a := z * w
  have hk : P (a * a - a) = 0 := by
    rw [map_sub, map_mul, hzw, single_mul_single_same, mul_one, sub_self]
  have e1 := h3 x y (a * a - a) hx hy
  rw [hk, trace_zero, zero_mul] at e1
  have e2 := hhalf y hy
  have e3 := (hhalf (a * y) (by rw [map_mul, hy, mul_zero])).1
  have e4 := (hhalf (y * a) (by rw [map_mul, hy, zero_mul])).2
  simp only [mul_sub, sub_mul, map_sub, ← mul_assoc] at e1 e2 e3 e4
  have : (2 : k) * e (x * y) = 0 := by
    linear_combination (-4) * e1 - 2 * e2.1 - 2 * e2.2 + 2 * e3 + 2 * e4 + e2.1 + e2.2
  exact (mul_eq_zero.1 this).resolve_left h2

/-- The defect of linearity over the values on the first column of matrix units lies in the
kernel. -/
theorem map_columnDefect {s : Matrix (Fin 2) (Fin 2) k →ₗ[k] A} (hs : ∀ M, P (s M) = M) (x : A)
    (i : Fin 2) :
    P (x * s (single i 0 1) - ∑ l, P x l i • s (single l 0 1)) = 0 := by
  rw [map_sub, map_mul, hs, map_sum]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [hs, mul_apply, Fin.sum_univ_two, single]

/-- A linear functional on two-by-two matrices that does not see the order of two factors and
vanishes at the identity is zero. -/
theorem eq_zero_of_apply_mul_comm (h2 : (2 : k) ≠ 0) {δ : Matrix (Fin 2) (Fin 2) k →ₗ[k] k}
    (hδ : ∀ X Y, δ (X * Y) = δ (Y * X)) (h1 : δ 1 = 0) : δ = 0 := by
  have hs : ∀ i j : Fin 2, i ≠ j → δ (single i j 1) = 0 := fun i j hij => by
    have h := hδ (single i i 1) (single i j 1)
    rwa [single_mul_single_same, mul_one, single_mul_single_of_ne _ _ _ _ hij.symm, map_zero] at h
  have hd : δ (single 0 0 1) = δ (single 1 1 1) := by
    have h := hδ (single 0 1 1) (single 1 0 1)
    rwa [single_mul_single_same, single_mul_single_same, mul_one] at h
  have h0 : δ (single 0 0 1) = 0 := by
    have h : (1 : Matrix (Fin 2) (Fin 2) k) = single 0 0 1 + single 1 1 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [single]
    rw [h, map_add, ← hd, ← two_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left h2
  refine (Matrix.stdBasis k (Fin 2) (Fin 2)).ext fun ⟨i, j⟩ => ?_
  rw [Matrix.stdBasis_eq_single, LinearMap.zero_apply]
  fin_cases i <;> fin_cases j
  · exact h0
  · exact hs 0 1 (by decide)
  · exact hs 1 0 (by decide)
  · exact hd.symm.trans h0

/-- **Deformations of an irreducible character of degree two.**  Let `P` be a homomorphism of an
algebra onto the two-by-two matrices, and let `e` be a linear functional with the derivatives at
the trace of `P` of the identities of a trace.  Then `e` is the trace of a derivation along `P`. -/
theorem exists_derivation_trace_eq (h2 : (2 : k) ≠ 0) (hP : Function.Surjective P) {e : A →ₗ[k] k}
    (h1 : e 1 = 0) (hcomm : ∀ x y, e (x * y) = e (y * x))
    (h3 : ∀ x y z, P x = 0 → P y = 0 → e (x * y * z) + e (x * z * y) = (P z).trace * e (x * y)) :
    ∃ U : A →ₗ[k] Matrix (Fin 2) (Fin 2) k, (∀ x y, U (x * y) = U x * P y + P x * U y) ∧
      ∀ x, (U x).trace = e x := by
  obtain ⟨s, hs'⟩ := P.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hP)
  have hs : ∀ M, P (s M) = M := fun M => LinearMap.congr_fun hs' M
  -- the matrix that represents `e` on multiples of an element
  let V : A →ₗ[k] Matrix (Fin 2) (Fin 2) k :=
    { toFun := fun x => Matrix.of fun p q => e (x * s (single q p 1))
      map_add' := fun x y => by ext p q; simp [add_mul]
      map_smul' := fun a x => by ext p q; simp }
  have hV : ∀ x M, (V x * M).trace = e (x * s M) := fun x M => by
    have hM : M = M 0 0 • single 0 0 1 + M 0 1 • single 0 1 1 + M 1 0 • single 1 0 1 +
        M 1 1 • single 1 1 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [single]
    conv_rhs => rw [hM]
    simp only [map_add, map_smul, mul_add, mul_smul_comm, smul_eq_mul]
    simp [V, trace_fin_two, mul_apply, Fin.sum_univ_two]
    ring
  have hk0 : ∀ {x y}, P x = 0 → P y = 0 → e (x * y) = 0 := fun hx hy =>
    apply_mul_eq_zero_of_mem_ker h2 hP h3 hx hy
  have hVk : ∀ {x}, P x = 0 → ∀ y, (V x * P y).trace = e (x * y) := fun {x} hx y => by
    rw [hV, ← sub_eq_zero, ← map_sub, ← mul_sub]
    exact hk0 hx (by rw [map_sub, hs, sub_self])
  have hVl : ∀ {x}, P x = 0 → ∀ a, V (a * x) = P a * V x := fun {x} hx a =>
    ext_iff_trace_mul_right.2 fun M => by
      rw [← hs M, hVk (by rw [map_mul, hx, mul_zero]), mul_assoc, hcomm, mul_assoc, ← hVk hx,
        map_mul, mul_assoc, ← mul_assoc (V x), trace_mul_comm]
  have hVr : ∀ {x}, P x = 0 → ∀ a, V (x * a) = V x * P a := fun {x} hx a =>
    ext_iff_trace_mul_right.2 fun M => by
      rw [← hs M, hVk (by rw [map_mul, hx, zero_mul]), mul_assoc, ← hVk hx, map_mul, mul_assoc]
  -- the derivation
  let κ : Fin 2 → A →ₗ[k] A := fun i =>
    { toFun := fun x => x * s (single i 0 1) - ∑ l, P x l i • s (single l 0 1)
      map_add' := fun x y => by
        simp only [map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib, add_mul]
        abel
      map_smul' := fun a x => by
        simp only [map_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
          smul_mul_assoc, smul_sub, RingHom.id_apply] }
  have hκ : ∀ i x, P (κ i x) = 0 := fun i x => map_columnDefect hs x i
  have hκm : ∀ i x y, κ i (x * y) = x * κ i y + ∑ l, P y l i • κ l x := fun i x y => by
    show x * y * s (single i 0 1) - ∑ l, P (x * y) l i • s (single l 0 1) =
      x * (y * s (single i 0 1) - ∑ l, P y l i • s (single l 0 1)) +
        ∑ l, P y l i • (x * s (single l 0 1) - ∑ m, P x m l • s (single m 0 1))
    simp only [Fin.sum_univ_two, map_mul, mul_apply, mul_sub, mul_add, mul_smul_comm, smul_sub,
      smul_add, smul_smul, add_smul, mul_assoc]
    module
  let U : A →ₗ[k] Matrix (Fin 2) (Fin 2) k :=
    { toFun := fun x => Matrix.of fun a b => V (κ b x) a 0
      map_add' := fun x y => by ext a b; simp only [map_add]; rfl
      map_smul' := fun c x => by ext a b; simp only [map_smul]; rfl }
  have hU : ∀ x a b, U x a b = V (κ b x) a 0 := fun x a b => rfl
  have hleib : ∀ x y, U (x * y) = U x * P y + P x * U y := fun x y => by
    ext a b
    rw [hU, hκm, map_add, hVl (hκ b y), map_sum]
    simp only [map_smul, Matrix.add_apply, mul_apply, Fin.sum_univ_two, hU, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hUk : ∀ {x}, P x = 0 → U x = V x := fun {x} hx => by
    ext a b
    have h : κ b x = x * s (single b 0 1) := by
      show x * s (single b 0 1) - ∑ l, P x l b • s (single l 0 1) = _
      simp [hx]
    rw [hU, h, hVr hx, hs]
    fin_cases b <;> simp [mul_apply, single]
  refine ⟨U, hleib, fun x => ?_⟩
  let d : A →ₗ[k] k := (traceLinearMap (Fin 2) k k) ∘ₗ U - e
  have hd : ∀ x, d x = (U x).trace - e x := fun x => rfl
  have hdk : ∀ {x}, P x = 0 → d x = 0 := fun {x} hx => by
    rw [hd, hUk hx, sub_eq_zero]
    have h := hVk hx 1
    rwa [map_one, mul_one, mul_one] at h
  have hds : ∀ x, d (s (P x)) = d x := fun x => by
    rw [← sub_eq_zero, ← map_sub]
    exact hdk (by rw [map_sub, hs, sub_self])
  have hdc : ∀ x y, d (x * y) = d (y * x) := fun x y => by
    rw [hd, hd, hcomm, hleib, hleib, trace_add, trace_add, trace_mul_comm (U x),
      trace_mul_comm (P x), add_comm]
  have hδ : d ∘ₗ s = 0 := eq_zero_of_apply_mul_comm h2 (fun X Y => by
    show d (s (X * Y)) = d (s (Y * X))
    have h : ∀ X Y, d (s (X * Y)) = d (s X * s Y) := fun X Y => by
      rw [← hds (s X * s Y), map_mul P (s X) (s Y), hs, hs]
    rw [h, h, hdc]) (by
    show d (s 1) = 0
    have hU1 : U 1 = 0 := by
      have h := hleib 1 1
      rw [map_one P, mul_one, mul_one, one_mul] at h
      exact left_eq_add.1 h
    rw [← map_one P, hds, hd, hU1, trace_zero, h1, sub_zero])
  have h := LinearMap.congr_fun hδ (P x)
  exact sub_eq_zero.1 ((hds x).symm.trans h)

end ComparisonTheorems.GoldmanBracket

end
