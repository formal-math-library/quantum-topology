import Canon.Lemmas.ComplementaryLemmas.WeakHopf.Integration
import Canon.RingTheory.HopfAlgebra.Weak.Quasitriangular

/-!
# The cochains of a pair of weak Hopf algebras

The co-Hochschild cochains of positive degree are the tensors that commute with the pair, and on
them the projection in the differential is the multiplication by `Δ(1)`.
-/

open Coalgebra TensorProduct WithConv WeakHopfAlgebra

namespace ComplementaryLemmas.WeakHopf

variable {R A : Type*} [CommRing R] [Ring A] [WeakHopfAlgebra R A]

theorem adjointAction_eq_conjugate (n : ℕ) (f : tensorPow R A n) (h : A) :
    adjointAction R A n h f = conjugate (iteratedComul R A n) f h := by
  rw [adjointAction, conjugate, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  generalize comul (R := R) h = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a b => simp [mul_assoc]

theorem iteratedComul_mul (n : ℕ) (a b : A) : iteratedComul R A n (a * b) =
    iteratedComul R A n a * iteratedComul R A n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => exact extend_mul ih a b

theorem coface_succ_of_le {n j : ℕ} (h : j ≤ n + 1) :
    coface R A (n + 1) j = (coface R A n j).rTensor A := by
  rw [coface, if_pos h]

theorem coface_succ_last (n : ℕ) :
    coface R A (n + 1) (n + 2) = comulLast R A (tensorPow R A n) := by
  rw [coface, if_neg (by omega), if_pos rfl]
  rfl

theorem coface_last (n : ℕ) (f : tensorPow R A n) :
    coface R A n (n + 2) f = f ⊗ₜ[R] (1 : A) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [coface, if_neg (by omega), if_neg (by omega)]
    rfl

theorem tmul_one_mul_tmul_one {T : Type*} [Semiring T] [Algebra R T] (x y : T) :
    (x ⊗ₜ[R] (1 : A)) * (y ⊗ₜ[R] (1 : A)) = (x * y) ⊗ₜ[R] (1 : A) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem one_tmul_mul_one_tmul (x y : A) :
    ((1 : A) ⊗ₜ[R] x) * ((1 : A) ⊗ₜ[R] y) = (1 : A) ⊗ₜ[R] (x * y) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem coface_of_lt {n j : ℕ} (h : n + 1 < j) : coface R A n j = coface R A n (n + 2) := by
  cases n with
  | zero =>
    match j, h with
    | _ + 2, _ => rfl
  | succ n =>
    rw [coface, coface, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem coface_mul (n j : ℕ) (x y : tensorPow R A n) :
    coface R A n j (x * y) = coface R A n j x * coface R A n j y := by
  rcases Nat.lt_or_ge (n + 1) j with h | h
  · rw [coface_of_lt h, coface_last, coface_last, coface_last]
    exact (tmul_one_mul_tmul_one x y).symm
  induction n generalizing j with
  | zero =>
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (one_tmul_mul_one_tmul x y).symm
    · exact comul_mul x y
  | succ n ih =>
    obtain h | rfl := Nat.le_or_eq_of_le_succ h
    · rw [coface_succ_of_le h]
      refine rTensor_mul (fun a b => ?_) x y
      exact ih j a b h
    · rw [coface_succ_last]
      exact comulLast_mul x y

/-- On the source base a coface carries `Δₙ` to `Δₙ₊₁` after multiplication by `Δₙ₊₁(1)`. -/
theorem coface_iteratedComul_mul {n j : ℕ} (h : j ≤ n + 1) {y : A}
    (hy : y ∈ LinearMap.range (sourceCounitalMap R A)) :
    coface R A n j (iteratedComul R A n y) * iteratedComul R A (n + 1) 1 =
      iteratedComul R A (n + 1) y := by
  induction n generalizing j y with
  | zero =>
    have h1 : iteratedComul R A 1 = comul := by
      rw [iteratedComul, iteratedComul, LinearMap.rTensor_id, LinearMap.id_comp]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [h1]
      exact (comul_of_mem_source (R := R) hy).symm
    · rw [h1]
      exact comul_mul_comul_one (R := R) y
  | succ n ih =>
    obtain h | rfl := Nat.le_or_eq_of_le_succ h
    · rw [coface_succ_of_le h]
      exact rTensor_extend_mul (iteratedComul_mul (n + 1)) (fun y hy => ih h hy) hy
    · rw [coface_succ_last]
      have h1 := comulLast_extend (iteratedComul R A n) y
      refine (congrArg (fun t => t * iteratedComul R A (n + 1 + 1) 1) h1).trans ?_
      have h2 := iteratedComul_mul (R := R) (n + 2) y 1
      rw [mul_one] at h2
      exact h2.symm

/-- The tensor product with one more factor in front. -/
noncomputable def prepend (R A : Type*) [CommRing R] [Ring A] [WeakHopfAlgebra R A] :
    (n : ℕ) → A ⊗[R] tensorPow R A n →ₗ[R] tensorPow R A (n + 1)
  | 0 => LinearMap.id
  | n + 1 => (prepend R A n).rTensor A ∘ₗ
      (TensorProduct.assoc R A (tensorPow R A n) A).symm.toLinearMap

theorem prepend_one_tmul (n : ℕ) (x : tensorPow R A n) :
    prepend R A n (1 ⊗ₜ x) = coface R A n 0 x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have key : ∀ x : tensorPow R A n ⊗[R] A, (prepend R A n).rTensor A
        ((TensorProduct.assoc R A (tensorPow R A n) A).symm (1 ⊗ₜ x)) =
          (coface R A n 0).rTensor A x := by
      intro x
      induction x with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul a b => simp [ih]
    rw [coface_succ_of_le (Nat.zero_le _)]
    exact key x

theorem prepend_mul (n : ℕ) (x y : A ⊗[R] tensorPow R A n) :
    prepend R A n (x * y) = prepend R A n x * prepend R A n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := map_mul (Algebra.TensorProduct.assoc R R R A (tensorPow R A n) A).symm x y
    have h2 := rTensor_mul (A := A) ih
      ((Algebra.TensorProduct.assoc R R R A (tensorPow R A n) A).symm x)
      ((Algebra.TensorProduct.assoc R R R A (tensorPow R A n) A).symm y)
    rw [← h1] at h2
    exact h2

theorem prepend_comul (n : ℕ) (a : A) :
    prepend R A n ((iteratedComul R A n).lTensor A (comul a)) = iteratedComul R A (n + 1) a := by
  induction n generalizing a with
  | zero =>
    have h1 : iteratedComul R A 1 = comul := by
      rw [iteratedComul, iteratedComul, LinearMap.rTensor_id, LinearMap.id_comp]
    rw [h1, iteratedComul, LinearMap.lTensor_id]
    rfl
  | succ n ih =>
    have k1 : ∀ t : A ⊗[R] A, (TensorProduct.assoc R A (tensorPow R A n) A).symm
        ((extend (iteratedComul R A n)).lTensor A t) =
        ((iteratedComul R A n).lTensor A).rTensor A
          ((TensorProduct.assoc R A A A).symm ((comul (R := R)).lTensor A t)) := by
      have k2 : ∀ (b : A) (s : A ⊗[R] A), (TensorProduct.assoc R A (tensorPow R A n) A).symm
          (b ⊗ₜ (iteratedComul R A n).rTensor A s) =
          ((iteratedComul R A n).lTensor A).rTensor A
            ((TensorProduct.assoc R A A A).symm (b ⊗ₜ s)) := by
        intro b s
        induction s with
        | zero => simp
        | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
        | tmul c d => simp
      intro t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b c => exact k2 b _
    have k3 : ∀ t : A ⊗[R] A, (prepend R A n).rTensor A (((iteratedComul R A n).lTensor A).rTensor A
        ((comul (R := R)).rTensor A t)) = (iteratedComul R A (n + 1)).rTensor A t := by
      intro t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b c => simp [← ih]
    change (prepend R A n).rTensor A ((TensorProduct.assoc R A (tensorPow R A n) A).symm
      ((extend (iteratedComul R A n)).lTensor A (comul a))) = _
    rw [k1, ← Coalgebra.coassoc_apply, LinearEquiv.symm_apply_apply, k3]
    rfl

/-- The inner cofaces carry `Δₙ` to `Δₙ₊₁`. -/
theorem coface_iteratedComul {n j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ n + 1) (a : A) :
    coface R A n j (iteratedComul R A n a) = iteratedComul R A (n + 1) a := by
  induction n generalizing j a with
  | zero =>
    obtain rfl : j = 1 := by omega
    rw [iteratedComul, iteratedComul, iteratedComul, LinearMap.rTensor_id, LinearMap.id_comp]
    rfl
  | succ n ih =>
    obtain h | rfl := Nat.le_or_eq_of_le_succ h₂
    · have key : ∀ t : A ⊗[R] A, (coface R A n j).rTensor A ((iteratedComul R A n).rTensor A t) =
          (iteratedComul R A (n + 1)).rTensor A t := by
        intro t
        induction t with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul b c => simp [ih h₁ h]
      rw [coface_succ_of_le h]
      exact key (comul a)
    · rw [coface_succ_last]
      exact comulLast_extend (iteratedComul R A n) a

variable {B : Subalgebra R A}

/-- The cofaces respect the commutant of the pair. -/
theorem coface_comm (hB : IsCoclosed B) {n : ℕ} (j : ℕ) {f : tensorPow R A n}
    (hc : ∀ b ∈ B, iteratedComul R A n b * f = f * iteratedComul R A n b) {b : A} (hb : b ∈ B) :
    iteratedComul R A (n + 1) b * coface R A n j f =
      coface R A n j f * iteratedComul R A (n + 1) b := by
  obtain ⟨S, hS⟩ := hB.exists_sum hb
  obtain rfl | h := Nat.eq_zero_or_pos j
  · rw [← prepend_one_tmul, ← prepend_comul, ← prepend_mul, ← prepend_mul, hS, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, hc _ i.2.2, one_mul, mul_one]
  · rcases Nat.lt_or_ge (n + 1) j with h' | h'
    · rw [coface_of_lt h', coface_last]
      have h1 : iteratedComul R A (n + 1) b =
          ∑ i ∈ S, iteratedComul R A n i.1 ⊗ₜ[R] (i.2 : A) := by
        rw [iteratedComul, LinearMap.comp_apply, hS, map_sum]
        rfl
      rw [h1]
      refine (Finset.sum_mul _ _ _).trans (Eq.trans ?_ (Finset.mul_sum _ _ _).symm)
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (Eq.trans ?_
        (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)
      rw [hc _ i.1.2, one_mul, mul_one]
    · rw [← coface_iteratedComul h h', ← coface_mul, hc b hb, coface_mul]

/-- The cochains of positive degree are the tensors that commute with the pair. -/
theorem mem_coHochschildCochains_succ (hB : IsCoclosed B) {n : ℕ} {f : tensorPow R A n} :
    f ∈ coHochschildCochains R A B (n + 1) ↔ f * iteratedComul R A n 1 = f ∧
      ∀ b ∈ B, iteratedComul R A n b * f = f * iteratedComul R A n b := by
  rw [← conjugate_iff (iteratedComul_mul n) hB, coHochschildCochains, Submodule.mem_inf]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    adjointAction_eq_conjugate, LinearMap.id_apply]

/-- The projection in the differential is the multiplication by `Δₙ₊₁(1)`. -/
theorem adjointAction_one_coface (hB : IsCoclosed B) {n : ℕ} (j : ℕ) {f : tensorPow R A n}
    (hc : ∀ b ∈ B, iteratedComul R A n b * f = f * iteratedComul R A n b) :
    adjointAction R A (n + 1) 1 (coface R A n j f) =
      coface R A n j f * iteratedComul R A (n + 1) 1 := by
  rw [adjointAction_eq_conjugate, conjugate_of_comm (iteratedComul_mul (n + 1)) hB
    (fun b hb => coface_comm hB j hc hb) B.one_mem, targetCounitalMap_one]

/-- The differential on cochains of positive degree. -/
theorem coHochschildDifferential_succ (hB : IsCoclosed B) {n : ℕ} {f : tensorPow R A n}
    (hc : ∀ b ∈ B, iteratedComul R A n b * f = f * iteratedComul R A n b) :
    coHochschildDifferential R A (n + 1) f = ∑ j ∈ Finset.range (n + 3),
      (-1 : R) ^ j • (coface R A n j f * iteratedComul R A (n + 1) 1) := by
  rw [coHochschildDifferential, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, map_smul, adjointAction_one_coface hB j hc]

/-- The differential in degree one. -/
theorem coHochschildDifferential_one (hB : IsCoclosed B) {f : A} (hc : ∀ b ∈ B, b * f = f * b) :
    @Eq (A ⊗[R] A) (coHochschildDifferential R A 1 f)
      ((1 ⊗ₜ[R] f) * comul 1 - comul f + (f ⊗ₜ[R] 1) * comul 1) := by
  have h1 := coHochschildDifferential_succ hB (n := 0) (f := f) hc
  have h2 : iteratedComul R A 1 = comul := by
    rw [iteratedComul, iteratedComul, LinearMap.rTensor_id, LinearMap.id_comp]
  rw [h2] at h1
  refine h1.trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
    one_smul, zero_add, neg_one_smul, neg_one_sq, ← sub_eq_add_neg]
  refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
  exact comul_mul_comul_one (R := R) f

end ComplementaryLemmas.WeakHopf
