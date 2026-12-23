import Canon.RingTheory.HopfAlgebra.Weak.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# The base algebras of a weak Hopf algebra

For a weak Hopf algebra `A` the values of the target counital map `ε_t` and of the source counital
map `ε_s` are the elements `z` with `Δ(z) = (z ⊗ 1)Δ(1)` and `y` with `Δ(y) = (1 ⊗ y)Δ(1)`. The two
sets commute, and `Δ(1)` is a sum of tensors `y ⊗ z`.
-/

open Coalgebra TensorProduct WithConv WeakHopfAlgebra

namespace ComplementaryLemmas.WeakHopf

variable {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

theorem comul_one_mul_comul (h : A) : comul (R := R) 1 * comul h = comul (R := R) h := by
  rw [← comul_mul, one_mul]

theorem comul_mul_comul_one (h : A) : comul (R := R) h * comul 1 = comul (R := R) h := by
  rw [← comul_mul, mul_one]

theorem assoc_mul (s t : (A ⊗[R] A) ⊗[R] A) : TensorProduct.assoc R A A A (s * t) =
    TensorProduct.assoc R A A A s * TensorProduct.assoc R A A A t :=
  map_mul (Algebra.TensorProduct.assoc R R R A A A) s t

theorem lTensor_comul_comul_one : (comul (R := R) (A := A)).lTensor A (comul 1) =
    TensorProduct.assoc R A A A (comul 1 ⊗ₜ[R] 1) * (1 ⊗ₜ[R] comul 1) := by
  rw [← Coalgebra.coassoc_apply, rTensor_comul_comul_one, assoc_mul, LinearEquiv.apply_symm_apply]

theorem lTensor_comul_comul_one' : (comul (R := R) (A := A)).lTensor A (comul 1) =
    (1 ⊗ₜ[R] comul 1) * TensorProduct.assoc R A A A (comul 1 ⊗ₜ[R] 1) := by
  rw [← Coalgebra.coassoc_apply, rTensor_comul_comul_one', assoc_mul, LinearEquiv.apply_symm_apply]

/-- The counit applied to the middle factor. -/
noncomputable def middleCounit (R A : Type*) [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A] :
    A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] A :=
  ((TensorProduct.lid R A).toLinearMap ∘ₗ (counit (R := R) (A := A)).rTensor A).lTensor A

theorem middleCounit_tmul (a b c : A) :
    middleCounit R A (a ⊗ₜ (b ⊗ₜ c)) = a ⊗ₜ (counit (R := R) b • c) := by
  simp [middleCounit]

theorem middleCounit_lTensor_comul (t : A ⊗[R] A) :
    middleCounit R A ((comul (R := R) (A := A)).lTensor A t) = t := by
  induction t with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => simp [middleCounit]

theorem middleCounit_assoc_rTensor_comul (t : A ⊗[R] A) :
    middleCounit R A (TensorProduct.assoc R A A A ((comul (R := R) (A := A)).rTensor A t)) = t := by
  have h0 : ∀ (s : A ⊗[R] A) (b : A), middleCounit R A (TensorProduct.assoc R A A A (s ⊗ₜ b)) =
      TensorProduct.rid R A ((counit (R := R) (A := A)).lTensor A s) ⊗ₜ b := by
    intro s b
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul a c => simp [middleCounit_tmul, TensorProduct.smul_tmul']
  induction t with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a b => simp [h0]

/-- `h₁ ⊗ ε_t(h₂) = 1₁ h ⊗ 1₂`. -/
theorem lTensor_targetCounitalMap_comul (h : A) :
    (targetCounitalMap R A).lTensor A (comul h) = comul 1 * (h ⊗ₜ[R] 1) := by
  have h0 : ∀ s : A ⊗[R] A, (targetCounitalMap R A).lTensor A s =
      middleCounit R A ((1 ⊗ₜ[R] comul 1) * TensorProduct.assoc R A A A (s ⊗ₜ[R] 1)) := by
    intro s
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, mul_add, hx, hy]
    | tmul a b => simp [middleCounit, targetCounitalMap, Algebra.TensorProduct.tmul_mul_tmul]
  have h1 : (comul (R := R) (A := A)).rTensor A (comul 1 * (h ⊗ₜ[R] 1)) =
      (comul (R := R) (A := A)).rTensor A (comul 1) * (comul (R := R) h ⊗ₜ[R] 1) := by
    generalize comul (R := R) (1 : A) = t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | tmul a b => simp [comul_mul]
  have h2 : comul (R := R) h ⊗ₜ[R] (1 : A) = (comul 1 ⊗ₜ[R] 1) * (comul h ⊗ₜ[R] 1) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, comul_one_mul_comul, mul_one]
  rw [h0, ← middleCounit_assoc_rTensor_comul (comul 1 * (h ⊗ₜ[R] 1)), h1, assoc_mul,
    Coalgebra.coassoc_apply, lTensor_comul_comul_one', mul_assoc, ← assoc_mul, ← h2]

/-- `ε_s(h₁) ⊗ h₂ = 1₁ ⊗ h 1₂`. -/
theorem rTensor_sourceCounitalMap_comul (h : A) :
    (sourceCounitalMap R A).rTensor A (comul h) = (1 ⊗ₜ[R] h) * comul 1 := by
  have h0 : ∀ s : A ⊗[R] A, (sourceCounitalMap R A).rTensor A s =
      middleCounit R A ((1 ⊗ₜ[R] s) * TensorProduct.assoc R A A A (comul 1 ⊗ₜ[R] 1)) := by
    intro s
    induction s with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, add_mul, hx, hy]
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, sourceCounitalMap]
      simp only [LinearMap.comp_apply, mk_apply, LinearMap.mulRight_apply]
      generalize comul (R := R) (1 : A) = t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, mul_add, hx, hy]
      | tmul c d =>
        simp [middleCounit_tmul, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul]
  have h1 : (comul (R := R) (A := A)).lTensor A ((1 ⊗ₜ[R] h) * comul 1) =
      (1 ⊗ₜ[R] comul (R := R) h) * (comul (R := R) (A := A)).lTensor A (comul 1) := by
    generalize comul (R := R) (1 : A) = t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul a b => simp [comul_mul]
  have h2 : (1 : A) ⊗ₜ[R] comul (R := R) h = (1 ⊗ₜ[R] comul h) * (1 ⊗ₜ[R] comul 1) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, comul_mul_comul_one, mul_one]
  rw [h0, ← middleCounit_lTensor_comul ((1 ⊗ₜ[R] h) * comul 1), h1, lTensor_comul_comul_one',
    ← mul_assoc, ← h2]

/-- The first factor of a tensor put through a functional. -/
noncomputable def leftSlice (p : A →ₗ[R] R) : A ⊗[R] A →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ p.rTensor A

/-- The second factor of a tensor put through a functional. -/
noncomputable def rightSlice (p : A →ₗ[R] R) : A ⊗[R] A →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ p.lTensor A

theorem leftSlice_tmul (p : A →ₗ[R] R) (a b : A) : leftSlice p (a ⊗ₜ[R] b) = p a • b := by
  simp [leftSlice]

theorem rightSlice_tmul (p : A →ₗ[R] R) (a b : A) : rightSlice p (a ⊗ₜ[R] b) = p b • a := by
  simp [rightSlice]

/-- `ε(x h₁) h₂ = ε(x 1₁) 1₂ h`. -/
theorem leftSlice_comul (x h : A) :
    leftSlice (counit (R := R) ∘ₗ LinearMap.mulLeft R x) (comul h) =
      leftSlice (counit (R := R) ∘ₗ LinearMap.mulLeft R x) (comul 1) * h := by
  have h0 : ∀ t : A ⊗[R] A, leftSlice (counit (R := R) ∘ₗ LinearMap.mulLeft R x)
      (middleCounit R A (TensorProduct.assoc R A A A (comul 1 ⊗ₜ[R] 1) * (1 ⊗ₜ[R] t))) =
        leftSlice (counit (R := R) ∘ₗ LinearMap.mulLeft R x) t := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
    | tmul c d =>
      have h := counit_mul_mul (R := R) x 1 c
      rw [mul_one] at h
      rw [leftSlice_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply, h]
      generalize comul (R := R) (1 : A) = s
      induction s with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy, add_smul]
      | tmul a b =>
        simp [middleCounit_tmul, leftSlice_tmul, Algebra.TensorProduct.tmul_mul_tmul, smul_smul,
          mul_comm]
  have h1 : ∀ t : A ⊗[R] A, leftSlice (counit (R := R) ∘ₗ LinearMap.mulLeft R x)
      (t * (1 ⊗ₜ[R] h)) = leftSlice (counit (R := R) ∘ₗ LinearMap.mulLeft R x) t * h := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul a b => simp [leftSlice_tmul]
  have h2 : (comul (R := R) (A := A)).lTensor A (comul 1 * (1 ⊗ₜ[R] h)) =
      (comul (R := R) (A := A)).lTensor A (comul 1) * (1 ⊗ₜ[R] comul (R := R) h) := by
    generalize comul (R := R) (1 : A) = t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | tmul a b => simp [comul_mul]
  have h3 : (1 : A) ⊗ₜ[R] comul (R := R) h = (1 ⊗ₜ[R] comul 1) * (1 ⊗ₜ[R] comul h) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, comul_one_mul_comul, mul_one]
  rw [← h1, ← middleCounit_lTensor_comul (comul 1 * (1 ⊗ₜ[R] h)), h2, lTensor_comul_comul_one,
    mul_assoc, ← h3, h0]

/-- `h₁ ε(h₂ x) = h 1₁ ε(1₂ x)`. -/
theorem rightSlice_comul (x h : A) :
    rightSlice (counit (R := R) ∘ₗ LinearMap.mulRight R x) (comul h) =
      h * rightSlice (counit (R := R) ∘ₗ LinearMap.mulRight R x) (comul 1) := by
  have h0 : ∀ t : A ⊗[R] A, rightSlice (counit (R := R) ∘ₗ LinearMap.mulRight R x)
      (middleCounit R A (TensorProduct.assoc R A A A (t ⊗ₜ[R] 1) * (1 ⊗ₜ[R] comul 1))) =
        rightSlice (counit (R := R) ∘ₗ LinearMap.mulRight R x) t := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
    | tmul c d =>
      have h := counit_mul_mul (R := R) d 1 x
      rw [mul_one] at h
      rw [rightSlice_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply, h]
      generalize comul (R := R) (1 : A) = s
      induction s with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy, add_smul]
      | tmul a b =>
        simp [middleCounit_tmul, rightSlice_tmul, Algebra.TensorProduct.tmul_mul_tmul, smul_smul]
  have h1 : ∀ t : A ⊗[R] A, rightSlice (counit (R := R) ∘ₗ LinearMap.mulRight R x)
      ((h ⊗ₜ[R] 1) * t) = h * rightSlice (counit (R := R) ∘ₗ LinearMap.mulRight R x) t := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul a b => simp [rightSlice_tmul]
  have h2 : TensorProduct.assoc R A A A ((comul (R := R) (A := A)).rTensor A
      ((h ⊗ₜ[R] 1) * comul 1)) = TensorProduct.assoc R A A A (comul (R := R) h ⊗ₜ[R] 1) *
        (comul (R := R) (A := A)).lTensor A (comul 1) := by
    rw [← Coalgebra.coassoc_apply, ← assoc_mul]
    generalize comul (R := R) (1 : A) = t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul a b => simp [comul_mul]
  have h3 : comul (R := R) h ⊗ₜ[R] (1 : A) = (comul h ⊗ₜ[R] 1) * (comul 1 ⊗ₜ[R] 1) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, comul_mul_comul_one, mul_one]
  rw [← h1, ← middleCounit_assoc_rTensor_comul ((h ⊗ₜ[R] 1) * comul 1), h2,
    lTensor_comul_comul_one, ← mul_assoc, ← assoc_mul, ← h3, h0]

theorem targetCounitalMap_eq (h : A) : targetCounitalMap R A h =
    leftSlice (counit (R := R) ∘ₗ LinearMap.mulRight R h) (comul 1) := by
  simp only [targetCounitalMap, LinearMap.comp_apply, LinearMap.flip_apply, mk_apply,
    LinearMap.mulLeft_apply]
  generalize comul (R := R) (1 : A) = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul a b => simp [leftSlice_tmul]

theorem sourceCounitalMap_eq (h : A) : sourceCounitalMap R A h =
    rightSlice (counit (R := R) ∘ₗ LinearMap.mulLeft R h) (comul 1) := by
  simp only [sourceCounitalMap, LinearMap.comp_apply, mk_apply, LinearMap.mulRight_apply]
  generalize comul (R := R) (1 : A) = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul a b => simp [rightSlice_tmul]

theorem comul_leftSlice (p : A →ₗ[R] R) (t : A ⊗[R] A) : comul (R := R) (leftSlice p t) =
    TensorProduct.lid R _ (p.rTensor _ ((comul (R := R) (A := A)).lTensor A t)) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [leftSlice_tmul]

theorem comul_rightSlice (p : A →ₗ[R] R) (t : A ⊗[R] A) : comul (R := R) (rightSlice p t) =
    TensorProduct.rid R _ (p.lTensor _ ((comul (R := R) (A := A)).rTensor A t)) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [rightSlice_tmul]

theorem comul_leftSlice_comul_one (p : A →ₗ[R] R) :
    comul (R := R) (leftSlice p (comul 1)) = (leftSlice p (comul 1) ⊗ₜ[R] 1) * comul 1 := by
  have h : ∀ s t : A ⊗[R] A, TensorProduct.lid R _ (p.rTensor _
      (TensorProduct.assoc R A A A (s ⊗ₜ[R] 1) * (1 ⊗ₜ[R] t))) = (leftSlice p s ⊗ₜ[R] 1) * t := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
      | tmul c d => simp [leftSlice_tmul, TensorProduct.smul_tmul']
  rw [comul_leftSlice, lTensor_comul_comul_one, h]

theorem comul_leftSlice_comul_one' (p : A →ₗ[R] R) :
    comul (R := R) (leftSlice p (comul 1)) = comul 1 * (leftSlice p (comul 1) ⊗ₜ[R] 1) := by
  have h : ∀ s t : A ⊗[R] A, TensorProduct.lid R _ (p.rTensor _
      ((1 ⊗ₜ[R] t) * TensorProduct.assoc R A A A (s ⊗ₜ[R] 1))) = t * (leftSlice p s ⊗ₜ[R] 1) := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, mul_add, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, add_mul, hx, hy]
      | tmul c d => simp [leftSlice_tmul, TensorProduct.smul_tmul']
  rw [comul_leftSlice, lTensor_comul_comul_one', h]

theorem comul_rightSlice_comul_one (p : A →ₗ[R] R) :
    comul (R := R) (rightSlice p (comul 1)) = (1 ⊗ₜ[R] rightSlice p (comul 1)) * comul 1 := by
  have h : ∀ s t : A ⊗[R] A, TensorProduct.rid R _ (p.lTensor _
      ((TensorProduct.assoc R A A A).symm (1 ⊗ₜ[R] t) * (s ⊗ₜ[R] 1))) =
        (1 ⊗ₜ[R] rightSlice p t) * s := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, mul_add, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, add_mul, hx, hy]
      | tmul c d => simp [rightSlice_tmul, TensorProduct.smul_tmul']
  rw [comul_rightSlice, rTensor_comul_comul_one', h]

theorem comul_rightSlice_comul_one' (p : A →ₗ[R] R) :
    comul (R := R) (rightSlice p (comul 1)) = comul 1 * (1 ⊗ₜ[R] rightSlice p (comul 1)) := by
  have h : ∀ s t : A ⊗[R] A, TensorProduct.rid R _ (p.lTensor _
      ((s ⊗ₜ[R] 1) * (TensorProduct.assoc R A A A).symm (1 ⊗ₜ[R] t))) =
        s * (1 ⊗ₜ[R] rightSlice p t) := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
      | tmul c d => simp [rightSlice_tmul, TensorProduct.smul_tmul']
  rw [comul_rightSlice, rTensor_comul_comul_one, h]

section Bases

variable {x y z : A}

theorem comul_of_mem_target (hz : z ∈ LinearMap.range (targetCounitalMap R A)) :
    comul (R := R) z = (z ⊗ₜ[R] 1) * comul 1 := by
  obtain ⟨h, rfl⟩ := hz
  rw [targetCounitalMap_eq, comul_leftSlice_comul_one]

theorem comul_of_mem_target' (hz : z ∈ LinearMap.range (targetCounitalMap R A)) :
    comul (R := R) z = comul 1 * (z ⊗ₜ[R] 1) := by
  obtain ⟨h, rfl⟩ := hz
  rw [targetCounitalMap_eq, comul_leftSlice_comul_one']

theorem comul_of_mem_source (hy : y ∈ LinearMap.range (sourceCounitalMap R A)) :
    comul (R := R) y = (1 ⊗ₜ[R] y) * comul 1 := by
  obtain ⟨h, rfl⟩ := hy
  rw [sourceCounitalMap_eq, comul_rightSlice_comul_one]

theorem comul_of_mem_source' (hy : y ∈ LinearMap.range (sourceCounitalMap R A)) :
    comul (R := R) y = comul 1 * (1 ⊗ₜ[R] y) := by
  obtain ⟨h, rfl⟩ := hy
  rw [sourceCounitalMap_eq, comul_rightSlice_comul_one']

theorem targetCounitalMap_eq_self (hz : z ∈ LinearMap.range (targetCounitalMap R A)) :
    targetCounitalMap R A z = z := by
  simp only [targetCounitalMap, LinearMap.comp_apply, LinearMap.flip_apply, mk_apply,
    LinearMap.mulLeft_apply, ← comul_of_mem_target' hz, rTensor_counit_comul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul]

/-- The target base and the source base commute. -/
theorem mul_comm_of_mem (hz : z ∈ LinearMap.range (targetCounitalMap R A))
    (hy : y ∈ LinearMap.range (sourceCounitalMap R A)) : z * y = y * z := by
  have h2 : comul (R := R) (z * y) = (z ⊗ₜ[R] y) * comul 1 := by
    rw [comul_mul, comul_of_mem_target hz, mul_assoc, comul_one_mul_comul, comul_of_mem_source hy,
      ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h3 : comul (R := R) (y * z) = (z ⊗ₜ[R] y) * comul 1 := by
    rw [comul_mul, comul_of_mem_source hy, mul_assoc, comul_one_mul_comul, comul_of_mem_target hz,
      ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h := h2.trans h3.symm
  have h1 := congrArg (fun t => TensorProduct.lid R A ((counit (R := R) (A := A)).rTensor A t)) h
  simpa using h1

theorem sourceCounitalMap_mul (h : A) (hy : y ∈ LinearMap.range (sourceCounitalMap R A)) :
    sourceCounitalMap R A (h * y) = sourceCounitalMap R A h * y := by
  rw [← mul_antipode_rTensor_comul, ← mul_antipode_rTensor_comul, comul_mul,
    comul_of_mem_source' hy, ← mul_assoc, comul_mul_comul_one]
  generalize comul (R := R) h = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul a b => simp [mul_assoc]

end Bases

/-- `ε(x ε_t(h)) = ε(x h)`. -/
theorem counit_mul_targetCounitalMap (x h : A) :
    counit (R := R) (x * targetCounitalMap R A h) = counit (R := R) (x * h) := by
  have h0 := counit_mul_mul' (R := R) x 1 h
  rw [mul_one] at h0
  rw [h0, targetCounitalMap_eq]
  generalize comul (R := R) (1 : A) = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul a b => simp [leftSlice_tmul]

/-- `ε(ε_s(h) x) = ε(h x)`. -/
theorem counit_sourceCounitalMap_mul (h x : A) :
    counit (R := R) (sourceCounitalMap R A h * x) = counit (R := R) (h * x) := by
  have h0 := counit_mul_mul' (R := R) h 1 x
  rw [mul_one] at h0
  rw [h0, sourceCounitalMap_eq]
  generalize comul (R := R) (1 : A) = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul a b => simp [rightSlice_tmul, mul_comm]

theorem targetCounitalMap_mul_targetCounitalMap (g h : A) :
    targetCounitalMap R A (g * targetCounitalMap R A h) = targetCounitalMap R A (g * h) := by
  rw [targetCounitalMap_eq, targetCounitalMap_eq (g * h)]
  congr 1
  refine congrArg leftSlice (LinearMap.ext fun a => ?_)
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, ← mul_assoc,
    counit_mul_targetCounitalMap]

theorem sourceCounitalMap_sourceCounitalMap_mul (g h : A) :
    sourceCounitalMap R A (sourceCounitalMap R A g * h) = sourceCounitalMap R A (g * h) := by
  rw [sourceCounitalMap_eq, sourceCounitalMap_eq (g * h)]
  congr 1
  refine congrArg rightSlice (LinearMap.ext fun a => ?_)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc,
    counit_sourceCounitalMap_mul]

end ComplementaryLemmas.WeakHopf
