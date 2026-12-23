/-
Polynomial paths in a vector space, with their derivatives and integrals.
-/
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Polynomial paths in a vector space

The functions `t ↦ ∑ tⁿ mₙ` on a field of characteristic `0` with values in a vector space have
derivatives and integrals, which are functions of this kind again.

## Main definitions

* `CategoryTheory.PolynomialPath`: the polynomial paths.
* `CategoryTheory.PolynomialPath.map`, `CategoryTheory.PolynomialPath.map₂`: linear and bilinear
  maps applied to paths.
* `CategoryTheory.PolynomialPath.derivative`, `CategoryTheory.PolynomialPath.integral`
-/

noncomputable section

namespace CategoryTheory

section Values

variable (K : Type*) [Field K] (M : Type*) [AddCommGroup M] [Module K M]

/-- The function `t ↦ ∑ tⁿ mₙ`. -/
def polynomialValue : (ℕ →₀ M) →ₗ[K] K → M :=
  LinearMap.pi fun t => Finsupp.lsum K fun n => t ^ n • LinearMap.id

theorem polynomialValue_single (n : ℕ) (m : M) (t : K) :
    polynomialValue K M (.single n m) t = t ^ n • m := by
  simp [polynomialValue]

/-- The polynomial paths in a vector space `M`: functions on the field with values in `M`. -/
abbrev PolynomialPath : Submodule K (K → M) := LinearMap.range (polynomialValue K M)

theorem injective_polynomialValue [Infinite K] : Function.Injective (polynomialValue K M) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => Finsupp.ext fun n =>
    (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have h : (f.sum fun k m => Polynomial.monomial k (φ m)) = 0 := Polynomial.funext fun t => by
    have h := congrArg φ (congrFun hf t)
    simp only [polynomialValue, LinearMap.pi_apply, Finsupp.lsum_apply, Finsupp.sum, map_sum,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul, Pi.zero_apply, map_zero] at h
    simp only [Finsupp.sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      Polynomial.eval_zero]
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h' := congrArg (fun p => Polynomial.coeff p n) h
  by_cases hn : f n = 0
  · rw [hn, map_zero]
  · simpa [Finsupp.sum, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn] using h'

end Values

namespace PolynomialPath

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M] {N : Type*}
  [AddCommGroup N] [Module K N] {P : Type*} [AddCommGroup P] [Module K P]

/-- The path `t ↦ tⁿ m`. -/
def monomial (n : ℕ) : M →ₗ[K] PolynomialPath K M :=
  (polynomialValue K M).rangeRestrict ∘ₗ Finsupp.lsingle n

@[simp]
theorem monomial_apply (n : ℕ) (m : M) (t : K) :
    (monomial n m : PolynomialPath K M).1 t = t ^ n • m :=
  polynomialValue_single K M n m t

@[ext]
theorem ext {x y : PolynomialPath K M} (h : ∀ t, x.1 t = y.1 t) : x = y :=
  Subtype.ext (funext h)

theorem induction {p : PolynomialPath K M → Prop} (add : ∀ x y, p x → p y → p (x + y))
    (monomial : ∀ n m, p (monomial n m)) (x : PolynomialPath K M) : p x := by
  obtain ⟨_, f, rfl⟩ := x
  induction f using Finsupp.induction_linear with
  | zero => exact (congrArg p (Subtype.ext (by simp))).mp (monomial 0 0)
  | add f g hf hg => exact (congrArg p (Subtype.ext (by simp))).mp (add _ _ hf hg)
  | single n m => exact monomial n m

/-- The constant path. -/
abbrev const (m : M) : PolynomialPath K M := monomial 0 m

/-- A linear map applied to a path. -/
def map (L : M →ₗ[K] N) : PolynomialPath K M →ₗ[K] PolynomialPath K N :=
  (L.compLeft K).restrict (by
    rintro x hx
    refine induction (p := fun x => (L.compLeft K) x.1 ∈ PolynomialPath K N) (fun x y hx hy => ?_)
      (fun n m => ?_) ⟨x, hx⟩
    · simpa using add_mem hx hy
    · exact (congrArg (· ∈ PolynomialPath K N) (funext fun t => by simp)).mp (monomial n (L m)).2)

@[simp]
theorem map_apply (L : M →ₗ[K] N) (x : PolynomialPath K M) (t : K) :
    (map L x).1 t = L (x.1 t) := rfl

theorem map₂_mem (B : M →ₗ[K] N →ₗ[K] P) (x : PolynomialPath K M) (y : PolynomialPath K N) :
    (fun t => B (x.1 t) (y.1 t)) ∈ PolynomialPath K P := by
  induction x using induction with
  | add x x' hx hx' =>
    exact (congrArg (· ∈ PolynomialPath K P) (funext fun t => by simp)).mp (add_mem hx hx')
  | monomial n m =>
    induction y using induction with
    | add y y' hy hy' =>
      exact (congrArg (· ∈ PolynomialPath K P) (funext fun t => by simp)).mp (add_mem hy hy')
    | monomial k m' =>
      exact (congrArg (· ∈ PolynomialPath K P) (funext fun t => by
        simp [pow_add, smul_smul, mul_comm])).mp (monomial (n + k) (B m m')).2

/-- A bilinear map applied to two paths. -/
def map₂ (B : M →ₗ[K] N →ₗ[K] P) :
    PolynomialPath K M →ₗ[K] PolynomialPath K N →ₗ[K] PolynomialPath K P :=
  LinearMap.mk₂ K (fun x y => ⟨fun t => B (x.1 t) (y.1 t), map₂_mem B x y⟩)
    (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
    (fun _ _ _ => by ext; simp)

@[simp]
theorem map₂_apply (B : M →ₗ[K] N →ₗ[K] P) (x : PolynomialPath K M) (y : PolynomialPath K N)
    (t : K) : (map₂ B x y).1 t = B (x.1 t) (y.1 t) := rfl

section CharZero

variable [CharZero K]

/-- The coefficients of a path. -/
def coefficients : PolynomialPath K M ≃ₗ[K] ℕ →₀ M :=
  (LinearEquiv.ofInjective _ (injective_polynomialValue K M)).symm

theorem coefficients_monomial (n : ℕ) (m : M) :
    coefficients (monomial n m : PolynomialPath K M) = .single n m :=
  (LinearEquiv.symm_apply_eq _).2 rfl

/-- The operator on paths that sends `tⁿ m` to `c n • tᵏ m` for `k = e n`. -/
def operator (c : ℕ → K) (e : ℕ → ℕ) : PolynomialPath K M →ₗ[K] PolynomialPath K M :=
  (Finsupp.lsum K fun n => c n • monomial (e n)) ∘ₗ coefficients.toLinearMap

theorem operator_monomial (c : ℕ → K) (e : ℕ → ℕ) (n : ℕ) (m : M) :
    operator c e (monomial n m) = c n • monomial (e n) m := by
  simp [operator, coefficients_monomial]

/-- The derivative of a path. -/
def derivative : PolynomialPath K M →ₗ[K] PolynomialPath K M := operator (fun n => n) (· - 1)

/-- The integral of a path that starts at zero. -/
def integral : PolynomialPath K M →ₗ[K] PolynomialPath K M :=
  operator (fun n => (n + 1 : K)⁻¹) (· + 1)

theorem operator_map (c : ℕ → K) (e : ℕ → ℕ) (L : M →ₗ[K] N) (x : PolynomialPath K M) :
    operator c e (map L x) = map L (operator c e x) := by
  induction x using induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | monomial n m =>
    have h : map L (monomial n m) = monomial (K := K) n (L m) := by ext; simp
    rw [h, operator_monomial, operator_monomial]
    ext
    simp

theorem derivative_map (L : M →ₗ[K] N) (x : PolynomialPath K M) :
    derivative (map L x) = map L (derivative x) := operator_map _ _ L x

theorem integral_map (L : M →ₗ[K] N) (x : PolynomialPath K M) :
    integral (map L x) = map L (integral x) := operator_map _ _ L x

@[simp]
theorem derivative_const (m : M) : derivative (const m : PolynomialPath K M) = 0 := by
  rw [derivative, operator_monomial, Nat.cast_zero, zero_smul]

theorem derivative_integral (x : PolynomialPath K M) : derivative (integral x) = x := by
  induction x using induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | monomial n m =>
    have h : (n + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [integral, operator_monomial, map_smul, derivative, operator_monomial]
    simp [smul_smul, h]

theorem integral_apply_zero (x : PolynomialPath K M) : (integral x).1 0 = 0 := by
  induction x using induction with
  | add x y hx hy => simp [hx, hy]
  | monomial n m => simp [integral, operator_monomial]

theorem integral_derivative (x : PolynomialPath K M) :
    integral (derivative x) = x - const (x.1 0) := by
  induction x using induction with
  | add x y hx hy =>
    simp only [map_add, hx, hy, Submodule.coe_add, Pi.add_apply]
    abel
  | monomial n m =>
    rw [derivative, operator_monomial, map_smul, integral, operator_monomial]
    obtain _ | n := n
    · simp
    · have h : (n + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero n
      simp [smul_smul, h]

theorem derivative_map₂ (B : M →ₗ[K] N →ₗ[K] P) (x : PolynomialPath K M) (y : PolynomialPath K N) :
    derivative (map₂ B x y) = map₂ B (derivative x) y + map₂ B x (derivative y) := by
  induction x using induction with
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx']
    abel
  | monomial n m =>
    induction y using induction with
    | add y y' hy hy' =>
      simp only [map_add, hy, hy']
      abel
    | monomial k m' =>
      have h : map₂ B (monomial n m) (monomial k m') = monomial (K := K) (n + k) (B m m') := by
        ext; simp [pow_add, smul_smul, mul_comm]
      rw [h, derivative, operator_monomial, derivative, operator_monomial, derivative,
        operator_monomial]
      ext t
      obtain _ | n := n
      · simp
      · obtain _ | k := k
        · simp
        · simp [smul_smul, ← add_smul]
          ring_nf

end CharZero

end PolynomialPath

open PolynomialPath

/-- The forms `p + dt q` with polynomial paths `p` and `q` in a vector space. -/
abbrev PathForm (K M : Type*) [Field K] [AddCommGroup M] [Module K M] : Type _ :=
  PolynomialPath K M × PolynomialPath K M

namespace PathForm

variable {K M N P : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup P] [Module K P]

/-- The value at `t` of the path `p` in a form `p + dt q`. -/
def value (t : K) : PathForm K M →ₗ[K] M :=
  LinearMap.proj t ∘ₗ (PolynomialPath K M).subtype ∘ₗ LinearMap.fst K _ _

/-- The value at `t` of the path `q` in a form `p + dt q`. -/
def speed (t : K) : PathForm K M →ₗ[K] M :=
  LinearMap.proj t ∘ₗ (PolynomialPath K M).subtype ∘ₗ LinearMap.snd K _ _

theorem ext {x y : PathForm K M} (h : ∀ t, value t x = value t y)
    (h' : ∀ t, speed t x = speed t y) : x = y :=
  Prod.ext (PolynomialPath.ext h) (PolynomialPath.ext h')

/-- The product of forms for a bilinear map `B` and signs `s` and `s'`, which are those of moving
`dt` to the front past an element of `M` or of `N`. -/
def mul (B : M →ₗ[K] N →ₗ[K] P) (s : M →ₗ[K] M) (s' : N →ₗ[K] N) :
    PathForm K M →ₗ[K] PathForm K N →ₗ[K] PathForm K P :=
  LinearMap.mk₂ K (fun x y => (map₂ B x.1 y.1, map₂ B (map s x.1) y.2 + map₂ B x.2 (map s' y.1)))
    (fun _ _ _ => ext (by simp [value]) (by simp [speed, add_add_add_comm]))
    (fun _ _ _ => ext (by simp [value]) (by simp [speed]))
    (fun _ _ _ => ext (by simp [value]) (by simp [speed, add_add_add_comm]))
    (fun _ _ _ => ext (by simp [value]) (by simp [speed]))

variable (B : M →ₗ[K] N →ₗ[K] P) (s : M →ₗ[K] M) (s' : N →ₗ[K] N) (x : PathForm K M)
  (y : PathForm K N) (t : K)

@[simp]
theorem value_mul : value t (mul B s s' x y) = B (value t x) (value t y) := rfl

@[simp]
theorem speed_mul : speed t (mul B s s' x y) =
    B (s (value t x)) (speed t y) + B (speed t x) (s' (value t y)) := rfl

/-- The constant path. -/
def const (m : M) : PathForm K M := (PolynomialPath.const m, 0)

@[simp]
theorem value_const (m : M) : value t (const m) = m := by simp [value, const]

@[simp]
theorem speed_const (m : M) : speed t (const m) = 0 := rfl

end PathForm

section Degrees

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The forms `p + dt q` of degree `n`, where `dt` has degree `-1`. -/
def PathForm.degree (ℳ : ℤ → Submodule K M) (n : ℤ) : Submodule K (PathForm K M) :=
  ⨅ t, (ℳ n).comap (value t) ⊓ (ℳ (n + 1)).comap (speed t)

theorem PathForm.mem_degree {ℳ : ℤ → Submodule K M} {n : ℤ} {x : PathForm K M} :
    x ∈ degree ℳ n ↔ ∀ t, value t x ∈ ℳ n ∧ speed t x ∈ ℳ (n + 1) := by
  simp [degree]

theorem PathForm.isInternal_degree (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ] :
    DirectSum.IsInternal (degree ℳ) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (eq_top_iff.2 fun x _ => ?_)
  · have hℳ := (DirectSum.Decomposition.isInternal ℳ).submodule_iSupIndep
    refine iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun x hx hx' => ext (fun t => ?_)
      fun t => ?_
    · refine (Submodule.disjoint_def.1 (iSupIndep_def.1 hℳ n) _ (mem_degree.1 hx t).1 ?_).trans
        (map_zero _).symm
      exact (iSup₂_le fun m hm x hx => Submodule.mem_iSup_of_mem m
        (Submodule.mem_iSup_of_mem hm (mem_degree.1 hx t).1) :
          ⨆ m ≠ n, degree ℳ m ≤ (⨆ m ≠ n, ℳ m).comap (value t)) hx'
    · refine (Submodule.disjoint_def.1 (iSupIndep_def.1 hℳ (n + 1)) _ (mem_degree.1 hx t).2
        ?_).trans (map_zero _).symm
      exact (iSup₂_le fun m hm x hx => Submodule.mem_iSup_of_mem (m + 1)
        (Submodule.mem_iSup_of_mem (by simpa using hm) (mem_degree.1 hx t).2) :
          ⨆ m ≠ n, degree ℳ m ≤ (⨆ m ≠ n + 1, ℳ m).comap (speed t)) hx'
  · have h₁ (p : PolynomialPath K M) : ((p, 0) : PathForm K M) ∈ ⨆ n, degree ℳ n := by
      induction p using PolynomialPath.induction with
      | add p q hp hq => simpa using add_mem hp hq
      | monomial k m =>
        induction m using DirectSum.Decomposition.inductionOn (ℳ := ℳ) with
        | zero => exact (map_zero (monomial (M := M) (K := K) k)).symm ▸ zero_mem _
        | add m m' hm hm' => simpa using add_mem hm hm'
        | @homogeneous n m =>
          exact Submodule.mem_iSup_of_mem n (mem_degree.2 fun t =>
            ⟨by simpa [value] using (ℳ n).smul_mem _ m.2, zero_mem _⟩)
    have h₂ (q : PolynomialPath K M) : ((0, q) : PathForm K M) ∈ ⨆ n, degree ℳ n := by
      induction q using PolynomialPath.induction with
      | add p q hp hq => simpa using add_mem hp hq
      | monomial k m =>
        induction m using DirectSum.Decomposition.inductionOn (ℳ := ℳ) with
        | zero => exact (map_zero (monomial (M := M) (K := K) k)).symm ▸ zero_mem _
        | add m m' hm hm' => simpa using add_mem hm hm'
        | @homogeneous n m =>
          exact Submodule.mem_iSup_of_mem (n - 1) (mem_degree.2 fun t =>
            ⟨zero_mem _, by simpa [speed] using (ℳ n).smul_mem _ m.2⟩)
    simpa using add_mem (h₁ x.1) (h₂ x.2)

variable [CharZero K]

/-- The slope at `t` of the path `p` in a form `p + dt q`. -/
def PathForm.slope (t : K) : PathForm K M →ₗ[K] M :=
  LinearMap.proj t ∘ₗ (PolynomialPath K M).subtype ∘ₗ derivative ∘ₗ LinearMap.fst K _ _

/-- The differential of forms with values in a vector space with a differential `D`. -/
def PathForm.differential (D : M →ₗ[K] M) : PathForm K M →ₗ[K] PathForm K M :=
  (map D ∘ₗ LinearMap.fst K _ _).prod
    (derivative ∘ₗ LinearMap.fst K _ _ - map D ∘ₗ LinearMap.snd K _ _)

@[simp]
theorem PathForm.slope_const (t : K) (m : M) : slope t (const m) = 0 :=
  congrArg (fun p : PolynomialPath K M => p.1 t) (derivative_const m)

variable (D : M →ₗ[K] M) (x : PathForm K M) (t : K)

@[simp]
theorem PathForm.value_differential : value t (differential D x) = D (value t x) := rfl

@[simp]
theorem PathForm.speed_differential :
    speed t (differential D x) = slope t x - D (speed t x) := rfl

@[simp]
theorem PathForm.slope_differential : slope t (differential D x) = D (slope t x) :=
  congrArg (fun p : PolynomialPath K M => p.1 t) (derivative_map D x.1)

theorem PathForm.differential_differential (h : ∀ m, D (D m) = 0) :
    differential D (differential D x) = 0 :=
  ext (fun t => by simp [h]) fun t => by simp [h]

theorem PathForm.slope_mem {S : Submodule K M} (h : ∀ t, value t x ∈ S) : slope t x ∈ S := by
  have h₁ : map S.mkQ x.1 = 0 :=
    PolynomialPath.ext fun t => (Submodule.Quotient.mk_eq_zero S).2 (h t)
  have h₂ := derivative_map S.mkQ x.1
  rw [h₁, map_zero] at h₂
  exact (Submodule.Quotient.mk_eq_zero S).1 (congrArg (fun p => p.1 t) h₂.symm)

theorem PathForm.slope_mul {N P : Type*} [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    (B : M →ₗ[K] N →ₗ[K] P) (s : M →ₗ[K] M) (s' : N →ₗ[K] N) (y : PathForm K N) :
    slope t (mul B s s' x y) = B (slope t x) (value t y) + B (value t x) (slope t y) :=
  congrArg (fun p : PolynomialPath K P => p.1 t) (derivative_map₂ B x.1 y.1)

end Degrees

end CategoryTheory
