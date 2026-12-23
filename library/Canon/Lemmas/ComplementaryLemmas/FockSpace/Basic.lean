import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Lagrange

/-!
# The bosonic Fock space

The bosonic Fock space of a complex inner product space `K` is the Hilbert space with a total family
of vectors `v ^ n`, for `v : K` and `n : ℕ`, where the inner product of `u ^ m` and `v ^ n` is
`n! ⟪u, v⟫ ^ n` for `m = n` and `0` otherwise: `v ^ n` is the (not normalised) state of `n` bosons
that are all in the state `v`. Creation and annihilation operators are densely defined. They are
written as linear operators on the whole space, which are the right ones on the domain.

## Main definitions

* `ComplementaryLemmas.FockSpace.Fock`, `ComplementaryLemmas.FockSpace.power`: the space and the vectors `v ^ n`.
* `ComplementaryLemmas.FockSpace.vacuum`: the state without bosons.
* `ComplementaryLemmas.FockSpace.domain`: the domain of the creation and annihilation operators.
* `ComplementaryLemmas.FockSpace.create`, `ComplementaryLemmas.FockSpace.annihilate`: these operators.

## Main results

* `ComplementaryLemmas.FockSpace.inner_create`: they are adjoint to each other.
* `ComplementaryLemmas.FockSpace.annihilate_create`, `ComplementaryLemmas.FockSpace.annihilate_comm`,
  `ComplementaryLemmas.FockSpace.create_comm`: the canonical commutation relations.
-/

open scoped InnerProductSpace ComplexOrder ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.FockSpace

variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]

section Kernel

private theorem posSemidef_inner : (Matrix.of fun x y : K => ⟪x, y⟫_ℂ).PosSemidef := by
  refine ⟨Matrix.ext fun x y => inner_conj_symm _ _, fun f => ?_⟩
  have h : (f.sum fun x a => f.sum fun y b => star a * ⟪x, y⟫_ℂ * b) =
      ⟪f.sum fun x a => a • x, f.sum fun x a => a • x⟫_ℂ := by
    simp only [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def]
    ring
  refine (?_ : (0 : ℂ) ≤ _).trans_eq h.symm
  rw [inner_self_eq_norm_sq_to_K]
  positivity

private theorem posSemidef_inner_pow (n : ℕ) :
    (Matrix.of fun x y : K => ⟪x, y⟫_ℂ ^ n).PosSemidef := by
  induction n with
  | zero =>
    refine ⟨Matrix.ext fun x y => by simp, fun f => ?_⟩
    have h : (f.sum fun x a => f.sum fun y b =>
        star a * (Matrix.of fun x y : K => ⟪x, y⟫_ℂ ^ 0) x y * b) =
          star (f.sum fun _ a => a) * f.sum fun _ a => a := by
      simp only [Finsupp.sum, Matrix.of_apply, pow_zero, mul_one, star_sum, Finset.sum_mul_sum]
    exact h ▸ star_mul_self_nonneg _
  | succ n ih => exact ih.hadamard (posSemidef_inner K)

/-- The inner products of the powers of the vectors of `K`. -/
private def gram : Matrix (ℕ × K) (ℕ × K) ℂ :=
  .of fun x y => if x.1 = y.1 then x.1.factorial * ⟪x.2, y.2⟫_ℂ ^ x.1 else 0

private theorem posSemidef_gram : (gram K).PosSemidef := by
  refine ⟨Matrix.ext fun x y => ?_, fun f => ?_⟩
  · by_cases h : x.1 = y.1
    · simp [gram, h, inner_conj_symm]
    · simp [gram, h, Ne.symm h]
  · have h : (f.sum fun x a => f.sum fun y b => star a * gram K x y * b) =
        f.curry.sum fun n g => (n.factorial : ℂ) * g.sum fun u a => g.sum fun v b =>
          star a * ⟪u, v⟫_ℂ ^ n * b := by
      rw [← Finsupp.sum_curry_index f fun n u a => f.sum fun y b => star a * gram K (n, u) y * b]
      refine Finsupp.sum_congr fun n hn => ?_
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun u _ => ?_
      rw [← Finsupp.sum_curry_index f fun m v b => star (f.curry n u) * gram K (n, u) (m, v) * b,
        Finsupp.mul_sum, Finsupp.sum, Finset.sum_eq_single n]
      · refine Finsupp.sum_congr fun v _ => ?_
        simp only [gram, Matrix.of_apply, if_true]
        ring
      · intro m _ hm
        simp [gram, hm.symm]
      · exact fun h => (h hn).elim
    rw [h]
    exact Finsupp.sum_nonneg fun n _ => mul_nonneg (by positivity)
      ((posSemidef_inner_pow K n).2 (f.curry n))

/-- The inner products of the powers, as operators of the complex line. -/
private def kernel : Matrix (ℕ × K) (ℕ × K) (ℂ →L[ℂ] ℂ) := .of fun x y => gram K x y • 1

private theorem posSemidef_kernel : (kernel K).PosSemidef := by
  refine ((RKHS.posSemidef_tfae (K := kernel K)).out 0 2).2 ?_
  refine ⟨?_, fun f => ?_⟩
  · ext x y
    simpa [kernel] using congrFun₂ (posSemidef_gram K).1 x y
  · have := (Complex.le_def.1 ((posSemidef_gram K).2 f)).1
    refine this.trans_eq (congrArg Complex.re ?_)
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have h : conj (gram K y x) = gram K x y := congrFun₂ (posSemidef_gram K).1 x y
    simp only [kernel, Matrix.of_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
      RCLike.inner_apply, map_mul, h, Complex.star_def]
    ring

local instance : Fact (kernel K).PosSemidef := ⟨posSemidef_kernel K⟩

/-- The bosonic Fock space of the complex inner product space `K`. -/
def Fock : Type _ := RKHS.OfKernel (kernel K)

instance : NormedAddCommGroup (Fock K) :=
  inferInstanceAs (NormedAddCommGroup (RKHS.OfKernel (kernel K)))

instance : InnerProductSpace ℂ (Fock K) :=
  inferInstanceAs (InnerProductSpace ℂ (RKHS.OfKernel (kernel K)))

instance : CompleteSpace (Fock K) := inferInstanceAs (CompleteSpace (RKHS.OfKernel (kernel K)))

variable {K}

/-- The state `v ^ n` of `n` bosons that are all in the state `v`. -/
def power (n : ℕ) (v : K) : Fock K := RKHS.kerFun (RKHS.OfKernel (kernel K)) (n, v) 1

/-- The inner products of the powers. -/
theorem inner_power (m n : ℕ) (u v : K) :
    ⟪power m u, power n v⟫_ℂ = if m = n then m.factorial * ⟪u, v⟫_ℂ ^ m else 0 := by
  refine (RKHS.kernel_inner (RKHS.OfKernel (kernel K)) (n, v) (m, u) 1 1).symm.trans ?_
  rw [RKHS.OfKernel.kernel_ofKernel]
  by_cases h : m = n
  · simp [kernel, gram, h]
  · simp [kernel, gram, h, Ne.symm h]

variable (K) in
/-- The domain of the creation and annihilation operators: the finite sums of powers. -/
def domain : Submodule ℂ (Fock K) := Submodule.span ℂ (Set.range fun x : ℕ × K => power x.1 x.2)

/-- The domain is dense. -/
theorem dense_domain : Dense (domain K : Set (Fock K)) := by
  refine (Submodule.dense_iff_topologicalClosure_eq_top.2
    (RKHS.kerFun_dense (RKHS.OfKernel (kernel K)))).mono (Submodule.span_le.2 ?_)
  rintro _ ⟨x, c, rfl⟩
  rw [← mul_one c, ← smul_eq_mul, map_smul]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x, rfl⟩)

end Kernel

variable {K}

/-- The powers are in the domain. -/
theorem power_mem_domain (n : ℕ) (v : K) : power n v ∈ domain K :=
  Submodule.subset_span ⟨(n, v), rfl⟩

/-- Linear maps that agree on the powers agree on the domain. -/
theorem eqOn_domain {E : Type*} [AddCommGroup E] [Module ℂ E] {S T : Fock K →ₗ[ℂ] E}
    (h : ∀ n (v : K), S (power n v) = T (power n v)) {φ : Fock K} (hφ : φ ∈ domain K) :
    S φ = T φ :=
  LinearMap.eqOn_span (s := Set.range fun x : ℕ × K => (power x.1 x.2 : Fock K))
    (by rintro _ ⟨x, rfl⟩; exact h x.1 x.2) hφ

/-- Vectors that have the same inner products with all powers are equal. -/
theorem ext_power {φ ψ : Fock K} (h : ∀ n (v : K), ⟪power n v, φ⟫_ℂ = ⟪power n v, ψ⟫_ℂ) :
    φ = ψ := by
  refine dense_domain.eq_of_inner_right ℂ fun x hx => ?_
  rw [← inner_conj_symm, ← inner_conj_symm x]
  refine congrArg conj (eqOn_domain (S := innerₛₗ ℂ φ) (T := innerₛₗ ℂ ψ) (fun n v => ?_) hx)
  rw [innerₛₗ_apply_apply, innerₛₗ_apply_apply, ← inner_conj_symm, h, inner_conj_symm]

section Operator

variable (K) in
private theorem exists_coords : ∃ P : Fock K →ₗ[ℂ] ℕ × K →₀ ℂ, ∀ φ ∈ domain K,
    Finsupp.linearCombination ℂ (fun x : ℕ × K => power x.1 x.2) (P φ) = φ := by
  let e := Finsupp.linearCombination ℂ (fun x : ℕ × K => (power x.1 x.2 : Fock K))
  obtain ⟨s, hs⟩ := e.rangeRestrict.exists_rightInverse_of_surjective e.range_rangeRestrict
  obtain ⟨P, hP⟩ := s.exists_extend
  refine ⟨P, fun φ hφ => ?_⟩
  have h : φ ∈ LinearMap.range e := by
    rw [Finsupp.range_linearCombination]
    exact hφ
  have := congrArg Subtype.val (LinearMap.congr_fun hs ⟨φ, h⟩)
  rwa [← hP] at this

/-- The linear operator that sends the powers to given vectors, if there is one. -/
private def operator (A : ℕ × K → Fock K) : Fock K →ₗ[ℂ] Fock K :=
  Finsupp.linearCombination ℂ A ∘ₗ (exists_coords K).choose

private theorem operator_add (A B : ℕ × K → Fock K) :
    operator (A + B) = operator A + operator B :=
  LinearMap.ext fun f => by
    simp [operator, Finsupp.linearCombination_apply, Finsupp.sum_add]

private theorem operator_smul (c : ℂ) (A : ℕ × K → Fock K) :
    operator (c • A) = c • operator A :=
  LinearMap.ext fun f => by
    simp [operator, Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm c]

private theorem operator_mem_domain {A : ℕ × K → Fock K} (h : ∀ x, A x ∈ domain K) (φ : Fock K) :
    operator A φ ∈ domain K := by
  simp only [operator, LinearMap.comp_apply, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (h x)

/-- There is a linear operator with given values on the powers if there is one that is adjoint to
it. -/
private theorem operator_power (A B : ℕ × K → Fock K)
    (h : ∀ x y : ℕ × K, ⟪A x, power y.1 y.2⟫_ℂ = ⟪power x.1 x.2, B y⟫_ℂ) (x : ℕ × K) :
    operator A (power x.1 x.2) = A x := by
  let f := (exists_coords K).choose (power x.1 x.2) - Finsupp.single x 1
  have hf : Finsupp.linearCombination ℂ (fun x : ℕ × K => (power x.1 x.2 : Fock K)) f = 0 := by
    rw [map_sub, (exists_coords K).choose_spec _ (power_mem_domain _ _),
      Finsupp.linearCombination_single, one_smul, sub_self]
  have hA : Finsupp.linearCombination ℂ A f = 0 := by
    refine ext_power fun n v => ?_
    rw [inner_zero_right, ← inner_conj_symm, map_eq_zero]
    have : ⟪Finsupp.linearCombination ℂ A f, power n v⟫_ℂ = ⟪Finsupp.linearCombination ℂ
        (fun x : ℕ × K => (power x.1 x.2 : Fock K)) f, B (n, v)⟫_ℂ := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left]
      exact Finset.sum_congr rfl fun y _ => by rw [h y (n, v)]
    rw [this, hf, inner_zero_left]
  rw [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at hA
  exact hA

end Operator

section Weight

open Polynomial

private theorem exists_weight (N : ℕ) : ∃ w : ℕ → ℂ, ∀ p : ℂ[X], p.natDegree ≤ N →
    ∑ j ∈ Finset.range (N + 1), w j * p.eval (j : ℂ) = p.derivative.eval 0 := by
  refine ⟨fun j => (Lagrange.basis (Finset.range (N + 1)) (fun i : ℕ => (i : ℂ)) j).coeff 1,
    fun p hp => ?_⟩
  have h := Lagrange.eq_interpolate (s := Finset.range (N + 1)) (v := fun i : ℕ => (i : ℂ))
    (f := p) Nat.cast_injective.injOn (by
      rw [Finset.card_range]
      exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast N.lt_succ_self))
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  conv_rhs => rw [h]
  simp [Lagrange.interpolate_apply, mul_comm]

/-- The coefficients of the derivative at `0` of a polynomial of degree at most `N` in its values at
`0, …, N`. -/
private def weight (N : ℕ) : ℕ → ℂ := (exists_weight N).choose

private theorem sum_weight {N : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ N) :
    ∑ j ∈ Finset.range (N + 1), weight N j * p.eval (j : ℂ) = p.derivative.eval 0 :=
  (exists_weight N).choose_spec p hp

/-- The state `u ^ n` with one more boson, in the state `v`: a combination of powers of the vectors
`u + j v`. -/
private def mulPower (v : K) (x : ℕ × K) : Fock K :=
  ((x.1 + 1 : ℕ) : ℂ)⁻¹ • ∑ j ∈ Finset.range (x.1 + 1 + 1),
    weight (x.1 + 1) j • power (x.1 + 1) (x.2 + (j : ℂ) • v)

private theorem inner_mulPower (v : K) (m n : ℕ) (u w : K) :
    ⟪power m w, mulPower v (n, u)⟫_ℂ =
      if m = n + 1 then m.factorial * (⟪w, v⟫_ℂ * ⟪w, u⟫_ℂ ^ n) else 0 := by
  simp only [mulPower, inner_smul_right, inner_sum, inner_power]
  split_ifs with h
  · subst h
    have h' := sum_weight (N := n + 1) (p := (C ⟪w, u⟫_ℂ + C ⟪w, v⟫_ℂ * X) ^ (n + 1))
      (by compute_degree!)
    simp only [derivative_pow_succ, eval_pow, eval_add, eval_mul, eval_C, eval_X, derivative_add,
      derivative_C, derivative_mul, derivative_X, mul_zero, mul_one, zero_mul, add_zero,
      zero_add] at h'
    simp only [mul_left_comm (weight _ _), ← Finset.mul_sum, inner_add_right, inner_smul_right,
      mul_comm _ ⟪w, v⟫_ℂ, h', Nat.cast_add, Nat.cast_one]
    have : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
    field_simp
  · simp

end Weight

/-- The creation operator of a boson in the state `v`. Outside the domain its values have no
meaning. -/
def create : K →ₗ[ℂ] Fock K →ₗ[ℂ] Fock K where
  toFun v := operator (mulPower v)
  map_add' v w := by
    rw [← operator_add]
    refine congrArg _ (funext fun x => ext_power fun n u => ?_)
    rw [Pi.add_apply, inner_add_right, inner_mulPower, inner_mulPower, inner_mulPower,
      inner_add_right]
    split_ifs <;> ring
  map_smul' c v := by
    rw [RingHom.id_apply, ← operator_smul]
    refine congrArg _ (funext fun x => ext_power fun n u => ?_)
    rw [Pi.smul_apply, inner_smul_right, inner_mulPower, inner_mulPower, inner_smul_right]
    split_ifs <;> ring

/-- The annihilation operator of a boson in the state `v`. Outside the domain its values have no
meaning. -/
def annihilate : K →ₗ⋆[ℂ] Fock K →ₗ[ℂ] Fock K where
  toFun v := operator fun x => ((x.1 : ℂ) * ⟪v, x.2⟫_ℂ) • power (x.1 - 1) x.2
  map_add' v w := by
    rw [← operator_add]
    refine congrArg _ (funext fun x => ?_)
    rw [Pi.add_apply, ← add_smul, inner_add_left, mul_add]
  map_smul' c v := by
    rw [← operator_smul]
    refine congrArg _ (funext fun x => ?_)
    rw [Pi.smul_apply, smul_smul, inner_smul_left, mul_left_comm]

private theorem inner_annihilate_power (v : K) (x y : ℕ × K) :
    ⟪((x.1 : ℂ) * ⟪v, x.2⟫_ℂ) • power (x.1 - 1) x.2, power y.1 y.2⟫_ℂ =
      ⟪power x.1 x.2, mulPower v y⟫_ℂ := by
  obtain ⟨n, u⟩ := x
  obtain ⟨m, w⟩ := y
  rw [inner_mulPower, inner_smul_left, inner_power, map_mul, inner_conj_symm]
  rcases n with _ | n
  · simp
  · by_cases h : n = m
    · simp [h, Nat.factorial_succ]
      ring
    · simp [h]

/-- Each of the bosons of a power can be annihilated. -/
theorem annihilate_power (v : K) (n : ℕ) (u : K) :
    annihilate v (power n u) = ((n : ℂ) * ⟪v, u⟫_ℂ) • power (n - 1) u :=
  operator_power _ (mulPower v) (inner_annihilate_power v) (n, u)

private theorem create_power (v : K) (n : ℕ) (u : K) : create v (power n u) = mulPower v (n, u) :=
  operator_power (mulPower v) _ (fun x y => by
    rw [← inner_conj_symm, ← inner_annihilate_power, inner_conj_symm]) (n, u)

/-- The coefficients of a creation operator. -/
theorem inner_power_create_power (v : K) (m n : ℕ) (u w : K) :
    ⟪power m w, create v (power n u)⟫_ℂ =
      if m = n + 1 then m.factorial * (⟪w, v⟫_ℂ * ⟪w, u⟫_ℂ ^ n) else 0 := by
  rw [create_power, inner_mulPower]

/-- A creation operator preserves the domain. -/
theorem create_mem_domain (v : K) (φ : Fock K) : create v φ ∈ domain K :=
  operator_mem_domain (fun _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (power_mem_domain _ _)) φ

/-- An annihilation operator preserves the domain. -/
theorem annihilate_mem_domain (v : K) (φ : Fock K) : annihilate v φ ∈ domain K :=
  operator_mem_domain (fun _ => Submodule.smul_mem _ _ (power_mem_domain _ _)) φ

/-- The creation and the annihilation of a boson are adjoint to each other on the domain. -/
theorem inner_create (v : K) {φ ψ : Fock K} (hφ : φ ∈ domain K) (hψ : ψ ∈ domain K) :
    ⟪create v φ, ψ⟫_ℂ = ⟪φ, annihilate v ψ⟫_ℂ := by
  refine eqOn_domain (S := (innerₛₗ ℂ (create v φ))) (T := innerₛₗ ℂ φ ∘ₗ annihilate v)
    (fun n u => ?_) hψ
  have h : ⟪power n u, create v φ⟫_ℂ = ⟪annihilate v (power n u), φ⟫_ℂ := by
    refine eqOn_domain (S := innerₛₗ ℂ (power n u) ∘ₗ create v)
      (T := innerₛₗ ℂ (annihilate v (power n u))) (fun m w => ?_) hφ
    simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, create_power, annihilate_power]
    exact (inner_annihilate_power v (n, u) (m, w)).symm
  simp only [LinearMap.comp_apply, innerₛₗ_apply_apply]
  rw [← inner_conj_symm, h, inner_conj_symm]

open Polynomial in
/-- **The canonical commutation relations.** -/
theorem annihilate_create (v w : K) {φ : Fock K} (hφ : φ ∈ domain K) :
    annihilate v (create w φ) = create w (annihilate v φ) + ⟪v, w⟫_ℂ • φ := by
  refine eqOn_domain (S := annihilate v ∘ₗ create w)
    (T := create w ∘ₗ annihilate v + ⟪v, w⟫_ℂ • .id) (fun n u => ext_power fun m x => ?_) hφ
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    annihilate_power, map_smul, create_power, inner_add_right, inner_smul_right, inner_mulPower,
    inner_power]
  rw [mulPower]
  simp only [map_smul, map_sum, annihilate_power, inner_smul_right, inner_sum, inner_power,
    Nat.add_sub_cancel]
  by_cases h : m = n
  · subst h
    have h' := sum_weight (N := m + 1)
      (p := (C ⟪v, u⟫_ℂ + C ⟪v, w⟫_ℂ * X) * (C ⟪x, u⟫_ℂ + C ⟪x, w⟫_ℂ * X) ^ m) (by
        refine natDegree_mul_le.trans ?_
        rw [add_comm]
        exact add_le_add (by compute_degree!) (by compute_degree!))
    simp only [derivative_mul, derivative_pow, derivative_add, derivative_C, derivative_X, eval_mul,
      eval_add, eval_pow, eval_C, eval_X, zero_mul, mul_zero, mul_one, zero_add, add_zero] at h'
    have hm : (m : ℂ) + 1 ≠ 0 := m.cast_add_one_ne_zero
    have e (j : ℕ) : weight (m + 1) j * (((m + 1 : ℕ) : ℂ) * ⟪v, u + (j : ℂ) • w⟫_ℂ *
        (m.factorial * ⟪x, u + (j : ℂ) • w⟫_ℂ ^ m)) = (m + 1) * m.factorial *
          (weight (m + 1) j * ((⟪v, u⟫_ℂ + ⟪v, w⟫_ℂ * j) * (⟪x, u⟫_ℂ + ⟪x, w⟫_ℂ * j) ^ m)) := by
      simp only [inner_add_right, inner_smul_right, Nat.cast_add, Nat.cast_one]
      ring
    simp only [if_true, e, ← Finset.mul_sum, h']
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, if_true, Nat.cast_add, Nat.cast_one] at hm ⊢
      field_simp
      ring
  · have h' : (n : ℂ) * ⟪v, u⟫_ℂ * (if m = n - 1 + 1 then
        m.factorial * (⟪x, w⟫_ℂ * ⟪x, u⟫_ℂ ^ (n - 1)) else 0) = 0 := by
      rcases n with _ | n
      · simp
      · simp [h]
    simp [h, h']

/-- Annihilation operators commute on the domain. -/
theorem annihilate_comm (v w : K) {φ : Fock K} (hφ : φ ∈ domain K) :
    annihilate v (annihilate w φ) = annihilate w (annihilate v φ) := by
  refine eqOn_domain (S := annihilate v ∘ₗ annihilate w) (T := annihilate w ∘ₗ annihilate v)
    (fun n u => ?_) hφ
  simp only [LinearMap.comp_apply, annihilate_power, map_smul, smul_smul]
  congr 1
  ring

/-- Creation operators commute on the domain. -/
theorem create_comm (v w : K) {φ : Fock K} (hφ : φ ∈ domain K) :
    create v (create w φ) = create w (create v φ) := by
  refine dense_domain.eq_of_inner_left ℂ fun ψ hψ => ?_
  rw [inner_create _ (create_mem_domain _ _) hψ, inner_create _ hφ (annihilate_mem_domain _ _),
    annihilate_comm _ _ hψ, ← inner_create _ hφ (annihilate_mem_domain _ _),
    ← inner_create _ (create_mem_domain _ _) hψ]

/-- The power `v ^ (n + 1)` is `v ^ n` with one more boson in the state `v`. -/
theorem create_power_self (n : ℕ) (v : K) : create v (power n v) = power (n + 1) v := by
  refine ext_power fun m w => ?_
  rw [inner_power_create_power, inner_power, ← pow_succ']
  split_ifs with h
  · rw [h]
  · rfl

variable (K) in
/-- The vacuum, the state without bosons. -/
def vacuum : Fock K := power 0 0

/-- The power `v ^ 0` is the vacuum. -/
theorem power_zero (v : K) : power 0 v = vacuum K :=
  ext_power fun n w => by
    rw [vacuum, inner_power, inner_power]
    split_ifs with h
    · rw [h, pow_zero, pow_zero]
    · rfl

/-- The vacuum is in the domain. -/
theorem vacuum_mem_domain : vacuum K ∈ domain K := power_mem_domain 0 0

/-- The norms of the powers. -/
theorem norm_power_sq (n : ℕ) (v : K) : ‖power n v‖ ^ 2 = n.factorial * (‖v‖ ^ 2) ^ n := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (power n v)
  rw [inner_power, if_pos rfl, inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h.symm

/-- The vacuum is a unit vector. -/
theorem norm_vacuum : ‖vacuum K‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
    rw [vacuum, norm_power_sq, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]

/-- There is nothing to annihilate in the vacuum. -/
theorem annihilate_vacuum (v : K) : annihilate v (vacuum K) = 0 := by
  rw [vacuum, annihilate_power, Nat.cast_zero, zero_mul, zero_smul]

/-- The power `v ^ n` depends continuously on `v`. -/
theorem continuous_power (n : ℕ) : Continuous fun v : K => (power n v : Fock K) := by
  refine continuous_iff_continuousAt.2 fun v => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h (w : K) : ‖power n w - power n v‖ = √(n.factorial * (‖w‖ ^ 2) ^ n -
      2 * RCLike.re (n.factorial * ⟪w, v⟫_ℂ ^ n) + n.factorial * (‖v‖ ^ 2) ^ n) := by
    rw [← norm_power_sq, ← norm_power_sq, ← Real.sqrt_sq (norm_nonneg (power n w - power n v)),
      norm_sub_sq (𝕜 := ℂ), inner_power, if_pos rfl]
  have hc : Continuous fun w : K => √(n.factorial * (‖w‖ ^ 2) ^ n -
      2 * RCLike.re (n.factorial * ⟪w, v⟫_ℂ ^ n) + n.factorial * (‖v‖ ^ 2) ^ n) := by fun_prop
  simp only [h]
  convert hc.tendsto v
  rw [← h, sub_self, norm_zero]

/-- The coefficients of a creation operator depend continuously on the state of the boson. -/
theorem continuous_inner_create {φ ψ : Fock K} (hφ : φ ∈ domain K) (hψ : ψ ∈ domain K) :
    Continuous fun v => ⟪φ, create v ψ⟫_ℂ := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨⟨m, w⟩, rfl⟩ := hφ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨⟨n, u⟩, rfl⟩ := hψ
      simp only [inner_power_create_power]
      split_ifs <;> fun_prop
    | zero => simpa using continuous_const
    | add ψ χ _ _ hψ hχ => simpa only [map_add, inner_add_right] using hψ.fun_add hχ
    | smul c ψ _ hψ => simpa only [map_smul, inner_smul_right] using hψ.const_mul c
  | zero => simpa using continuous_const
  | add φ χ _ _ hφ hχ => simpa only [inner_add_left] using hφ.fun_add hχ
  | smul c φ _ hφ => simpa only [inner_smul_left] using hφ.const_mul _

end ComplementaryLemmas.FockSpace
