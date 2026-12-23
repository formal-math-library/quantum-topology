import Canon.Associator.Drinfeld
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.Associator.GroupLike
import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Lemmas.KZAssociator.Drinfeld
import Canon.Lemmas.KZAssociator.Rescale
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tests for series in two free variables and Drinfeld associators

The value of a series on two elements, which for elements of degree one of a graded algebra is
the substitution into its completion; group-like series, which are the exponentials of primitive
series (over a field of characteristic zero: of Lie series) and are closed under products,
inverses and linear substitutions (among them the exponential series
of a variable, with all its binomial cross terms, while the geometric series is not group-like),
and the first examples of Drinfeld associators: the trivial series for a parameter of square
zero, the series `1 + (ε² / 24) [A, B]` for a parameter `ε` of cube zero, and series that fail
one of the relations.  Over `ℂ` the Knizhnik–Zamolodchikov associator is a Drinfeld associator with
parameter `μ` exactly for `μ = 2 π i` and `μ = -2 π i`; multiplying the variables by a scalar
multiplies the parameter, so there is a Drinfeld associator with parameter `1` over `ℂ`.  With
invertible parameter the values at chord diagrams on three strands are the associators of
`StrandChord.IsAssociator` (`isAssociator_strandChord`).

The last section draws consequences of the relations for every Drinfeld associator `Φ` with
parameter `μ`: it is also one with parameter `-μ`; it has no term of degree one; its term of
degree two is `(μ² / 24) [A, B]`; and `Φ(a, b) = 1` whenever `a` and `b` commute.
-/

namespace Associator.DrinfeldSanity

open PowerSeries TensorProduct

variable {k : Type*} [CommRing k]

/-- The variable `x` as a series: its only term is `x`, in degree one. -/
noncomputable def gen (k : Type*) [CommRing k] {X : Type*} (x : X) :
    GradedCompletion (FreeAlgebra.gradedPart k X) :=
  GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart k X) 1
    ⟨FreeAlgebra.ι k x, by
      rw [FreeAlgebra.gradedPart, pow_one]
      exact Submodule.subset_span ⟨x, rfl⟩⟩

theorem coe_gen {X : Type*} (x : X) :
    (gen k x : PowerSeries (FreeAlgebra k X)) = monomial 1 (FreeAlgebra.ι k x) :=
  rfl

/-! ### The value of a series on two elements -/

section Eval

variable {S : Type*} [Ring S] [Algebra k S]

/-- The value of the series `1` is `1`. -/
theorem eval_one (a b : S) :
    eval (1 : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) a b = 1 :=
  map_one _

/-- The value of a product is the product of the values. -/
theorem eval_mul (Φ Ψ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a b : S) :
    eval (Φ * Ψ) a b = eval Φ a b * eval Ψ a b :=
  map_mul _ _ _

/-- The value of a sum is the sum of the values. -/
theorem eval_add (Φ Ψ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a b : S) :
    eval (Φ + Ψ) a b = eval Φ a b + eval Ψ a b :=
  map_add _ _ _

/-- The value of a difference is the difference of the values. -/
theorem eval_sub (Φ Ψ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a b : S) :
    eval (Φ - Ψ) a b = eval Φ a b - eval Ψ a b :=
  map_sub _ _ _

/-- The value of a scalar multiple. -/
theorem eval_smul (c : k) (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a b : S) :
    eval (c • Φ) a b = c • eval Φ a b := by
  ext d
  simp [eval]

/-- The first variable takes the value `a`: the series `A` has the value `a T`. -/
theorem eval_gen_zero (a b : S) : eval (gen k (0 : Fin 2)) a b = monomial 1 a := by
  rw [eval, coe_gen]
  ext d
  rw [coeff_map, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

/-- The second variable takes the value `b`: the series `B` has the value `b T`. -/
theorem eval_gen_one (a b : S) : eval (gen k (1 : Fin 2)) a b = monomial 1 b := by
  rw [eval, coe_gen]
  ext d
  rw [coeff_map, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

/-- The value of a series at its own variables is the series itself. -/
theorem eval_ι (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :
    eval Φ (FreeAlgebra.ι k (0 : Fin 2)) (FreeAlgebra.ι k (1 : Fin 2)) =
      (Φ : PowerSeries (FreeAlgebra k (Fin 2))) := by
  have h : FreeAlgebra.lift k ![FreeAlgebra.ι k (0 : Fin 2), FreeAlgebra.ι k (1 : Fin 2)] =
      AlgHom.id k (FreeAlgebra k (Fin 2)) := by
    ext i
    fin_cases i <;> simp
  ext d
  rw [eval, coeff_map, h]
  rfl

/-- Values are carried along by algebra maps: `f (Φ(a, b)) = Φ(f a, f b)`, term by term. -/
theorem map_eval {S' : Type*} [Ring S'] [Algebra k S'] (f : S →ₐ[k] S')
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a b : S) :
    PowerSeries.map f.toRingHom (eval Φ a b) = eval Φ (f a) (f b) := by
  have h : f.comp (FreeAlgebra.lift k ![a, b]) = FreeAlgebra.lift k ![f a, f b] := by
    ext i
    fin_cases i <;> simp
  ext d
  rw [eval, eval, coeff_map, coeff_map, coeff_map, ← h]
  rfl

/-- The term of degree `d` of the value is the term of degree `d` of the series, with the
two elements put for the variables. -/
theorem coeff_eval (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a b : S) (d : ℕ) :
    coeff d (eval Φ a b) =
      FreeAlgebra.lift k ![a, b]
        (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d Φ) :=
  coeff_map _ _ _

/-- For elements `a`, `b` of degree one of a graded algebra the value `Φ(a, b)` lies in the
completion of that algebra: it is the image of `Φ` under the map of completions that puts `a`,
`b` for the variables. -/
theorem eval_eq_map_of_degree_one (𝒜 : ℕ → Submodule k S) [SetLike.GradedMonoid 𝒜] {a b : S}
    (ha : a ∈ 𝒜 1) (hb : b ∈ 𝒜 1)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :
    eval Φ a b ∈ GradedCompletion 𝒜 ∧
      ((GradedCompletion.map (FreeAlgebra.lift k ![a, b])
          (lift_mem_graded 𝒜 fun x => by fin_cases x <;> simp [ha, hb]) Φ :
          GradedCompletion 𝒜) : PowerSeries S) = eval Φ a b := by
  refine ⟨?_, coe_map_lift_eq_eval 𝒜 ha hb Φ⟩
  rw [← coe_map_lift_eq_eval 𝒜 ha hb Φ]
  exact SetLike.coe_mem _

/-- A homogeneous polynomial of degree `d` takes at the formal multiples `T a`, `T b` the value
`T ^ d` times its value at `a`, `b`. -/
theorem lift_monomial_of_mem_gradedPart (a b : S) {d : ℕ} {w : FreeAlgebra k (Fin 2)}
    (hw : w ∈ FreeAlgebra.gradedPart k (Fin 2) d) :
    FreeAlgebra.lift k ![monomial 1 a, monomial 1 b] w =
      monomial d (FreeAlgebra.lift k ![a, b] w) := by
  rw [FreeAlgebra.gradedPart] at hw
  induction hw using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, PowerSeries.algebraMap_apply, monomial_zero_eq_C_apply]
  | add x y i _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mem_mul m hm i x _ hx =>
    have h1 : FreeAlgebra.lift k ![monomial 1 a, monomial 1 b] m =
        monomial 1 (FreeAlgebra.lift k ![a, b] m) := by
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        fin_cases j <;> rfl
      | zero => rw [map_zero, map_zero, map_zero]
      | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
      | smul r y _ hy =>
        rw [map_smul, map_smul, hy]
        ext e
        simp only [PowerSeries.coeff_smul, coeff_monomial]
        split_ifs <;> simp
    rw [map_mul, map_mul, h1, hx, monomial_mul_monomial, add_comm 1 i]

/-- `eval Φ a b` is the substitution of `T a` and `T b` in the sense of power series: modulo
`T ^ (n + 1)` it is the value at `T a`, `T b` of the polynomial `Φ₀ + ⋯ + Φₙ`, for every `n`. -/
theorem coeff_eval_eq_lift_monomial (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    (a b : S) {n e : ℕ} (he : e ≤ n) :
    coeff e (eval Φ a b) = coeff e (FreeAlgebra.lift k ![monomial 1 a, monomial 1 b]
      (∑ d ∈ Finset.range (n + 1),
        GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d Φ)) := by
  rw [map_sum, map_sum, Finset.sum_eq_single e]
  · rw [lift_monomial_of_mem_gradedPart a b (GradedCompletion.component_mem e Φ),
      coeff_monomial_same, coeff_eval]
  · intro d _ hd
    rw [lift_monomial_of_mem_gradedPart a b (GradedCompletion.component_mem d Φ),
      coeff_monomial, if_neg hd.symm]
  · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h

/-- A homogeneous polynomial of degree `d` takes a value without terms below degree `d` at two
power series without constant term. -/
theorem coeff_lift_eq_zero_of_mem_gradedPart {u v : PowerSeries S} (hu : constantCoeff u = 0)
    (hv : constantCoeff v = 0) {d : ℕ} {w : FreeAlgebra k (Fin 2)}
    (hw : w ∈ FreeAlgebra.gradedPart k (Fin 2) d) :
    ∀ n < d, coeff n (FreeAlgebra.lift k ![u, v] w) = 0 := by
  rw [FreeAlgebra.gradedPart] at hw
  induction hw using Submodule.pow_induction_on_left' with
  | algebraMap r => exact fun n hn => absurd hn n.not_lt_zero
  | add x y i _ _ hx hy =>
    intro n hn
    rw [map_add, map_add, hx n hn, hy n hn, add_zero]
  | mem_mul m hm i x _ hx =>
    intro n hn
    have h0 : constantCoeff (FreeAlgebra.lift k ![u, v] m) = 0 := by
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        rw [FreeAlgebra.lift_ι_apply]
        fin_cases j
        · simpa using hu
        · simpa using hv
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
      | smul r y _ hy =>
        rw [map_smul, ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
          coeff_zero_eq_constantCoeff_apply, hy, smul_zero]
    rw [map_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · rw [h, coeff_zero_eq_constantCoeff_apply, h0, zero_mul]
    · rw [hx p.2 (by omega), mul_zero]

/-- The substitution of two power series `u`, `v` without constant term is `eval` over the
algebra of power series followed by `ħ = 1`: its term of degree `n` is the finite sum over
`d ≤ n` of the terms of degree `n` of the terms `Φ_d(u, v)`, and it is the term of degree `n` of
the value at `u`, `v` of every partial sum `Φ₀ + ⋯ + Φ_N` with `n ≤ N`. -/
theorem coeff_lift_sum_eq_sum_coeff_eval
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) {u v : PowerSeries S}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) {n N : ℕ} (hn : n ≤ N) :
    coeff n (FreeAlgebra.lift k ![u, v] (∑ d ∈ Finset.range (N + 1),
        GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d Φ)) =
      ∑ d ∈ Finset.range (n + 1), coeff n (coeff d (eval Φ u v)) := by
  rw [map_sum, map_sum]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd => ?_).symm.trans
    (Finset.sum_congr rfl fun d _ => by rw [coeff_eval])
  exact coeff_lift_eq_zero_of_mem_gradedPart hu hv (GradedCompletion.component_mem d Φ) n
    (by simp only [Finset.mem_range] at hd; omega)

/-- Scaling both elements by `c` scales the term of degree `d` by `c ^ d`, as putting `c T` for
`T` does. -/
theorem coeff_eval_smul (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (c : k)
    (a b : S) (d : ℕ) :
    coeff d (eval Φ (c • a) (c • b)) = c ^ d • coeff d (eval Φ a b) := by
  have h : ∀ n, ∀ w ∈ FreeAlgebra.gradedPart k (Fin 2) n,
      FreeAlgebra.lift k ![c • a, c • b] w = c ^ n • FreeAlgebra.lift k ![a, b] w := by
    intro n w hw
    rw [FreeAlgebra.gradedPart] at hw
    induction hw using Submodule.pow_induction_on_left' with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_smul]
    | add x y i _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
    | mem_mul m hm i x _ hx =>
      have h1 : FreeAlgebra.lift k ![c • a, c • b] m = c • FreeAlgebra.lift k ![a, b] m := by
        induction hm using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨j, rfl⟩ := hy
          rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
          fin_cases j <;> rfl
        | zero => rw [map_zero, map_zero, smul_zero]
        | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, smul_add]
        | smul r y _ hy => rw [map_smul, map_smul, hy, smul_comm]
      rw [map_mul, map_mul, h1, hx, smul_mul_smul_comm, ← pow_succ']
  rw [coeff_eval, coeff_eval, h d _ (GradedCompletion.component_mem d Φ)]

/-- The product series `A B` has the value `a b T ^ 2`, and so not
`a b`: the value keeps track of the degree. -/
theorem eval_gen_mul_gen (a b : S) :
    eval (gen k (0 : Fin 2) * gen k 1) a b = monomial 2 (a * b) := by
  rw [eval_mul, eval_gen_zero, eval_gen_one, monomial_mul_monomial]

end Eval

/-! ### Group-like series -/

section GroupLike

variable {X : Type*}

theorem component_gen (x : X) (d : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart k X) d (gen k x) =
      if d = 1 then FreeAlgebra.ι k x else 0 :=
  GradedCompletion.component_ofHomogeneous _ _ _

/-- The series `1` is group-like. -/
theorem isGroupLike_one : IsGroupLike (1 : GradedCompletion (FreeAlgebra.gradedPart k X)) where
  component_zero := GradedCompletion.component_zero_one
  comul_component d := by
    simp only [GradedCompletion.component_one]
    rcases d with _ | d
    · simp [Algebra.TensorProduct.one_def]
    · rw [if_neg (Nat.succ_ne_zero d), map_zero]
      refine (Finset.sum_eq_zero fun p hp => ?_).symm
      rw [Finset.mem_antidiagonal] at hp
      by_cases h : p.1 = 0
      · rw [if_neg (by omega : ¬ p.2 = 0), tmul_zero]
      · rw [if_neg h, zero_tmul]

/-- The series `0` is not group-like: its term of degree `0` is not `1`. -/
theorem not_isGroupLike_zero [Nontrivial k] :
    ¬ IsGroupLike (0 : GradedCompletion (FreeAlgebra.gradedPart k X)) := fun h => by
  have h0 := h.component_zero
  rw [map_zero] at h0
  exact zero_ne_one h0

/-- For a scalar `ε` of square zero and a primitive element `y` of degree one, `Δ y = y ⊗ 1 +
1 ⊗ y`, the series `1 + ε y` is group-like. -/
theorem isGroupLike_one_add_smul_ofHomogeneous {ε : k} (hε : ε * ε = 0)
    (y : FreeAlgebra.gradedPart k X 1)
    (hy : freeComul k X y = (y : FreeAlgebra k X) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] (y : FreeAlgebra k X)) :
    IsGroupLike
      (1 + ε • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart k X) 1 y) where
  component_zero := by
    rw [map_add, map_smul, GradedCompletion.component_one,
      GradedCompletion.component_ofHomogeneous, if_pos rfl, if_neg (by decide), smul_zero,
      add_zero]
  comul_component d := by
    simp only [map_add, map_smul, GradedCompletion.component_one,
      GradedCompletion.component_ofHomogeneous]
    rcases d with _ | _ | _ | d
    · simp [Algebra.TensorProduct.one_def]
    · simp [Finset.Nat.antidiagonal_succ, hy, add_comm]
      rw [TensorProduct.smul_tmul']
    · simp [Finset.Nat.antidiagonal_succ]
      rw [TensorProduct.smul_tmul', smul_smul, hε, zero_smul, zero_tmul]
    · rw [if_neg (by omega), if_neg (by omega), map_zero, smul_zero, add_zero]
      refine (Finset.sum_eq_zero fun p hp => ?_).symm
      rw [Finset.mem_antidiagonal] at hp
      by_cases h : p.1 < 2
      · rw [if_neg (by omega : ¬ p.2 = 0), if_neg (by omega : ¬ p.2 = 1), smul_zero, add_zero,
          tmul_zero]
      · rw [if_neg (by omega : ¬ p.1 = 0), if_neg (by omega : ¬ p.1 = 1), smul_zero, add_zero,
          zero_tmul]

/-- For a scalar `ε` of square zero and a primitive element `y` of degree two, the series
`1 + ε y` is group-like. -/
theorem isGroupLike_one_add_smul_ofHomogeneous_two {ε : k} (hε : ε * ε = 0)
    (y : FreeAlgebra.gradedPart k X 2)
    (hy : freeComul k X y = (y : FreeAlgebra k X) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] (y : FreeAlgebra k X)) :
    IsGroupLike
      (1 + ε • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart k X) 2 y) where
  component_zero := by
    rw [map_add, map_smul, GradedCompletion.component_one,
      GradedCompletion.component_ofHomogeneous, if_pos rfl, if_neg (by decide), smul_zero,
      add_zero]
  comul_component d := by
    simp only [map_add, map_smul, GradedCompletion.component_one,
      GradedCompletion.component_ofHomogeneous]
    rcases d with _ | _ | _ | _ | _ | d
    · simp [Algebra.TensorProduct.one_def]
    · simp [Finset.Nat.antidiagonal_succ]
    · simp [Finset.Nat.antidiagonal_succ, hy, add_comm]
      rw [TensorProduct.smul_tmul']
    · simp [Finset.Nat.antidiagonal_succ]
    · simp [Finset.Nat.antidiagonal_succ]
      rw [TensorProduct.smul_tmul', smul_smul, hε, zero_smul, zero_tmul]
    · rw [if_neg (by omega), if_neg (by omega), map_zero, smul_zero, add_zero]
      refine (Finset.sum_eq_zero fun p hp => ?_).symm
      rw [Finset.mem_antidiagonal] at hp
      by_cases h : p.1 < 3
      · rw [if_neg (by omega : ¬ p.2 = 0), if_neg (by omega : ¬ p.2 = 2), smul_zero, add_zero,
          tmul_zero]
      · rw [if_neg (by omega : ¬ p.1 = 0), if_neg (by omega : ¬ p.1 = 2), smul_zero, add_zero,
          zero_tmul]

/-- For a scalar `ε` of square zero the series `1 + ε x` is group-like, because the variable
`x` is primitive: `Δ x = x ⊗ 1 + 1 ⊗ x`. -/
theorem isGroupLike_one_add_smul_gen {ε : k} (hε : ε * ε = 0) (x : X) :
    IsGroupLike (1 + ε • gen k x) :=
  isGroupLike_one_add_smul_ofHomogeneous hε _ (by simp [freeComul])

/-- The series `1 + x` is not group-like: `Δ` of its term of degree two, which is zero, is
not `x ⊗ x`. -/
theorem not_isGroupLike_one_add_gen [Nontrivial k] (x : X) :
    ¬ IsGroupLike (1 + gen k x) := fun h => by
  have h2 := h.comul_component 2
  simp only [map_add, GradedCompletion.component_one, component_gen] at h2
  simp [Finset.Nat.antidiagonal_succ] at h2
  have h3 := congrArg (Algebra.TensorProduct.productMap (FreeAlgebra.lift k fun _ : X => (1 : k))
    (FreeAlgebra.lift k fun _ : X => (1 : k))) h2
  rw [map_zero, Algebra.TensorProduct.productMap_apply_tmul, FreeAlgebra.lift_ι_apply,
    mul_one] at h3
  exact zero_ne_one h3

/-- The power `x ^ d` of a variable is homogeneous of degree `d`. -/
theorem ι_pow_mem_gradedPart (x : X) (d : ℕ) :
    FreeAlgebra.ι k x ^ d ∈ FreeAlgebra.gradedPart k X d := by
  rw [FreeAlgebra.gradedPart]
  exact Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self x)) d

/-- The series `∑ c d • x ^ d` in one variable `x` with prescribed coefficients `c d`. -/
noncomputable def seriesGen (c : ℕ → k) (x : X) :
    GradedCompletion (FreeAlgebra.gradedPart k X) :=
  GradedCompletion.mk _ fun d =>
    ⟨c d • FreeAlgebra.ι k x ^ d, Submodule.smul_mem _ _ (ι_pow_mem_gradedPart x d)⟩

theorem component_seriesGen (c : ℕ → k) (x : X) (d : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart k X) d (seriesGen c x) =
      c d • FreeAlgebra.ι k x ^ d := by
  rw [seriesGen, GradedCompletion.component_mk]

/-- The coproduct of a power of a variable, by the binomial theorem for the commuting elements
`x ⊗ 1` and `1 ⊗ x`: `Δ (x ^ d) = ∑_{i + j = d} (d choose i) x ^ i ⊗ x ^ j`. -/
theorem freeComul_ι_pow (x : X) (d : ℕ) :
    freeComul k X (FreeAlgebra.ι k x ^ d) =
      ∑ p ∈ Finset.antidiagonal d,
        ((d.choose p.1 : ℕ) : k) •
          ((FreeAlgebra.ι k x ^ p.1) ⊗ₜ[k] (FreeAlgebra.ι k x ^ p.2)) := by
  rw [map_pow, freeComul, FreeAlgebra.lift_ι_apply]
  have hc : Commute (FreeAlgebra.ι k x ⊗ₜ[k] (1 : FreeAlgebra k X))
      ((1 : FreeAlgebra k X) ⊗ₜ[k] FreeAlgebra.ι k x) := by
    rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hc.add_pow']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Nat.cast_smul_eq_nsmul]

/-- A series `∑ c d • x ^ d` in one variable is group-like as soon as `c 0 = 1` and
`c (i + j) * ((i + j) choose i) = c i * c j` for all `i`, `j`. -/
theorem isGroupLike_seriesGen {c : ℕ → k} (h0 : c 0 = 1)
    (hc : ∀ i j, c (i + j) * ((i + j).choose i : k) = c i * c j) (x : X) :
    IsGroupLike (seriesGen c x) where
  component_zero := by rw [component_seriesGen, h0, pow_zero, one_smul]
  comul_component d := by
    simp only [component_seriesGen]
    rw [map_smul, freeComul_ι_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [smul_smul, TensorProduct.smul_tmul_smul, ← hp, hc]

/-- The exponential series `exp x = ∑ x ^ d / d!` of a variable `x`, over a commutative
`ℚ`-algebra. -/
noncomputable def expGen [Algebra ℚ k] (x : X) : GradedCompletion (FreeAlgebra.gradedPart k X) :=
  seriesGen (fun d => algebraMap ℚ k (d.factorial : ℚ)⁻¹) x

/-- The exponential series of a variable is group-like: `Δ (x ^ d / d!)` is the sum of the
`x ^ i / i! ⊗ x ^ j / j!` with `i + j = d`, all cross terms being present with the binomial
coefficients. -/
theorem isGroupLike_expGen [Algebra ℚ k] (x : X) : IsGroupLike (expGen (k := k) x) := by
  refine isGroupLike_seriesGen (by simp) (fun i j => ?_) x
  rw [← map_natCast (algebraMap ℚ k), ← map_mul, ← map_mul]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h
  have h' : (((i + j).choose i : ℕ) : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) =
      ((i + j).factorial : ℚ) := by exact_mod_cast h
  have hi : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hch : (((i + j).choose i : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h']
  field_simp

/-- The geometric series `∑ x ^ d` of a variable is not group-like: in degree two the
coproduct of `x ^ 2` has the cross term `2 • x ⊗ x`, not `x ⊗ x`.  The weights `1 / d!` of the
exponential series are needed. -/
theorem not_isGroupLike_seriesGen_one [Nontrivial k] (x : X) :
    ¬ IsGroupLike (seriesGen (fun _ => (1 : k)) x) := fun h => by
  have h2 := h.comul_component 2
  simp only [component_seriesGen, one_smul] at h2
  have h3 := congrArg (Algebra.TensorProduct.productMap (FreeAlgebra.lift k fun _ : X => (1 : k))
    (FreeAlgebra.lift k fun _ : X => (1 : k))) h2
  rw [freeComul_ι_pow] at h3
  simp [Finset.Nat.antidiagonal_succ] at h3
  have h4 : (1 : k) = 0 := by linear_combination h3
  exact one_ne_zero h4

/-- The group-like series are the exponentials of the primitive series, those with
`Δ f_d = f_d ⊗ 1 + 1 ⊗ f_d` in every degree and no constant term, over every commutative
`ℚ`-algebra. -/
theorem isGroupLike_iff_exp_primitive [Algebra ℚ k]
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k X)) :
    IsGroupLike Φ ↔ ∃ f : GradedCompletion (FreeAlgebra.gradedPart k X),
      GradedCompletion.component (FreeAlgebra.gradedPart k X) 0 f = 0 ∧
      (∀ d, freeComul k X (GradedCompletion.component (FreeAlgebra.gradedPart k X) d f) =
        GradedCompletion.component (FreeAlgebra.gradedPart k X) d f ⊗ₜ[k] 1 +
          1 ⊗ₜ[k] GradedCompletion.component (FreeAlgebra.gradedPart k X) d f) ∧
      Φ = GradedCompletion.exp f :=
  isGroupLike_iff_exists_eq_exp

/-- Over a field of characteristic zero the group-like series are the exponentials of the Lie
series in the variables. -/
theorem isGroupLike_iff_exp_lie {K : Type*} [Field K] [CharZero K] (Φ : KV.Ass K X) :
    IsGroupLike Φ ↔ ∃ f ∈ KV.lie K X, Φ = GradedCompletion.exp f := by
  rw [KV.Ass.isGroupLike_iff_log_mem_lie]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨_, h, (GradedCompletion.exp_log h0).symm⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨GradedCompletion.component_zero_exp f, ?_⟩
    rw [GradedCompletion.log_exp
      (KV.Ass.component_zero_eq_zero_iff.mpr (KV.coeff_nil_of_mem_lie hf))]
    exact hf

/-- Products of group-like series are group-like. -/
theorem isGroupLike_mul {Φ Ψ : GradedCompletion (FreeAlgebra.gradedPart k X)} (h : IsGroupLike Φ)
    (h' : IsGroupLike Ψ) : IsGroupLike (Φ * Ψ) :=
  h.mul h'

/-- A group-like series has a group-like inverse. -/
theorem exists_isGroupLike_inv {Φ : GradedCompletion (FreeAlgebra.gradedPart k X)}
    (h : IsGroupLike Φ) : ∃ Ψ, Φ * Ψ = 1 ∧ Ψ * Φ = 1 ∧ IsGroupLike Ψ := by
  obtain ⟨u, hu⟩ := GradedCompletion.isUnit_of_component_zero_eq_one Φ h.component_zero
  subst hu
  exact ⟨_, u.mul_inv, u.inv_mul, h.of_mul_eq_one u.mul_inv u.inv_mul⟩

/-- The substituted values `x`, `-x - y` are linear forms. -/
theorem neg_sub_mem_gradedPart_one (i : Fin 2) :
    ![FreeAlgebra.ι k (0 : Fin 2), -FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k 1] i ∈
      FreeAlgebra.gradedPart k (Fin 2) 1 := by
  have hι : ∀ i : Fin 2, FreeAlgebra.ι k i ∈ FreeAlgebra.gradedPart k (Fin 2) 1 := fun i => by
    rw [FreeAlgebra.gradedPart, pow_one]
    exact Submodule.subset_span ⟨i, rfl⟩
  fin_cases i
  · exact hι 0
  · exact Submodule.sub_mem _ (Submodule.neg_mem _ (hι 0)) (hι 1)

/-- A group-like series in `x`, `y` stays group-like after `y` is replaced by `-x - y`, as for
`g₁ = Φ(x, -x - y)`. -/
theorem isGroupLike_map_neg_sub {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h : IsGroupLike Φ) :
    IsGroupLike (GradedCompletion.map
      (FreeAlgebra.lift k ![FreeAlgebra.ι k (0 : Fin 2),
        -FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k 1])
      (lift_mem_gradedPart neg_sub_mem_gradedPart_one) Φ) :=
  h.map_lift neg_sub_mem_gradedPart_one

end GroupLike

/-! ### Drinfeld associators -/

section Drinfeld

variable [Algebra ℚ k] {S : Type*} [Ring S] [Algebra k S]

theorem coeff_expSeries (c : k) (a : S) (n : ℕ) :
    coeff n (expSeries c a) = (algebraMap ℚ k (n.factorial : ℚ)⁻¹ * c ^ n) • a ^ n :=
  coeff_mk _ _

/-- For a scalar `c` of square zero, `exp(c a T) = 1 + c a T`. -/
theorem expSeries_of_sq_eq_zero {c : k} (hc : c ^ 2 = 0) (a : S) :
    expSeries c a = 1 + monomial 1 (c • a) := by
  ext n
  rw [coeff_expSeries, map_add, coeff_one, coeff_monomial]
  rcases n with _ | _ | n
  · simp
  · simp
  · have h : c ^ (n + 1 + 1) = 0 := by rw [pow_succ, pow_succ, mul_assoc, ← sq, hc, mul_zero]
    simp [h]

omit [Algebra ℚ k] in
/-- For a scalar `ε` of square zero, `(1 + ε u T)(1 + ε v T) = 1 + ε (u + v) T`. -/
theorem one_add_monomial_mul {ε : k} (hε : ε * ε = 0) (u v : S) :
    (1 + monomial 1 (ε • u)) * (1 + monomial 1 (ε • v)) = 1 + monomial 1 (ε • (u + v)) := by
  simp only [add_mul, mul_add, one_mul, mul_one, monomial_mul_monomial, smul_mul_smul_comm,
    hε, zero_smul, map_zero, add_zero, smul_add, map_add]
  abel

/-- The trivial series `1` is a Drinfeld associator for every parameter of square zero, in
particular for the parameter `0`. -/
theorem isDrinfeldAssociator_one_of_sq_eq_zero {μ : k} (hμ : μ ^ 2 = 0) :
    IsDrinfeldAssociator μ (1 : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) where
  hexagon := by
    have hc : ((2⁻¹ : ℚ) • μ) ^ 2 = 0 := by rw [smul_pow, hμ, smul_zero]
    rw [eval_one, eval_one, eval_one, mul_one, mul_one, mul_one, expSeries_of_sq_eq_zero hc,
      expSeries_of_sq_eq_zero hc, expSeries_of_sq_eq_zero hc,
      one_add_monomial_mul (by rw [← sq, hc]), one_add_monomial_mul (by rw [← sq, hc])]
    rw [show FreeAlgebra.ι k (0 : Fin 2) + (-FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k 1) +
      FreeAlgebra.ι k 1 = 0 by abel, smul_zero, map_zero, add_zero]
  pentagon := by
    simp only [eval_one, mul_one]
  groupLike := isGroupLike_one
  swap_mul := by
    rw [eval_one, eval_one, mul_one]

/-- The trivial series is a Drinfeld associator for the parameter `0`. -/
theorem isDrinfeldAssociator_zero_one :
    IsDrinfeldAssociator (0 : k) (1 : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :=
  isDrinfeldAssociator_one_of_sq_eq_zero (zero_pow two_ne_zero)

/-- Over `ℚ` the trivial series is not a Drinfeld associator for the parameter `1`: the terms
of degree two of `exp(A / 2) exp(C / 2) exp(B / 2)`, `C = -A - B`, add up to `-[A, B] / 8`. -/
theorem not_isDrinfeldAssociator_one_one :
    ¬ IsDrinfeldAssociator (1 : ℚ)
      (1 : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))) := fun h => by
  have h1 := h.hexagon
  rw [eval_one, eval_one, eval_one, mul_one, mul_one, mul_one] at h1
  have h2 := congrArg (fun s => FreeAlgebra.lift ℚ
    (![!![0, 1; 0, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ) (coeff 2 s)) h1
  simp [coeff_mul, coeff_expSeries, Finset.Nat.antidiagonal_succ] at h2
  have h00 := congrFun (congrFun h2 0) 0
  simp [pow_two] at h00
  norm_num at h00

omit [Algebra ℚ k] in
/-- The value of the series `1 + ε (A - B)` at `a`, `b` is `1 + ε (a - b) T`. -/
theorem eval_one_add_smul_sub (ε : k) (a b : S) :
    eval (1 + ε • (gen k (0 : Fin 2) - gen k 1)) a b = 1 + monomial 1 (ε • (a - b)) := by
  rw [eval_add, eval_one, eval_smul, eval_sub, eval_gen_zero, eval_gen_one]
  congr 1
  ext d
  simp only [PowerSeries.coeff_smul, map_sub, coeff_monomial, smul_sub]
  split_ifs <;> simp

omit [Algebra ℚ k] in
/-- For `ε` of square zero the series `1 + ε (A - B)` satisfies the relation
`Φ(B, A) Φ(A, B) = 1`. -/
theorem swap_mul_one_add_smul_sub {ε : k} (hε : ε * ε = 0) :
    eval (1 + ε • (gen k (0 : Fin 2) - gen k 1)) (FreeAlgebra.ι k (1 : Fin 2))
        (FreeAlgebra.ι k (0 : Fin 2)) *
      eval (1 + ε • (gen k (0 : Fin 2) - gen k 1)) (FreeAlgebra.ι k (0 : Fin 2))
        (FreeAlgebra.ι k (1 : Fin 2)) = 1 := by
  rw [eval_one_add_smul_sub, eval_one_add_smul_sub, one_add_monomial_mul hε,
    show FreeAlgebra.ι k (1 : Fin 2) - FreeAlgebra.ι k 0 +
      (FreeAlgebra.ι k 0 - FreeAlgebra.ι k 1) = 0 by abel, smul_zero, map_zero, add_zero]

/-- For `ε` of square zero the series `1 + ε (A - B)` satisfies the hexagon relation with
parameter `0`. -/
theorem hexagon_one_add_smul_sub {ε : k} (hε : ε * ε = 0) :
    expSeries ((2⁻¹ : ℚ) • (0 : k)) (FreeAlgebra.ι k (0 : Fin 2)) *
      eval (1 + ε • (gen k (0 : Fin 2) - gen k 1))
        (-FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k (1 : Fin 2))
        (FreeAlgebra.ι k (0 : Fin 2)) *
      expSeries ((2⁻¹ : ℚ) • (0 : k))
        (-FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k (1 : Fin 2)) *
      eval (1 + ε • (gen k (0 : Fin 2) - gen k 1)) (FreeAlgebra.ι k (1 : Fin 2))
        (-FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k (1 : Fin 2)) *
      expSeries ((2⁻¹ : ℚ) • (0 : k)) (FreeAlgebra.ι k (1 : Fin 2)) *
      eval (1 + ε • (gen k (0 : Fin 2) - gen k 1)) (FreeAlgebra.ι k (0 : Fin 2))
        (FreeAlgebra.ι k (1 : Fin 2)) = 1 := by
  have h0 : ∀ a : FreeAlgebra k (Fin 2), expSeries ((2⁻¹ : ℚ) • (0 : k)) a = 1 := fun a => by
    rw [smul_zero, expSeries_of_sq_eq_zero (zero_pow two_ne_zero), zero_smul, map_zero,
      add_zero]
  rw [h0, h0, h0, one_mul, mul_one, mul_one, eval_one_add_smul_sub, eval_one_add_smul_sub,
    eval_one_add_smul_sub, one_add_monomial_mul hε, one_add_monomial_mul hε,
    show -FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k 1 - FreeAlgebra.ι k 0 +
      (FreeAlgebra.ι k 1 - (-FreeAlgebra.ι k 0 - FreeAlgebra.ι k 1)) +
      (FreeAlgebra.ι k 0 - FreeAlgebra.ι k 1) = 0 by abel, smul_zero, map_zero, add_zero]

omit [Algebra ℚ k] in
/-- For `ε` of square zero the series `1 + ε (A - B)` is group-like. -/
theorem isGroupLike_one_add_smul_sub {ε : k} (hε : ε * ε = 0) :
    IsGroupLike (1 + ε • (gen k (0 : Fin 2) - gen k 1)) := by
  rw [gen, gen, ← map_sub]
  exact isGroupLike_one_add_smul_ofHomogeneous hε _ (by simp [freeComul, sub_tmul, tmul_sub]; abel)

/-- For a nonzero `ε` of square zero the series `1 + ε (A - B)` is not a Drinfeld associator
with parameter `0`: it is group-like and satisfies the relation `Φ(B, A) Φ(A, B) = 1` and the
hexagon relation, but the two sides of the pentagon relation differ by `ε (t₁₂ - t₃₄)`. -/
theorem not_isDrinfeldAssociator_one_add_smul_sub {ε : k} (hε : ε * ε = 0) (hε0 : ε ≠ 0) :
    ¬ IsDrinfeldAssociator (0 : k) (1 + ε • (gen k (0 : Fin 2) - gen k 1)) := fun h => by
  classical
  have h1 := h.pentagon
  rw [eval_one_add_smul_sub, eval_one_add_smul_sub, eval_one_add_smul_sub,
    eval_one_add_smul_sub, eval_one_add_smul_sub, one_add_monomial_mul hε,
    one_add_monomial_mul hε, one_add_monomial_mul hε] at h1
  have h2 := congrArg (coeff 1) h1
  rw [map_add, map_add, coeff_monomial_same, coeff_monomial_same] at h2
  have h3 := congrArg (ChordDiagram.HorizontalAlgebra.liftCommute (k := k) (n := 4)
    (fun c => if c = ChordDiagram.Chord.mk 0 1 (by decide) then (1 : k) else 0)
    (fun _ _ => Commute.all _ _)) (add_left_cancel h2)
  simp [ChordDiagram.HorizontalAlgebra.chord, ChordDiagram.Chord.mk_eq_mk_iff] at h3
  exact hε0 h3

omit [Algebra ℚ k] in
/-- For a scalar `e` with `e ^ 3 = 0`,
`(1 + e u T + e² v T²)(1 + e u' T + e² v' T²) = 1 + e (u + u') T + e² (v + u u' + v') T²`. -/
theorem trunc_mul {e : k} (he : e ^ 3 = 0) (u v u' v' : S) :
    (1 + monomial 1 (e • u) + monomial 2 (e ^ 2 • v)) *
        (1 + monomial 1 (e • u') + monomial 2 (e ^ 2 • v')) =
      1 + monomial 1 (e • (u + u')) + monomial 2 (e ^ 2 • (v + u * u' + v')) := by
  have h2 : ∀ x y : S, (e • x) * (e • y) = e ^ 2 • (x * y) := fun x y => by
    rw [smul_mul_smul_comm, ← sq]
  have h3 : ∀ x y : S, (e • x) * (e ^ 2 • y) = 0 := fun x y => by
    rw [smul_mul_smul_comm, ← pow_succ', he, zero_smul]
  have h3' : ∀ x y : S, (e ^ 2 • x) * (e • y) = 0 := fun x y => by
    rw [smul_mul_smul_comm, ← pow_succ, he, zero_smul]
  have h4 : ∀ x y : S, (e ^ 2 • x) * (e ^ 2 • y) = 0 := fun x y => by
    rw [smul_mul_smul_comm, ← pow_add, pow_succ, he, zero_mul, zero_smul]
  simp only [add_mul, mul_add, one_mul, mul_one, monomial_mul_monomial, h2, h3, h3', h4,
    map_zero, add_zero, smul_add, map_add]
  abel

omit [Algebra ℚ k] in
theorem trunc_eq_one {e : k} {u v : S} (hu : u = 0) (hv : v = 0) :
    1 + monomial 1 (e • u) + monomial 2 (e ^ 2 • v) = (1 : PowerSeries S) := by
  rw [hu, hv, smul_zero, smul_zero, map_zero, map_zero, add_zero, add_zero]

/-- For a scalar `ε` with `ε ^ 3 = 0`, `exp(ε a T / 2) = 1 + ε a T / 2 + ε² a² T² / 8`, written
with the scalar `e = ε / 12`. -/
theorem expSeries_of_pow_three_eq_zero {ε : k} (hε : ε ^ 3 = 0) (a : S) :
    expSeries ((2⁻¹ : ℚ) • ε) a =
      1 + monomial 1 (((12⁻¹ : ℚ) • ε) • (6 • a)) +
        monomial 2 (((12⁻¹ : ℚ) • ε) ^ 2 • (18 • a ^ 2)) := by
  have h1 : (2⁻¹ : ℚ) • ε = (6 : ℕ) • ((12⁻¹ : ℚ) • ε) := by module
  have h2 : algebraMap ℚ k ((2 : ℚ)⁻¹) * ((2⁻¹ : ℚ) • ε) ^ 2 =
      (18 : ℕ) • ((12⁻¹ : ℚ) • ε) ^ 2 := by
    rw [← Algebra.smul_def, smul_pow, smul_pow]
    module
  ext n
  rw [coeff_expSeries, map_add, map_add, coeff_one, coeff_monomial, coeff_monomial]
  rcases n with _ | _ | _ | n
  · simp
  · rw [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul, pow_one, pow_one, h1,
      if_neg (by decide : ¬ (0 + 1 = 0)), if_pos (by decide : 0 + 1 = 1),
      if_neg (by decide : ¬ (0 + 1 = 2)), zero_add, add_zero, smul_assoc, smul_comm]
  · rw [Nat.factorial_two, Nat.cast_ofNat, h2, if_neg (by decide), if_neg (by decide),
      if_pos rfl, zero_add, zero_add, zero_add, smul_assoc, smul_comm]
  · have h : ((2⁻¹ : ℚ) • ε) ^ (n + 1 + 1 + 1) = 0 := by
      rw [smul_pow, show n + 1 + 1 + 1 = n + 3 from rfl, pow_add ε, hε, mul_zero, smul_zero]
    simp [h]

omit [Algebra ℚ k] in
theorem coe_comm_gen :
    (gen k (0 : Fin 2) * gen k 1 - gen k 1 * gen k 0 :
        GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) =
      GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart k (Fin 2)) 2
        ⟨FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 - FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0, by
          have h : ∀ i j : Fin 2, FreeAlgebra.ι k i * FreeAlgebra.ι k j ∈
              FreeAlgebra.gradedPart k (Fin 2) 2 := fun i j => by
            rw [FreeAlgebra.gradedPart, pow_two]
            exact Submodule.mul_mem_mul (Submodule.subset_span ⟨i, rfl⟩)
              (Submodule.subset_span ⟨j, rfl⟩)
          exact Submodule.sub_mem _ (h 0 1) (h 1 0)⟩ := by
  refine Subtype.ext ?_
  change monomial 1 (FreeAlgebra.ι k (0 : Fin 2)) * monomial 1 (FreeAlgebra.ι k 1) -
    monomial 1 (FreeAlgebra.ι k 1) * monomial 1 (FreeAlgebra.ι k 0) = monomial 2 _
  rw [monomial_mul_monomial, monomial_mul_monomial, ← map_sub]

/-- The value at `a`, `b` of the series `1 + (ε² / 24) [A, B]` is `1 + (ε² / 24) [a, b] T²`,
written with the scalar `e = ε / 12`. -/
theorem eval_one_add_smul_comm (ε : k) (a b : S) :
    eval (1 + ((24⁻¹ : ℚ) • ε ^ 2) • (gen k (0 : Fin 2) * gen k 1 - gen k 1 * gen k 0)) a b =
      1 + monomial 1 (((12⁻¹ : ℚ) • ε) • (0 : S)) +
        monomial 2 (((12⁻¹ : ℚ) • ε) ^ 2 • (6 • (a * b - b * a))) := by
  have h : (24⁻¹ : ℚ) • ε ^ 2 = (6 : ℕ) • ((12⁻¹ : ℚ) • ε) ^ 2 := by
    rw [smul_pow]
    module
  rw [eval_add, eval_one, eval_smul, eval_sub, eval_mul, eval_mul, eval_gen_zero, eval_gen_one,
    monomial_mul_monomial, monomial_mul_monomial, ← map_sub, smul_zero, map_zero, add_zero, h]
  congr 1
  ext d
  simp only [PowerSeries.coeff_smul, coeff_monomial]
  split_ifs
  · rw [smul_assoc, smul_comm]
  · simp

omit [Algebra ℚ k] in
theorem trunc_congr {e : k} {u v u' v' : S} (hu : u = u') (hv : v = v') :
    1 + monomial 1 (e • u) + monomial 2 (e ^ 2 • v) =
      (1 + monomial 1 (e • u') + monomial 2 (e ^ 2 • v') : PowerSeries S) := by
  rw [hu, hv]

/-- For a scalar `ε` with `ε ^ 3 = 0` the series `1 + (ε² / 24) [A, B]` is a Drinfeld
associator with parameter `ε`.  In the hexagon relation the terms of degree two of
`exp(ε A / 2) exp(ε C / 2) exp(ε B / 2)`, which add up to `-(ε² / 8) [A, B]`, cancel against
`(ε² / 24) ([C, A] + [B, C] + [A, B]) = (ε² / 8) [A, B]`. -/
theorem isDrinfeldAssociator_one_add_smul_comm {ε : k} (hε : ε ^ 3 = 0) :
    IsDrinfeldAssociator ε
      (1 + ((24⁻¹ : ℚ) • ε ^ 2) • (gen k (0 : Fin 2) * gen k 1 - gen k 1 * gen k 0)) where
  hexagon := by
    have he : ((12⁻¹ : ℚ) • ε) ^ 3 = 0 := by rw [smul_pow, hε, smul_zero]
    rw [expSeries_of_pow_three_eq_zero hε, expSeries_of_pow_three_eq_zero hε,
      expSeries_of_pow_three_eq_zero hε, eval_one_add_smul_comm, eval_one_add_smul_comm,
      eval_one_add_smul_comm, trunc_mul he, trunc_mul he, trunc_mul he, trunc_mul he,
      trunc_mul he]
    exact trunc_eq_one (by noncomm_ring) (by noncomm_ring)
  pentagon := by
    have he : ((12⁻¹ : ℚ) • ε) ^ 3 = 0 := by rw [smul_pow, hε, smul_zero]
    have h1 := ChordDiagram.HorizontalAlgebra.chord_mul_chord_of_disjoint (k := k)
      (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h2 := ChordDiagram.HorizontalAlgebra.chord_mul_chord_of_disjoint (k := k)
      (0 : Fin 4) 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [eval_one_add_smul_comm, eval_one_add_smul_comm, eval_one_add_smul_comm,
      eval_one_add_smul_comm, eval_one_add_smul_comm, trunc_mul he, trunc_mul he, trunc_mul he]
    refine trunc_congr (by abel) ?_
    simp only [mul_add, add_mul, mul_zero, add_zero, smul_add, smul_sub, h1, h2]
    abel
  groupLike := by
    have hκ : ((24⁻¹ : ℚ) • ε ^ 2) * ((24⁻¹ : ℚ) • ε ^ 2) = 0 := by
      rw [smul_mul_smul_comm, ← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_add, hε, zero_mul,
        smul_zero]
    rw [coe_comm_gen]
    refine isGroupLike_one_add_smul_ofHomogeneous_two hκ _ ?_
    simp only [map_sub, map_mul, freeComul, FreeAlgebra.lift_ι_apply, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, sub_tmul, tmul_sub]
    abel
  swap_mul := by
    have he : ((12⁻¹ : ℚ) • ε) ^ 3 = 0 := by rw [smul_pow, hε, smul_zero]
    rw [eval_one_add_smul_comm, eval_one_add_smul_comm, trunc_mul he]
    exact trunc_eq_one (by abel) (by noncomm_ring)

end Drinfeld

/-! ### The Knizhnik–Zamolodchikov associator -/

/-- The Knizhnik–Zamolodchikov associator is a Drinfeld associator with parameter `2 π i`. -/
theorem isDrinfeldAssociator_kz :
    IsDrinfeldAssociator (2 * (Real.pi : ℂ) * Complex.I) KZ.phi :=
  isDrinfeldAssociator_phi

/-- The Knizhnik–Zamolodchikov associator is a Drinfeld associator with parameter `μ` exactly
for `μ = 2 π i` and `μ = -2 π i`: the parameter is determined up to sign. -/
theorem isDrinfeldAssociator_kz_iff {μ : ℂ} :
    IsDrinfeldAssociator μ KZ.phi ↔
      μ = 2 * (Real.pi : ℂ) * Complex.I ∨ μ = -(2 * (Real.pi : ℂ) * Complex.I) :=
  isDrinfeldAssociator_phi_iff

/-- The Knizhnik–Zamolodchikov associator is not a Drinfeld associator with parameter `1`. -/
theorem not_isDrinfeldAssociator_one_kz : ¬IsDrinfeldAssociator (1 : ℂ) KZ.phi :=
  not_isDrinfeldAssociator_one_phi

/-- The Knizhnik–Zamolodchikov associator is group-like. -/
theorem isGroupLike_kz : IsGroupLike KZ.phi :=
  isDrinfeldAssociator_phi.groupLike

/-- Multiplying both variables of a Drinfeld associator with parameter `μ` by a scalar `c`
gives a Drinfeld associator with parameter `c μ`: there is a series `Ψ` with
`Ψ(a, b) = Φ(c a, c b)` for all `a`, `b`, and it is a Drinfeld associator with parameter
`c μ`. -/
theorem exists_isDrinfeldAssociator_mul {k : Type*} [CommRing k] [Algebra ℚ k] {μ : k}
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} (h : IsDrinfeldAssociator μ Φ)
    (c : k) :
    ∃ Ψ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)),
      IsDrinfeldAssociator (c * μ) Ψ ∧
        ∀ {S : Type*} [Ring S] [Algebra k S] (a b : S), eval Ψ a b = eval Φ (c • a) (c • b) :=
  ⟨rescale c (Fin 2) Φ, h.rescale c, fun a b => eval_rescale c Φ a b⟩

/-- There is a Drinfeld associator with parameter `1` over the complex numbers: the
Knizhnik–Zamolodchikov associator with both variables divided by `2 π i`. -/
theorem exists_isDrinfeldAssociator_one_complex :
    ∃ Φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), IsDrinfeldAssociator (1 : ℂ) Φ :=
  exists_isDrinfeldAssociator_one

/-- A Drinfeld associator `Φ(A, B)` with invertible parameter `μ` gives the associator
`Φ(t₁₂ / μ, t₂₃ / μ)` of chord diagrams on three strands: the series satisfies the axioms of
`StrandChord.IsAssociator` at the diagrams `t₁₂`, `t₂₃` with one chord. -/
theorem isAssociator_strandChord [Algebra ℚ k] (μ : kˣ)
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} (h : IsDrinfeldAssociator (μ : k) Φ) :
    StrandChord.IsAssociator k (StrandChord.CompletedChordAlgebra.evalChords k ↑μ⁻¹ Φ) := by
  have h1 := h.rescale (↑μ⁻¹ : k)
  rw [Units.inv_mul] at h1
  have h2 := StrandChord.isAssociator_evalChords h1
  have e : StrandChord.CompletedChordAlgebra.evalChords k 1 (rescale (↑μ⁻¹ : k) (Fin 2) Φ) =
      StrandChord.CompletedChordAlgebra.evalChords k ↑μ⁻¹ Φ := by
    have h := eval_rescale (↑μ⁻¹ : k) Φ
      (StrandChord.ChordAlgebra.of k (Fin 3) (StrandChord.Diagram.chord 0 1))
      (StrandChord.ChordAlgebra.of k (Fin 3) (StrandChord.Diagram.chord 1 2))
    unfold StrandChord.CompletedChordAlgebra.evalChords
    simp only [one_smul]
    exact Subtype.ext h
  rwa [e] at h2

/-! ### Consequences of the relations -/

section Consequences

variable [Algebra ℚ k] {S : Type*} [Ring S] [Algebra k S]

/-- The exponential series of one element multiply by adding the scalars:
`exp(c a T) exp(c' a T) = exp((c + c') a T)`. -/
theorem expSeries_mul_expSeries (c c' : k) (a : S) :
    expSeries c a * expSeries c' a = expSeries (c + c') a := by
  have key : ∀ e : k, expSeries e a =
      PowerSeries.mk fun n => coeff n (PowerSeries.rescale e (PowerSeries.exp k)) • a ^ n := by
    intro e
    ext n
    rw [coeff_expSeries, coeff_mk, coeff_rescale, coeff_exp, one_div, mul_comm]
  have hmul : ∀ f g : PowerSeries k,
      (PowerSeries.mk fun n => coeff n f • a ^ n) * (PowerSeries.mk fun n => coeff n g • a ^ n) =
        (PowerSeries.mk fun n => coeff n (f * g) • a ^ n : PowerSeries S) := by
    intro f g
    ext n
    rw [coeff_mul, coeff_mk, coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_mk, coeff_mk, smul_mul_smul_comm, ← pow_add, hp]
  rw [key, key, key, hmul, PowerSeries.exp_mul_exp_eq_exp_add]

/-- The exponential series with scalar `0` is `1`. -/
theorem expSeries_zero (a : S) : expSeries (0 : k) a = 1 := by
  ext n
  rw [coeff_expSeries, coeff_one]
  rcases n with _ | n
  · simp
  · simp

/-- `exp(-c a T) exp(c a T) = 1`. -/
theorem expSeries_neg_mul_expSeries (c : k) (a : S) : expSeries (-c) a * expSeries c a = 1 := by
  rw [expSeries_mul_expSeries, neg_add_cancel, expSeries_zero]

/-- For a Drinfeld associator `Φ(b, a) Φ(a, b) = 1` for any two elements `a`, `b` of any
algebra: the relation for the two variables gives it for all values. -/
theorem eval_swap_mul_eval {μ : k} {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h : IsDrinfeldAssociator μ Φ) (a b : S) : eval Φ b a * eval Φ a b = 1 := by
  have key := congrArg (PowerSeries.map (FreeAlgebra.lift k ![a, b]).toRingHom) h.swap_mul
  simpa only [map_mul, map_one, map_eval, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using key

omit [Algebra ℚ k] [Algebra k S] in
/-- In a product of six factors equal to `1`, each with a left inverse, the product of the
inverses in the opposite order is `1`. -/
theorem inv_chain {a b c d e f a' b' c' d' e' f' : S} (h : a * b * c * d * e * f = 1)
    (ha : a' * a = 1) (hb : b' * b = 1) (hc : c' * c = 1) (hd : d' * d = 1) (he : e' * e = 1)
    (hf : f' * f = 1) : f' * e' * d' * c' * b' * a' = 1 := by
  have ha' : ∀ x, a' * (a * x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ x, b' * (b * x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  have hc' : ∀ x, c' * (c * x) = x := fun x => by rw [← mul_assoc, hc, one_mul]
  have hd' : ∀ x, d' * (d * x) = x := fun x => by rw [← mul_assoc, hd, one_mul]
  have he' : ∀ x, e' * (e * x) = x := fun x => by rw [← mul_assoc, he, one_mul]
  calc f' * e' * d' * c' * b' * a'
      = f' * e' * d' * c' * b' * a' * (a * b * c * d * e * f) := by rw [h, mul_one]
    _ = 1 := by simp only [mul_assoc, ha', hb', hc', hd', he', hf]

/-- The parameter of a Drinfeld associator is only determined up to sign: a Drinfeld associator
with parameter `μ` is one with parameter `-μ`.  Inverting the hexagon relation, with
`Φ(a, b)⁻¹ = Φ(b, a)`, and exchanging the two variables gives the hexagon relation with
`exp(-μ A / 2)`. -/
theorem isDrinfeldAssociator_neg {μ : k}
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} (h : IsDrinfeldAssociator μ Φ) :
    IsDrinfeldAssociator (-μ) Φ where
  hexagon := by
    have h1 := inv_chain h.hexagon (expSeries_neg_mul_expSeries _ _) (eval_swap_mul_eval h _ _)
      (expSeries_neg_mul_expSeries _ _) (eval_swap_mul_eval h _ _)
      (expSeries_neg_mul_expSeries _ _) (eval_swap_mul_eval h _ _)
    have h2 := congrArg (PowerSeries.map (FreeAlgebra.lift k
      ![FreeAlgebra.ι k (1 : Fin 2), FreeAlgebra.ι k (0 : Fin 2)]).toRingHom) h1
    simp only [map_mul, map_one, map_eval, Associator.map_expSeries, map_sub, map_neg,
      FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [show -FreeAlgebra.ι k (1 : Fin 2) - FreeAlgebra.ι k (0 : Fin 2) =
      -FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k (1 : Fin 2) by abel] at h2
    simp only [mul_assoc] at h2
    have h3 := left_inv_eq_right_inv h.swap_mul h2
    simp only [← mul_assoc] at h3
    rw [smul_neg, ← h3]
    exact h.swap_mul
  pentagon := h.pentagon
  groupLike := h.groupLike
  swap_mul := h.swap_mul

/-- The set of Drinfeld associators with parameter `μ` is the set of those with parameter
`-μ`. -/
theorem isDrinfeldAssociator_neg_iff {μ : k}
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} :
    IsDrinfeldAssociator (-μ) Φ ↔ IsDrinfeldAssociator μ Φ :=
  ⟨fun h => by simpa only [neg_neg] using isDrinfeldAssociator_neg h, isDrinfeldAssociator_neg⟩

/-- The term of degree zero of the value of a Drinfeld associator is `1`. -/
theorem coeff_zero_eval {μ : k} {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h : IsDrinfeldAssociator μ Φ) (a b : S) : coeff 0 (eval Φ a b) = 1 := by
  rw [coeff_eval, h.groupLike.component_zero, map_one]

omit [Algebra ℚ k] in
/-- If the term of degree one of `Φ` is `α A + β B`, the term of degree one of `Φ(a, b)` is
`α a + β b`. -/
theorem coeff_one_eval {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} {α β : k}
    (hΦ : α • FreeAlgebra.ι k (0 : Fin 2) + β • FreeAlgebra.ι k (1 : Fin 2) =
      GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 1 Φ) (a b : S) :
    coeff 1 (eval Φ a b) = α • a + β • b := by
  rw [coeff_eval, ← hΦ]
  simp

/-- A Drinfeld associator has no term of degree one: it is `1` plus terms of degree at least
two.  A term `α A + β B` of degree one would make the two sides of the pentagon relation
differ by `α t₁₂ + β t₃₄` in degree one. -/
theorem component_one_of_isDrinfeldAssociator {μ : k}
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} (h : IsDrinfeldAssociator μ Φ) :
    GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 1 Φ = 0 := by
  classical
  have hmem := GradedCompletion.component_mem 1 Φ
  rw [FreeAlgebra.gradedPart, pow_one, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [Fin.sum_univ_two] at hc
  have h2 := congrArg (coeff 1) h.pentagon
  simp only [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.sum_map, Finset.sum_singleton, Function.Embedding.prodMap,
    Function.Embedding.coeFn_mk, Prod.map, Function.Embedding.refl_apply, Nat.succ_eq_add_one,
    zero_add, coeff_zero_eval h, coeff_one_eval hc, one_mul, mul_one] at h2
  have h3 := congrArg (ChordDiagram.HorizontalAlgebra.liftCommute (k := k) (n := 4)
    (fun c => if c = ChordDiagram.Chord.mk 0 1 (by decide) then (1 : k) else 0)
    (fun _ _ => Commute.all _ _)) h2
  have h4 := congrArg (ChordDiagram.HorizontalAlgebra.liftCommute (k := k) (n := 4)
    (fun c => if c = ChordDiagram.Chord.mk 2 3 (by decide) then (1 : k) else 0)
    (fun _ _ => Commute.all _ _)) h2
  simp [ChordDiagram.HorizontalAlgebra.chord, ChordDiagram.Chord.mk_eq_mk_iff] at h3 h4
  rw [← hc, h3, h4, zero_smul, zero_smul, add_zero]

omit [Algebra ℚ k] in
/-- Multiplying the values of the variables by a scalar `c` multiplies the value of a
homogeneous polynomial of degree `d` by `c ^ d`. -/
theorem lift_smul_of_mem_gradedPart {X : Type*} (c : k) (g : X → S) {d : ℕ}
    {x : FreeAlgebra k X} (hx : x ∈ FreeAlgebra.gradedPart k X d) :
    FreeAlgebra.lift k (fun i => c • g i) x = c ^ d • FreeAlgebra.lift k g x := by
  rw [FreeAlgebra.gradedPart] at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i hx hy ihx ihy => rw [map_add, map_add, ihx, ihy, smul_add]
  | mem_mul m hm i x hx ih =>
    have hm' : FreeAlgebra.lift k (fun i => c • g i) m = c • FreeAlgebra.lift k g m := by
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        simp
      | zero => simp
      | add y z _ _ ihy ihz => rw [map_add, map_add, ihy, ihz, smul_add]
      | smul r y _ ihy => rw [map_smul, map_smul, ihy, smul_comm]
    rw [map_mul, map_mul, ih, hm', smul_mul_smul_comm, pow_succ']

omit [Algebra ℚ k] in
/-- The values of noncommutative polynomials on two commuting elements commute. -/
theorem commute_lift {a b : S} (hab : Commute a b) (x y : FreeAlgebra k (Fin 2)) :
    Commute (FreeAlgebra.lift k ![a, b] x) (FreeAlgebra.lift k ![a, b] y) := by
  have hgen : ∀ i j : Fin 2, Commute (![a, b] i) (![a, b] j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Commute.refl a
    · exact hab
    · exact hab.symm
    · exact Commute.refl b
  have h1 : ∀ (i : Fin 2) (y : FreeAlgebra k (Fin 2)),
      Commute (![a, b] i) (FreeAlgebra.lift k ![a, b] y) := by
    intro i y
    induction y using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
    | grade1 j => rw [FreeAlgebra.lift_ι_apply]; exact hgen i j
    | mul u v hu hv => rw [map_mul]; exact hu.mul_right hv
    | add u v hu hv => rw [map_add]; exact hu.add_right hv
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
  | grade1 i => rw [FreeAlgebra.lift_ι_apply]; exact h1 i y
  | mul u v hu hv => rw [map_mul]; exact hu.mul_left hv
  | add u v hu hv => rw [map_add]; exact hu.add_left hv

omit [Algebra ℚ k] in
/-- For a group-like series `Φ` and commuting elements `a`, `b`, the values `u d` of the terms
of `Φ` satisfy `2 ^ d u d = ∑_{i + j = d} u i u j`: apply to `Δ Φ = Φ ⊗ Φ` the algebra map
`x ⊗ y ↦ x(a, b) y(a, b)`, which after `Δ` puts `2 a`, `2 b` for the variables. -/
theorem two_pow_smul_coeff_eval {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (hΦ : IsGroupLike Φ) {a b : S} (hab : Commute a b) (d : ℕ) :
    (2 : k) ^ d • coeff d (eval Φ a b) =
      ∑ p ∈ Finset.antidiagonal d, coeff p.1 (eval Φ a b) * coeff p.2 (eval Φ a b) := by
  have hD : (Algebra.TensorProduct.lift (FreeAlgebra.lift k ![a, b]) (FreeAlgebra.lift k ![a, b])
      (commute_lift hab)).comp (freeComul k (Fin 2)) =
      FreeAlgebra.lift k (fun i => (2 : k) • ![a, b] i) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp [freeComul, two_smul]
  have h1 := congrArg (fun f => f (GradedCompletion.component
    (FreeAlgebra.gradedPart k (Fin 2)) d Φ)) hD
  simp only [AlgHom.comp_apply] at h1
  rw [lift_smul_of_mem_gradedPart _ _ (GradedCompletion.component_mem d Φ),
    hΦ.comul_component d, map_sum] at h1
  simp only [coeff_eval]
  rw [← h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Algebra.TensorProduct.lift_tmul]

/-- A Drinfeld associator takes the value `1` on commuting elements: `Φ(a, b) = 1` whenever
`a b = b a`.  By induction on the degree `d ≥ 2`, the terms between the two ends of
`2 ^ d u d = ∑_{i + j = d} u i u j` vanish, the term of degree one being zero, so that
`(2 ^ d - 2) u d = 0`. -/
theorem eval_eq_one_of_commute {μ : k} {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h : IsDrinfeldAssociator μ Φ) {a b : S} (hab : Commute a b) : eval Φ a b = 1 := by
  have h0 : coeff 0 (eval Φ a b) = 1 := by
    rw [coeff_eval, h.groupLike.component_zero, map_one]
  have key : ∀ d, 0 < d → coeff d (eval Φ a b) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases d with _ | _ | n
      · exact absurd hd (lt_irrefl 0)
      · rw [coeff_eval, component_one_of_isDrinfeldAssociator h, map_zero]
      · have h2 := two_pow_smul_coeff_eval h.groupLike hab (n + 1 + 1)
        rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', h0, one_mul,
          mul_one, Finset.sum_eq_zero, add_zero] at h2
        · have hq : ((2 : ℚ) ^ (n + 1 + 1) - 2) ≠ 0 := by
            have h3 : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
            rw [pow_succ, pow_succ]
            linarith
          have hu : IsUnit ((2 : k) ^ (n + 1 + 1) - 2) := by
            have h4 := (IsUnit.mk0 _ hq).map (algebraMap ℚ k)
            rwa [map_sub, map_pow, map_ofNat] at h4
          refine hu.smul_eq_zero.1 ?_
          rw [sub_smul, h2, two_smul, sub_self]
        · intro p hp
          rw [Finset.mem_antidiagonal] at hp
          rw [ih (p.1 + 1) (by omega) (by omega), zero_mul]
  ext d
  rcases d with _ | d
  · rw [h0, coeff_one, if_pos rfl]
  · rw [key _ d.succ_pos, coeff_one, if_neg d.succ_ne_zero]

/-- A Drinfeld associator is trivial when one variable is put to zero: `Φ(a, 0) = 1`. -/
theorem eval_zero_right {μ : k} {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h : IsDrinfeldAssociator μ Φ) (a : S) : eval Φ a 0 = 1 :=
  eval_eq_one_of_commute h (Commute.zero_right a)

/-- A Drinfeld associator is trivial when one variable is put to zero: `Φ(0, b) = 1`. -/
theorem eval_zero_left {μ : k} {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h : IsDrinfeldAssociator μ Φ) (b : S) : eval Φ 0 b = 1 :=
  eval_eq_one_of_commute h (Commute.zero_left b)

/-- The term of degree two of a Drinfeld associator is a multiple of the commutator `[A, B]`:
it vanishes on commuting values of the variables. -/
theorem exists_component_two_eq_smul_comm {μ : k}
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} (h : IsDrinfeldAssociator μ Φ) :
    ∃ γ : k, GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 2 Φ =
      γ • (FreeAlgebra.ι k (0 : Fin 2) * FreeAlgebra.ι k 1 -
        FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0) := by
  have hmem : GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 2 Φ ∈
      Submodule.span k (Set.range fun p : Fin 2 × Fin 2 =>
        FreeAlgebra.ι k p.1 * FreeAlgebra.ι k p.2) := by
    have h2 := GradedCompletion.component_mem 2 Φ
    rw [FreeAlgebra.gradedPart, pow_two, Submodule.span_mul_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hc
  have hv : ∀ a b : k, c (0, 0) * (a * a) + c (0, 1) * (a * b) +
      (c (1, 0) * (b * a) + c (1, 1) * (b * b)) = 0 := by
    intro a b
    have h1 := congrArg (coeff 2) (eval_eq_one_of_commute h (Commute.all a b))
    rw [coeff_eval, ← hc, coeff_one, if_neg (by decide)] at h1
    simpa using h1
  have h00 := hv 1 0
  have h11 := hv 0 1
  have h01 := hv 1 1
  simp only [mul_one, mul_zero, add_zero, zero_add] at h00 h11 h01
  refine ⟨c (0, 1), ?_⟩
  have h10 : c (1, 0) = -c (0, 1) := by linear_combination h01 - h00 - h11
  rw [← hc, h00, h11, h10]
  simp only [zero_smul, zero_add, add_zero, neg_smul, smul_sub]
  abel

/-- The hexagon relation of a Drinfeld associator holds for any two elements `a`, `b` of any
algebra, with `c = -a - b`:
`exp(μ a / 2) Φ(c, a) exp(μ c / 2) Φ(b, c) exp(μ b / 2) Φ(a, b) = 1`. -/
theorem hexagon_eval {μ : k} {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h : IsDrinfeldAssociator μ Φ) (a b : S) :
    expSeries ((2⁻¹ : ℚ) • μ) a * eval Φ (-a - b) a * expSeries ((2⁻¹ : ℚ) • μ) (-a - b) *
      eval Φ b (-a - b) * expSeries ((2⁻¹ : ℚ) • μ) b * eval Φ a b = 1 := by
  have key := congrArg (PowerSeries.map (FreeAlgebra.lift k ![a, b]).toRingHom) h.hexagon
  simpa only [map_mul, map_one, map_eval, Associator.map_expSeries, map_sub, map_neg,
    FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using key

omit [Algebra ℚ k] [Algebra k S] in
/-- The terms of degree at most two of a product of two series with constant term `1`. -/
theorem coeff_low_mul {f g : PowerSeries S} {u v u' v' : S}
    (hf : coeff 0 f = 1 ∧ coeff 1 f = u ∧ coeff 2 f = v)
    (hg : coeff 0 g = 1 ∧ coeff 1 g = u' ∧ coeff 2 g = v') :
    coeff 0 (f * g) = 1 ∧ coeff 1 (f * g) = u + u' ∧ coeff 2 (f * g) = v + u * u' + v' := by
  obtain ⟨hf0, hf1, hf2⟩ := hf
  obtain ⟨hg0, hg1, hg2⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · simp [coeff_mul, hf0, hg0]
  · simp [coeff_mul, Finset.Nat.antidiagonal_succ, hf0, hg0, hf1, hg1, add_comm]
  · simp [coeff_mul, Finset.Nat.antidiagonal_succ, hf0, hg0, hf1, hg1, hf2, hg2]
    abel

/-- The terms of degree at most two of `exp(e a T)`. -/
theorem coeff_low_expSeries (e : k) (a : S) :
    coeff 0 (expSeries e a) = 1 ∧ coeff 1 (expSeries e a) = e • a ∧
      coeff 2 (expSeries e a) = (algebraMap ℚ k 2⁻¹ * e ^ 2) • a ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [coeff_expSeries]
  · simp [coeff_expSeries]
  · simp [coeff_expSeries]

/-- The terms of degree at most two of the value of a Drinfeld associator whose term of degree
two is `γ [A, B]`. -/
theorem coeff_low_eval {μ γ : k} {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h : IsDrinfeldAssociator μ Φ)
    (hγ : GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 2 Φ =
      γ • (FreeAlgebra.ι k (0 : Fin 2) * FreeAlgebra.ι k 1 -
        FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)) (a b : S) :
    coeff 0 (eval Φ a b) = 1 ∧ coeff 1 (eval Φ a b) = 0 ∧
      coeff 2 (eval Φ a b) = γ • (a * b - b * a) := by
  refine ⟨coeff_zero_eval h a b, ?_, ?_⟩
  · rw [coeff_eval, component_one_of_isDrinfeldAssociator h, map_zero]
  · rw [coeff_eval, hγ]
    simp

/-- The term of degree two of a Drinfeld associator with parameter `μ` is `(μ² / 24) [A, B]`:
it is a multiple `γ [A, B]` of the commutator, and the terms of degree two of the hexagon
relation add up to `(3 γ - μ² / 8) [A, B]`. -/
theorem component_two_of_isDrinfeldAssociator {μ : k}
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} (h : IsDrinfeldAssociator μ Φ) :
    GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 2 Φ =
      ((24⁻¹ : ℚ) • μ ^ 2) • (FreeAlgebra.ι k (0 : Fin 2) * FreeAlgebra.ι k 1 -
        FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0) := by
  obtain ⟨γ, hγ⟩ := exists_component_two_eq_smul_comm h
  have hE := fun a : Matrix (Fin 2) (Fin 2) k => coeff_low_expSeries ((2⁻¹ : ℚ) • μ) a
  have hΦ := fun a b : Matrix (Fin 2) (Fin 2) k => coeff_low_eval h hγ a b
  have h6 := (coeff_low_mul (coeff_low_mul (coeff_low_mul (coeff_low_mul (coeff_low_mul
    (hE !![0, 1; 0, 0]) (hΦ (-!![0, 1; 0, 0] - !![0, 0; 1, 0]) !![0, 1; 0, 0]))
    (hE (-!![0, 1; 0, 0] - !![0, 0; 1, 0])))
    (hΦ !![0, 0; 1, 0] (-!![0, 1; 0, 0] - !![0, 0; 1, 0])))
    (hE !![0, 0; 1, 0])) (hΦ !![0, 1; 0, 0] !![0, 0; 1, 0])).2.2
  rw [hexagon_eval h, coeff_one, if_neg (by decide)] at h6
  have h00 := congrFun (congrFun h6 0) 0
  simp [pow_two] at h00
  simp only [← pow_two, ← Algebra.smul_def] at h00
  have hγ' : γ = (24⁻¹ : ℚ) • μ ^ 2 := by
    linear_combination (norm := module) (-(3⁻¹ : ℚ)) • h00
  rw [hγ, hγ']

end Consequences

end Associator.DrinfeldSanity
