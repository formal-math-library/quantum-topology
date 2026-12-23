import Canon.KZ.Equations
import Canon.Lemmas.KZ.LegCalculus
import Canon.Lie.InvariantTensor.Sanity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Tests for the Knizhnik–Zamolodchikov equations

* The partial derivatives of a solution exist and are the ones the equations give; the solutions
  on a region form a vector space, restrict to open parts of the region, and for a tensor power
  with a finite basis they are the functions with analytic coordinates that satisfy the equations
  coordinate by coordinate.
* A region consists of configurations of distinct points: there is no solution on all of `ℂ^n`
  for `n ≥ 2`, nor on a set that is not open.
* A solution followed along a path of its region is a horizontal section along the path, in the
  sense of `KZ.IsHorizontal`.
* The system is equivariant for the symmetric group: permuting the variables and the tensor
  factors together carries solutions to solutions.
* Two points: `(z₀ - z₁) ^ p • T` is a solution exactly when `T` is an eigenvector of
  `(ħ/2πi) t₀₁` and of `(ħ/2πi) t₁₀` with eigenvalue `p`.
* `gl₂` with the tensor `∑ E_ij ⊗ E_ji`, acting on `ℂ² ⊗ ℂ²` by the exchange of the factors:
  `(z₀ - z₁) ^ p e_c ⊗ e_c` is a solution exactly for `ħ = 2πi p`, and
  `(z₀ - z₁) ^ p (e₀ ⊗ e₁ - e₁ ⊗ e₀)` exactly for `ħ = -2πi p`.
* Three points, where each equation has two terms: `(z₀ - z₁)(z₀ - z₂)(z₁ - z₂) e₀ ⊗ e₀ ⊗ e₀` is
  a solution for `ħ = 2πi` on all configurations of three distinct points.
* A function that is not analytic is not a solution, even for `ħ = 0`.
* A tensor that is not symmetric: for `t = E₀₀ ⊗ (E₀₀ + E₁₀)` the first leg acts on the factor of
  the variable of the equation.
-/

namespace KZ

open scoped TensorProduct

/-- The configurations of `n` distinct points form an open set of `ℂ^n`. -/
theorem isOpen_setOf_injective (n : ℕ) : IsOpen {z : Fin n → ℂ | Function.Injective z} := by
  have e : {z : Fin n → ℂ | Function.Injective z} =
      ⋂ a : Fin n, ⋂ b : Fin n, {z | a ≠ b → z a ≠ z b} := by
    ext z
    simp only [Set.mem_iInter]
    exact ⟨fun h a b hab e => hab (h e), fun h a b e => by_contra fun hab => h a b hab e⟩
  rw [e]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  by_cases hab : a = b
  · simp [hab]
  · simp only [ne_eq, hab, not_false_eq_true, forall_const]
    exact isOpen_ne_fun (continuous_apply a) (continuous_apply b)

section General

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- The partial derivatives of a solution exist: read through a linear functional, a solution has
in each variable the complex derivative that the equations give. -/
theorem IsSolutionOn.hasDerivAt {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ⨂[ℂ]^n V} (h : IsSolutionOn V ħ t U F) (φ : Module.Dual ℂ (⨂[ℂ]^n V))
    {z : Fin n → ℂ} (hz : z ∈ U) (a : Fin n) :
    HasDerivAt (fun w => φ (F (Function.update z a w)))
      (φ ((ħ / (2 * Real.pi * Complex.I)) •
        ∑ b ∈ Finset.univ.erase a, (z a - z b)⁻¹ • leg V t a b (F z))) (z a) := by
  have h1 : DifferentiableAt ℂ (fun z => φ (F z)) (Function.update z a (z a)) := by
    rw [Function.update_eq_self]
    exact ((h.2.2 φ).1 z hz).differentiableAt
  have h2 : DifferentiableAt ℂ (fun w => φ (F (Function.update z a w))) (z a) :=
    h1.comp (z a) (hasDerivAt_update z a (z a)).differentiableAt
  rw [← (h.2.2 φ).2 z hz a]
  exact h2.hasDerivAt

/-- A function is a solution exactly when it is analytic on an open set of configurations of
distinct points and has there the partial derivatives that the equations give. -/
theorem isSolutionOn_iff_hasDerivAt (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (U : Set (Fin n → ℂ))
    (F : (Fin n → ℂ) → ⨂[ℂ]^n V) :
    IsSolutionOn V ħ t U F ↔ IsOpen U ∧ (∀ z ∈ U, ∀ a b, a ≠ b → z a ≠ z b) ∧
      ∀ φ : Module.Dual ℂ (⨂[ℂ]^n V), AnalyticOnNhd ℂ (fun z => φ (F z)) U ∧
        ∀ z ∈ U, ∀ a : Fin n, HasDerivAt (fun w => φ (F (Function.update z a w)))
          (φ ((ħ / (2 * Real.pi * Complex.I)) •
            ∑ b ∈ Finset.univ.erase a, (z a - z b)⁻¹ • leg V t a b (F z))) (z a) := by
  constructor
  · intro h
    exact ⟨h.1, fun z hz a b hab e => hab (h.2.1 z hz e),
      fun φ => ⟨(h.2.2 φ).1, fun z hz a => h.hasDerivAt V φ hz a⟩⟩
  · rintro ⟨hU, hinj, h⟩
    exact ⟨hU, fun z hz a b e => by_contra fun hab => hinj z hz a b hab e,
      fun φ => ⟨(h φ).1, fun z hz a => ((h φ).2 z hz a).deriv⟩⟩

variable {V}

/-- No function is a solution on all of `ℂ^n` for `n ≥ 2`: the points of the region are
configurations of distinct points. -/
theorem IsSolutionOn.le_one_of_univ {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {F : (Fin n → ℂ) → ⨂[ℂ]^n V}
    (h : IsSolutionOn V ħ t Set.univ F) : n ≤ 1 := by
  by_contra hn
  have h2 : 1 < n := Nat.lt_of_not_le hn
  have e := h.2.1 (fun _ => 0) (Set.mem_univ _) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, h2⟩) rfl
  simp [Fin.ext_iff] at e

/-- A solution on a region is a solution on every open part of it. -/
theorem IsSolutionOn.mono {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {U U' : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ⨂[ℂ]^n V} (h : IsSolutionOn V ħ t U F) (hU' : IsOpen U') (hs : U' ⊆ U) :
    IsSolutionOn V ħ t U' F :=
  ⟨hU', fun z hz => h.2.1 z (hs hz),
    fun φ => ⟨((h.2.2 φ).1).mono hs, fun z hz a => (h.2.2 φ).2 z (hs hz) a⟩⟩

/-- The zero function is a solution on every open set of configurations of distinct points. -/
theorem isSolutionOn_zero_iff (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (U : Set (Fin n → ℂ)) :
    IsSolutionOn V ħ t U (fun _ => 0) ↔ IsOpen U ∧ ∀ z ∈ U, Function.Injective z := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hU, hinj⟩
    refine ⟨hU, hinj, fun φ => ⟨?_, fun z hz a => ?_⟩⟩
    · simp only [map_zero]
      exact analyticOnNhd_const
    · simp

/-- The solutions on a region form a vector space: sums. -/
theorem IsSolutionOn.add {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {U : Set (Fin n → ℂ)}
    {F G : (Fin n → ℂ) → ⨂[ℂ]^n V} (hF : IsSolutionOn V ħ t U F) (hG : IsSolutionOn V ħ t U G) :
    IsSolutionOn V ħ t U (fun z => F z + G z) := by
  refine ⟨hF.1, hF.2.1, fun φ => ⟨?_, fun z hz a => ?_⟩⟩
  · simp only [map_add]
    exact ((hF.2.2 φ).1).add ((hG.2.2 φ).1)
  · have key := (hF.hasDerivAt V φ hz a).add (hG.hasDerivAt V φ hz a)
    simp only [map_add, smul_add, Finset.sum_add_distrib]
    exact key.deriv

/-- The solutions on a region form a vector space: multiples. -/
theorem IsSolutionOn.smul {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ⨂[ℂ]^n V} (hF : IsSolutionOn V ħ t U F) (c : ℂ) :
    IsSolutionOn V ħ t U (fun z => c • F z) := by
  refine ⟨hF.1, hF.2.1, fun φ => ⟨?_, fun z hz a => ?_⟩⟩
  · simp only [map_smul, smul_eq_mul]
    exact analyticOnNhd_const.mul (hF.2.2 φ).1
  · have key := (hF.hasDerivAt V φ hz a).const_mul c
    simp only [map_smul, smul_eq_mul, map_sum, Finset.mul_sum] at key ⊢
    rw [key.deriv]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- When the tensor power has a finite basis, as it has for `V` of finite dimension, a function
is a solution exactly when its coordinates in the basis are analytic and the equations hold
coordinate by coordinate: the usual meaning of an analytic solution. -/
theorem isSolutionOn_iff_basis {ι : Type*} [Fintype ι] (β : Module.Basis ι ℂ (⨂[ℂ]^n V)) (ħ : ℂ)
    (t : 𝔤 ⊗[ℂ] 𝔤) (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → ⨂[ℂ]^n V) :
    IsSolutionOn V ħ t U F ↔ IsOpen U ∧ (∀ z ∈ U, Function.Injective z) ∧
      ∀ i : ι, AnalyticOnNhd ℂ (fun z => β.repr (F z) i) U ∧
        ∀ z ∈ U, ∀ a : Fin n, HasDerivAt (fun w => β.repr (F (Function.update z a w)) i)
          (β.repr ((ħ / (2 * Real.pi * Complex.I)) •
            ∑ b ∈ Finset.univ.erase a, (z a - z b)⁻¹ • leg V t a b (F z)) i) (z a) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun i => ⟨(h.2.2 (β.coord i)).1,
      fun z hz a => h.hasDerivAt V (β.coord i) hz a⟩⟩
  · rintro ⟨hU, hinj, h⟩
    have key : ∀ (φ : Module.Dual ℂ (⨂[ℂ]^n V)) (x : ⨂[ℂ]^n V),
        φ x = ∑ i, β.repr x i * φ (β i) := fun φ x => by
      conv_lhs => rw [← β.sum_repr x]
      simp only [map_sum, map_smul, smul_eq_mul]
    refine ⟨hU, hinj, fun φ => ⟨?_, fun z hz a => ?_⟩⟩
    · rw [show (fun z => φ (F z)) = fun z => ∑ i, β.repr (F z) i * φ (β i) from
        funext fun z => key φ (F z)]
      exact Finset.analyticOnNhd_fun_sum _ fun i _ => ((h i).1).mul analyticOnNhd_const
    · rw [show (fun w => φ (F (Function.update z a w))) =
          fun w => ∑ i, β.repr (F (Function.update z a w)) i * φ (β i) from
        funext fun w => key φ _, key φ (_ • _)]
      exact (HasDerivAt.fun_sum fun i _ => ((h i).2 z hz a).mul_const (φ (β i))).deriv

/-- A solution, followed along a differentiable path in its region, is a horizontal section of
the Knizhnik–Zamolodchikov equations along the path. -/
theorem IsSolutionOn.isHorizontal {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ⨂[ℂ]^n V} (h : IsSolutionOn V ħ t U F) (γ : ℝ → Fin n → ℂ)
    (hγ : ∀ s, γ s ∈ U) (hd : ∀ s, DifferentiableAt ℝ γ s) :
    IsHorizontal V ħ t γ fun s => F (γ s) := by
  intro φ s
  have hz := hγ s
  have hA : HasFDerivAt (fun z => φ (F z)) (fderiv ℂ (fun z => φ (F z)) (γ s)) (γ s) :=
    ((h.2.2 φ).1 _ hz).differentiableAt.hasFDerivAt
  have h1 := (hA.restrictScalars ℝ).comp_hasDerivAt s (hd s).hasDerivAt
  have hderiv : ∀ a, deriv (fun u => γ u a) s = deriv γ s a := fun a =>
    ((hasDerivAt_pi.1 (hd s).hasDerivAt) a).deriv
  have hpart : ∀ a, fderiv ℂ (fun z => φ (F z)) (γ s) (Pi.single a 1) =
      φ ((ħ / (2 * Real.pi * Complex.I)) •
        ∑ b ∈ Finset.univ.erase a, (γ s a - γ s b)⁻¹ • leg V t a b (F (γ s))) := fun a => by
    have hA' : HasFDerivAt (fun z => φ (F z)) (fderiv ℂ (fun z => φ (F z)) (γ s))
        (Function.update (γ s) a (γ s a)) := by
      rw [Function.update_eq_self]
      exact hA
    exact (hA'.comp_hasDerivAt (γ s a) (hasDerivAt_update (γ s) a (γ s a))).unique
      (h.hasDerivAt V φ hz a)
  have hval : (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ (fun z => φ (F z)) (γ s)))
      (deriv γ s) = φ (ħ • pathOperator V t γ s (F (γ s))) := by
    rw [ContinuousLinearMap.coe_restrictScalars']
    conv_lhs => rw [pi_eq_sum_univ' (deriv γ s)]
    simp only [map_sum, map_smul, hpart, smul_eq_mul, pathOperator, LinearMap.sum_apply,
      LinearMap.smul_apply, Fintype.sum_prod_type, pathCoeff, hderiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_erase (Finset.univ : Finset (Fin n)) (a := a) (by simp)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have hz' : γ s a - γ s b ≠ 0 := sub_ne_zero.2 fun e => hab (h.2.1 _ hz e)
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [if_neg hab]
    field_simp
  rw [hval] at h1
  exact h1

/-- The system is equivariant for the symmetric group: permuting the variables and the tensor
factors together carries a solution to a solution. -/
theorem IsSolutionOn.perm {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ⨂[ℂ]^n V} (h : IsSolutionOn V ħ t U F) (σ : Equiv.Perm (Fin n)) :
    IsSolutionOn V ħ t {z | z ∘ σ ∈ U}
      (fun z => PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ (F (z ∘ σ))) := by
  have hcont : Continuous fun z : Fin n → ℂ => z ∘ σ :=
    continuous_pi fun i => continuous_apply (σ i)
  refine (isSolutionOn_iff_hasDerivAt V _ _ _ _).2 ⟨h.1.preimage hcont, fun z hz a b hab => ?_,
    fun φ => ⟨fun z hz => ?_, fun z hz a => ?_⟩⟩
  · exact fun e => hab (((Function.Injective.of_comp_iff' z σ.bijective).1 (h.2.1 _ hz)) e)
  · have hL : AnalyticAt ℂ (fun z : Fin n → ℂ => z ∘ σ) z :=
      (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin n => ℂ) (σ i))).analyticAt z
    exact ((h.2.2 (φ ∘ₗ (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ).toLinearMap)).1 _
      hz).comp_of_eq hL rfl
  · have h1 := h.hasDerivAt V (φ ∘ₗ (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ).toLinearMap)
      hz (σ.symm a)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_smul, map_sum,
      reindex_leg, Equiv.apply_symm_apply, ← Function.update_comp_equiv] at h1
    have e : ∑ j ∈ Finset.univ.erase (σ.symm a), (z a - z (σ j))⁻¹ • φ (leg V t a (σ j)
        (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ (F (z ∘ σ)))) =
        ∑ b ∈ Finset.univ.erase a, (z a - z b)⁻¹ • φ (leg V t a b
          (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ (F (z ∘ σ)))) :=
      Finset.sum_equiv σ (fun j => by simp [Equiv.eq_symm_apply]) fun j _ => rfl
    simp only [map_smul, map_sum]
    rw [← e]
    exact h1

end General

section TwoPoints

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- The configurations of two distinct points form an open set. -/
theorem isOpen_setOf_zero_ne_one : IsOpen {z : Fin 2 → ℂ | z 0 ≠ z 1} :=
  isOpen_ne_fun (continuous_apply 0) (continuous_apply 1)

/-- For two points, a function `(z₀ - z₁) ^ p • T`, with `p` an integer and `T` a fixed tensor, is
a solution of the Knizhnik–Zamolodchikov equations on the configurations of two distinct points
exactly when `T` is an eigenvector of `(ħ/2πi) t₀₁` and of `(ħ/2πi) t₁₀` with eigenvalue `p`. -/
theorem isSolutionOn_zpow_smul_iff (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (p : ℤ) (T : ⨂[ℂ]^2 V) :
    IsSolutionOn V ħ t {z : Fin 2 → ℂ | z 0 ≠ z 1} (fun z => (z 0 - z 1) ^ p • T) ↔
      (p : ℂ) • T = (ħ / (2 * Real.pi * Complex.I)) • leg V t 0 1 T ∧
        (p : ℂ) • T = (ħ / (2 * Real.pi * Complex.I)) • leg V t 1 0 T := by
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have f0 : ∀ (z : Fin 2 → ℂ) (φ : Module.Dual ℂ (⨂[ℂ]^2 V)),
      (fun w => φ ((Function.update z 0 w 0 - Function.update z 0 w 1) ^ p • T)) =
        fun w => φ ((w - z 1) ^ p • T) := fun z φ => by
    funext w
    simp
  have f1 : ∀ (z : Fin 2 → ℂ) (φ : Module.Dual ℂ (⨂[ℂ]^2 V)),
      (fun w => φ ((Function.update z 1 w 0 - Function.update z 1 w 1) ^ p • T)) =
        fun w => φ ((z 0 - w) ^ p • T) := fun z φ => by
    funext w
    simp
  have r0 : ∀ z : Fin 2 → ℂ, z 0 ≠ z 1 →
      (ħ / (2 * Real.pi * Complex.I)) • ∑ b ∈ (Finset.univ : Finset (Fin 2)).erase 0,
        (z 0 - z b)⁻¹ • leg V t 0 b ((z 0 - z 1) ^ p • T) =
      (z 0 - z 1) ^ (p - 1) • (ħ / (2 * Real.pi * Complex.I)) • leg V t 0 1 T := fun z hz => by
    rw [e0, Finset.sum_singleton, map_smul, smul_smul, smul_smul, smul_smul,
      zpow_sub_one₀ (sub_ne_zero.2 hz)]
    congr 1
    ring
  have r1 : ∀ z : Fin 2 → ℂ, z 0 ≠ z 1 →
      (ħ / (2 * Real.pi * Complex.I)) • ∑ b ∈ (Finset.univ : Finset (Fin 2)).erase 1,
        (z 1 - z b)⁻¹ • leg V t 1 b ((z 0 - z 1) ^ p • T) =
      (-(z 0 - z 1) ^ (p - 1)) • (ħ / (2 * Real.pi * Complex.I)) • leg V t 1 0 T := fun z hz => by
    rw [e1, Finset.sum_singleton, map_smul, smul_smul, smul_smul, smul_smul,
      zpow_sub_one₀ (sub_ne_zero.2 hz), ← neg_sub (z 0) (z 1), inv_neg]
    congr 1
    ring
  have hne : ∀ z : Fin 2 → ℂ, z 0 ≠ z 1 → (z 0 - z 1) ^ (p - 1) ≠ 0 := fun z hz =>
    zpow_ne_zero _ (sub_ne_zero.2 hz)
  constructor
  · intro h
    have hz : (![1, 0] : Fin 2 → ℂ) 0 ≠ (![1, 0] : Fin 2 → ℂ) 1 := by simp
    constructor
    · refine IteratedIntegral.eq_of_forall_dual_apply_eq fun φ => ?_
      have h1 := h.hasDerivAt V φ hz 0
      rw [f0, r0 _ hz] at h1
      have h2 := hasDerivAt_dual_sub_zpow_smul φ T ((![1, 0] : Fin 2 → ℂ) 1) p hz
      have h3 := h2.unique h1
      simpa using h3
    · refine IteratedIntegral.eq_of_forall_dual_apply_eq fun φ => ?_
      have h1 := h.hasDerivAt V φ hz 1
      rw [f1, r1 _ hz] at h1
      have h2 := hasDerivAt_dual_const_sub_zpow_smul φ T ((![1, 0] : Fin 2 → ℂ) 0) p (Ne.symm hz)
      have h3 := h2.unique h1
      simpa using h3
  · rintro ⟨h01, h10⟩
    refine (isSolutionOn_iff_hasDerivAt V _ _ _ _).2 ⟨isOpen_setOf_zero_ne_one,
      fun z hz a b hab => ?_, fun φ => ⟨fun z hz => ?_, fun z hz a => ?_⟩⟩
    · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact hz | exact Ne.symm hz
    · have hz' : z 0 - z 1 ≠ 0 := sub_ne_zero.2 hz
      have h1 : AnalyticAt ℂ (fun z : Fin 2 → ℂ => z 0 - z 1) z :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt z).sub
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt z)
      have h2 : AnalyticAt ℂ (fun z : Fin 2 → ℂ => (z 0 - z 1) ^ p * φ T) z :=
        (h1.zpow (n := p) hz').mul analyticAt_const
      simpa only [map_smul, smul_eq_mul] using h2
    · fin_cases a
      · change HasDerivAt (fun w => φ ((Function.update z 0 w 0 - Function.update z 0 w 1) ^ p •
          T)) (φ ((ħ / (2 * Real.pi * Complex.I)) • ∑ b ∈ (Finset.univ : Finset (Fin 2)).erase 0,
            (z 0 - z b)⁻¹ • leg V t 0 b ((z 0 - z 1) ^ p • T))) (z 0)
        rw [f0, r0 z hz, ← h01, smul_smul, mul_comm]
        exact hasDerivAt_dual_sub_zpow_smul φ T (z 1) p hz
      · change HasDerivAt (fun w => φ ((Function.update z 1 w 0 - Function.update z 1 w 1) ^ p •
          T)) (φ ((ħ / (2 * Real.pi * Complex.I)) • ∑ b ∈ (Finset.univ : Finset (Fin 2)).erase 1,
            (z 1 - z b)⁻¹ • leg V t 1 b ((z 0 - z 1) ^ p • T))) (z 1)
        rw [f1, r1 z hz, ← h10, smul_smul, neg_mul, mul_comm]
        exact hasDerivAt_dual_const_sub_zpow_smul φ T (z 0) p (Ne.symm hz)

end TwoPoints

section Casimir

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The tensors `e_c ⊗ e_d` of `ℂ² ⊗ ℂ²` are not zero. -/
theorem tprod_single_pair_ne_zero (c d : Fin 2) :
    PiTensorProduct.tprod ℂ ![(Pi.single c 1 : Fin 2 → ℂ), Pi.single d 1] ≠ 0 := by
  intro h
  have h1 := congrArg (IteratedIntegral.coordProd 2 ![c, d]) h
  simp [IteratedIntegral.coordProd_tprod, Fin.prod_univ_two] at h1

/-- The antisymmetric tensor `e₀ ⊗ e₁ - e₁ ⊗ e₀` is not zero. -/
theorem tprod_single_pair_sub_ne_zero :
    PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1] -
      PiTensorProduct.tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1] ≠ 0 := by
  intro h
  have h1 := congrArg (IteratedIntegral.coordProd 2 ![0, 1]) h
  simp [IteratedIntegral.coordProd_tprod, Fin.prod_univ_two] at h1

/-- An example with the source's data: `𝔤 = gl₂` with the tensor `t = ∑ E_ij ⊗ E_ji`, which is
symmetric and invariant and acts on `ℂ² ⊗ ℂ²` by exchanging the factors, and two points. The
function `(z₀ - z₁) ^ p e_c ⊗ e_c` is a solution exactly for `ħ = 2πi p`: the factor `2πi` of
the equations is there. -/
theorem isSolutionOn_casimir_zpow_smul_iff (ħ : ℂ) (p : ℤ) (c : Fin 2) :
    IsSolutionOn (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) ħ
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ))
        {z : Fin 2 → ℂ | z 0 ≠ z 1}
        (fun z => (z 0 - z 1) ^ p • PiTensorProduct.tprod ℂ ![Pi.single c 1, Pi.single c 1]) ↔
      ħ = 2 * Real.pi * Complex.I * p := by
  rw [isSolutionOn_zpow_smul_iff, leg_casimir_zero_one_tprod, leg_casimir_one_zero_tprod, and_self]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · intro h
    have h1 := smul_left_injective ℂ (tprod_single_pair_ne_zero c c) h
    field_simp at h1
    rw [← h1]
    ring
  · rintro rfl
    congr 1
    field_simp

/-- The example is of the source's kind: the tensor `∑ E_ij ⊗ E_ji` of `gl₂` is symmetric and
invariant, the module `ℂ²` has finite dimension, and `(z₀ - z₁) ^ p e_c ⊗ e_c` is a solution for
`ħ = 2πi p` on the configurations of two distinct points. -/
theorem isSymmInvariantTensor_and_isSolutionOn_casimir (p : ℤ) (c : Fin 2) :
    LieAlgebra.IsSymmInvariantTensor ℂ
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ)) ∧
      FiniteDimensional ℂ (Fin 2 → ℂ) ∧
      IsSolutionOn (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) (2 * Real.pi * Complex.I * p)
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ))
        {z : Fin 2 → ℂ | z 0 ≠ z 1}
        (fun z => (z 0 - z 1) ^ p • PiTensorProduct.tprod ℂ ![Pi.single c 1, Pi.single c 1]) :=
  ⟨LieAlgebra.isSymmInvariantTensor_sum_single_tmul_single (Fin 2) ℂ, inferInstance,
    (isSolutionOn_casimir_zpow_smul_iff _ p c).2 rfl⟩

/-- On the antisymmetric tensor `e₀ ⊗ e₁ - e₁ ⊗ e₀` the exchange of the factors is `-1`, and
`(z₀ - z₁) ^ p (e₀ ⊗ e₁ - e₁ ⊗ e₀)` is a solution exactly for `ħ = -2πi p`: the operators `t_ab`
act on the values of the function. -/
theorem isSolutionOn_casimir_zpow_smul_sub_iff (ħ : ℂ) (p : ℤ) :
    IsSolutionOn (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) ħ
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ))
        {z : Fin 2 → ℂ | z 0 ≠ z 1}
        (fun z => (z 0 - z 1) ^ p • (PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1] -
          PiTensorProduct.tprod ℂ ![Pi.single 1 1, Pi.single 0 1])) ↔
      ħ = -(2 * Real.pi * Complex.I * p) := by
  rw [isSolutionOn_zpow_smul_iff, map_sub, map_sub, leg_casimir_zero_one_tprod,
    leg_casimir_zero_one_tprod, leg_casimir_one_zero_tprod, leg_casimir_one_zero_tprod, and_self,
    ← neg_sub (PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1])
      (PiTensorProduct.tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1]),
    smul_neg, ← neg_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · intro h
    have h1 := smul_left_injective ℂ tprod_single_pair_sub_ne_zero h
    field_simp at h1
    rw [← neg_eq_iff_eq_neg, ← h1]
    ring
  · rintro rfl
    congr 1
    field_simp

/-- The points of a region are distinct: the zero function is not a solution on all of `ℂ²`. -/
theorem not_isSolutionOn_univ_zero (ħ : ℂ) :
    ¬IsSolutionOn (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) ħ
      (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ))
      (Set.univ : Set (Fin 2 → ℂ)) (fun _ => 0) := fun h =>
  absurd h.le_one_of_univ (by decide)

/-- A region is open: the zero function is not a solution on a set of one configuration. -/
theorem not_isSolutionOn_singleton_zero (ħ : ℂ) :
    ¬IsSolutionOn (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) ħ
      (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ))
      ({![1, 0]} : Set (Fin 2 → ℂ)) (fun _ => 0) := by
  intro h
  have h1 : ({![1, 0]} : Set (Fin 2 → ℂ)) = ∅ ∨ ({![1, 0]} : Set (Fin 2 → ℂ)) = Set.univ :=
    isClopen_iff.1 ⟨isClosed_singleton, h.1⟩
  rcases h1 with h1 | h1
  · exact Set.singleton_ne_empty _ h1
  · have h2 : (0 : Fin 2 → ℂ) ∈ ({![1, 0]} : Set (Fin 2 → ℂ)) := h1 ▸ Set.mem_univ _
    have h3 := congrFun (Set.mem_singleton_iff.1 h2) 0
    simp at h3

/-- A solution is analytic: for `ħ = 0`, where the equations ask for partial derivatives zero,
the function `conj z₀ • e₀ ⊗ e₀` is not a solution, although the `deriv` of a function that is
not differentiable is zero. -/
theorem not_isSolutionOn_conj_smul :
    ¬IsSolutionOn (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) 0
      (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ))
      {z : Fin 2 → ℂ | z 0 ≠ z 1}
      (fun z => (starRingEnd ℂ) (z 0) •
        PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 0 1]) := by
  intro h
  have hz : (![1, 0] : Fin 2 → ℂ) 0 ≠ (![1, 0] : Fin 2 → ℂ) 1 := by simp
  have h1 := (h.hasDerivAt _ (IteratedIntegral.coordProd 2 ![0, 0]) hz 0).differentiableAt
  have e : (fun w : ℂ => IteratedIntegral.coordProd 2 ![0, 0]
      ((starRingEnd ℂ) (Function.update (![1, 0] : Fin 2 → ℂ) 0 w 0) •
        PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1])) =
      fun w : ℂ => (starRingEnd ℂ) w * 1 := by
    funext w
    simp [IteratedIntegral.coordProd_tprod]
  rw [e] at h1
  exact not_differentiableAt_conj_mul one_ne_zero _ h1

/-- Three points, where each equation has two terms: for `gl₂` with the tensor
`t = ∑ E_ij ⊗ E_ji`, which fixes `e₀ ⊗ e₀ ⊗ e₀` in each pair of factors, and for `ħ = 2πi`, the
function `(z₀ - z₁)(z₀ - z₂)(z₁ - z₂) e₀ ⊗ e₀ ⊗ e₀` is a solution on all configurations of three
distinct points. -/
theorem isSolutionOn_casimir_three :
    IsSolutionOn (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) (2 * Real.pi * Complex.I)
      (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ))
      {z : Fin 3 → ℂ | Function.Injective z}
      (fun z => ((z 0 - z 1) * (z 0 - z 2) * (z 1 - z 2)) •
        PiTensorProduct.tprod ℂ fun _ : Fin 3 => (Pi.single 0 1 : Fin 2 → ℂ)) := by
  have hκ : 2 * (Real.pi : ℂ) * Complex.I / (2 * Real.pi * Complex.I) = 1 :=
    div_self (by simp [Real.pi_ne_zero])
  have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have hproj : ∀ i : Fin 3, AnalyticOnNhd ℂ (fun z : Fin 3 → ℂ => z i)
      {z : Fin 3 → ℂ | Function.Injective z} := fun i z _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt z
  refine (isSolutionOn_iff_hasDerivAt _ _ _ _ _).2 ⟨isOpen_setOf_injective 3,
    fun z hz a b hab e => hab (hz e), fun φ => ⟨?_, fun z hz a => ?_⟩⟩
  · simp only [map_smul, smul_eq_mul]
    exact ((((hproj 0).sub (hproj 1)).mul ((hproj 0).sub (hproj 2))).mul
      ((hproj 1).sub (hproj 2))).mul analyticOnNhd_const
  · have h01 : z 0 - z 1 ≠ 0 := sub_ne_zero.2 fun e => absurd (hz e) (by decide)
    have h02 : z 0 - z 2 ≠ 0 := sub_ne_zero.2 fun e => absurd (hz e) (by decide)
    have h12 : z 1 - z 2 ≠ 0 := sub_ne_zero.2 fun e => absurd (hz e) (by decide)
    have h10 : z 1 - z 0 ≠ 0 := sub_ne_zero.2 fun e => absurd (hz e) (by decide)
    have h20 : z 2 - z 0 ≠ 0 := sub_ne_zero.2 fun e => absurd (hz e) (by decide)
    have h21 : z 2 - z 1 ≠ 0 := sub_ne_zero.2 fun e => absurd (hz e) (by decide)
    fin_cases a
    · simp only [Fin.zero_eta, hκ, one_smul, e0, Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide),
        map_add, map_smul, leg_casimir_tprod_const (show (0 : Fin 3) ≠ 1 by decide),
        leg_casimir_tprod_const (show (0 : Fin 3) ≠ 2 by decide), smul_eq_mul,
        Function.update_self, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
      have h := ((((hasDerivAt_id' (z 0)).sub_const (z 1)).fun_mul
        ((hasDerivAt_id' (z 0)).sub_const (z 2))).mul_const (z 1 - z 2)).mul_const
        (φ (PiTensorProduct.tprod ℂ fun _ : Fin 3 => (Pi.single 0 1 : Fin 2 → ℂ)))
      refine h.congr_deriv ?_
      field_simp
    · simp only [Fin.mk_one, hκ, one_smul, e1, Finset.sum_pair (show (0 : Fin 3) ≠ 2 by decide),
        map_add, map_smul, leg_casimir_tprod_const (show (1 : Fin 3) ≠ 0 by decide),
        leg_casimir_tprod_const (show (1 : Fin 3) ≠ 2 by decide), smul_eq_mul,
        Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
      have h := ((((hasDerivAt_id' (z 1)).const_sub (z 0)).mul_const (z 0 - z 2)).fun_mul
        ((hasDerivAt_id' (z 1)).sub_const (z 2))).mul_const
        (φ (PiTensorProduct.tprod ℂ fun _ : Fin 3 => (Pi.single 0 1 : Fin 2 → ℂ)))
      refine h.congr_deriv ?_
      field_simp
      ring
    · simp only [Fin.reduceFinMk, hκ, one_smul, e2,
        Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide),
        map_add, map_smul, leg_casimir_tprod_const (show (2 : Fin 3) ≠ 0 by decide),
        leg_casimir_tprod_const (show (2 : Fin 3) ≠ 1 by decide), smul_eq_mul,
        Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
        Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)]
      have h := ((((hasDerivAt_id' (z 2)).const_sub (z 0)).const_mul (z 0 - z 1)).fun_mul
        ((hasDerivAt_id' (z 2)).const_sub (z 1))).mul_const
        (φ (PiTensorProduct.tprod ℂ fun _ : Fin 3 => (Pi.single 0 1 : Fin 2 → ℂ)))
      refine h.congr_deriv ?_
      field_simp
      ring

end Casimir

section NonSymmetric

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- A tensor that is not symmetric shows which leg acts on which factor. For
`t = E₀₀ ⊗ (E₀₀ + E₁₀)` in `gl₂ ⊗ gl₂` and `ħ = 2πi` the function
`(z₀ - z₁) e₀ ⊗ e₀ + z₀ e₀ ⊗ e₁ - z₁ e₁ ⊗ e₀` is a solution: in the equation of the variable
`z_a` the first leg of `t` acts on the factor `a`. -/
theorem isSolutionOn_single_tmul_add :
    IsSolutionOn (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) (2 * Real.pi * Complex.I)
      (Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] (Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 0 (1 : ℂ)))
      {z : Fin 2 → ℂ | z 0 ≠ z 1}
      (fun z => (z 0 - z 1) • PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 0 1] +
        z 0 • PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1] -
        z 1 • PiTensorProduct.tprod ℂ ![Pi.single 1 1, Pi.single 0 1]) := by
  have hκ : 2 * (Real.pi : ℂ) * Complex.I / (2 * Real.pi * Complex.I) = 1 :=
    div_self (by simp [Real.pi_ne_zero])
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  obtain ⟨a1, a2, a3⟩ := leg_single_tmul_add_zero_one_tprod
  obtain ⟨b1, b2, b3⟩ := leg_single_tmul_add_one_zero_tprod
  have hproj : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun z : Fin 2 → ℂ => z i)
      {z : Fin 2 → ℂ | z 0 ≠ z 1} := fun i z _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z
  refine (isSolutionOn_iff_hasDerivAt _ _ _ _ _).2 ⟨isOpen_setOf_zero_ne_one,
    fun z hz a b hab => ?_, fun φ => ⟨?_, fun z hz a => ?_⟩⟩
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact hz | exact Ne.symm hz
  · simp only [map_add, map_sub, map_smul, smul_eq_mul]
    exact ((((hproj 0).sub (hproj 1)).mul analyticOnNhd_const).add
      ((hproj 0).mul analyticOnNhd_const)).sub ((hproj 1).mul analyticOnNhd_const)
  · have hz' : z 0 - z 1 ≠ 0 := sub_ne_zero.2 hz
    fin_cases a
    · simp only [Fin.zero_eta, hκ, one_smul, e0, Finset.sum_singleton, map_add, map_sub, map_smul,
        a1, a2, a3, smul_zero, add_zero, sub_zero, smul_eq_mul, Function.update_self,
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      rw [← mul_assoc, inv_mul_cancel₀ hz', one_mul]
      have h1 := ((((hasDerivAt_id (z 0)).sub_const (z 1)).mul_const
        (φ (PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1]))).add
        ((hasDerivAt_id (z 0)).mul_const
          (φ (PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1])))).sub_const
        (z 1 * φ (PiTensorProduct.tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1]))
      simpa using h1
    · simp only [Fin.mk_one, hκ, one_smul, e1, Finset.sum_singleton, map_add, map_sub, map_smul,
        b1, b2, b3, smul_zero, add_zero, sub_zero, smul_eq_mul, Function.update_self,
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      have h1 := ((((hasDerivAt_id (z 1)).const_sub (z 0)).mul_const
        (φ (PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1]))).add_const
        (z 0 * φ (PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1]))).fun_sub
        ((hasDerivAt_id (z 1)).mul_const
          (φ (PiTensorProduct.tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1])))
      have h2 : (z 1 - z 0)⁻¹ * ((z 0 - z 1) *
          (φ (PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1]) +
            φ (PiTensorProduct.tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1]))) =
          -1 * φ (PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1]) -
            1 * φ (PiTensorProduct.tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1]) := by
        have hz'' : z 1 - z 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
        field_simp
        ring
      rw [h2]
      simpa using h1

/-- With the legs of that tensor exchanged, `t = (E₀₀ + E₁₀) ⊗ E₀₀`, the same function is not a
solution. -/
theorem not_isSolutionOn_add_tmul_single :
    ¬IsSolutionOn (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) (2 * Real.pi * Complex.I)
      ((Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 0 (1 : ℂ)) ⊗ₜ[ℂ] Matrix.single 0 0 (1 : ℂ))
      {z : Fin 2 → ℂ | z 0 ≠ z 1}
      (fun z => (z 0 - z 1) • PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 0 1] +
        z 0 • PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1] -
        z 1 • PiTensorProduct.tprod ℂ ![Pi.single 1 1, Pi.single 0 1]) := by
  intro h
  have hκ : 2 * (Real.pi : ℂ) * Complex.I / (2 * Real.pi * Complex.I) = 1 :=
    div_self (by simp [Real.pi_ne_zero])
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  obtain ⟨b1, b2, b3⟩ := leg_single_tmul_add_one_zero_tprod
  have sw : ∀ u w : Fin 2 → ℂ, leg (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
      ((Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 0 (1 : ℂ)) ⊗ₜ[ℂ] Matrix.single 0 0 (1 : ℂ))
      0 1 (PiTensorProduct.tprod ℂ ![u, w]) = leg (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
      (Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] (Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 0 (1 : ℂ)))
      1 0 (PiTensorProduct.tprod ℂ ![u, w]) := fun u w => by
    rw [leg_tmul_zero_one_apply_tprod, leg_tmul_one_zero_apply_tprod]
  have hz : (![1, 0] : Fin 2 → ℂ) 0 ≠ (![1, 0] : Fin 2 → ℂ) 1 := by simp
  have h1 := h.hasDerivAt _ (IteratedIntegral.coordProd 2 ![0, 1]) hz 0
  simp only [hκ, one_smul, e0, Finset.sum_singleton, map_add, map_sub, map_smul, sw,
    b1, b2, b3, smul_zero, add_zero, sub_zero, smul_eq_mul, Function.update_self,
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    IteratedIntegral.coordProd_tprod, Fin.prod_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero, mul_one, add_zero, sub_zero,
    zero_add, inv_one] at h1
  exact one_ne_zero ((hasDerivAt_id (1 : ℂ)).unique h1)

end NonSymmetric

end KZ
