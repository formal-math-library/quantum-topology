/-
Cocycles of a representation in `SL₂(ℂ)` along which all traces are stationary.
-/
import Canon.Lemmas.CharacterVariety.Reducibility

/-!
# Cocycles along which all traces are stationary

A representation in `SL₂(ℂ)` without a common eigenvector spans the algebra of all matrices.  So a
cocycle along which the traces of all values are stationary comes from a derivation of this
algebra, which is inner: it is a coboundary.

## Main results

* `ComparisonTheorems.GoldmanBracket.eq_zero_of_forall_trace_mul_eq_zero`: the traces of the products
  with the values of the representation determine a matrix.
* `ComparisonTheorems.GoldmanBracket.exists_coboundary_of_trace_eq_zero`: the cocycle is a coboundary.
-/

open Matrix CharacterVariety

namespace ComparisonTheorems.GoldmanBracket

/-- A matrix whose products with `1`, `A`, `B` and `A B` have trace zero is zero when the
commutator of `A` and `B` has a trace other than `2`. -/
theorem eq_zero_of_trace_mul_eq_zero {A B : SpecialLinearGroup (Fin 2) ℂ}
    (h : (A * B * A⁻¹ * B⁻¹).1.trace ≠ 2) {X : Matrix (Fin 2) (Fin 2) ℂ} (h1 : X.trace = 0)
    (hA : (X * A.1).trace = 0) (hB : (X * B.1).trace = 0) (hAB : (X * (A.1 * B.1)).trace = 0) :
    X = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := of ![
    ![A.1 0 0 - A.1 1 1, A.1 1 0, A.1 0 1], ![B.1 0 0 - B.1 1 1, B.1 1 0, B.1 0 1],
    ![(A.1 * B.1) 0 0 - (A.1 * B.1) 1 1, (A.1 * B.1) 1 0, (A.1 * B.1) 0 1]]
  have hdA := A.2
  have hdB := B.2
  have hM : M.det ≠ 0 := fun h0 => h <| by
    have h2 : (A * B * A⁻¹ * B⁻¹).1 = A.1 * B.1 * A.1.adjugate * B.1.adjugate := by
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
        SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_inv]
    rw [h2]
    rw [det_fin_two] at hdA hdB
    simp only [M, det_fin_three, of_apply, cons_val, Matrix.mul_apply, Fin.sum_univ_two] at h0
    simp only [adjugate_fin_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    linear_combination -h0 + 2 * (B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0) * hdA + 2 * hdB
  have key : ∀ C : Matrix (Fin 2) (Fin 2) ℂ, (X * C).trace = 0 →
      (C 0 0 - C 1 1) * X 0 0 + C 1 0 * X 0 1 + C 0 1 * X 1 0 = 0 := fun C hC => by
    rw [trace_fin_two] at h1 hC
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hC
    linear_combination hC - C 1 1 * h1
  have h3 := Matrix.eq_zero_of_mulVec_eq_zero hM (v := ![X 0 0, X 0 1, X 1 0]) <| by
    ext i
    fin_cases i
    · simpa [M, mulVec, dotProduct, Fin.sum_univ_three] using key _ hA
    · simpa [M, mulVec, dotProduct, Fin.sum_univ_three] using key _ hB
    · simpa [M, mulVec, dotProduct, Fin.sum_univ_three] using key _ hAB
  have h00 : X 0 0 = 0 := congrFun h3 0
  have h01 : X 0 1 = 0 := congrFun h3 1
  have h10 : X 1 0 = 0 := congrFun h3 2
  rw [trace_fin_two, h00, zero_add] at h1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h1]

/-- For a representation in `SL₂(ℂ)` without a common eigenvector the traces of the products with
its values determine a matrix. -/
theorem eq_zero_of_forall_trace_mul_eq_zero {π : Type*} [Group π]
    {φ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hφ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (φ γ).1 *ᵥ v = t • v)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : ∀ γ, (X * (φ γ).1).trace = 0) : X = 0 := by
  rw [← forall_trace_commutator_eq_two_iff] at hφ
  push Not at hφ
  obtain ⟨a, b, hab⟩ := hφ
  refine eq_zero_of_trace_mul_eq_zero (A := φ a) (B := φ b) ?_ ?_ (hX a) (hX b) ?_
  · rwa [map_mul, map_mul, map_mul, map_inv, map_inv] at hab
  · have h := hX 1
    rwa [map_one, SpecialLinearGroup.coe_one, mul_one] at h
  · have h := hX (a * b)
    rwa [map_mul, SpecialLinearGroup.coe_mul] at h

/-- The values of a representation in `SL₂(ℂ)` without a common eigenvector span the matrices. -/
theorem span_range_eq_top {π : Type*} [Group π] {φ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hφ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (φ γ).1 *ᵥ v = t • v) :
    Submodule.span ℂ (Set.range fun γ => (φ γ).1) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let Y : Matrix (Fin 2) (Fin 2) ℂ := of fun i j => f (single j i 1)
  have hY : ∀ X, (Y * X).trace = f X := fun X => by
    conv_rhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, Matrix.trace, diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hs : single i j (X i j) = X i j • single i j (1 : ℂ) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, smul_eq_mul, mul_comm]
    rfl
  have h0 : Y = 0 := eq_zero_of_forall_trace_mul_eq_zero hφ fun γ => by
    rw [hY]
    exact hf (Submodule.subset_span ⟨γ, rfl⟩)
  exact hf0 (LinearMap.ext fun X => by rw [← hY, h0, zero_mul, trace_zero, LinearMap.zero_apply])

/-- A derivation of the algebra of matrices is inner. -/
theorem exists_derivation_eq_commutator {n : ℕ} {δ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℂ]
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hδ : ∀ X Y, δ (X * Y) = δ X * Y + X * δ Y) :
    ∃ Z, ∀ X, δ X = Z * X - X * Z := by
  refine ⟨∑ i, δ (single i 0 1) * single 0 i 1, fun X => ?_⟩
  have h1 : ∑ i : Fin (n + 1), single i 0 (1 : ℂ) * single 0 i 1 = 1 := by
    ext a b
    simp [Matrix.sum_apply, single_apply, one_apply, ite_and]
  have h2 : ∀ i, X * single i 0 1 = ∑ j, X j i • single j 0 1 := fun i => by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and]
  have h3 : ∀ j, single 0 j 1 * X = ∑ i, X j i • single 0 i 1 := fun j => by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and]
  rw [eq_sub_iff_add_eq]
  calc δ X + X * ∑ i, δ (single i 0 1) * single 0 i 1
      = ∑ i, δ (X * single i 0 1) * single 0 i 1 := by
        conv_lhs => rw [← mul_one (δ X), ← h1]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hδ, add_mul, mul_assoc, mul_assoc]
    _ = (∑ i, δ (single i 0 1) * single 0 i 1) * X := by
        simp only [h2, map_sum, map_smul, Finset.sum_mul, mul_assoc, h3, Finset.mul_sum,
          smul_mul_assoc, mul_smul_comm]
        exact Finset.sum_comm

/-- **Cocycles along which all traces are stationary.**  For a representation in `SL₂(ℂ)` without a
common eigenvector, a cocycle `u` with `tr (u γ * φ γ) = 0` for all `γ` is a coboundary. -/
theorem exists_coboundary_of_trace_eq_zero {π : Type*} [Group π]
    {φ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hφ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (φ γ).1 *ᵥ v = t • v)
    {u : π → Matrix (Fin 2) (Fin 2) ℂ} (hu : ∀ a b, u (a * b) = u a + (φ a).1 * u b * (φ a)⁻¹.1)
    (h : ∀ γ, (u γ * (φ γ).1).trace = 0) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 ∧ ∀ γ, u γ = X - (φ γ).1 * X * (φ γ)⁻¹.1 := by
  have hinv : ∀ a, (φ a)⁻¹.1 * (φ a).1 = 1 := fun a =>
    congrArg Subtype.val (inv_mul_cancel (φ a))
  have hinv' : ∀ a, (φ a).1 * (φ a)⁻¹.1 = 1 := fun a =>
    congrArg Subtype.val (mul_inv_cancel (φ a))
  let U : π → Matrix (Fin 2) (Fin 2) ℂ := fun γ => u γ * (φ γ).1
  have hφm : ∀ a b, (φ (a * b)).1 = (φ a).1 * (φ b).1 := fun a b => by
    rw [map_mul]
    rfl
  have hU : ∀ a b, U (a * b) = U a * (φ b).1 + (φ a).1 * U b := fun a b => by
    simp only [U]
    rw [hu, hφm, add_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (φ a)⁻¹.1, hinv, mul_one,
      mul_assoc _ (u b)]
  -- the values of the cocycle factor through the matrices
  let Φ : (π →₀ ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := Finsupp.linearCombination ℂ fun γ => (φ γ).1
  let Υ : (π →₀ ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := Finsupp.linearCombination ℂ U
  have hker : ∀ s, Φ s = 0 → Υ s = 0 := fun s hs =>
    eq_zero_of_forall_trace_mul_eq_zero hφ fun b => by
      have h1 : (traceLinearMap (Fin 2) ℂ ℂ).comp ((LinearMap.mulRight ℂ (φ b).1).comp Υ) +
          (traceLinearMap (Fin 2) ℂ ℂ).comp ((LinearMap.mulRight ℂ (U b)).comp Φ) = 0 := by
        refine Finsupp.lhom_ext fun a t => ?_
        have h2 : (U a * (φ b).1).trace + ((φ a).1 * U b).trace = 0 := by
          rw [← trace_add, ← hU]
          exact h _
        have h3 : t * (U a * (φ b).1).trace + t * ((φ a).1 * U b).trace = 0 := by
          rw [← mul_add, h2, mul_zero]
        simpa [Φ, Υ, Finsupp.linearCombination_single] using h3
      have h2 := LinearMap.congr_fun h1 s
      simpa [hs] using h2
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective Φ (by
    rw [Finsupp.range_linearCombination, span_range_eq_top hφ])
  let δ := Υ.comp σ
  have hδ : ∀ γ, δ (φ γ).1 = U γ := fun γ => by
    have h1 : Υ (σ (φ γ).1 - Finsupp.single γ 1) = 0 := hker _ <| by
      have h2 := LinearMap.congr_fun hσ (φ γ).1
      rw [LinearMap.comp_apply, LinearMap.id_apply] at h2
      rw [map_sub, h2, Finsupp.linearCombination_single, one_smul, sub_self]
    rw [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at h1
    exact h1
  have hspan := span_range_eq_top hφ
  have hδ1 : ∀ a Y, δ ((φ a).1 * Y) = δ (φ a).1 * Y + (φ a).1 * δ Y := fun a => by
    refine LinearMap.congr_fun (f := δ.comp (LinearMap.mulLeft ℂ (φ a).1))
      (g := LinearMap.mulLeft ℂ (δ (φ a).1) + (LinearMap.mulLeft ℂ (φ a).1).comp δ)
      (LinearMap.ext_on_range hspan fun b => ?_)
    show δ ((φ a).1 * (φ b).1) = δ (φ a).1 * (φ b).1 + (φ a).1 * δ (φ b).1
    rw [← hφm, hδ, hδ, hδ, hU]
  obtain ⟨Z, hZ⟩ := exists_derivation_eq_commutator (δ := δ) fun X Y =>
    LinearMap.congr_fun (f := δ.comp (LinearMap.mulRight ℂ Y))
      (g := (LinearMap.mulRight ℂ Y).comp δ + LinearMap.mulRight ℂ (δ Y))
      (LinearMap.ext_on_range hspan fun a => hδ1 a Y) X
  refine ⟨Z - (1 / 2 * Z.trace) • 1, ?_, fun γ => ?_⟩
  · rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  · have h1 : u γ * (φ γ).1 = Z * (φ γ).1 - (φ γ).1 * Z := (hδ γ).symm.trans (hZ _)
    have h2 : u γ = (Z * (φ γ).1 - (φ γ).1 * Z) * (φ γ)⁻¹.1 := by
      rw [← h1, mul_assoc, hinv', mul_one]
    rw [h2, sub_mul, mul_assoc Z, hinv', mul_one, mul_sub, sub_mul, mul_smul_comm, mul_one,
      smul_mul_assoc, hinv', sub_sub_sub_cancel_right]

end ComparisonTheorems.GoldmanBracket
