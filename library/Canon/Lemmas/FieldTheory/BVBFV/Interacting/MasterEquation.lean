/-
The classical master equation of BF and split Chern-Simons theory.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.CubicBracket
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The master equation of BF and split Chern–Simons theory

The Jacobi identity gives the classical master equation for both theories, for split
Chern–Simons theory with the invariance of the pairing and the duality of the two halves of the
basis.

* `BVBFV.satisfiesCME_bf`, `BVBFV.satisfiesCME_splitChernSimons`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

omit [DecidableEq ι] in
/-- The contraction of two structure constants is a double bracket. -/
theorem sum_repr_lie_mul (b : Module.Basis ι ℝ 𝔤) (m r : ι) (z : 𝔤) :
    ∑ i, b.repr ⁅b i, b r⁆ m * b.repr z i = b.repr ⁅z, b r⁆ m := by
  conv_rhs => rw [← b.sum_repr z]
  rw [sum_lie, map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [smul_lie, mul_comm]

/-- The `A`-derivative half of BF theory. -/
theorem derivativeHalf_bf_inl (b : Module.Basis ι ℝ 𝔤) (i : ι) (x y : ι ⊕ ι) :
    derivativeHalf n (fun t : ι × ι × ι => ![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2])
        (fun t => 2⁻¹ * b.repr ⁅b t.2.1, b t.2.2⁆ t.1) (Sum.inl i) x y =
      match x, y with
      | Sum.inr m, Sum.inl r =>
          ((n : ℤ) - 1).negOnePow * b.repr ⁅b i, b r⁆ m
      | _, _ => 0 := by
  have hs : ∀ m r, b.repr ⁅b r, b i⁆ m = -b.repr ⁅b i, b r⁆ m := fun m r => by
    rw [← lie_skew, map_neg]
    rfl
  rcases x with m' | m' <;> rcases y with r' | r' <;>
    simp [derivativeHalf, Fin.sum_univ_three, Fintype.sum_prod_type, ite_and,
      Fin.succAbove, leadSign, sortingSign, sortingParity, List.finRange, fieldDegree,
      Int.negOnePow_add, hs]
  ring

/-- The `B`-derivative half of BF theory. -/
theorem derivativeHalf_bf_inr (b : Module.Basis ι ℝ 𝔤) (i : ι) (x y : ι ⊕ ι) :
    derivativeHalf n (fun t : ι × ι × ι => ![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2])
        (fun t => 2⁻¹ * b.repr ⁅b t.2.1, b t.2.2⁆ t.1) (Sum.inr i) x y =
      match x, y with
      | Sum.inl j, Sum.inl k => 2⁻¹ * b.repr ⁅b j, b k⁆ i
      | _, _ => 0 := by
  rcases x with j' | j' <;> rcases y with k' | k' <;>
    simp [derivativeHalf, Fin.sum_univ_three, Fintype.sum_prod_type, ite_and,
      Fin.succAbove, leadSign, sortingSign, sortingParity, List.finRange, fieldDegree]

/-- **BF theory satisfies the master equation.** -/
theorem satisfiesCME_bf {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (b : Module.Basis ι ℝ 𝔤) :
    (Interaction.bf n M b).SatisfiesCME := by
  intro w x q v
  refine (sum_cubic_bracket (n := n) (ι := ι)
    (fun t : ι × ι × ι => ![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2])
    (fun t => 2⁻¹ * b.repr ⁅b t.2.1, b t.2.2⁆ t.1) w v).trans (mul_eq_zero_of_right _ ?_)
  refine sum_spreading_eq_zero_of_cyclic (n := n) w (fun a c d e => ∑ i,
    derivativeHalf n (fun t : ι × ι × ι => ![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2])
        (fun t => 2⁻¹ * b.repr ⁅b t.2.1, b t.2.2⁆ t.1) (Sum.inl i) a c *
      derivativeHalf n (fun t : ι × ι × ι => ![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2])
        (fun t => 2⁻¹ * b.repr ⁅b t.2.1, b t.2.2⁆ t.1) (Sum.inr i) d e)
    (fun x₀ x₁ x₂ x₃ => ?_) fun x₀ x₁ x₂ x₃ h => ?_
  · simp only [derivativeHalf_bf_inl, derivativeHalf_bf_inr]
    rcases x₀ with m | m <;> rcases x₁ with r | r <;> rcases x₂ with j | j <;>
      rcases x₃ with k | k <;>
      simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have e : ∀ r j k : ι, ∑ i, ((((n : ℤ) - 1).negOnePow : ℤ) : ℝ) * b.repr ⁅b i, b r⁆ m *
        (2⁻¹ * b.repr ⁅b j, b k⁆ i) = ((((n : ℤ) - 1).negOnePow : ℤ) : ℝ) * 2⁻¹ *
          b.repr ⁅⁅b j, b k⁆, b r⁆ m := fun r j k => by
      rw [← sum_repr_lie_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, e, e, ← mul_add, ← mul_add]
    refine mul_eq_zero_of_right _ ?_
    have hj : ⁅⁅b j, b k⁆, b r⁆ + ⁅⁅b k, b r⁆, b j⁆ + ⁅⁅b r, b j⁆, b k⁆ = 0 := by
      have := lie_jacobi (b r) (b j) (b k)
      rw [← lie_skew ⁅b j, b k⁆, ← lie_skew ⁅b k, b r⁆, ← lie_skew ⁅b r, b j⁆,
        ← neg_add, ← neg_add, this, neg_zero]
    simpa using DFunLike.congr_fun (congrArg b.repr hj) m
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp only [derivativeHalf_bf_inl, derivativeHalf_bf_inr]
    rcases x₀ with m | m <;> rcases x₁ with r | r <;> rcases x₂ with j | j <;>
      rcases x₃ with k | k <;> simp
    simp [fieldDegree] at h

/-- A left derivative of split Chern–Simons theory is three times the structure constant. -/
theorem derivativeHalf_splitChernSimons (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hsymm : ∀ x y, B x y = B y x)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (l x y : ι ⊕ ι) :
    derivativeHalf 2 (fun t : (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι) => ![t.1, t.2.1, t.2.2])
        (fun t => 6⁻¹ * B (e t.1) ⁅e t.2.1, e t.2.2⁆) l x y =
      2⁻¹ * B (e l) ⁅e x, e y⁆ := by
  have hd : ∀ a : ι ⊕ ι, fieldDegree 2 a = 1 := by rintro (_ | _) <;> rfl
  have h1 : B (e x) ⁅e l, e y⁆ = -B (e l) ⁅e x, e y⁆ := by
    rw [← hinv, ← hinv, ← lie_skew (e l) (e x), map_neg, LinearMap.neg_apply, neg_neg]
  have h2 : B (e x) ⁅e y, e l⁆ = B (e l) ⁅e x, e y⁆ := by
    rw [← hinv, hsymm]
  simp [-Fintype.sum_sum_type, derivativeHalf, Fin.sum_univ_three, Fintype.sum_prod_type, ite_and,
    Fin.succAbove, leadSign, sortingSign, sortingParity, List.finRange, hd, h1, h2,
    Int.negOnePow_add]
  ring

/-- The pairing of two vectors in a basis of two dual isotropic halves. -/
theorem bilin_eq_sum_dual (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (hsymm : ∀ x y, B x y = B y x)
    (hl : ∀ i j, B (e (Sum.inl i)) (e (Sum.inl j)) = 0)
    (hr : ∀ i j, B (e (Sum.inr i)) (e (Sum.inr j)) = 0)
    (hd : ∀ i j, B (e (Sum.inl i)) (e (Sum.inr j)) = if i = j then 1 else 0) (u v : 𝔤) :
    B u v = ∑ i, (B (e (Sum.inl i)) u * B (e (Sum.inr i)) v +
      B (e (Sum.inl i)) v * B (e (Sum.inr i)) u) := by
  have cl : ∀ i, B (e (Sum.inr i)) u = e.repr u (Sum.inl i) := fun i => by
    conv_lhs => rw [← e.sum_repr u, map_sum]
    simp [Fintype.sum_sum_type, hr, hsymm (e (Sum.inr i)) (e (Sum.inl _)), hd]
  have cr : ∀ i, B (e (Sum.inl i)) u = e.repr u (Sum.inr i) := fun i => by
    conv_lhs => rw [← e.sum_repr u, map_sum]
    simp [Fintype.sum_sum_type, hl, hd]
  conv_lhs => rw [← e.sum_repr u, LinearMap.BilinForm.sum_left, Fintype.sum_sum_type]
  simp only [LinearMap.BilinForm.smul_left, cl, cr]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Split Chern–Simons theory satisfies the master equation.** -/
theorem satisfiesCME_splitChernSimons {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hsymm : ∀ x y, B x y = B y x)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hl : ∀ i j, B (e (Sum.inl i)) (e (Sum.inl j)) = 0)
    (hr : ∀ i j, B (e (Sum.inr i)) (e (Sum.inr j)) = 0)
    (hd : ∀ i j, B (e (Sum.inl i)) (e (Sum.inr j)) = if i = j then 1 else 0) :
    (Interaction.splitChernSimons M B e).SatisfiesCME := by
  intro w x q v
  refine (sum_cubic_bracket (n := 2) (ι := ι)
    (fun t : (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι) => ![t.1, t.2.1, t.2.2])
    (fun t => 6⁻¹ * B (e t.1) ⁅e t.2.1, e t.2.2⁆) w v).trans (mul_eq_zero_of_right _ ?_)
  simp only [derivativeHalf_splitChernSimons B e hsymm hinv]
  set H : ι ⊕ ι → ι ⊕ ι → ι ⊕ ι → ι ⊕ ι → ℝ := fun p q r s =>
    ∑ i, 2⁻¹ * B (e (Sum.inl i)) ⁅e p, e q⁆ * (2⁻¹ * B (e (Sum.inr i)) ⁅e r, e s⁆) with hH
  set f : (ι ⊕ ι → ι ⊕ ι → ι ⊕ ι → ι ⊕ ι → ℝ) → (Fin 4 → Fin w.length) → ℝ := fun Φ τ =>
    if Function.Bijective τ then ((spreadSign 2 (w.get ∘ τ) τ : ℤ) : ℝ) *
      Φ (w.get (τ 0)) (w.get (τ 1)) (w.get (τ 2)) (w.get (τ 3)) else 0 with hf
  show ∑ τ, f H τ = 0
  let c : Fin 4 ≃ Fin 4 :=
    ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  let E : (Fin 4 → Fin w.length) ≃ (Fin 4 → Fin w.length) := c.symm.arrowCongr (Equiv.refl _)
  have hE : ∀ τ, E τ = τ ∘ c := fun _ => rfl
  have hswap : ∀ τ, f H τ + f H (E τ) = f (fun p q r s => H p q r s + H r s p q) τ := fun τ => by
    have hb : Function.Bijective (τ ∘ c) ↔ Function.Bijective τ :=
      Function.Bijective.of_comp_iff _ c.bijective
    simp only [hf, hE, hb]
    by_cases hτ : Function.Bijective τ
    · have hdeg : ∀ a : ι ⊕ ι, fieldDegree 2 a = 1 := by rintro (_ | _) <;> rfl
      have flip : ∀ i j, i ≠ j →
          (if τ i < τ j then (1 : ℤ) else 0) + (if τ j < τ i then 1 else 0) = 1 := fun i j h => by
        rcases lt_or_gt_of_ne (hτ.injective.ne h) with h' | h' <;> simp [h', not_lt.2 h'.le]
      have e02 := flip 0 2 (by decide)
      have e03 := flip 0 3 (by decide)
      have e12 := flip 1 2 (by decide)
      have e13 := flip 1 3 (by decide)
      have hs : spreadSign 2 (w.get ∘ τ ∘ c) (τ ∘ c) = spreadSign 2 (w.get ∘ τ) τ := by
        simp only [spreadSign, sortingSign, sortingParity_four, Function.comp_apply, hdeg, mul_one,
          c, Equiv.coe_fn_mk, Matrix.cons_val]
        rw [Int.negOnePow_eq_iff, Int.even_iff]
        omega
      simp only [if_pos hτ]
      rw [hs, ← mul_add]
      rfl
    · simp only [if_neg hτ, add_zero]
  have hzero : ∑ τ, f (fun p q r s => H p q r s + H r s p q) τ = 0 := by
    refine sum_spreading_eq_zero_of_cyclic (n := 2) w (fun p q r s => H p q r s + H r s p q)
      (fun p q r s => ?_) fun p q r s h => ?_
    · have key : ∀ p q r s, H p q r s + H r s p q = 4⁻¹ * B (e p) ⁅e q, ⁅e r, e s⁆⁆ :=
        fun p q r s => by
          rw [← hinv, bilin_eq_sum_dual B e hsymm hl hr hd ⁅e p, e q⁆ ⁅e r, e s⁆, hH,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      rw [key, key, key, ← mul_add, ← mul_add, ← map_add, ← map_add, lie_jacobi]
      simp
    · exfalso
      have hdeg : ∀ a : ι ⊕ ι, fieldDegree 2 a = 1 := by rintro (_ | _) <;> rfl
      simp [hdeg] at h
  simp only [← hswap, Finset.sum_add_distrib, Equiv.sum_comp E (f H)] at hzero
  linarith

end BVBFV
