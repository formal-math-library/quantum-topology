import Canon.Lemmas.ComplementaryLemmas.FormalGroup.FunctionalEquation

/-!
# Functional equations in one variable with one term

Let `f(X) ≡ X` modulo degree `2` satisfy `f(X) - s σ_* f(X^q) ∈ A[[X]]`, where `s 𝔞 ⊂ A`. Then the
series `F(X, Y)` with `f(F(X, Y)) = f(X) + f(Y)` has its coefficients in `A`, and so has the series
`φ(X)` with `f(φ(X)) = a f(X)`, for `a ∈ A` fixed by `σ`.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {D : FunctionalEquationData A K}
variable {ι τ : Type*} {s : K} {f : PowerSeries K}

/-- The type `s₁ = s`, `sᵢ = 0` for `i ≥ 2` of functional equations in one variable. -/
def singleType (s : K) : ℕ+ → Matrix ι ι K := fun i _ _ ↦ if i = 1 then s else 0

/-- If `s 𝔞 ⊂ A`, then the entries of `singleType s` carry `𝔞` into `A`. -/
theorem singleType_mul_mem (hs : ∀ a ∈ D.𝔞, s * algebraMap A K a ∈ (algebraMap A K).range)
    (i : ℕ+) (j k : ι) (a : A) (ha : a ∈ D.𝔞) :
    singleType s i j k * algebraMap A K a ∈ (algebraMap A K).range := by
  rw [singleType]
  split_ifs with h
  exacts [hs a ha, by rw [zero_mul]; exact zero_mem _]

/-- The coefficients of positive degree of the remainders of type `singleType s` are those of
`g - s σ_* g(X^q)`. -/
theorem coeff_remainder_singleType [Fintype ι] [Unique ι] (g : MvPowerSeries τ K) {N : ℕ}
    (hN : N ≠ 0) (n : τ →₀ ℕ) (j : ι) : coeff n (remainder D (singleType s) (fun _ ↦ g) N j) =
      coeff n g - s * coeff n (twist D τ 1 g) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [remainder, map_sub, map_sum, sum_eq_single_of_mem 0 (mem_range.2 N.succ_pos)]
  · rw [Fintype.sum_unique, ← smul_eq_C_mul, coeff_smul]
    rfl
  · intro i _ hi
    have : i.succPNat ≠ 1 := fun h ↦ hi (by simpa using congrArg PNat.val h)
    rw [Fintype.sum_unique, singleType, if_neg this, map_zero, zero_mul, map_zero]

/-- The coefficients of `σ_* f(X^q)`. -/
theorem coeff_twist_one (f : PowerSeries K) (n : ℕ) : PowerSeries.coeff n (twist D Unit 1 f) =
    D.σ (if D.q ∣ n then PowerSeries.coeff (n / D.q) f else 0) := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have := coeff_twist_smul D 1 f (Finsupp.single () m)
    rw [pow_one, pow_one, Finsupp.smul_single, smul_eq_mul] at this
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (q_ne_zero D))]
    exact this
  · rw [map_zero]
    refine coeff_twist_of_not_dvd D 1 f fun h' ↦ h ?_
    simpa using h' ()

/-- A functional equation `f(X) - s σ_* f(X^q) ∈ A[[X]]` has type `singleType s`. -/
theorem isOfType_singleType (h0 : f.constantCoeff = 0)
    (h : ∀ n, PowerSeries.coeff n f -
      s * D.σ (if D.q ∣ n then PowerSeries.coeff (n / D.q) f else 0) ∈ (algebraMap A K).range) :
    IsOfType D (singleType s) fun _ : Unit ↦ f := by
  refine ⟨fun _ ↦ h0, fun _ n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [map_zero, remainder, range_zero, sum_empty, sub_zero, coeff_zero_eq_constantCoeff_apply]
    exact h0 ▸ zero_mem _
  · rw [coeff_remainder_singleType f (fun h ↦ hn ((Finsupp.degree_eq_zero_iff n).1 h))]
    have := h (n ())
    rw [← coeff_twist_one] at this
    rwa [Finsupp.unique_single n]

/-- `f(X) ≡ X` modulo degree `2`, if `f(0) = 0` and `f'(0) = 1`. -/
theorem modEqDegree_two_X (h0 : f.constantCoeff = 0) (h1 : PowerSeries.coeff 1 f = 1) :
    ModEqDegree 2 f (X ()) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = Finsupp.single () k := ⟨n (), Finsupp.unique_single n⟩
  rw [Finsupp.degree_single] at hn
  change PowerSeries.coeff k f = PowerSeries.coeff k PowerSeries.X
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [PowerSeries.coeff_zero_X, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  · rw [PowerSeries.coeff_one_X, h1]

/-- The series `φ` with `f(φ) = g` has its coefficients in `A`, if `f` and `g` satisfy functional
equations of the same type. -/
theorem coeff_mem_of_subst_eq (h0 : f.constantCoeff = 0) (h1 : PowerSeries.coeff 1 f = 1)
    (hs : ∀ a ∈ D.𝔞, s * algebraMap A K a ∈ (algebraMap A K).range)
    (hf : IsOfType D (singleType s) fun _ : Unit ↦ f) {φ g : MvPowerSeries τ K}
    (hφ : constantCoeff φ = 0) (h : f.subst φ = g) (hg : IsOfType D (singleType s) fun _ : Unit ↦ g)
    (e : τ →₀ ℕ) : coeff e φ ∈ (algebraMap A K).range := by
  subst h
  exact hf.coeff_mem_of_subst (singleType_mul_mem hs) (fun _ ↦ modEqDegree_two_X h0 h1)
    (φ := fun _ ↦ φ) (fun _ ↦ hφ) hg () e

/-- The series `F(X, Y)` with `f(F(X, Y)) = f(X) + f(Y)` has its coefficients in `A`. -/
theorem coeff_mem_of_subst_eq_add (h0 : f.constantCoeff = 0) (h1 : PowerSeries.coeff 1 f = 1)
    (hs : ∀ a ∈ D.𝔞, s * algebraMap A K a ∈ (algebraMap A K).range)
    (hf : IsOfType D (singleType s) fun _ : Unit ↦ f) {F : MvPowerSeries (Fin 2) K}
    (hF : constantCoeff F = 0) (h : f.subst F = f.subst (X 0 : MvPowerSeries (Fin 2) K) +
      f.subst (X 1 : MvPowerSeries (Fin 2) K)) (e : Fin 2 →₀ ℕ) :
    coeff e F ∈ (algebraMap A K).range := by
  have hX (c : Fin 2) : IsOfType D (singleType s) fun _ : Unit ↦
      f.subst (X c : MvPowerSeries (Fin 2) K) := by
    have := hf.subst (singleType_mul_mem hs) (G := fun _ ↦ (X c : MvPowerSeries (Fin 2) A))
      fun _ ↦ constantCoeff_X _
    simp only [map_X] at this
    exact this
  exact coeff_mem_of_subst_eq h0 h1 hs hf hF h ((hX 0).add (hX 1)) e

/-- The series `φ(X)` with `f(φ(X)) = a f(X)` has its coefficients in `A`, for `a ∈ A` fixed by
`σ`. -/
theorem coeff_mem_of_subst_eq_mul (h0 : f.constantCoeff = 0) (h1 : PowerSeries.coeff 1 f = 1)
    (hs : ∀ a ∈ D.𝔞, s * algebraMap A K a ∈ (algebraMap A K).range)
    (hf : IsOfType D (singleType s) fun _ : Unit ↦ f) {a : A}
    (ha : D.σ (algebraMap A K a) = algebraMap A K a) {φ : PowerSeries K}
    (hφ : φ.constantCoeff = 0) (h : f.subst φ = PowerSeries.C (algebraMap A K a) * f) (n : ℕ) :
    PowerSeries.coeff n φ ∈ (algebraMap A K).range :=
  coeff_mem_of_subst_eq h0 h1 hs hf hφ h (hf.C_mul ha) _

end ComplementaryLemmas.FunctionalEquation
