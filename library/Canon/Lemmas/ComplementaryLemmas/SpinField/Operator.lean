import Mathlib.RingTheory.LaurentSeries

/-!
# Laurent series of operators

The Laurent series whose coefficients are operators on a vector space act on the Laurent series
whose coefficients are vectors. For a family `ψ` of fermion modes the series `∑ f_j ψ_{-j} z^j`
satisfy the anticommutation relations of a Clifford algebra; this is the first step towards the
spin field of the Ising model (`Canon.Lemmas.ComplementaryLemmas.SpinField.Field`).
-/

noncomputable section

namespace ComplementaryLemmas.SpinField

open HahnSeries

/-- Only finitely many products of coefficients contribute to a coefficient of a product. -/
theorem finite_coeff_sub {R S : Type*} [Zero R] [Zero S] (x : HahnSeries ℤ R)
    (y : HahnSeries ℤ S) (k : ℤ) : {i : ℤ | x.coeff i ≠ 0 ∧ y.coeff (k - i) ≠ 0}.Finite := by
  have h := Set.AddAntidiagonal.finite_of_isPWO x.isPWO_support y.isPWO_support k
  refine (h.image Prod.fst).subset fun i hi => ⟨(i, k - i), ?_, rfl⟩
  exact ⟨hi.1, hi.2, by ring⟩

/-- The coefficients of a Laurent series of scalars times one of vectors. -/
theorem coeff_smul_eq_finsum {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (r : HahnSeries ℤ R) (u : HahnSeries ℤ V) (k : ℤ) :
    ((HahnModule.of R).symm (r • HahnModule.of R u)).coeff k =
      ∑ᶠ i, r.coeff i • u.coeff (k - i) := by
  rw [HahnModule.coeff_smul]
  rw [finsum_eq_sum_of_support_subset (s := (finite_coeff_sub r u k).toFinset)]
  · refine Finset.sum_nbij' Prod.fst (fun i => (i, k - i)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ h
      simp at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      obtain rfl : j = k - i := by omega
      exact ⟨h1, h2⟩
    · intro i h
      simpa using h
    · rintro ⟨i, j⟩ h
      simp at h ⊢
      omega
    · simp
    · rintro ⟨i, j⟩ h
      simp at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      obtain rfl : j = k - i := by omega
      rfl
  · intro i hi
    simp
    rw [Function.mem_support] at hi
    constructor
    · intro h; simp [h] at hi
    · intro h; simp [h] at hi

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A Laurent series of operators acts on the Laurent series of vectors. -/
def act : HahnSeries ℤ (Module.End F V) →ₐ[F] Module.End F (HahnSeries ℤ V) :=
  AlgHom.ofLinearMap
    { toFun := fun r =>
      { toFun := fun u => (HahnModule.of (Module.End F V)).symm (r • HahnModule.of _ u)
        map_add' := fun u v => by simp
        map_smul' := fun c u => by
          ext k
          simp [coeff_smul_eq_finsum, smul_finsum] }
      map_add' := fun r s => by
        ext u k
        simp [add_smul]
      map_smul' := fun c r => by
        ext u k
        simp [coeff_smul_eq_finsum, smul_finsum] }
    (by ext u k; simp)
    (fun r s => LinearMap.ext fun u => by
      have h := mul_smul r s (HahnModule.of (Γ := ℤ) (V := V) (Module.End F V) u)
      exact h)

theorem coeff_act (r : HahnSeries ℤ (Module.End F V)) (u : HahnSeries ℤ V) (k : ℤ) :
    (act r u).coeff k = ∑ᶠ i, r.coeff i (u.coeff (k - i)) :=
  coeff_smul_eq_finsum (R := Module.End F V) r u k

/-- The terms of `coeff_act` are almost all zero. -/
theorem finite_support_act (r : HahnSeries ℤ (Module.End F V)) (u : HahnSeries ℤ V) (k : ℤ) :
    Function.HasFiniteSupport fun i => r.coeff i (u.coeff (k - i)) := by
  refine (finite_coeff_sub r u k).subset fun i hi => ⟨fun h => hi ?_, fun h => hi ?_⟩
  · simp [h]
  · simp [h]

/-- Multiplication by a power of the variable, and a constant operator. -/
theorem coeff_act_single (p : ℤ) (a : Module.End F V) (u : HahnSeries ℤ V) (k : ℤ) :
    (act (single p a) u).coeff k = a (u.coeff (k - p)) := by
  rw [coeff_act, finsum_eq_single _ p]
  · simp
  · intro i hi
    simp [coeff_single_of_ne hi]

variable (F) in
/-- The Euler operator `z ∂/∂z` on Laurent series. -/
def euler : HahnSeries ℤ V →ₗ[F] HahnSeries ℤ V where
  toFun u := ⟨fun k => (k : F) • u.coeff k, u.isPWO_support.mono fun k hk h => hk <| by
    change u.coeff k = 0 at h
    change (k : F) • u.coeff k = 0
    rw [h, smul_zero]⟩
  map_add' u v := by ext k; simp
  map_smul' c u := by ext k; exact smul_comm (k : F) c (u.coeff k)

@[simp] theorem coeff_euler (u : HahnSeries ℤ V) (k : ℤ) :
    (euler F u).coeff k = (k : F) • u.coeff k := rfl

/-- The product rule. -/
theorem euler_act (r : HahnSeries ℤ (Module.End F V)) (u : HahnSeries ℤ V) :
    euler F (act r u) = act (euler F r) u + act r (euler F u) := by
  ext k
  rw [coeff_euler, coeff_add, coeff_act, coeff_act, coeff_act, smul_finsum,
    ← finsum_add_distrib (finite_support_act _ _ _) (finite_support_act _ _ _)]
  refine finsum_congr fun i => ?_
  simp [← add_smul]

/-- The coefficients of a product of Laurent series. -/
theorem coeff_mul_eq_finsum {R : Type*} [Ring R] (x y : HahnSeries ℤ R) (k : ℤ) :
    (x * y).coeff k = ∑ᶠ i, x.coeff i * y.coeff (k - i) :=
  coeff_smul_eq_finsum x y k

/-- The terms of `coeff_mul_eq_finsum` are almost all zero. -/
theorem finite_support_mul {R : Type*} [Ring R] (x y : HahnSeries ℤ R) (k : ℤ) :
    Function.HasFiniteSupport fun i => x.coeff i * y.coeff (k - i) := by
  refine (finite_coeff_sub x y k).subset fun i hi => ⟨fun h => hi ?_, fun h => hi ?_⟩
  · simp [h]
  · simp [h]

/-- The series `∑ f_j ψ_{-j} z^j` of the modes `ψ`. -/
def modes (ψ : ℤ → Module.End F V) : HahnSeries ℤ F →ₗ[F] HahnSeries ℤ (Module.End F V) where
  toFun f := ⟨fun j => f.coeff j • ψ (-j), f.isPWO_support.mono fun j hj h => hj <| by
    change f.coeff j = 0 at h
    change f.coeff j • ψ (-j) = 0
    rw [h, zero_smul]⟩
  map_add' f g := by ext j; simp [add_smul]
  map_smul' c f := by ext j; simp [mul_smul]

@[simp] theorem coeff_modes (ψ : ℤ → Module.End F V) (f : HahnSeries ℤ F) (j : ℤ) :
    (modes ψ f).coeff j = f.coeff j • ψ (-j) := rfl

/-- The anticommutator of two series of modes is the constant term of the product. -/
theorem modes_mul_add_swap {ψ : ℤ → Module.End F V}
    (hψ : ∀ j k, ψ j * ψ k + ψ k * ψ j = if j + k = 0 then 1 else 0) (f g : HahnSeries ℤ F) :
    modes ψ f * modes ψ g + modes ψ g * modes ψ f = single 0 ((f * g).coeff 0 • 1) := by
  ext1; funext k
  have h2 : (modes ψ g * modes ψ f).coeff k =
      ∑ᶠ i, (modes ψ g).coeff (k - i) * (modes ψ f).coeff i := by
    rw [coeff_mul_eq_finsum, ← finsum_comp_equiv (Equiv.subLeft k)]
    simp
  have h3 : Function.HasFiniteSupport fun i =>
      (modes ψ g).coeff (k - i) * (modes ψ f).coeff i := by
    refine (finite_coeff_sub f g k).subset fun i hi => ⟨fun h => hi ?_, fun h => hi ?_⟩
    · simp [h]
    · simp [h]
  rw [coeff_add, h2, coeff_mul_eq_finsum, ← finsum_add_distrib (finite_support_mul _ _ _) h3]
  have h4 : ∀ i, (modes ψ f).coeff i * (modes ψ g).coeff (k - i) +
      (modes ψ g).coeff (k - i) * (modes ψ f).coeff i =
        (f.coeff i * g.coeff (k - i)) • if k = 0 then 1 else 0 := fun i => by
    have := hψ (-i) (-(k - i))
    simp only [coeff_modes, smul_mul_smul_comm]
    rw [mul_comm (g.coeff _), ← smul_add, this]
    congr 2
    exact propext (by omega)
  rw [finsum_congr h4, ← finsum_smul' (finite_support_mul f g k), ← coeff_mul_eq_finsum]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, coeff_single_of_ne hk]

end ComplementaryLemmas.SpinField
