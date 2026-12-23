/-
Tests for the factorization of an unmarked circle.
-/
import Canon.Algebra.Homology.MatrixFactorization.IsFactorization
import Canon.KhovanovRozansky.Resolution
import Canon.KhovanovRozansky.UnmarkedCircle
import Canon.Lemmas.MatrixFactorization.ZeroDifferential
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# Tests for the factorization `A⟨1⟩` of an unmarked circle

* The values: the module of degree `0` is zero, the module of degree `1` is `ℚ[X]/(Xⁿ)`, of
  dimension `n`, and both differentials are zero; so the cohomology is zero in degree `0` and is
  `A`, of dimension `n`, in degree `1`.
* It is the shift `⟨1⟩` of the algebra `A` placed in degree `0`, and it is not its own shift when
  `n ≥ 1`: the degree in which `A` sits matters.
* It is a factorization of the potential `0` (both modules are free), it is not contractible when
  `n ≥ 1`, and for `n = 1` it is `0 → ℚ → 0`.
* Link with the library's other form of the factorization of a circle: the graded factorization
  `circleFactorizationB n`.
-/

namespace KhovanovRozansky.UnmarkedCircleSanity

open CategoryTheory Polynomial

/-- Value. The module of degree `0` is zero. -/
theorem subsingleton_X₀ : ∀ n : ℕ, Subsingleton (unmarkedCircleFactorization n).X₀ :=
  fun _ => (inferInstance : Subsingleton PUnit)

/-- Value. The module of degree `1` is the algebra `ℚ[X]/(Xⁿ)`. -/
theorem nonempty_X₁_linearEquiv (n : ℕ) :
    Nonempty ((unmarkedCircleFactorization n).X₁ ≃ₗ[ℚ] AdjoinRoot (X ^ n : ℚ[X])) :=
  ⟨LinearEquiv.refl ℚ (AdjoinRoot (X ^ n : ℚ[X]))⟩

/-- Value. The module of degree `1` has dimension `n`, the sum of the Betti numbers of the complex
projective space of dimension `n - 1`. -/
theorem finrank_X₁ : ∀ n : ℕ, Module.finrank ℚ (unmarkedCircleFactorization n).X₁ = n := by
  intro n
  have h : Module.finrank ℚ (AdjoinRoot (X ^ n : ℚ[X])) = n := by
    rw [(AdjoinRoot.powerBasis (pow_ne_zero n X_ne_zero)).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_X_pow]
  exact h

/-- Value. The module of degree `1` is finite-dimensional. -/
theorem finite_X₁ : ∀ n : ℕ, Module.Finite ℚ (unmarkedCircleFactorization n).X₁ :=
  fun n => (AdjoinRoot.powerBasis (pow_ne_zero n (X_ne_zero : (X : ℚ[X]) ≠ 0))).finite

/-- Value. Both differentials are zero. -/
theorem d₀_eq_zero_and_d₁_eq_zero :
    ∀ n : ℕ, (unmarkedCircleFactorization n).d₀ = 0 ∧ (unmarkedCircleFactorization n).d₁ = 0 :=
  fun _ => ⟨rfl, rfl⟩

/-- Property. The factorization of a circle is a matrix factorization of the potential `0`: its
two modules are free. -/
theorem isFactorization (n : ℕ) : (unmarkedCircleFactorization n).IsFactorization :=
  ⟨Module.Free.of_divisionRing ℚ _, Module.Free.of_divisionRing ℚ _⟩

/-- The shift `⟨1⟩`. The factorization of a circle is the shift of the algebra `A`, placed in
degree `0` as the complex `A → 0 → A`. -/
theorem eq_shift_ofModule (n : ℕ) :
    unmarkedCircleFactorization n =
      Duplex.shift.obj (Duplex.withZeroDifferential (ModuleCat.of ℚ (CohomologyRing n).1) (ModuleCat.of _ PUnit)) :=
  rfl

/-- Value. The cohomology of degree `0` is zero. -/
theorem subsingleton_cohomologyZero (n : ℕ) :
    Subsingleton (TwoPeriodicComplex.cohomologyZero (unmarkedCircleFactorization n)) := by
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with | H a => ?_
  induction b using Submodule.Quotient.induction_on with | H b => ?_
  exact congrArg _ (Subtype.ext (Subsingleton.elim (α := PUnit) a.1 b.1))

/-- Value. The cohomology of degree `1` is `A`: it has dimension `n`. -/
theorem finrank_cohomologyOne (n : ℕ) :
    Module.finrank ℚ (TwoPeriodicComplex.cohomologyOne (unmarkedCircleFactorization n)) = n := by
  have e : TwoPeriodicComplex.cohomologyOne (unmarkedCircleFactorization n) ≃ₗ[ℚ]
      (unmarkedCircleFactorization n).X₁ :=
    (Submodule.quotEquivOfEqBot _ (by
      rw [eq_bot_iff]
      rintro x ⟨y, hy⟩
      exact (Submodule.mem_bot ℚ).2 (Subtype.ext hy.symm))).trans
      (LinearEquiv.ofTop _ (LinearMap.ker_zero))
  rw [e.finrank_eq, finrank_X₁]

/-- Failing example. For `n ≥ 1` the factorization of a circle is not isomorphic to its shift
`A → 0 → A`: the algebra sits in degree `1`, not in degree `0`. -/
theorem not_nonempty_iso_shift (n : ℕ) (hn : 0 < n) :
    ¬ Nonempty (unmarkedCircleFactorization n ≅
      Duplex.shift.obj (unmarkedCircleFactorization n)) := by
  rintro ⟨e⟩
  have e₁ : (unmarkedCircleFactorization n).X₁ ≃ₗ[ℚ] (unmarkedCircleFactorization n).X₀ :=
    LinearEquiv.ofLinearMap e.hom.f₁ e.inv.f₁
      (congrArg Duplex.Hom.f₁ e.inv_hom_id) (congrArg Duplex.Hom.f₁ e.hom_inv_id)
  have h := e₁.finrank_eq
  rw [finrank_X₁] at h
  have h0 : Module.finrank ℚ (unmarkedCircleFactorization n).X₀ = 0 :=
    have := subsingleton_X₀ n
    Module.finrank_zero_of_subsingleton
  omega

/-- Failing example. For `n ≥ 1` the factorization of a circle is not contractible: its identity
is not homotopic to zero. -/
theorem not_homotopic_id_zero (n : ℕ) (hn : 0 < n) :
    ¬ Duplex.homotopic (𝟙 (unmarkedCircleFactorization n)) 0 := by
  rintro ⟨h⟩
  have h1 : (LinearMap.id : (unmarkedCircleFactorization n).X₁ →ₗ[ℚ] _) = 0 := by
    have := h.eq₁
    rwa [Duplex.id_f₁, Duplex.zero_f₁, sub_zero, (d₀_eq_zero_and_d₁_eq_zero n).1,
      (d₀_eq_zero_and_d₁_eq_zero n).2, LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
      at this
  have h2 : Module.finrank ℚ (unmarkedCircleFactorization n).X₁ = 0 := by
    have : Subsingleton (unmarkedCircleFactorization n).X₁ :=
      ⟨fun a b => by
        have ha := LinearMap.congr_fun h1 a
        have hb := LinearMap.congr_fun h1 b
        exact ha.trans hb.symm⟩
    exact Module.finrank_zero_of_subsingleton
  rw [finrank_X₁] at h2
  omega

/-- Example. For `n = 1` the factorization of a circle is `0 → ℚ → 0`. -/
theorem nonempty_X₁_one_linearEquiv :
    Nonempty ((unmarkedCircleFactorization 1).X₁ ≃ₗ[ℚ] ℚ) :=
  haveI := finite_X₁ 1
  ⟨LinearEquiv.ofFinrankEq _ _ (by rw [finrank_X₁, Module.finrank_self])⟩

/-- The stated default. For `n = 0` the factorization of a circle is zero in both degrees. -/
theorem subsingleton_X₁_zero : Subsingleton (unmarkedCircleFactorization 0).X₁ :=
  haveI := finite_X₁ 0
  (Module.finrank_zero_iff (R := ℚ)).1 (finrank_X₁ 0)

/-- Link. The graded factorization `circleFactorizationB n` of a circle is of the same shape: its
basis has as many elements as the dimension of the module of degree `1`, all of them of parity
`1`, and its differential is zero. -/
theorem natCard_gen_circleFactorizationB (n : ℕ) :
    Nat.card (circleFactorizationB n).Gen =
        Module.finrank ℚ (unmarkedCircleFactorization n).X₁ ∧
      (∀ g, (circleFactorizationB n).parity g = 1) ∧ (circleFactorizationB n).d = 0 :=
  ⟨(Nat.card_fin n).trans (finrank_X₁ n).symm, fun _ => rfl, rfl⟩

end KhovanovRozansky.UnmarkedCircleSanity
