import Canon.AlgebraicGeometry.DModule.DAlgebra
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

open Polynomial

namespace Algebra.AffineDiffOpAlgebra.Widening

/-- Removing the degree-`(i+1)` term of `p`, of degree `≤ i + 1`, leaves degree `≤ i`. -/
theorem sub_lead_mem {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {i : ℕ} {p : A[X]}
    (hp : p ∈ (degreeLE A ((i + 1 : ℕ) : WithBot ℕ)).restrictScalars R) :
    p - C (p.coeff (i + 1)) * X ^ (i + 1) ∈ (degreeLE A (i : WithBot ℕ)).restrictScalars R := by
  rw [Submodule.restrictScalars_mem, mem_degreeLE] at hp ⊢
  rw [degree_le_iff_coeff_zero] at hp ⊢
  intro m hm
  rw [coeff_sub, coeff_C_mul_X_pow]
  have hm' : i + 1 ≤ m := by exact_mod_cast hm
  rcases hm'.lt_or_eq with h | rfl
  · rw [if_neg h.ne', hp m (by exact_mod_cast h), sub_zero]
  · rw [if_pos rfl, sub_self]

/-- `Sym_B(B ∂) = B[ξ]` with the degree filtration, an affine algebra of differential operators on
`X = Spec B` over `S = Spec R`, for any commutative ring `R` and commutative `R`-algebra `B`. -/
def symAffine (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] :
    AffineDiffOpAlgebra R B B[X] where
  ι := (Algebra.ofId B B[X]).restrictScalars R
  F i := (degreeLE B (i : WithBot ℕ)).restrictScalars R
  mono _ _ h := degreeLE_mono (WithBot.coe_le_coe.2 h)
  mul_le i j := Submodule.mul_le.2 fun p hp q hq => by
    simp only [Submodule.restrictScalars_mem, mem_degreeLE] at hp hq ⊢
    exact (degree_mul_le p q).trans (by push_cast; exact add_le_add hp hq)
  exhaustive p := ⟨p.natDegree, mem_degreeLE.2 degree_le_natDegree⟩
  zero_eq := by
    ext p
    simp only [Submodule.restrictScalars_mem, mem_degreeLE, LinearMap.mem_range,
      AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars', Algebra.ofId_apply,
      Polynomial.algebraMap_eq, Nat.cast_zero]
    exact ⟨fun h => ⟨_, (eq_C_of_degree_le_zero h).symm⟩, fun ⟨a, ha⟩ => ha ▸ degree_C_le⟩
  commutator_mem i a x _ := by rw [mul_comm, sub_self]; exact zero_mem _
  fg_gr i := by
    refine ⟨{X ^ (i + 1)}, ?_, fun p hp => ?_⟩
    · simp only [Finset.coe_singleton, Set.singleton_subset_iff]
      exact mem_degreeLE.2 ((degree_X_pow_le (R := B) (i + 1)).trans le_rfl)
    · have h1 : C (p.coeff (i + 1)) * X ^ (i + 1) ∈ Submodule.span R {y | ∃ a, ∃ x ∈
          ({X ^ (i + 1)} : Finset B[X]), y = (Algebra.ofId B B[X]).restrictScalars R a * x} :=
        Submodule.subset_span ⟨p.coeff (i + 1), X ^ (i + 1), Finset.mem_singleton_self _, by simp⟩
      simpa using Submodule.add_mem_sup h1 (sub_lead_mem hp)
  gen i p hp := by
    have h1 : X * (C (p.coeff (i + 1)) * X ^ i) ∈
        (degreeLE B ((1 : ℕ) : WithBot ℕ)).restrictScalars R *
          (degreeLE B (i : WithBot ℕ)).restrictScalars R :=
      Submodule.mul_mem_mul (mem_degreeLE.2 (by simpa using degree_X_le))
        (mem_degreeLE.2 ((degree_C_mul_X_pow_le _ _).trans le_rfl))
    have h2 : X * (C (p.coeff (i + 1)) * X ^ i) = C (p.coeff (i + 1)) * X ^ (i + 1) := by ring
    rw [h2] at h1
    simpa using Submodule.add_mem_sup h1 (sub_lead_mem hp)

/-- The ideals `(x₀, …, x_{n-1})` of `ℚ[x₀, x₁, …]`, an increasing chain. -/
def chain : ℕ →o Ideal (MvPolynomial ℕ ℚ) where
  toFun n := Ideal.span ((fun i => MvPolynomial.X i) '' Set.Iio n)
  monotone' _ _ h := Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

/-- `x_n ∉ (x₀, …, x_{n-1})`: evaluation at the `n`-th basis point kills the ideal, not `x_n`. -/
theorem X_not_mem_chain (n : ℕ) : (MvPolynomial.X n : MvPolynomial ℕ ℚ) ∉ chain n := by
  intro h
  let x : ℕ → ℚ := fun i => if i = n then 1 else 0
  have hle : chain n ≤ RingHom.ker (MvPolynomial.eval x) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.eval_X]
    exact if_neg (ne_of_lt hi)
  have h0 := hle h
  rw [RingHom.mem_ker, MvPolynomial.eval_X] at h0
  exact one_ne_zero ((if_pos rfl).symm.trans h0)

/-- `x_n ∈ (x₀, …, x_n)`. -/
theorem X_mem_chain_succ (n : ℕ) : (MvPolynomial.X n : MvPolynomial ℕ ℚ) ∈ chain (n + 1) :=
  Ideal.subset_span ⟨n, Set.mem_Iio.2 (Nat.lt_succ_self n), rfl⟩

/-- The negated hypothesis: `ℚ[x₀, x₁, …]` is not a noetherian ring (the chain
`(x₀) ⊂ (x₀, x₁) ⊂ ⋯` never stops). -/
theorem not_isNoetherianRing_mvPolynomial : ¬ IsNoetherianRing (MvPolynomial ℕ ℚ) := by
  intro hB
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 hB chain
  exact X_not_mem_chain n ((hn (n + 1) (Nat.le_succ n)).symm ▸ X_mem_chain_succ n)

/-- Off the source's hypotheses: over `R = ℚ`, on `X = Spec B` with `B = ℚ[x₀, x₁, …]`, which is
not noetherian, `L = B[ξ]` filtered by degree is an affine algebra of differential operators, and
not a degenerate one (`ξ ∉ L_0`). -/
theorem exists_of_not_isNoetherianRing :
    (∃ L : AffineDiffOpAlgebra ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ)[X],
      (∀ i, L.F i = (degreeLE (MvPolynomial ℕ ℚ) (i : WithBot ℕ)).restrictScalars ℚ) ∧
        (X : (MvPolynomial ℕ ℚ)[X]) ∉ L.F 0) ∧
      ¬ IsNoetherianRing (MvPolynomial ℕ ℚ) := by
  refine ⟨⟨symAffine ℚ (MvPolynomial ℕ ℚ), fun _ => rfl, fun h => ?_⟩,
    not_isNoetherianRing_mvPolynomial⟩
  have h' : (X : (MvPolynomial ℕ ℚ)[X]).degree ≤ ((0 : ℕ) : WithBot ℕ) :=
    mem_degreeLE.1 ((Submodule.restrictScalars_mem _ _ _).1 h)
  rw [degree_X] at h'
  exact absurd h' (by decide)

/-- The printed case back: on `X = 𝔸¹_ℚ = Spec ℚ[x]` over `S = Spec ℚ`, both noetherian, the same
`L = ℚ[x][ξ]` is an affine algebra of differential operators. -/
theorem exists_of_isNoetherianRing :
    (∃ L : AffineDiffOpAlgebra ℚ ℚ[X] ℚ[X][X],
      ∀ i, L.F i = (degreeLE ℚ[X] (i : WithBot ℕ)).restrictScalars ℚ) ∧
      IsNoetherianRing ℚ ∧ IsNoetherianRing ℚ[X] :=
  ⟨⟨symAffine ℚ ℚ[X], fun _ => rfl⟩, inferInstance, Polynomial.isNoetherianRing⟩

end Algebra.AffineDiffOpAlgebra.Widening
