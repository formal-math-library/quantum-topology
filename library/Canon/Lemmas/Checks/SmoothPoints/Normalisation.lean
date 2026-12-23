/-
Finite projections of an algebraic set to an affine space with prescribed linear parts.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.NoetherNormalization

/-!
# Finite projections with prescribed linear parts

A coordinate `y i` of a finite projection to an affine space may be replaced by `y i ^ M + L` for
any function `L`, when `M` is large enough.

## Main results

* `Checks.SmoothPoints.exists_isIntegral`.
-/

open MvPolynomial

namespace Checks.SmoothPoints

variable {R κ : Type*} [CommRing R] [Algebra ℂ R] {y : κ → R}

/-- A homomorphism is integral as soon as the coordinates of a finite projection are integral over
it. -/
theorem isIntegral_of_isIntegralElem {κ' : Type*}
    (hy : (aeval y : MvPolynomial κ ℂ →ₐ[ℂ] R).IsIntegral) {φ : MvPolynomial κ' ℂ →ₐ[ℂ] R}
    (h : ∀ k, φ.toRingHom.IsIntegralElem (y k)) : φ.IsIntegral := by
  let _ : Algebra (MvPolynomial κ' ℂ) R := φ.toRingHom.toAlgebra
  intro r
  obtain ⟨p, hp, hr⟩ := hy r
  let S := integralClosure (MvPolynomial κ' ℂ) R
  let ψ : MvPolynomial κ ℂ →+* S :=
    eval₂Hom ((algebraMap (MvPolynomial κ' ℂ) S).comp C) fun k => ⟨y k, h k⟩
  have hψ : (algebraMap S R).comp ψ = (aeval y : MvPolynomial κ ℂ →ₐ[ℂ] R).toRingHom :=
    MvPolynomial.ringHom_ext (fun z => by
      simp only [ψ, coe_eval₂Hom, RingHom.comp_apply, eval₂_C]
      exact (φ.commutes z).trans (AlgHom.commutes (aeval y) z).symm) fun k => by simp [ψ]
  have : IsIntegral S r := ⟨p.map ψ, hp.map ψ, by
    rw [Polynomial.eval₂_map, hψ]
    exact hr⟩
  exact isIntegral_trans (R := MvPolynomial κ' ℂ) r this

/-- A coordinate of a finite projection may be replaced by a high power of it plus any function. -/
theorem exists_isIntegral_update [DecidableEq κ]
    (hy : (aeval y : MvPolynomial κ ℂ →ₐ[ℂ] R).IsIntegral) (i : κ) (L : R) :
    ∃ M > 1, (aeval (Function.update y i (y i ^ M + L)) : MvPolynomial κ ℂ →ₐ[ℂ] R).IsIntegral := by
  obtain ⟨p, hp, hpL⟩ := hy L
  let θ : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial (MvPolynomial κ ℂ) :=
    aeval fun k => if k = i then Polynomial.X else Polynomial.C (X k)
  let n := p.natDegree
  let D := (Finset.range n).sup fun j => (θ (p.coeff j)).natDegree
  refine ⟨D + 2, by omega, isIntegral_of_isIntegralElem hy fun k => ?_⟩
  set φ : MvPolynomial κ ℂ →ₐ[ℂ] R := aeval (Function.update y i (y i ^ (D + 2) + L))
  by_cases hk : k = i
  swap
  · have : y k = φ.toRingHom (X k) := by simp [φ, hk]
    rw [this]
    exact RingHom.isIntegralElem_map _
  subst hk
  let g : Polynomial (MvPolynomial κ ℂ) := Polynomial.X ^ (D + 2) - Polynomial.C (X k)
  have hg : g.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hgdeg : g.natDegree = D + 2 := Polynomial.natDegree_X_pow_sub_C
  have hsum : (∑ j ∈ Finset.range n, (-1) ^ (n + j) * g ^ j * θ (p.coeff j)).degree <
      (g ^ n).degree := by
    rw [Polynomial.degree_eq_natDegree (hg.pow n).ne_zero, ← Polynomial.mem_degreeLT]
    refine Submodule.sum_mem _ fun j hj => Polynomial.mem_degreeLT.2 ?_
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.2 ?_)
    have h₁ : (θ (p.coeff j)).natDegree ≤ D :=
      Finset.le_sup (f := fun j => (θ (p.coeff j)).natDegree) hj
    have h₂ : ((-1) ^ (n + j) * g ^ j : Polynomial (MvPolynomial κ ℂ)).natDegree ≤ j * (D + 2) := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [hg.natDegree_pow, hgdeg]
      have : ((-1) ^ (n + j) : Polynomial (MvPolynomial κ ℂ)).natDegree = 0 := by
        rcases neg_one_pow_eq_or (Polynomial (MvPolynomial κ ℂ)) (n + j) with h | h <;> simp [h]
      omega
    have h₃ := Polynomial.natDegree_mul_le (p := (-1) ^ (n + j) * g ^ j) (q := θ (p.coeff j))
    rw [hg.natDegree_pow, hgdeg]
    have h₄ : (j + 1) * (D + 2) ≤ n * (D + 2) := Nat.mul_le_mul_right _ (Finset.mem_range.1 hj)
    rw [add_mul] at h₄
    omega
  refine ⟨_, (hg.pow n).add_of_left hsum, ?_⟩
  have hθ : ∀ a, (θ a).eval₂ φ.toRingHom (y k) = aeval y a := fun a => by
    induction a using MvPolynomial.induction_on with
    | C z => simp [θ, φ]
    | add a b ha hb => rw [map_add, Polynomial.eval₂_add, ha, hb, map_add]
    | mul_X a l ha =>
      rw [map_mul, Polynomial.eval₂_mul, ha, map_mul]
      refine congrArg (aeval y a * ·) ?_
      by_cases hl : l = k
      · simp [θ, hl]
      · simp [θ, φ, hl]
  have hgL : g.eval₂ φ.toRingHom (y k) = -L := by
    simp [g, φ]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one, hgL, hθ]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one,
    one_mul] at hpL
  have h := congrArg (fun r => (-1) ^ n * r) hpL
  simp only [mul_zero, mul_add, Finset.mul_sum] at h
  rw [← h, add_comm, neg_pow L n]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [neg_pow L j, pow_add]
  have : ((-1 : R) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  linear_combination ((-1) ^ n * L ^ j * aeval y (p.coeff j)) * this

/-- **Finite projections with prescribed linear parts**: every coordinate may be replaced by a power
of it plus a given function. -/
theorem exists_isIntegral [Finite κ] (hy : (aeval y : MvPolynomial κ ℂ →ₐ[ℂ] R).IsIntegral)
    (L : κ → R) : ∃ M : κ → ℕ, (∀ i, M i > 1) ∧
      (aeval fun i => y i ^ M i + L i : MvPolynomial κ ℂ →ₐ[ℂ] R).IsIntegral := by
  classical
  have := Fintype.ofFinite κ
  suffices h : ∀ s : Finset κ, ∃ M : κ → ℕ, (∀ i, M i > 1) ∧
      (aeval fun i => if i ∈ s then y i ^ M i + L i else y i :
        MvPolynomial κ ℂ →ₐ[ℂ] R).IsIntegral by simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 2, fun _ => one_lt_two, by simpa using hy⟩
  | insert i s hi ih =>
    obtain ⟨M, hM, h⟩ := ih
    obtain ⟨N, hN, h'⟩ := exists_isIntegral_update h i (L i)
    refine ⟨Function.update M i N, fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp [hj, hN, hM]
    · convert h' using 2
      ext j
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [hj]

/-- An integral homomorphism to a domain from the polynomials in as many variables as for a finite
projection is injective. -/
theorem injective_of_isIntegral [IsDomain R] [Finite κ] {φ₀ φ : MvPolynomial κ ℂ →ₐ[ℂ] R}
    (h₀ : Function.Injective φ₀) (hφ : φ.IsIntegral) : Function.Injective φ := by
  have hind : AlgebraicIndependent ℂ fun i => φ₀ (X i) := by
    rw [algebraicIndependent_iff_injective_aeval]
    convert h₀
    exact MvPolynomial.algHom_ext fun i => by simp
  let ψ : MvPolynomial κ ℂ →ₐ[ℂ] Algebra.adjoin ℂ (Set.range fun i => φ (X i)) :=
    aeval fun i => ⟨φ (X i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hψ : (Subalgebra.val _).comp ψ = φ := MvPolynomial.algHom_ext fun i => by simp [ψ]
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun i => φ (X i))) R := ⟨fun r => by
    obtain ⟨p, hp, hr⟩ := hφ r
    refine IsIntegral.isAlgebraic ⟨p.map ψ.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← hr]
    exact congrArg (fun f => Polynomial.eval₂ f r p) (congrArg AlgHom.toRingHom hψ)⟩
  have h := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℂ
    (fun i => φ (X i)) hind.lift_cardinalMk_le_trdeg
  have h' := algebraicIndependent_iff_injective_aeval.1 h.1
  convert h'
  exact MvPolynomial.algHom_ext fun i => by simp

end Checks.SmoothPoints
