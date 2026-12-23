import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Chart
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.AlgebraTower

/-!
# A chart from a basis over the polynomials

A ring finite free over the polynomials in `t`, mapped injectively to a ring where `t` becomes
invertible and generating it after inverting `t`, is a chart of that ring.

## Main statements

* `DetCohomology.Weil.exists_chart_of_basis`.
-/

open Polynomial Module

universe u

namespace DetCohomology.Weil

/-- The image of a ring with a basis over the polynomials in `t` is a chart of a ring in which it
becomes dense after inverting `t`. -/
theorem exists_chart_of_basis {R B P : Type u} [CommRing R] [CommRing B] [CommRing P]
    [Algebra R B] [Algebra R P] (g : B →ₐ[R] P) {t : B} {u : Pˣ} (hu : g t = u) {n : ℕ}
    (b : letI := (aeval t : R[X] →ₐ[R] B).toRingHom.toAlgebra; Basis (Fin n) R[X] B)
    (hinj : Function.Injective g) (hsurj : ∀ p : P, ∃ (k : ℕ) (x : B), g x = (u : P) ^ k * p) :
    ∃ C : Chart R u, C.ring = g.range := by
  classical
  let := (aeval t : R[X] →ₐ[R] B).toRingHom.toAlgebra
  have : IsScalarTower R R[X] B := .of_algebraMap_eq fun r => (aeval_C t r).symm
  let bR : Basis (ℕ × Fin n) R B := (basisMonomials R).smulTower b
  let v : Fin n × ℤ → P := fun x => ((u ^ x.2 : Pˣ) : P) * g (b x.1)
  have hv : ∀ x : ℕ × Fin n, g (bR x) = v (x.2, (x.1 : ℤ)) := fun x => by
    simp [bR, v, Basis.smulTower_apply, coe_basisMonomials, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra, aeval_monomial, hu]
  have hli₀ : LinearIndependent R fun x : ℕ × Fin n => g (bR x) :=
    bR.linearIndependent.map' g.toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  have hli : LinearIndependent R v := by
    rw [linearIndependent_iff']
    intro s c hc x hx
    let N : ℕ := s.sup fun y => (-y.2).toNat
    have hN : ∀ y ∈ s, 0 ≤ y.2 + N := fun y hy => by
      have : (-y.2).toNat ≤ N := Finset.le_sup (f := fun y : Fin n × ℤ => (-y.2).toNat) hy
      omega
    let φ : s → ℕ × Fin n := fun y => ((y.1.2 + N).toNat, y.1.1)
    have hφ : Function.Injective φ := fun y z h => by
      simp only [φ, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.2 (by have := hN _ y.2; have := hN _ z.2; omega))
    refine Fintype.linearIndependent_iff.1 (hli₀.comp φ hφ) (fun y => c y) ?_ ⟨x, hx⟩
    rw [← mul_zero ((u ^ (N : ℤ) : Pˣ) : P), ← hc, Finset.mul_sum,
      ← Finset.sum_coe_sort s (fun y => _ * c y • v y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Function.comp_apply, hv]
    rw [mul_smul_comm]
    refine congrArg (c y • ·) ?_
    simp only [φ, v]
    rw [Int.toNat_of_nonneg (hN _ y.2), add_comm, zpow_add, Units.val_mul, mul_assoc]
  let S := Submodule.span R (Set.range v)
  have hmem : ∀ (x : B) (z : ℤ), ((u ^ z : Pˣ) : P) * g x ∈ S := fun x z => by
    rw [← bR.linearCombination_repr x, Finsupp.linearCombination_apply, map_finsuppSum,
      Finsupp.sum, Finset.mul_sum]
    refine S.sum_mem fun y _ => ?_
    rw [map_smul, mul_smul_comm, hv]
    refine S.smul_mem _ (Submodule.subset_span ⟨(y.2, z + y.1), ?_⟩)
    simp [v, zpow_add, mul_assoc]
  have hsp : ⊤ ≤ S := fun p _ => by
    obtain ⟨k, x, hx⟩ := hsurj p
    have := hmem x (-(k : ℤ))
    rwa [hx, ← Units.val_pow_eq_pow_val, ← mul_assoc, ← Units.val_mul, ← zpow_natCast,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul] at this
  let β := Basis.mk hli hsp
  refine ⟨⟨g.range, n, β, fun i k => by simp [β, v], fun p => ⟨?_, fun h => ?_⟩⟩, rfl⟩
  · rintro ⟨y, rfl⟩ i k hk
    have : (Finsupp.lapply (i, k)).comp (β.repr.toLinearMap.comp g.toLinearMap) = 0 :=
      bR.ext fun x => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, hv,
          show v (x.2, (x.1 : ℤ)) = β (x.2, (x.1 : ℤ)) from (Basis.mk_apply hli hsp _).symm,
          Basis.repr_self, Finsupp.lapply_apply, LinearMap.zero_apply]
        exact Finsupp.single_eq_of_ne fun h => absurd (congrArg Prod.snd h) (by omega)
    exact LinearMap.congr_fun this y
  · rw [← β.linearCombination_repr p, Finsupp.linearCombination_apply]
    refine Subalgebra.sum_mem _ fun x hx => Subalgebra.smul_mem _ ?_ _
    refine (AlgHom.mem_range g).2 ⟨bR (x.2.toNat, x.1), ?_⟩
    have : 0 ≤ x.2 := by
      by_contra hneg
      exact Finsupp.mem_support_iff.1 hx (h x.1 x.2 (by omega))
    show g _ = _
    rw [hv, Int.toNat_of_nonneg this]
    exact (Basis.mk_apply hli hsp _).symm

end DetCohomology.Weil
