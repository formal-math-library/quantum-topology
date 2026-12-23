import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions

/-!
# Power series over a complete ring

The ring of power series over a complete ring is complete, and its homomorphisms to a ring in which
the variable becomes nilpotent are given by the images of the constants and of the variable.

## Main results

* `ComplementaryLemmas.EllipticDeformation.exists_powerSeriesMap`,
  `ComplementaryLemmas.EllipticDeformation.powerSeriesMap_ext`: homomorphisms from power series.
* `ComplementaryLemmas.EllipticDeformation.isAdicComplete_powerSeries`: completeness.
-/

open PowerSeries

namespace ComplementaryLemmas.EllipticDeformation

variable {R A : Type*} [CommRing R] [CommRing A]

/-- A power series can be evaluated at a nilpotent element. -/
theorem exists_powerSeriesMap (ψ : R →+* A) {t : A} (ht : IsNilpotent t) :
    ∃ φ : PowerSeries R →+* A, φ.comp (C (R := R)) = ψ ∧ φ X = t := by
  let _ : UniformSpace R := ⊥
  let _ : UniformSpace A := ⊥
  have h1 : Continuous ψ := continuous_of_discreteTopology
  have h2 : PowerSeries.HasEval t := ht.isTopologicallyNilpotent
  refine ⟨PowerSeries.eval₂Hom h1 h2, ?_, ?_⟩
  · ext a
    rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_C]
  · rw [coe_eval₂Hom, eval₂_X]

theorem powerSeriesMap_ext {φ ψ : PowerSeries R →+* A} (hC : φ.comp (C (R := R)) = ψ.comp C)
    (hX : φ X = ψ X) (h : IsNilpotent (φ X)) : φ = ψ := by
  obtain ⟨n, hn⟩ := h
  have h1 : φ.comp (Polynomial.coeToPowerSeries.ringHom (R := R)) =
      ψ.comp Polynomial.coeToPowerSeries.ringHom := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext a
      simpa using RingHom.congr_fun hC a
    · simpa using hX
  ext f
  rw [f.eq_X_pow_mul_shift_add_trunc n, map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hX,
    hn, zero_mul, zero_mul]
  exact congrArg (0 + ·) (RingHom.congr_fun h1 (f.trunc n))

variable {I : Ideal R}

/-- The powers of the ideal of the power series with constant coefficient in an ideal. -/
theorem mem_comap_pow_iff {n : ℕ} {f : PowerSeries R} :
    f ∈ I.comap (constantCoeff (R := R)) ^ n ↔ ∀ i, coeff i f ∈ I ^ (n - i) := by
  constructor
  · induction n generalizing f with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      refine fun hf => Submodule.mul_induction_on hf (fun g hg h hh i => ?_) fun g h hg hh i => ?_
      · rw [coeff_mul]
        refine Submodule.sum_mem _ fun q hq => ?_
        rw [← Finset.mem_antidiagonal.1 hq]
        obtain ⟨a, b⟩ := q
        have h1 := ih hh b
        cases a with
        | zero =>
          have h2 : coeff 0 g * coeff b h ∈ I * I ^ (n - b) :=
            Ideal.mul_mem_mul (by simpa using hg) h1
          rw [← pow_succ'] at h2
          exact Ideal.pow_le_pow_right (by omega) h2
        | succ a => exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) h1)
      · rw [map_add]
        exact add_mem (hg i) (hh i)
  · intro hf
    have hX : (X : PowerSeries R) ∈ I.comap (constantCoeff (R := R)) := by simp
    rw [f.eq_X_pow_mul_shift_add_trunc n, trunc_apply]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX n)) ?_
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial, monomial_eq_C_mul_X_pow]
    have h1 : C (coeff i f) ∈ I.comap (constantCoeff (R := R)) ^ (n - i) := by
      have h2 := Ideal.mem_map_of_mem (C (R := R)) (hf i)
      rw [Ideal.map_pow] at h2
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a ha => by simpa using ha) _ h2
    have h3 := Ideal.mul_mem_mul h1 (Ideal.pow_mem_pow hX i)
    rwa [← pow_add, Nat.sub_add_cancel (Finset.mem_Ico.1 hi).2.le] at h3

/-- **The ring of power series over a complete ring is complete.** -/
theorem isAdicComplete_powerSeries [IsAdicComplete I R] :
    IsAdicComplete (I.comap (constantCoeff (R := R))) (PowerSeries R) where
  haus' f hf := by
    ext i
    refine IsHausdorff.haus (I := I) inferInstance _ fun n => ?_
    have h1 := hf (n + i)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at h1 ⊢
    simpa using mem_comap_pow_iff.1 h1 i
  prec' f hf := by
    have h1 (i : ℕ) : ∃ L, ∀ n, coeff i (f (n + i)) ≡ L [SMOD I ^ n • (⊤ : Submodule R R)] := by
      refine IsPrecomplete.prec (I := I) inferInstance fun {m n} hmn => ?_
      have h2 := hf (Nat.add_le_add_right hmn i)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h2 ⊢
      simpa using mem_comap_pow_iff.1 h2 i
    choose L hL using h1
    refine ⟨PowerSeries.mk L, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_comap_pow_iff]
    intro i
    rw [map_sub, coeff_mk]
    rcases le_total i n with h | h
    · have h3 := hL i (n - i)
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Nat.sub_add_cancel h] at h3
    · rw [Nat.sub_eq_zero_of_le h, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top

end ComplementaryLemmas.EllipticDeformation
