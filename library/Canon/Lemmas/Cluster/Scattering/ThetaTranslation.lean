/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.ThetaProduct

/-!
# Translations of exponents

An exponent of height zero on every degree is moved by no crossing. Adding it to an initial
exponent changes neither the sums over broken lines nor the coefficients of their products: for
principal coefficients these are the translations by `N`.

## Main statements

* `Cluster.ScatteringDiagram.lineSeries_add_of_wallHeight_eq_zero`;
* `Cluster.ScatteringDiagram.productCoeff_add_of_wallHeight_eq_zero`.
-/

open Matrix Finset

namespace Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [CommRing k]

/-- A transport at the parameter `1` does not move an exponent of height zero on all degrees. -/
theorem IsConsistentFamily.pathTransport_of_wallHeight_eq_zero
    {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k} (hF : IsConsistentFamily B (1 : kˣ) F)
    {a b : ι → ℝ} (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) {s : ι → ℤ}
    (hs : ∀ p : ex →₀ ℕ, wallHeight p s = 0) : pathTransport B (1 : kˣ) F a b s = 1 := by
  classical
  rcases eq_or_ne a b with rfl | hne
  · rw [pathTransport_self]
  obtain ⟨γ, hγ, rfl, rfl, -⟩ :=
    exists_isGenericPath_segment hne ha hb isOpen_univ fun _ _ => trivial
  ext ν
  obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
  rw [hF.coeff_pathTransport_eq hγ hne hts le_rfl]
  have key : ∀ (l : List ((ex →₀ ℕ) × PowerSeries k × SignType)), IsEventSeq l →
      eventProduct B (1 : kˣ) l s = 1 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons e l ih =>
      ext μ
      rw [eventProduct, coeff_crossingComp, Finset.sum_eq_single (0, μ)]
      · rw [coeff_wallAutomorphism_of_wallHeight_eq_zero _ (hl e List.mem_cons_self).1 _ _ (hs _),
          if_pos rfl, one_mul, wallExponent_zero, add_zero,
          ih fun x hx => hl x (List.mem_cons_of_mem e hx)]
      · intro p hp hne'
        rw [coeff_wallAutomorphism_of_wallHeight_eq_zero _ (hl e List.mem_cons_self).1 _ _ (hs _),
          if_neg fun h => hne' (Prod.ext h (by simpa [h] using mem_antidiagonal.1 hp)), zero_mul]
      · simp
  rw [key _ (isEventSeq_crossingEvent hF.1 hts)]

namespace ScatteringDiagram

variable {𝔇 : ScatteringDiagram B k} (hB : ∀ i j : ex, B i j = -B j i)
  (hF : IsConsistentFamily B (1 : kˣ) 𝔇.wallFunctionAt)

omit [DecidableEq ι] in
/-- A translation does not move the far points. -/
theorem isFarPoint_add_iff {s : ι → ℤ} (hs : ∀ p : ex →₀ ℕ, wallHeight p s = 0) (z : ι → ℝ)
    (r : ι → ℤ) (ν : ex →₀ ℕ) : IsFarPoint z (r + s) ν ↔ IsFarPoint z r ν := by
  have h : ∀ p : ex →₀ ℕ, wallHeight p (r + s) = wallHeight p r := fun p => by
    rw [wallHeight, add_dotProduct]
    exact (congrArg (_ + ·) (hs p)).trans (add_zero _)
  simp only [IsFarPoint, h]

include hB hF

/-- A translation of the initial exponent does not change the sums over broken lines. -/
theorem lineSeries_add_of_wallHeight_eq_zero {s : ι → ℤ}
    (hs : ∀ p : ex →₀ ℕ, wallHeight p s = 0) (m : ι → ℤ) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) :
    𝔇.lineSeries 1 (m + s) Q = 𝔇.lineSeries 1 m Q := by
  classical
  ext ν
  refine sub_eq_zero.1 ((map_sub (MvPowerSeries.coeff ν) _ _).symm.trans ?_)
  refine coeff_eq_zero_of_isFarPoint (B := B) (r := m) (q := (1 : kˣ)) (F := 𝔇.wallFunctionAt)
    (fun x => 𝔇.lineSeries 1 (m + s) x - 𝔇.lineSeries 1 m x) (fun a b ha hb => ?_) (fun μ => ?_)
    hQ ν
  · have hmul := (hF.isMultiplicative_pathTransport hB ha hb).crossingComp_mul (B := B)
      (𝔇.lineSeries 1 (m + s) a) 1 m s
    rw [mul_one, crossingComp_one_right,
      hF.pathTransport_of_wallHeight_eq_zero ha hb hs, mul_one] at hmul
    rw [lineSeries_pathTransport hB hF (m + s) ha hb, hmul,
      lineSeries_pathTransport hB hF m ha hb]
    ext μ
    simp only [coeff_crossingComp, map_sub, sub_mul, Finset.sum_sub_distrib]
  · obtain ⟨z, hz, hfar⟩ := exists_isFarPoint (m + wallExponent B μ) μ
    refine ⟨z, hz, hfar, ?_⟩
    rw [map_sub, coeff_lineSeries, coeff_lineSeries, lineSum_of_isFarPoint hB hF hz hfar,
      lineSum_of_isFarPoint hB hF hz (by
        rw [add_right_comm]
        exact (isFarPoint_add_iff hs z _ μ).2 hfar), sub_self]

/-- A translation of a factor does not change the coefficients of a product. -/
theorem productCoeff_add_of_wallHeight_eq_zero {s : ι → ℤ}
    (hs : ∀ p : ex →₀ ℕ, wallHeight p s = 0) (m m' : ι → ℤ) (ν : ex →₀ ℕ) :
    𝔇.productCoeff (m + s) m' ν = 𝔇.productCoeff m m' ν := by
  obtain ⟨z, hz, hfar⟩ := exists_isFarPoint (m + m' + wallExponent B ν) ν
  rw [← productCoeff_eq hB hF m m' hz hfar, ← productCoeff_eq hB hF (m + s) m' hz,
    lineSeries_add_of_wallHeight_eq_zero hB hF hs m hz]
  rw [show m + s + m' + wallExponent B ν = m + m' + wallExponent B ν + s by abel]
  exact (isFarPoint_add_iff hs z _ ν).2 hfar

end ScatteringDiagram

end Cluster
