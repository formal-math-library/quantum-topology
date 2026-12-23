/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Lemmas.Cluster.Scattering.Rescale
import Canon.Lemmas.Cluster.Scattering.ConsistentFamily

/-!
# The rescaled family of a cluster diagram with multipliers

The walls of a cluster diagram with multipliers that are not initial stay behind far along
`p*(n)` on the hyperplane of `n`. So far along this direction the rescaled diagram has the
function `(1 + X) ^ (c / D)` on the hyperplane of a unit vector and `1` on the others.

## Main definitions

* `Cluster.farSeries`: the series far along the exponent of a normal.

## Main statements

* `Cluster.ScatteringDiagram.IsClusterDiagram.isConsistentFamily_rescale`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.exists_coeff_rescale_eq_farSeries`.
-/

noncomputable section

namespace Cluster

open Matrix Finset Filter

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [Field k]
  [CharZero k]

open Classical in
/-- The series far along `p*(n)`: `(1 + X) ^ (c / D)` for a unit vector `n`, and `1` otherwise. -/
def farSeries (k : Type*) [Field k] [CharZero k] (d : ι → ℕ+) (n : ex →₀ ℕ) : PowerSeries k :=
  if ∃ i : ex, n = Finsupp.single i 1 then
    ratPower (1 + PowerSeries.X) (rescaleExponent d n)
  else 1

/-- The far series of a unit vector. -/
theorem farSeries_single (d : ι → ℕ+) (i : ex) :
    farSeries k d (Finsupp.single i 1 : ex →₀ ℕ) =
      ratPower (1 + PowerSeries.X) (rescaleExponent d (Finsupp.single i 1 : ex →₀ ℕ)) :=
  if_pos ⟨i, rfl⟩

/-- The far series of another vector. -/
theorem farSeries_of_ne (d : ι → ℕ+) {n : ex →₀ ℕ} (hn : ∀ i : ex, n ≠ Finsupp.single i 1) :
    farSeries k d n = 1 :=
  if_neg fun ⟨i, hi⟩ => hn i hi

variable [DecidableEq ι]

namespace ScatteringDiagram

variable {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+}

/-- The wall functions of the rescaled diagram of a cluster diagram form a consistent family. -/
theorem IsClusterDiagram.isConsistentFamily_rescale (h : 𝔇.IsClusterDiagram d)
    (hB : ∀ i j : ex, B i j = -B j i) :
    IsConsistentFamily B (1 : kˣ) (𝔇.rescale d).wallFunctionAt :=
  (𝔇.rescale d).isConsistentFamily_wallFunctionAt hB (h.2.1.isQuantumConsistent_rescale h.1)

/-- Far along `p*(n)` on the hyperplane of `n` the rescaled family of a cluster diagram has the
coefficients of the far series. -/
theorem IsClusterDiagram.exists_coeff_rescale_eq_farSeries (h : 𝔇.IsClusterDiagram d)
    (hB : ∀ i j : ex, B i j = -B j i) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) (y : ι → ℝ)
    (j : ℕ) : ∃ T₀ : ℝ, ∀ T ≥ T₀,
      IsGenericOn (wallNormal n) (y + T • fun i => (wallExponent B n i : ℝ)) →
        PowerSeries.coeff j ((𝔇.rescale d).wallFunctionAt n
            (y + T • fun i => (wallExponent B n i : ℝ))) =
          PowerSeries.coeff j (farSeries k d n) := by
  classical
  set p : ι → ℝ := fun i => (wallExponent B n i : ℝ) with hp
  set N := j * n.degree
  have hpn : intPairing (wallNormal n) p = 0 := by
    rw [hp, intPairing_intCast, dotProduct_comm, wallExponent_dotProduct_wallNormal hB,
      Int.cast_zero]
  -- outgoing walls stay behind
  have hev : ∀ W ∈ ((𝔇.rescale d).finite_nontrivialAt N).toFinset, ∀ᶠ T : ℝ in atTop,
      W.normal = n → ¬ W.IsIncoming → y + T • p ∉ W.support := by
    intro W _
    by_cases hWn : W.normal = n ∧ ¬ W.IsIncoming
    · obtain ⟨S, hS⟩ := W.support_polyhedral
      obtain ⟨a, ha, hlt⟩ : ∃ a ∈ S, intPairing a p < 0 := by
        by_contra! hc
        refine hWn.2 ?_
        rw [Wall.IsIncoming, hS, hWn.1]
        exact ⟨hpn, Set.mem_iInter₂.2 hc⟩
      refine (eventually_gt_atTop (|intPairing a y| / -intPairing a p)).mono fun T hT _ _ hmem => ?_
      rw [hS] at hmem
      have h1 : 0 ≤ intPairing a (y + T • p) := Set.mem_iInter₂.1 hmem.2 a ha
      rw [intPairing_add_right, intPairing_smul_right] at h1
      rw [div_lt_iff₀ (neg_pos.2 hlt)] at hT
      linarith [le_abs_self (intPairing a y)]
    · exact Eventually.of_forall fun T h1 h2 => absurd ⟨h1, h2⟩ hWn
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((Finset.eventually_all _).2 hev)
  refine ⟨T₀, fun T hT hgen => ?_⟩
  set y' := y + T • p with hy'
  have hleft : ∀ W ∈ (𝔇.rescale d).wallsAt N y', ∃ (i : ex) (V : Wall B k),
      V.IsInitial i ∧ W = V.rescale d ∧ n = Finsupp.single i 1 := by
    intro W hW
    obtain ⟨hWw, hWy, hWN⟩ := mem_wallsAt.1 hW
    have hWn := hgen.normal_eq hn W.normal_primitive (W.intPairing_eq_zero hWy)
    have hin : W.IsIncoming := by
      by_contra hout
      exact hT₀ T hT W ((Set.Finite.mem_toFinset _).2 ⟨hWw, hWN⟩) hWn hout hWy
    obtain ⟨i, V, hV, rfl⟩ := h.exists_eq_rescale_of_isIncoming hWw hin
    exact ⟨i, V, hV, rfl, by rw [← hWn, Wall.rescale_normal, hV.1]⟩
  rw [wallFunctionAt, PowerSeries.coeff_mk, wallProductAt]
  by_cases hunit : ∃ i : ex, n = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := hunit
    obtain ⟨V, hV, hVi⟩ := h.2.2.1 i
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod, farSeries_single,
        constantCoeff_ratPower (show PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries k)
          = 1 by simp)]
      exact Finset.prod_eq_one fun W _ => W.series_constantCoeff
    have hset : (𝔇.rescale d).wallsAt N y' = {V.rescale d} := by
      ext W
      rw [Finset.mem_singleton]
      constructor
      · intro hW
        obtain ⟨l, U, hU, rfl, hl⟩ := hleft W hW
        obtain rfl : l = i := ((Finsupp.single_eq_single_iff _ _ _ _).1 hl.symm).elim
          (fun hc => hc.1) fun hc => absurd hc.1 one_ne_zero
        congr 1
        obtain ⟨hU1, hU2, hU3⟩ := hU
        obtain ⟨hV1, hV2, hV3⟩ := hVi
        cases U
        cases V
        simp only [Wall.mk.injEq] at hU1 hU2 hU3 hV1 hV2 hV3 ⊢
        exact ⟨hU2.trans hV2.symm, hU1.trans hV1.symm, hU3.trans hV3.symm⟩
      · rintro rfl
        refine mem_wallsAt.2 ⟨⟨V, hV, rfl⟩, ?_, (V.nontrivialAt_rescale_iff d N).2
          ⟨1, one_pos, ?_, ?_⟩⟩
        · rw [Wall.rescale_support, hVi.2.1]
          exact hgen.1
        · rw [hVi.1]
          exact Nat.mul_le_mul_right _ hj
        · rw [hVi.2.2]
          simp
    rw [hset, Finset.prod_singleton, Wall.rescale_series, hVi.1, hVi.2.2, farSeries_single]
  · push Not at hunit
    have hempty : (𝔇.rescale d).wallsAt N y' = ∅ :=
      Finset.eq_empty_of_forall_notMem fun W hW => by
        obtain ⟨i, -, -, -, hi⟩ := hleft W hW
        exact hunit i hi
    rw [hempty, Finset.prod_empty, farSeries_of_ne d hunit]

end ScatteringDiagram

end Cluster
