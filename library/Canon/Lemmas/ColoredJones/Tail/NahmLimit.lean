/-
The limit of the tail series of an alternating code as a Nahm sum.
-/
import Canon.Lemmas.ColoredJones.Tail.NahmLabels
import Canon.Lemmas.ColoredJones.Tail.NahmTail

/-!
# The Nahm sum as the limit of the tail series

For a connected `A`-adequate alternating code without free components and any face `p₀` the
exponents of the Nahm sum are integers, the sum is regular, and for a suitable turning of the code the
tail series agrees modulo `q ^ (n + 1)` with the series of coefficients
`Diagram.PD.nahmSumCoeff` (`Diagram.PD.exists_nahmSum_limit`).
-/

open Finset
open ColoredJones.Tail

namespace PowerSeries

/-- The partial product up to `a` agrees with the infinite product through degree `a`. -/
theorem X_pow_dvd_qPochhammerInfty_sub (a : ℕ) :
    (X : PowerSeries ℤ) ^ (a + 1) ∣ qPochhammerInfty X - qPochhammerSelf X a := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [map_sub, coeff_qPochhammerInfty_X, sub_eq_zero]
  induction a, Nat.lt_succ_iff.1 hd using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ih (by omega)]
    unfold qPochhammerSelf
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), mul_sub, mul_one, map_sub,
      coeff_mul_X_pow', if_neg (by omega), sub_zero]

end PowerSeries

namespace Diagram

namespace PD

variable {D : PD}

/-- A code with a crossing has a face of the Tait graph. -/
theorem nonempty_taitFace (hc : 1 ≤ D.numCrossings) : Nonempty D.TaitFace :=
  ⟨D.incidenceFace (D.underEquiv (⟨0, hc⟩, 0))⟩

variable (h : D.IsAlternating) (hA : D.IsAAdequate) (hP : D.numPieces = 1) (hl : D.loops = 0)
  (p₀ : D.TaitFace)
include h hA hP hl

/-- **The Nahm sum is the limit of the tail series.** -/
theorem exists_nahmSum_limit :
    (∀ l ∈ D.nahmLattice p₀, 2 ∣ D.nahmA l + D.nahmTwiceB l) ∧
      (∀ N : ℤ, {l | l ∈ D.nahmLattice p₀ ∧ D.nahmA l + D.nahmTwiceB l ≤ 2 * N}.Finite) ∧
      ∃ τ : D.Dart → ℤ, CombinatorialMapB.IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ ∧
        ∃ Φ : PowerSeries ℤ,
        (∀ d : ℕ, D.nahmSumCoeff p₀ d = PowerSeries.coeff d Φ) ∧
        (∀ d : ℤ, d < 0 → D.nahmSumCoeff p₀ d = 0) ∧
        ∀ n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) ∣ vertexTail τ n - Φ := by
  classical
  obtain ⟨⟨O, hO⟩, hp₀⟩ := Quotient.mk_surjective p₀
  obtain ⟨τ, hτ, hout⟩ := exists_centredTurning_outer h hP hO
  set succ := centredSucc h
  set ω := D.centredWeight h τ
  have hpos : ∀ {u}, Centred.IsState succ u →
      (4 : ℤ) ∣ 2 * (Centred.pairing succ u : ℤ) + D.centredLinear τ u ∧
        ∀ v, (Centred.load u v : ℤ) ≤ ω u :=
    fun hu => weight_dvd_and_load_le h hτ hA hu
  have hdata : ∀ l ∈ D.nahmLattice p₀, D.nahmA l + D.nahmTwiceB l = 2 * ω (D.labelState l) ∧
      D.centredSign τ (D.labelState l) = (((-1 : ℤˣ) ^ D.nahmTwiceB l : ℤˣ) : ℤ) := by
    intro l hlat
    have hL := centredLinear_labelState h hlat hl hτ hout hO hp₀
    obtain ⟨w, hw⟩ := (hpos (isState_labelState h hlat)).1
    refine ⟨?_, ?_⟩
    · rw [nahmA_eq_pairing h hlat]
      simp only [succ] at hw
      simp only [ω, centredWeight]
      omega
    · rw [centredSign, hL, Int.mul_ediv_cancel_left _ two_ne_zero]
  have hexp : ∀ l ∈ D.nahmLattice p₀, D.nahmExponent l = ω (D.labelState l) := fun l hlat => by
    rw [nahmExponent, (hdata l hlat).1, Int.mul_ediv_cancel_left _ two_ne_zero]
  obtain ⟨S, hS, hdvd⟩ := exists_vertexTail_limit h hτ hA hl
    PowerSeries.X_pow_dvd_qPochhammerInfty_sub
  set P : PowerSeries ℤ := PowerSeries.qPochhammerInfty PowerSeries.X ^ D.numCrossings
  refine ⟨fun l hlat => ⟨_, (hdata l hlat).1⟩, fun N => ?_, τ, hτ.1, P * S,
    fun d => ?_, fun d hd => ?_, hdvd⟩
  · refine Set.Finite.of_finite_image ((Centred.box succ N.toNat).finite_toSet.subset ?_)
      ((labelState_injOn h hP hl p₀).mono fun l hlN => hlN.1)
    rintro u ⟨l, ⟨hlat, hlN⟩, rfl⟩
    rw [(hdata l hlat).1] at hlN
    refine Centred.mem_box.2 ⟨isState_labelState h hlat, fun v => ?_⟩
    have := (hpos (isState_labelState h hlat)).2 v
    omega
  · set g : (D.Crossing × Fin 2 → ℕ) → ℤ := fun u =>
      PowerSeries.coeff d (P * Centred.limitTerm (D.centredSign τ) ω u)
    have himg : D.labelState '' D.nahmLattice p₀ = {u | Centred.IsState succ u} :=
      Set.ext fun u => ⟨fun ⟨l, hlat, he⟩ => he ▸ isState_labelState h hlat,
        fun hu => exists_labelState h hl p₀ hu⟩
    have hterm : ∀ l ∈ D.nahmLattice p₀, (if D.nahmExponent l ≤ (d : ℤ) then
        (((-1 : ℤˣ) ^ D.nahmTwiceB l : ℤˣ) : ℤ) *
          PowerSeries.coeff ((d : ℤ) - D.nahmExponent l).toNat (P * D.nahmDenominatorInv l)
        else 0) = g (D.labelState l) := by
      intro l hlat
      have h0 : 0 ≤ ω (D.labelState l) :=
        centredWeight_nonneg h hτ hA (isState_labelState h hlat)
      simp only [g, Centred.limitTerm, mul_left_comm P, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', hexp l hlat, (hdata l hlat).2, nahmDenominatorInv_eq l]
      by_cases hd : ω (D.labelState l) ≤ d
      · rw [if_pos hd, if_pos (show (ω (D.labelState l)).toNat ≤ d by omega),
          show ((d : ℤ) - ω (D.labelState l)).toNat = d - (ω (D.labelState l)).toNat by omega]
      · rw [if_neg hd, if_neg (show ¬ (ω (D.labelState l)).toNat ≤ d by omega), mul_zero]
    rw [nahmSumCoeff, finsum_mem_congr rfl hterm,
      ← finsum_mem_image (f := g) (labelState_injOn h hP hl p₀), himg]
    have hsum : PowerSeries.coeff d (P * S) = ∑ u ∈ Centred.box succ d, g u := by
      simp only [g, PowerSeries.coeff_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ij hij => ?_
      rw [hS ij.2 d (by rw [HasAntidiagonal.mem_antidiagonal] at hij; omega), Finset.mul_sum]
    rw [hsum]
    refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun u => ?_)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Centred.mem_box,
      Function.mem_support]
    refine ⟨fun ⟨hu, hne⟩ => ⟨⟨hu, fun v => ?_⟩, hne⟩, fun ⟨hu, hne⟩ => ⟨hu.1, hne⟩⟩
    by_contra hv
    have := (hpos hu).2 v
    refine hne ?_
    simp only [g, Centred.limitTerm, mul_left_comm P, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    rw [if_neg (by omega), mul_zero]
  · rw [nahmSumCoeff]
    refine finsum_eq_zero_of_forall_eq_zero fun l => ?_
    by_cases hlat : l ∈ D.nahmLattice p₀
    · have h0 := centredWeight_nonneg h hτ hA (isState_labelState h hlat)
      rw [finsum_eq_if, if_pos hlat, hexp l hlat, if_neg]
      simp only [ω]
      omega
    · rw [finsum_eq_if, if_neg hlat]

end PD

end Diagram
