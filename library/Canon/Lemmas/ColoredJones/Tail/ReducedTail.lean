/-
The tail series of a code as a multiple of the series of a circle.
-/
import Canon.Lemmas.ColoredJones.Tail.CutArc
import Canon.Lemmas.ColoredJones.Tail.LowestNormalisation

/-!
# The reduced tail series

For a turning of an oriented `A`-adequate code with a component the tail series of colour `N` is
`1 + q + ... + q ^ N` times a polynomial in `q` (`Diagram.PD.exists_geom_mul_eq_vertexTail`).  For
a code with a crossing the factor is the circle that an arc next to an outer face closes.
-/

open Finset PowerSeries CombinatorialMapB

namespace Diagram

namespace PD

variable {D : PD} {τ : D.Dart → ℤ}

/-- **The series of a circle divides the tail series** in polynomials. -/
theorem exists_geom_mul_eq_vertexTail (o : D.Orientation)
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (hA : D.IsAAdequate)
    (hc : 0 < D.numCrossings ∨ 0 < D.loops) (N : ℕ) :
    ∃ P : Polynomial ℤ, P.coeff 0 = 1 ∧
      (∑ i ∈ range (N + 1), X ^ i) * (P : PowerSeries ℤ) = vertexTail τ N := by
  classical
  have hst := IsStateTurning.of_isTurning D hτ
  set G : PowerSeries ℤ := ∑ i ∈ range (N + 1), X ^ i with hG
  set R := (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).range
  have hXR : (X : PowerSeries ℤ) ∈ R := ⟨Polynomial.X, by simp⟩
  have hGR : G ∈ R := sum_mem fun i _ => pow_mem hXR i
  have hterm : ∀ m ∈ D.vertexStates N, vertexTerm τ N m ∈ R := fun m hm =>
    mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem hXR _))
      (D.exists_coe_eq_vertexSeries o hm)
  have h1G : constantCoeff G = 1 := by
    rw [hG, map_sum, sum_range_succ', sum_eq_zero fun i _ => by simp]
    simp
  suffices h : ∃ T ∈ R, G * T = vertexTail τ N by
    obtain ⟨T, ⟨P, hP⟩, hT⟩ := h
    have hP' : (P : PowerSeries ℤ) = T := hP
    refine ⟨P, ?_, by rw [hP', hT]⟩
    have h1 := congrArg constantCoeff hT
    rwa [map_mul, h1G, one_mul, constantCoeff_vertexTail hst hA, ← hP',
      ← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe] at h1
  by_cases hl : 0 < D.loops
  · refine ⟨(∑ m ∈ D.vertexStates N, vertexTerm τ N m) * G ^ (D.loops - 1),
      mul_mem (sum_mem hterm) (pow_mem hGR _), ?_⟩
    rw [vertexTail, ← hG, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hl]
  have hl0 : D.loops = 0 := by omega
  obtain ⟨v, hv⟩ := exists_outer hτ (by omega)
  set S := ∑ m ∈ (D.vertexStates N).filter (fun m => m v = 0), vertexTerm τ N m
  have hS : S ∈ R := sum_mem fun m hm => hterm m (mem_filter.1 hm).1
  obtain ⟨η, A, φ, hη, hφ, -, hφt⟩ := LinkPoly.exists_turn_data
  have hφinj : Function.Injective φ := fun x y hxy => by
    rw [hφt, hφt] at hxy
    have h1 := PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
      (HahnSeries.ofPowerSeries_injective hxy)
    ext n
    have h2 := congrArg (coeff (8 * n)) h1
    rwa [coeff_expand_mul, coeff_expand_mul] at h2
  have hη' : (η : LaurentSeries ℂ) ^ 4 = -(A : LaurentSeries ℂ) ^ 2 := by
    simpa using congrArg Units.val hη
  have key := vertexSum_eq_loopWeight_mul η A φ N hη' hφ hτ hv
  rw [vertexSum_eq_mul_vertexTail hst hA η A φ hη hφ N,
    sum_congr rfl fun m hm => vertexWeight_eq_mul_vertexTerm hst hA η A φ hη hφ (mem_filter.1 hm).1,
    ← mul_sum, ← map_sum, hl0, pow_zero, mul_one, loopWeight_eq_mul_geom η A φ hη hφ N, ← hG,
    numCircles_eq, hl0, add_zero, ← groundCircles] at key
  have hX : φ (X ^ N) * ((η ^ (4 * (N : ℤ)) : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) *
      ((η ^ (4 * (N : ℤ)) : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) = 1 := by
    rw [map_pow, map_X_pow_eq_zpow η A φ hη hφ, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
      ← zpow_add]
    ring_nf
    simp
  have hXT : X ^ N * vertexTail τ N = G * S := by
    refine hφinj ?_
    rw [map_mul, map_mul]
    refine (Units.mul_right_inj ((A ^ ((D.numCrossings : ℤ) * N ^ 2) *
      η ^ (4 * ((N : ℤ) * D.groundCircles)) : (LaurentSeries ℂ)ˣ))).1 ?_
    rw [mul_left_comm, key]
    linear_combination (φ G * φ S * ((A ^ ((D.numCrossings : ℤ) * N ^ 2) *
      η ^ (4 * ((N : ℤ) * D.groundCircles)) : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ)) * hX
  obtain ⟨T, hT⟩ := hS
  have hT' : (T : PowerSeries ℤ) = S := hT
  have hdvd : (X : PowerSeries ℤ) ^ N ∣ (T : PowerSeries ℤ) := by
    have hu : IsUnit G := isUnit_iff_constantCoeff.2 (by rw [h1G]; exact isUnit_one)
    refine (hu.dvd_mul_left).1 ?_
    rw [hT', ← hXT]
    exact dvd_mul_right _ _
  obtain ⟨T', rfl⟩ : Polynomial.X ^ N ∣ T := Polynomial.X_pow_dvd_iff.2 fun d hd => by
    rw [← Polynomial.coeff_coe]
    exact PowerSeries.X_pow_dvd_iff.1 hdvd d hd
  refine ⟨(T' : PowerSeries ℤ), ⟨T', rfl⟩, mul_left_cancel₀ (pow_ne_zero N X_ne_zero) ?_⟩
  rw [hXT, ← hT', Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  ring

end PD

end Diagram
