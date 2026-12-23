/-
The coloured vertex sums of an adequate diagram as units times power series.
-/
import Canon.Lemmas.ColoredJones.Tail.VertexDegree
import Canon.Lemmas.ColoredJones.Tail.ZeroLimit
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The tail of the vertex sum

For an `A`-adequate diagram with a state turning the vertex sum of colour `N` is a unit times a
power series `Diagram.PD.vertexTail` in `q = A ^ (-4)` with constant coefficient `1`.  A state
enters the power `q ^ e` with `e` at least its distance from the ground state, so modulo `q ^ j`
only the states within distance `j` of the ground state matter.

## Main results

* `Diagram.PD.vertexSum_eq_mul_vertexTail`: the factorisation.
* `Diagram.PD.constantCoeff_vertexTail`: the constant coefficient is `1`.
* `Diagram.PD.dvd_sum_vertexTerm_sub`: the states that matter modulo a power of `q`.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

variable {D : PD}

/-- The power of `q` carried by a state: an eighth of its drop. -/
noncomputable def vertexExcess (τ : D.Dart → ℤ) (N : ℕ) (m : D.Dart → ℕ) : ℕ :=
  (vertexDrop τ N (fun d => (m d : ℤ)) / 8).toNat

/-- The series contributed by a state. -/
noncomputable def vertexTerm (τ : D.Dart → ℤ) (N : ℕ) (m : D.Dart → ℕ) : PowerSeries ℤ :=
  (-1) ^ (D.cornerForm N fun d => (m d : ℤ)).natAbs * X ^ vertexExcess τ N m * D.vertexSeries N m

/-- The vertex sum divided by its leading unit, as a power series in `q`. -/
noncomputable def vertexTail (τ : D.Dart → ℤ) (N : ℕ) : PowerSeries ℤ :=
  (∑ m ∈ D.vertexStates N, vertexTerm τ N m) * (∑ i ∈ range (N + 1), X ^ i) ^ D.loops

/-- The numbers of a state at a fixed difference from the ground state. -/
def stateNear (τ : D.Dart → ℤ) (z : D.Dart → ℤ) (N : ℕ) : D.Dart → ℕ := fun d =>
  (z d + N * spinVec (groundOut τ) d).toNat

/-! ### States -/

/-- The out counts are at most `N`. -/
theorem le_of_mem_vertexStates {N : ℕ} {m : D.Dart → ℕ} (hm : m ∈ D.vertexStates N) (d : D.Dart) :
    m d ≤ N := by
  have := (mem_vertexStates D).1 hm |>.1 d
  omega

/-- The arcs and crossings of a state, in the integers. -/
theorem cast_mem_vertexStates {N : ℕ} {m : D.Dart → ℕ} (hm : m ∈ D.vertexStates N) :
    (∀ d, (0 : ℤ) ≤ m d) ∧ (∀ d, (m d : ℤ) + m (D.edge d) = N) ∧
      ∀ c, ∑ i : ZMod 4, (m (c, i) : ℤ) = 2 * N := by
  obtain ⟨he, hc, -⟩ := (mem_vertexStates D).1 hm
  exact ⟨fun d => Int.natCast_nonneg _, fun d => by exact_mod_cast he d,
    fun c => by exact_mod_cast hc c⟩

/-- The bilinear form of a state is not negative. -/
theorem cornerForm_nonneg {N : ℕ} {m : D.Dart → ℕ} (hm : m ∈ D.vertexStates N) :
    0 ≤ D.cornerForm N fun d => (m d : ℤ) :=
  sum_nonneg fun d _ => mul_nonneg
    (sub_nonneg.2 (show (m d : ℤ) ≤ N by exact_mod_cast le_of_mem_vertexStates hm d))
    (Int.natCast_nonneg _)

variable {τ : D.Dart → ℤ} (hτ : D.IsStateTurning τ) (hA : D.IsAAdequate)
include hτ hA

/-- Eight times the excess is the drop. -/
theorem eight_mul_vertexExcess {N : ℕ} {m : D.Dart → ℕ} (hm : m ∈ D.vertexStates N) :
    8 * (vertexExcess τ N m : ℤ) = vertexDrop τ N fun d => (m d : ℤ) := by
  obtain ⟨hb, he, hc⟩ := cast_mem_vertexStates hm
  have h8 := eight_dvd_vertexDrop hτ hb he hc
  have h0 : (0 : ℤ) ≤ vertexDrop τ N fun d => (m d : ℤ) := by
    rcases isEmpty_or_nonempty D.Dart with h | ⟨⟨d⟩⟩
    · have hmg : (fun d => (m d : ℤ)) = fun d => (N : ℤ) * spinVec (groundOut τ) d :=
        funext fun d => isEmptyElim d
      rw [hmg, vertexDrop_smul_groundOut hτ hA]
    · exact le_trans (by positivity) (eight_mul_abs_le_vertexDrop hτ hA hb he hc d)
  rw [vertexExcess, Int.toNat_of_nonneg (Int.ediv_nonneg h0 (by norm_num)),
    Int.mul_ediv_cancel' h8]

/-- A state enters the power of `q` at least its distance from the ground state. -/
theorem abs_sub_le_vertexExcess {N : ℕ} {m : D.Dart → ℕ} (hm : m ∈ D.vertexStates N)
    (d : D.Dart) : |(m d : ℤ) - N * spinVec (groundOut τ) d| ≤ vertexExcess τ N m := by
  obtain ⟨hb, he, hc⟩ := cast_mem_vertexStates hm
  have := eight_mul_abs_le_vertexDrop hτ hA hb he hc d
  rw [← eight_mul_vertexExcess hτ hA hm] at this
  omega

/-! ### The factorisation -/

omit hτ hA in
/-- The powers of `q` as powers of `η`. -/
theorem map_X_pow_eq_zpow {R : Type*} [CommRing R] (η A : Rˣ)
    (φ : PowerSeries ℤ →+* R) (hη : η ^ 4 = -A ^ 2)
    (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (i : ℕ) :
    φ X ^ i = ((η ^ ((-8 : ℤ) * i) : Rˣ) : R) := by
  have h4 : η ^ (4 : ℤ) = -(A ^ (2 : ℤ)) := by simpa [zpow_ofNat] using hη
  have h8 : A ^ (-4 : ℤ) = η ^ (-8 : ℤ) := by
    rw [show (-8 : ℤ) = 4 * (-2) by norm_num, zpow_mul, h4, Even.neg_zpow (by decide : Even (-2 : ℤ)),
      ← zpow_mul]
    norm_num
  rw [hφ, h8, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- **The weight of a state is the leading unit times its term.** -/
theorem vertexWeight_eq_mul_vertexTerm {R : Type*} [CommRing R] (η A : Rˣ)
    (φ : PowerSeries ℤ →+* R) (hη : η ^ 4 = -A ^ 2)
    (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {N : ℕ} {m : D.Dart → ℕ} (hm : m ∈ D.vertexStates N) :
    D.vertexWeight η A φ τ N m =
      ((A ^ ((D.numCrossings : ℤ) * N ^ 2) * η ^ (4 * ((N : ℤ) * D.groundCircles)) : Rˣ) : R) *
        φ (vertexTerm τ N m) := by
  have h4 : η ^ (4 : ℤ) = -(A ^ (2 : ℤ)) := by simpa [zpow_ofNat] using hη
  have hq := map_X_pow_eq_zpow η A φ hη hφ
  have hsign : η ^ (4 : ℤ) * A ^ (-2 : ℤ) = -1 := by
    rw [h4, neg_mul, ← zpow_add]
    norm_num
  set r := (D.cornerForm N fun d => (m d : ℤ)).natAbs with hr
  have hr' : (r : ℤ) = D.cornerForm N fun d => (m d : ℤ) :=
    Int.natAbs_of_nonneg (cornerForm_nonneg hm)
  have he := eight_mul_vertexExcess hτ hA hm
  have hT : D.weightTurnExponent τ N (fun d => (m d : ℤ)) =
      4 * ((N : ℤ) * D.groundCircles) + 4 * r + (-8 : ℤ) * vertexExcess τ N m := by
    rw [vertexDrop, weightAExponent, ← hr'] at he
    linarith
  have hu : A ^ D.weightAExponent N (fun d => (m d : ℤ)) *
      η ^ D.weightTurnExponent τ N (fun d => (m d : ℤ)) =
      A ^ ((D.numCrossings : ℤ) * N ^ 2) * η ^ (4 * ((N : ℤ) * D.groundCircles)) *
        ((-1) ^ r * η ^ ((-8 : ℤ) * vertexExcess τ N m)) := by
    rw [hT, weightAExponent, ← hr', ← hsign, mul_pow, ← zpow_natCast (η ^ (4 : ℤ)),
      ← zpow_natCast (A ^ (-2 : ℤ)), ← zpow_mul, ← zpow_mul, zpow_add, zpow_add, sub_eq_add_neg,
      zpow_add, ← neg_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [vertexWeight, hu, vertexTerm, ← hr, map_mul, map_mul, map_pow, map_pow, map_neg, map_one,
    hq]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  ring

omit hτ hA in
/-- The value of a circle is a power of `η` times `1 + q + ... + q ^ N`. -/
theorem loopWeight_eq_mul_geom {R : Type*} [CommRing R] (η A : Rˣ)
    (φ : PowerSeries ℤ →+* R) (hη : η ^ 4 = -A ^ 2)
    (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (N : ℕ) :
    loopWeight η N = ((η ^ (4 * (N : ℤ)) : Rˣ) : R) * φ (∑ i ∈ range (N + 1), X ^ i) := by
  have hq := map_X_pow_eq_zpow η A φ hη hφ
  rw [loopWeight, map_sum, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := by simpa [Nat.lt_succ_iff] using mem_range.1 hi
  rw [map_pow, hq, ← Units.val_mul, ← zpow_add]
  congr 2
  rw [show ((N + 1 - 1 - i : ℕ) : ℤ) = (N : ℤ) - i by omega]
  ring

/-- **The vertex sum is a unit times its tail.** -/
theorem vertexSum_eq_mul_vertexTail {R : Type*} [CommRing R] (η A : Rˣ)
    (φ : PowerSeries ℤ →+* R) (hη : η ^ 4 = -A ^ 2)
    (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (N : ℕ) :
    D.vertexSum η A φ τ N =
      ((A ^ ((D.numCrossings : ℤ) * N ^ 2) *
          η ^ (4 * ((N : ℤ) * D.numCircles fun _ => false)) : Rˣ) : R) *
        φ (vertexTail τ N) := by
  have hw := fun m (hm : m ∈ D.vertexStates N) =>
    vertexWeight_eq_mul_vertexTerm hτ hA η A φ hη hφ hm
  have hl := loopWeight_eq_mul_geom η A φ hη hφ N
  rw [vertexSum, sum_congr rfl hw, hl, ← mul_sum, ← map_sum, mul_pow, ← map_pow, vertexTail,
    map_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast (η ^ (4 * (N : ℤ))), ← zpow_mul,
    numCircles_eq, ← groundCircles]
  push_cast
  rw [mul_add, mul_add, zpow_add]
  simp only [Units.val_mul, mul_assoc, mul_comm, mul_left_comm]

/-! ### The ground state -/

omit hτ hA in
/-- The ground state of colour `N`, as a state near itself. -/
theorem cast_stateNear_zero (N : ℕ) (d : D.Dart) :
    ((stateNear τ 0 N d : ℕ) : ℤ) = N * spinVec (groundOut τ) d := by
  simp only [stateNear, Pi.zero_apply, zero_add, spinVec]
  split <;> simp

/-- The ground state is a state. -/
theorem stateNear_zero_mem (N : ℕ) : stateNear τ 0 N ∈ D.vertexStates N := by
  have hg := isSpinState_groundOut hτ
  refine (mem_vertexStates D).2 ⟨fun d => ?_, fun c => ?_, fun c => ?_⟩
  · have h1 : (stateNear τ 0 N d : ℤ) + stateNear τ 0 N (D.edge d) = N := by
      rw [cast_stateNear_zero, cast_stateNear_zero]
      simp only [spinVec, hg.1]
      cases groundOut τ d <;> simp
    exact_mod_cast h1
  · have h1 : ∑ i : ZMod 4, (stateNear τ 0 N (c, i) : ℤ) = 2 * N := by
      simp only [cast_stateNear_zero, ← mul_sum]
      rw [show ∑ i : ZMod 4, spinVec (groundOut τ) (c, i) = 2 from hg.2 c, mul_comm]
    exact_mod_cast h1
  · have h1 : (N : ℤ) ≤ (D.underSum (stateNear τ 0 N) c : ℕ) := by
      rw [cast_underSum]
      have h2 : D.underSum (fun d => (stateNear τ 0 N d : ℤ)) c =
          N * D.underSum (spinVec (groundOut τ)) c := by
        simp only [cast_stateNear_zero, underSum, mul_sum, mul_ite, mul_zero]
      have h3 : 0 ≤ D.underSum (spinVec (groundOut τ)) c := sum_nonneg fun i _ => by
        simp only [spinVec]
        split_ifs <;> simp
      have h4 := underCount_groundOut_ne_zero hτ hA c
      rw [← underSum_spinVec] at h4
      rw [h2]
      exact le_mul_of_one_le_right (by omega) (by omega)
    exact_mod_cast h1

/-- The ground state is the only state without excess. -/
theorem eq_stateNear_zero {N : ℕ} {m : D.Dart → ℕ} (hm : m ∈ D.vertexStates N)
    (he : vertexExcess τ N m = 0) : m = stateNear τ 0 N := funext fun d => by
  have h := abs_sub_le_vertexExcess hτ hA hm d
  rw [he, Nat.cast_zero, abs_nonpos_iff, sub_eq_zero, ← cast_stateNear_zero] at h
  exact_mod_cast h

/-- **The tail starts with `1`.** -/
theorem constantCoeff_vertexTail (N : ℕ) : constantCoeff (vertexTail τ N) = 1 := by
  classical
  have h0 : constantCoeff (∑ i ∈ range (N + 1), (X : PowerSeries ℤ) ^ i) = 1 := by
    rw [map_sum, sum_range_succ', sum_eq_zero fun i _ => by simp]
    simp
  have hg : (fun d => (stateNear τ 0 N d : ℤ)) = fun d => (N : ℤ) * spinVec (groundOut τ) d :=
    funext (cast_stateNear_zero N)
  have hR : D.cornerForm N (fun d => (N : ℤ) * spinVec (groundOut τ) d) = 0 := by
    have h : D.cornerForm N (fun d => (N : ℤ) * spinVec (groundOut τ) d) =
        (N : ℤ) ^ 2 * D.cornerForm 1 (spinVec (groundOut τ)) := by
      rw [cornerForm, cornerForm, mul_sum]
      exact sum_congr rfl fun d _ => by ring
    rw [h, cornerForm_one_groundOut hτ hA, mul_zero]
  rw [vertexTail, map_mul, map_pow, h0, one_pow, mul_one, map_sum,
    sum_eq_single (stateNear τ 0 N)]
  · simp [vertexTerm, vertexExcess, hg, hR, vertexDrop_smul_groundOut hτ hA,
      constantCoeff_vertexSeries]
  · intro m hm hne
    have : vertexExcess τ N m ≠ 0 := fun h => hne (eq_stateNear_zero hτ hA hm h)
    simp [vertexTerm, this]
  · exact fun h => absurd (stateNear_zero_mem hτ hA N) h

/-! ### States far from the ground state -/

/-- Modulo `q ^ j` only the states within distance `j` of the ground state matter. -/
theorem dvd_sum_vertexTerm_sub (N j : ℕ) :
    (X : PowerSeries ℤ) ^ j ∣ (∑ m ∈ D.vertexStates N, vertexTerm τ N m) -
      ∑ z ∈ Fintype.piFinset (fun _ : D.Dart => Icc (-(j : ℤ)) j),
        if (∀ d, 0 ≤ z d + (N : ℕ) * spinVec (groundOut τ) d) ∧
            stateNear τ z N ∈ D.vertexStates N
          then vertexTerm τ N (stateNear τ z N) else 0 := by
  classical
  have hsum : (∑ z ∈ Fintype.piFinset (fun _ : D.Dart => Icc (-(j : ℤ)) j),
      if (∀ d, 0 ≤ z d + (N : ℕ) * spinVec (groundOut τ) d) ∧
          stateNear τ z N ∈ D.vertexStates N
        then vertexTerm τ N (stateNear τ z N) else 0) =
      ∑ m ∈ (D.vertexStates N).filter
        (fun m => ∀ d, |(m d : ℤ) - N * spinVec (groundOut τ) d| ≤ j), vertexTerm τ N m := by
    rw [← sum_filter]
    refine sum_bij' (fun z _ => stateNear τ z N)
      (fun m _ d => (m d : ℤ) - N * spinVec (groundOut τ) d) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro z hz
      simp only [mem_filter, Fintype.mem_piFinset, mem_Icc] at hz ⊢
      refine ⟨hz.2.2, fun d => ?_⟩
      rw [stateNear, Int.toNat_of_nonneg (hz.2.1 d), add_sub_cancel_right, abs_le]
      exact hz.1 d
    · intro m hm
      simp only [mem_filter, Fintype.mem_piFinset, mem_Icc] at hm ⊢
      refine ⟨fun d => abs_le.1 (hm.2 d), fun d => by simp, ?_⟩
      convert hm.1 using 1
      funext d
      simp [stateNear]
    · intro z hz
      simp only [mem_filter] at hz
      funext d
      simp only [stateNear, Int.toNat_of_nonneg (hz.2.1 d), add_sub_cancel_right]
    · intro m _
      funext d
      simp [stateNear]
  rw [hsum, ← sum_filter_add_sum_filter_not (D.vertexStates N)
    fun m => ∀ d, |(m d : ℤ) - N * spinVec (groundOut τ) d| ≤ j, add_sub_cancel_left]
  refine dvd_sum fun m hm => ?_
  obtain ⟨hm, hne⟩ := mem_filter.1 hm
  push Not at hne
  obtain ⟨d, hd⟩ := hne
  have := abs_sub_le_vertexExcess hτ hA hm d
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _) _

end PD

end Diagram
