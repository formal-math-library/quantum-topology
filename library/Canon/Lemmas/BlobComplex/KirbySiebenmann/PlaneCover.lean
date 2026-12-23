/-
Rings round the lattice points of the plane.
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Rings round the lattice points of the plane

## Main results

* `KirbySiebenmann.isPathConnected_ring`: rings are path connected.
* `KirbySiebenmann.isPathConnected_outer`: so is the plane without small squares round the lattice
  points.
* `KirbySiebenmann.exists_forall_ring`: what holds on a sphere and is open holds on a ring.
-/

open Set

namespace KirbySiebenmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A ring** is path connected. -/
theorem isPathConnected_ring (hE : 1 < Module.rank ℝ E) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (c : E) : IsPathConnected {t | ‖t - c‖ ∈ Ioo a b} := by
  have h := (isPathConnected_sphere hE 0 zero_le_one).prod
    ((convex_Ioo a b).isPathConnected (nonempty_Ioo.2 hab))
  convert h.image (f := fun q : E × ℝ => c + q.2 • q.1) (by fun_prop) using 1
  ext t
  constructor
  · intro ht
    have hz : ‖t - c‖ ≠ 0 := (ha.trans_lt ht.1).ne'
    exact ⟨(‖t - c‖⁻¹ • (t - c), ‖t - c‖), ⟨by simp [norm_smul, hz], ht⟩,
      by simp [smul_inv_smul₀ hz]⟩
  · rintro ⟨q, hq, rfl⟩
    have h1 : ‖q.1‖ = 1 := by simpa using hq.1
    rw [mem_ofPred_eq, add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_eq_abs,
      abs_of_pos (ha.trans_lt hq.2.1)]
    exact hq.2

/-- An open set that contains a sphere contains a ring. -/
theorem exists_forall_ring [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {a : ℝ} (ha : 0 < a)
    (h : ∀ t, ‖t‖ = a → t ∈ U) : ∃ δ ∈ Ioc 0 a, ∀ t, ‖t‖ ∈ Ioo (a - δ) (a + δ) → t ∈ U := by
  have := FiniteDimensional.proper_real E
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_sphere (0 : E) a).exists_thickening_subset_open hU
    fun t ht => h t (by simpa using ht)
  refine ⟨min δ a, ⟨lt_min hδ ha, min_le_right _ _⟩, fun t ht => hδU ?_⟩
  have ht0 : 0 < ‖t‖ := by linarith [ht.1, min_le_right δ a]
  rw [Metric.mem_thickening_iff]
  refine ⟨(a / ‖t‖) • t, by simp [norm_smul, abs_of_pos ha, ht0.ne'], ?_⟩
  have h1 : ‖t - (a / ‖t‖) • t‖ = |‖t‖ - a| := by
    rw [← one_smul ℝ t, smul_smul, mul_one, ← sub_smul, norm_smul, one_smul, Real.norm_eq_abs,
      ← abs_of_pos ht0, ← abs_mul, abs_of_pos ht0, sub_mul, one_mul, div_mul_cancel₀ _ ht0.ne']
  rw [dist_eq_norm, h1, abs_lt]
  constructor <;> linarith [ht.1, ht.2, min_le_left δ a]

/-- Going to the middle between two integers one goes away from the integers. -/
theorem abs_sub_round_le {x z : ℝ} (hz : z ∈ segment ℝ x (⌊x⌋ + 1 / 2)) :
    |x - round x| ≤ |z - round z| := by
  rw [segment_eq_uIcc] at hz
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  have hz' : ⌊z⌋ = ⌊x⌋ := by
    rw [Int.floor_eq_iff]
    rcases mem_uIcc.1 hz with h | h <;> constructor <;> linarith
  rw [abs_sub_round_eq_min, abs_sub_round_eq_min, Int.fract, Int.fract, hz', le_min_iff]
  rcases mem_uIcc.1 hz with h | h
  · exact ⟨(min_le_left _ _).trans (by linarith), (min_le_left _ _).trans (by linarith)⟩
  · exact ⟨(min_le_right _ _).trans (by linarith), (min_le_right _ _).trans (by linarith)⟩

/-- The middle between two integers. -/
theorem abs_sub_round_half (n : ℤ) : |(n + 1 / 2 : ℝ) - round (n + 1 / 2 : ℝ)| = 1 / 2 := by
  rw [abs_sub_round_eq_min, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The nearest integer. -/
theorem round_eq_of_abs_sub_lt {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 2) : round x = k := by
  rw [abs_lt] at h
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith

/-- The lattice point at a distance less than `1/2`. -/
theorem round_eq_of_norm_sub_lt {ι : Type*} [Fintype ι] {t : ι → ℝ} {v : ι → ℤ}
    (h : ‖t - fun i => (v i : ℝ)‖ < 1 / 2) : (fun i => round (t i)) = v :=
  funext fun i => round_eq_of_abs_sub_lt ((norm_le_pi_norm (t - fun i => (v i : ℝ)) i).trans_lt h)

/-- One coordinate moves along a segment. -/
theorem joinedIn_update {ι : Type*} [DecidableEq ι] {S : Set (ι → ℝ)} {t : ι → ℝ} {i : ι} {x : ℝ}
    (h : ∀ z ∈ segment ℝ (t i) x, Function.update t i z ∈ S) :
    JoinedIn S t (Function.update t i x) := by
  refine .of_segment_subset ?_
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  convert h _ ⟨a, b, ha, hb, hab, rfl⟩ using 1
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj, ← add_mul, hab]

/-- **The plane without small squares round the lattice points** is path connected. -/
theorem isPathConnected_outer {r : ℝ} (hr : r < 1 / 2) :
    IsPathConnected {t : Fin 2 → ℝ | ∃ i, r < |t i - round (t i)|} := by
  have h2 : |(1 / 2 : ℝ) - round (1 / 2 : ℝ)| = 1 / 2 := by simpa using abs_sub_round_half 0
  refine ⟨fun _ => 1 / 2, ⟨0, by rwa [h2]⟩, fun {t} ht => ?_⟩
  obtain ⟨i, hi⟩ := ht
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne i
  -- the coordinate `i` goes to the middle, then the other one, then `i` again
  set S := {t : Fin 2 → ℝ | ∃ i, r < |t i - round (t i)|}
  let t₁ := Function.update t i (⌊t i⌋ + 1 / 2)
  let t₂ := Function.update t₁ j (1 / 2)
  have h1 : JoinedIn S t t₁ := joinedIn_update fun z hz =>
    ⟨i, by simpa using hi.trans_le (abs_sub_round_le hz)⟩
  have h3 : JoinedIn S t₁ t₂ := joinedIn_update fun z _ => ⟨i, by
    rw [Function.update_of_ne hj.symm, show t₁ i = _ from Function.update_self ..,
      abs_sub_round_half]
    exact hr⟩
  have h4 : JoinedIn S t₂ (Function.update t₂ i (1 / 2)) := joinedIn_update fun z _ => ⟨j, by
    rw [Function.update_of_ne hj, show t₂ j = _ from Function.update_self .., h2]
    exact hr⟩
  convert ((h1.trans h3).trans h4).symm using 1
  ext k
  rcases eq_or_ne k i with rfl | hk
  · simp
  · obtain rfl : k = j := by omega
    simp [t₂, hj]

end KirbySiebenmann
