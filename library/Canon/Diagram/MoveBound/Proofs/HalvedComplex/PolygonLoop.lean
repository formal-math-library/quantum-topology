/-
Polygonal loops and the turns of maps to the circle along them.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ProjectiveLine
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.CircleValuedDegree

/-!
# Polygonal loops

A closed sequence of points whose segments lie in a set gives a loop there, by one formula.  If a
map to the circle turns uniformly along each segment, its degree on the loop is the sum of the
turns.  Two loops whose segments lie pairwise in convex parts of the set are homotopic.

## Main definitions

* `LowDimensionalTopology.polygonPoint`, `LowDimensionalTopology.polygonPath`.

## Main results

* `LowDimensionalTopology.circleDegreeHom_polygonPath`, `LowDimensionalTopology.homotopic_polygonPath`.
* `LowDimensionalTopology.not_nullhomotopic_line_comp`.
-/

open Set Canon
open scoped unitInterval Real

noncomputable section

namespace LowDimensionalTopology

variable {ι : Type*} {Z : Set (ι → ℝ)} {q q' : ℕ → ι → ℝ} {N : ℕ}

/-- Zero below `0`, one above `1`, and the identity between. -/
def ramp (t : ℝ) : ℝ :=
  max 0 (min 1 t)

/-- The point at time `t` of the polygon through the first `N + 1` points of a sequence. -/
def polygonPoint (q : ℕ → ι → ℝ) (N : ℕ) (t : ℝ) : ι → ℝ :=
  q 0 + ∑ i ∈ Finset.range N, ramp (N * t - i) • (q (i + 1) - q i)

/-- The polygon runs uniformly along its segments. -/
theorem sum_ramp {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℕ → E) {i : ℕ} (hi : i < N) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    ∑ j ∈ Finset.range N, ramp ((N : ℝ) * ((i + r) / N) - j) • a j =
      ∑ j ∈ Finset.range i, a j + r • a i := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [mul_div_cancel₀ _ hN, ← Finset.sum_subset (Finset.range_subset_range.2 hi) fun j _ hj => ?_,
    Finset.sum_range_succ]
  · congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Finset.mem_range.1 hj
      rw [ramp, min_eq_left (by linarith [hr.1]), max_eq_right zero_le_one, one_smul]
    · rw [ramp, add_sub_cancel_left, min_eq_right hr.2, max_eq_right hr.1]
  · have : (i : ℝ) + 1 ≤ j := by
      rw [Finset.mem_range, not_lt] at hj
      exact_mod_cast hj
    rw [ramp, min_eq_right (by linarith [hr.2]), max_eq_left (by linarith [hr.2]), zero_smul]

/-- The polygon runs uniformly along its segments. -/
theorem polygonPoint_segment {i : ℕ} (hi : i < N) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    polygonPoint q N ((i + r) / N) = (1 - r) • q i + r • q (i + 1) := by
  rw [polygonPoint, sum_ramp _ hi hr, Finset.sum_range_sub]
  module

/-- Every time is on one of the segments. -/
theorem exists_segment_time (hN : 0 < N) (t : I) :
    ∃ i < N, ∃ r ∈ Icc (0 : ℝ) 1, (t : ℝ) = (i + r) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases eq_or_lt_of_le t.2.2 with h | h
  · refine ⟨N - 1, by omega, 1, right_mem_Icc.2 zero_le_one, ?_⟩
    rw [h, Nat.cast_pred hN]
    field_simp
    ring
  · have h0 : 0 ≤ (N : ℝ) * t := mul_nonneg hN'.le t.2.1
    refine ⟨⌊(N : ℝ) * t⌋₊, (Nat.floor_lt h0).2 (by nlinarith), N * t - ⌊(N : ℝ) * t⌋₊,
      ⟨by linarith [Nat.floor_le h0], by linarith [Nat.lt_floor_add_one ((N : ℝ) * t)]⟩, ?_⟩
    rw [add_sub_cancel, mul_div_cancel_left₀ _ hN'.ne']

/-- The polygon is continuous. -/
@[fun_prop]
theorem continuous_polygonPoint (q : ℕ → ι → ℝ) (N : ℕ) : Continuous (polygonPoint q N) := by
  unfold polygonPoint ramp
  fun_prop

/-- The polygon of a closed sequence whose segments lie in a set, as a loop there. -/
def polygonPath (hN : 0 < N) (hclosed : q N = q 0)
    (h : ∀ i < N, segment ℝ (q i) (q (i + 1)) ⊆ Z) :
    Path (⟨q 0, h 0 hN (left_mem_segment ℝ _ _)⟩ : Z) ⟨q 0, h 0 hN (left_mem_segment ℝ _ _)⟩ where
  toFun t := ⟨polygonPoint q N t, by
    obtain ⟨i, hi, r, hr, ht⟩ := exists_segment_time hN t
    rw [ht, polygonPoint_segment hi hr]
    exact h i hi ⟨1 - r, r, by linarith [hr.2], hr.1, by ring, rfl⟩⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by
    have := polygonPoint_segment (q := q) (N := N) (r := 0) hN ⟨le_rfl, zero_le_one⟩
    simpa using this)
  target' := Subtype.ext (by
    have h1 := polygonPoint_segment (q := q) (i := N - 1) (N := N) (r := 1) (by omega)
      ⟨zero_le_one, le_rfl⟩
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [show ((N - 1 : ℕ) : ℝ) + 1 = N by rw [Nat.cast_pred hN]; ring, div_self hN',
      show N - 1 + 1 = N by omega, hclosed] at h1
    simpa using h1)

/-- If a map to the circle turns uniformly on each segment, its degree on the polygon is the sum of
the turns. -/
theorem circleDegreeHom_polygonPath (hN : 0 < N) (hclosed : q N = q 0)
    (h : ∀ i < N, segment ℝ (q i) (q (i + 1)) ⊆ Z) (f : C(Z, Circle)) (F : (ι → ℝ) → Circle)
    (hF : ∀ x : Z, f x = F x) (d : ℕ → ℝ) {k : ℤ}
    (hd : ∀ i < N, ∀ r ∈ Icc (0 : ℝ) 1,
      F ((1 - r) • q i + r • q (i + 1)) = F (q i) * Circle.exp (2 * π * (r * d i)))
    (hk : ∑ i ∈ Finset.range N, d i = k) :
    circleDegreeHom f _ (FundamentalGroup.fromPath (.mk (polygonPath hN hclosed h))) =
      Multiplicative.ofAdd k := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (F (q 0))
  have hq : ∀ i ≤ N, F (q i) = Circle.exp (a + 2 * π * ∑ j ∈ Finset.range i, d j) := fun i hi => by
    induction i with
    | zero => simp [ha]
    | succ i ih =>
      have h1 := hd i (by omega) 1 ⟨zero_le_one, le_rfl⟩
      simp only [sub_self, zero_smul, one_smul, zero_add, one_mul] at h1
      rw [h1, ih (by omega), ← Circle.exp_add, Finset.sum_range_succ]
      ring_nf
  refine circleDegreeHom_of_lift f
    ⟨fun t => a + 2 * π * ∑ i ∈ Finset.range N, ramp (N * (t : ℝ) - i) • d i,
      by unfold ramp; fun_prop⟩ (fun t => ?_) ?_
  · obtain ⟨i, hi, r, hr, ht⟩ := exists_segment_time hN t
    rw [hF]
    show Circle.exp (a + 2 * π * ∑ i ∈ Finset.range N, ramp (N * (t : ℝ) - i) • d i) =
      F (polygonPoint q N t)
    rw [ht, sum_ramp _ hi hr, polygonPoint_segment hi hr, hd i hi r hr, hq i hi.le,
      ← Circle.exp_add, smul_eq_mul]
    ring_nf
  · show (a + 2 * π * ∑ i ∈ Finset.range N, ramp (N * ((1 : I) : ℝ) - i) • d i) -
      (a + 2 * π * ∑ i ∈ Finset.range N, ramp (N * ((0 : I) : ℝ) - i) • d i) = 2 * π * k
    have e1 : ∀ i ∈ Finset.range N, ramp ((N : ℝ) * ((1 : I) : ℝ) - i) • d i = d i := fun i hi => by
      have : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
      rw [ramp, min_eq_left (by simp; linarith), max_eq_right zero_le_one, one_smul]
    have e0 : ∀ i ∈ Finset.range N, ramp ((N : ℝ) * ((0 : I) : ℝ) - i) • d i = 0 := fun i _ => by
      have : (0 : ℝ) ≤ i := i.cast_nonneg
      rw [ramp, min_eq_right (by simp; linarith), max_eq_left (by simp), zero_smul]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e0, hk, Finset.sum_const_zero]
    ring

/-- Polygons whose segments lie in pairs in convex parts of a set give homotopic closed curves. -/
theorem homotopic_polygonPath (hN : 0 < N) (hclosed : q N = q 0) (hclosed' : q' N = q' 0)
    (h : ∀ i < N, segment ℝ (q i) (q (i + 1)) ⊆ Z)
    (h' : ∀ i < N, segment ℝ (q' i) (q' (i + 1)) ⊆ Z)
    (hC : ∀ i < N, ∃ C ⊆ Z, Convex ℝ C ∧ q i ∈ C ∧ q (i + 1) ∈ C ∧ q' i ∈ C ∧ q' (i + 1) ∈ C) :
    (polygonPath hN hclosed h).circleCurve.Homotopic
      (polygonPath hN hclosed' h').circleCurve := by
  let P := polygonPath hN hclosed h
  let P' := polygonPath hN hclosed' h'
  have hmem : ∀ (s : I) (z : Circle),
      (1 - (s : ℝ)) • (P.circleCurve z : ι → ℝ) + (s : ℝ) • (P'.circleCurve z : ι → ℝ) ∈ Z := by
    intro s z
    obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
    rw [Path.circleCurve_exp, Path.circleCurve_exp]
    obtain ⟨i, hi, r, hr, ht⟩ := exists_segment_time hN t
    obtain ⟨C, hCZ, hcv, h1, h2, h3, h4⟩ := hC i hi
    refine hCZ (hcv ?_ ?_ (by linarith [s.2.2]) s.2.1 (by ring)) <;>
      show polygonPoint _ N t ∈ C <;> rw [ht, polygonPoint_segment hi hr]
    · exact hcv h1 h2 (by linarith [hr.2]) hr.1 (by ring)
    · exact hcv h3 h4 (by linarith [hr.2]) hr.1 (by ring)
  exact ⟨{
    toFun := fun w => ⟨_, hmem w.1 w.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (by simp [P])
    map_one_left := fun z => Subtype.ext (by simp [P']) }⟩

/-- A loop along which a map to the circle turns once has a direction that is not null-homotopic
among lines. -/
theorem not_nullhomotopic_line_comp {X : Type*} [TopologicalSpace X] {x : X} (p : Path x x)
    (f : C(X, Circle))
    (hp : circleDegreeHom f x (FundamentalGroup.fromPath (.mk p)) = Multiplicative.ofAdd 1) :
    ¬ (RealProjectivePlane.line.comp (f.comp p.circleCurve)).Nullhomotopic := by
  obtain ⟨L, k, hL, hk⟩ := exists_loop_lift f p
  rw [circleDegreeHom_of_lift f L hL hk, EmbeddingLike.apply_eq_iff_eq] at hp
  subst hp
  have hq : Topology.IsQuotientMap fun w : I × I => (w.1, Circle.exp (2 * π * w.2)) :=
    Topology.IsQuotientMap.of_surjective_continuous
      (Function.surjective_id.prodMap Canon.surjective_exp_two_pi) (by fun_prop)
  let A : I × I → ℝ := fun w => (1 - (w.1 : ℝ)) * L w.2 + (w.1 : ℝ) * (2 * π * w.2)
  have hA : Function.FactorsThrough (fun w => Circle.exp (A w))
      fun w : I × I => (w.1, Circle.exp (2 * π * w.2)) := by
    rintro ⟨s, u⟩ ⟨s', v⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.injEq .. ▸ h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hst : (u : ℝ) = v + m := by
      have := Real.two_pi_pos
      nlinarith
    have h1 : -1 ≤ m ∧ m ≤ 1 := by
      have := u.2.1; have := u.2.2; have := v.2.1; have := v.2.2
      have ha : ((-1 : ℤ) : ℝ) ≤ m := by push_cast; linarith
      have hb : (m : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact ⟨Int.cast_le.1 ha, Int.cast_le.1 hb⟩
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · push_cast at hst
      obtain rfl : u = 0 := Subtype.ext (show (u : ℝ) = 0 by linarith [u.2.1, v.2.2])
      obtain rfl : v = 1 := Subtype.ext (show (v : ℝ) = 1 by simp at hst; linarith)
      refine Circle.exp_eq_exp.2 ⟨-1, ?_⟩
      simp only [A, Icc.coe_zero, Icc.coe_one]
      push_cast at hk ⊢
      linear_combination (-(1 - (s : ℝ))) * hk
    · obtain rfl : u = v := Subtype.ext (by simpa using hst)
      rfl
    · push_cast at hst
      obtain rfl : v = 0 := Subtype.ext (show (v : ℝ) = 0 by linarith [v.2.1, u.2.2])
      obtain rfl : u = 1 := Subtype.ext (show (u : ℝ) = 1 by rw [Icc.coe_zero] at hst; linarith)
      refine Circle.exp_eq_exp.2 ⟨1, ?_⟩
      simp only [A, Icc.coe_zero, Icc.coe_one]
      push_cast at hk ⊢
      linear_combination (1 - (s : ℝ)) * hk
  let H : C(I × Circle, Circle) := Topology.IsQuotientMap.lift
    (f := (⟨fun w : I × I => (w.1, Circle.exp (2 * π * w.2)), by fun_prop⟩ : C(I × I, I × Circle)))
    hq ⟨fun w => Circle.exp (A w), by fun_prop⟩ hA
  have hH : ∀ s t : I, H (s, Circle.exp (2 * π * t)) = Circle.exp (A (s, t)) := fun s t =>
    DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp
      (f := (⟨fun w : I × I => (w.1, Circle.exp (2 * π * w.2)), by fun_prop⟩ :
        C(I × I, I × Circle)))
      hq ⟨fun w => Circle.exp (A w), by fun_prop⟩ hA) (s, t)
  have hhom : (f.comp p.circleCurve).Homotopic (ContinuousMap.id Circle) :=
    ⟨{  toFun := H
        continuous_toFun := H.continuous
        map_zero_left := fun z => by
          obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
          simp [hH, A, hL, Path.circleCurve_exp]
        map_one_left := fun z => by
          obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
          simp [hH, A] }⟩
  rintro ⟨y, hy⟩
  exact RealProjectivePlane.not_nullhomotopic_line
    ⟨y, (((ContinuousMap.Homotopic.refl RealProjectivePlane.line).comp hhom).symm.trans hy)⟩

end LowDimensionalTopology
