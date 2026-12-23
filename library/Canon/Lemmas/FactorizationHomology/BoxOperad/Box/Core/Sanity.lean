/-
Tests of the structure of a bounded open box and of its set of points.
-/
import Canon.Lemmas.FactorizationHomology.BoxOperad.Box.Core
import Mathlib.Analysis.BoxIntegral.Box.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Tests of the set of points of a box

The sets of boxes are exactly the products of non-empty bounded open intervals, each of one box.
In every dimension such a set is non-empty, open, bounded, convex and connected, and its closure
and volume are those of the product of its sides.  The empty set, a point, the whole space, a
closed interval, two intervals and a round disc are no boxes.  Boxes correspond to Mathlib's boxes
with the same ends.
-/

namespace FactorizationHomology

namespace RnBox

open MeasureTheory

/-- Any centre and any positive half sides are those of a box. -/
theorem exists_center_radius_eq (n : ℕ) (c r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ a : RnBox n, a.center = c ∧ a.radius = r :=
  ⟨⟨c, r, hr⟩, rfl, rfl⟩

/-- The half sides of a box are exactly the tuples of positive numbers. -/
theorem exists_radius_eq_iff (n : ℕ) (r : Fin n → ℝ) :
    (∃ a : RnBox n, a.radius = r) ↔ ∀ i, 0 < r i :=
  ⟨fun ⟨a, ha⟩ i => ha ▸ a.radius_pos i, fun h => ⟨⟨0, r, h⟩, rfl⟩⟩

/-- **Example.** The unit square about the origin is the open cube. -/
theorem exists_set_eq_cube (n : ℕ) :
    ∃ a : RnBox n, a.center = 0 ∧ a.radius = 1 ∧ a.set = {x | ∀ i, |x i| < 1} :=
  ⟨⟨0, 1, fun _ => one_pos⟩, rfl, rfl,
    Set.ext fun x => mem_set.trans (by simp [lo, hi, abs_lt])⟩

/-- **Example.** The sides may differ: the rectangle `(1, 5) × (-1, 0)`. -/
theorem exists_rectangle : ∃ a : RnBox 2, a.center = ![3, -1 / 2] ∧ a.radius = ![2, 1 / 2] ∧
    a.set = {x | 1 < x 0 ∧ x 0 < 5 ∧ -1 < x 1 ∧ x 1 < 0} :=
  ⟨⟨![3, -1 / 2], ![2, 1 / 2], fun i => by fin_cases i <;> norm_num⟩, rfl, rfl,
    Set.ext fun x => mem_set.trans (by simp [Fin.forall_fin_two, lo, hi]; norm_num [and_assoc])⟩

/-- The points of a box are those whose distance from the centre in each coordinate is less than
the half side there. -/
theorem mem_set_iff_abs_sub_lt (n : ℕ) (a : RnBox n) (x : Fin n → ℝ) :
    x ∈ a.set ↔ ∀ i, |x i - a.center i| < a.radius i := by
  refine mem_set.trans (forall_congr' fun i => ?_)
  rw [abs_sub_lt_iff]
  simp only [lo, hi]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- In every dimension a box is non-empty: it has its centre. -/
theorem center_mem_set (n : ℕ) (a : RnBox n) : a.center ∈ a.set :=
  (mem_set_iff_abs_sub_lt n a _).2 fun i => by simpa using a.radius_pos i

/-- In every dimension a box is non-empty. -/
theorem set_nonempty (n : ℕ) (a : RnBox n) : a.set.Nonempty :=
  ⟨_, center_mem_set n a⟩

/-- In every dimension a box is open. -/
theorem set_isOpen (n : ℕ) (a : RnBox n) : IsOpen a.set :=
  a.isOpen_set

/-- In every dimension a box is bounded. -/
theorem set_isBounded (n : ℕ) (a : RnBox n) : Bornology.IsBounded a.set :=
  (Metric.isBounded_Icc a.lo a.hi).subset fun _ hx =>
    ⟨fun i => (mem_set.1 hx i).1.le, fun i => (mem_set.1 hx i).2.le⟩

/-- In every dimension a box is convex. -/
theorem set_convex (n : ℕ) (a : RnBox n) : Convex ℝ a.set :=
  a.convex_set

/-- In every dimension a box is connected. -/
theorem set_isConnected (n : ℕ) (a : RnBox n) : IsConnected a.set :=
  ⟨set_nonempty n a, a.convex_set.isPreconnected⟩

/-- The lower end is below the upper one. -/
theorem lo_lt_hi_apply (n : ℕ) (a : RnBox n) (i : Fin n) : a.lo i < a.hi i := by
  have := a.radius_pos i
  simp only [lo, hi]
  linarith

/-- The closure of a box is the closed box with the same ends. -/
theorem closure_set (n : ℕ) (a : RnBox n) : closure a.set = Set.Icc a.lo a.hi := by
  rw [← Set.pi_univ_Icc, set, closure_pi_set]
  exact Set.pi_congr rfl fun i _ => closure_Ioo (lo_lt_hi_apply n a i).ne

/-- The volume of a box is the product of its sides, which are twice the half sides. -/
theorem volume_set (n : ℕ) (a : RnBox n) :
    volume a.set = ∏ i, ENNReal.ofReal (2 * a.radius i) := by
  rw [set, volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.volume_Ioo, lo, hi]
  congr 1
  ring

/-- A box with equal sides is a ball for the greatest-coordinate distance. -/
theorem set_eq_ball (n : ℕ) (a : RnBox n) (t : ℝ) (ht : 0 < t) (h : ∀ i, a.radius i = t) :
    a.set = Metric.ball a.center t := by
  ext x
  rw [Metric.mem_ball, dist_pi_lt_iff ht, mem_set_iff_abs_sub_lt]
  simp only [Real.dist_eq, h]

/-- A box is determined by its set of points. -/
theorem eq_of_set_eq (n : ℕ) (a b : RnBox n) (h : a.set = b.set) : a = b := by
  have hle := lo_lt_hi_apply n
  have key := congrArg closure h
  rw [closure_set, closure_set, Set.Icc_eq_Icc_iff fun i => (hle a i).le] at key
  rcases a with ⟨c, r, hr⟩
  rcases b with ⟨c', r', hr'⟩
  have e : ∀ i, c i = c' i ∧ r i = r' i := fun i => by
    have e₁ := congrFun key.1 i
    have e₂ := congrFun key.2 i
    simp only [lo, hi] at e₁ e₂
    constructor <;> linarith
  obtain rfl : c = c' := funext fun i => (e i).1
  obtain rfl : r = r' := funext fun i => (e i).2
  rfl

/-- The sets of boxes are exactly the products of non-empty bounded open intervals. -/
theorem exists_set_eq_iff (n : ℕ) (S : Set (Fin n → ℝ)) :
    (∃ a : RnBox n, a.set = S) ↔
      ∃ l h : Fin n → ℝ, (∀ i, l i < h i) ∧ S = Set.univ.pi fun i => Set.Ioo (l i) (h i) := by
  refine ⟨fun ⟨a, ha⟩ => ⟨a.lo, a.hi, lo_lt_hi_apply n a, ha.symm⟩,
    fun ⟨l, h, hlh, hS⟩ =>
      ⟨⟨fun i => (l i + h i) / 2, fun i => (h i - l i) / 2, fun i => by linarith [hlh i]⟩, ?_⟩⟩
  subst hS
  ext x
  simp only [set, lo, hi, Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  ring_nf

/-- Each product of non-empty bounded open intervals is the set of exactly one box. -/
theorem existsUnique_box (n : ℕ) (l h : Fin n → ℝ) (hlh : ∀ i, l i < h i) :
    ∃! a : RnBox n, a.set = Set.univ.pi fun i => Set.Ioo (l i) (h i) := by
  obtain ⟨a, ha⟩ := (exists_set_eq_iff n _).2 ⟨l, h, hlh, rfl⟩
  exact ⟨a, ha, fun b hb => eq_of_set_eq n b a (hb.trans ha.symm)⟩

/-- One box lies in another exactly when each of its sides does. -/
theorem set_subset_set_iff (n : ℕ) (a b : RnBox n) :
    a.set ⊆ b.set ↔ ∀ i, b.lo i ≤ a.lo i ∧ a.hi i ≤ b.hi i := by
  refine ⟨fun h i => ?_, fun h x hx => mem_set.2 fun i =>
    ⟨(h i).1.trans_lt (mem_set.1 hx i).1, (mem_set.1 hx i).2.trans_le (h i).2⟩⟩
  have hc := closure_mono h
  rw [closure_set, closure_set, Set.Icc_subset_Icc_iff fun i => (lo_lt_hi_apply n a i).le] at hc
  exact ⟨hc.1 i, hc.2 i⟩

/-- Boxes are the boxes of Mathlib with the same ends, whose open boxes are the sets of points. -/
theorem exists_equiv_boxIntegral (n : ℕ) :
    ∃ e : RnBox n ≃ BoxIntegral.Box (Fin n),
      ∀ a, (e a).lower = a.lo ∧ (e a).upper = a.hi ∧ BoxIntegral.Box.Ioo (e a) = a.set := by
  let e : RnBox n → BoxIntegral.Box (Fin n) := fun a => ⟨a.lo, a.hi, lo_lt_hi_apply n a⟩
  have hinj : Function.Injective e := fun a b h =>
    eq_of_set_eq n a b (congrArg (fun B => BoxIntegral.Box.Ioo B) h)
  have hsurj : Function.Surjective e := fun B => by
    obtain ⟨a, ha⟩ := (exists_set_eq_iff n _).2 ⟨B.lower, B.upper, B.lower_lt_upper, rfl⟩
    refine ⟨a, ?_⟩
    have key := congrArg closure ha
    rw [closure_set, closure_pi_set, Set.pi_congr rfl
      (fun i _ => closure_Ioo (B.lower_lt_upper i).ne), Set.pi_univ_Icc,
      Set.Icc_eq_Icc_iff fun i => (lo_lt_hi_apply n a i).le] at key
    ext
    simp [e, BoxIntegral.Box.mem_def, key.1, key.2]
  exact ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, fun a => ⟨rfl, rfl, rfl⟩⟩

/-! ### Sets that are no boxes -/

/-- In dimension zero the only box is the point. -/
theorem set_of_dimension_zero (a b : RnBox 0) : a = b ∧ a.set = Set.univ :=
  ⟨eq_of_set_eq 0 a b (Set.ext fun x => by simp [mem_set]), Set.eq_univ_of_forall fun x =>
    mem_set.2 fun i => i.elim0⟩

/-- In positive dimension a box is not the whole space, not empty and not a point. -/
theorem set_ne_univ_empty_point (n : ℕ) (a : RnBox (n + 1)) :
    a.set ≠ Set.univ ∧ a.set ≠ ∅ ∧ ∀ x, a.set ≠ {x} := by
  refine ⟨fun h => ?_, (set_nonempty _ a).ne_empty, fun x hx => ?_⟩
  · exact lt_irrefl _ (mem_set.1 (h ▸ Set.mem_univ a.lo) 0).1
  · have h := closure_set (n + 1) a
    rw [hx, closure_singleton] at h
    have hlo : a.lo ∈ ({x} : Set _) :=
      h ▸ Set.left_mem_Icc.2 fun i => (lo_lt_hi_apply _ a i).le
    have hhi : a.hi ∈ ({x} : Set _) :=
      h ▸ Set.right_mem_Icc.2 fun i => (lo_lt_hi_apply _ a i).le
    exact (lo_lt_hi_apply _ a 0).ne (congrFun (hlo.trans hhi.symm) 0)

/-- A closed interval is no box. -/
theorem set_ne_closed_interval (a : RnBox 1) (l h : Fin 1 → ℝ) (hlh : l ≤ h) :
    a.set ≠ Set.Icc l h := fun he => by
  have hc := closure_set 1 a
  rw [he, isClosed_Icc.closure_eq] at hc
  have hmem : a.lo ∈ a.set := by
    rw [((Set.Icc_eq_Icc_iff hlh).1 hc).1.symm, he]
    exact Set.left_mem_Icc.2 hlh
  exact lt_irrefl _ (mem_set.1 hmem 0).1

/-- Two separated intervals are no box. -/
theorem set_ne_two_intervals (a : RnBox 1) :
    a.set ≠ {x | (0 < x 0 ∧ x 0 < 1) ∨ (2 < x 0 ∧ x 0 < 3)} := by
  intro he
  have h1 : (![1 / 2] : Fin 1 → ℝ) ∈ a.set := by rw [he]; norm_num
  have h2 : (![5 / 2] : Fin 1 → ℝ) ∈ a.set := by rw [he]; norm_num
  have h3 : (![3 / 2] : Fin 1 → ℝ) ∈ a.set := mem_set.2 fun i => by
    fin_cases i
    have e1 := mem_set.1 h1 0
    have e2 := mem_set.1 h2 0
    simp only [Matrix.cons_val_zero] at e1 e2
    constructor <;> simp <;> linarith
  rw [he] at h3
  norm_num at h3

/-- The round disc is bounded, open and convex, and is no box. -/
theorem set_ne_round_disc (a : RnBox 2) : a.set ≠ {x | x 0 ^ 2 + x 1 ^ 2 < 1} := by
  intro he
  have h1 : (![4 / 5, 0] : Fin 2 → ℝ) ∈ a.set := by rw [he]; norm_num
  have h2 : (![0, 4 / 5] : Fin 2 → ℝ) ∈ a.set := by rw [he]; norm_num
  have h3 : (![4 / 5, 4 / 5] : Fin 2 → ℝ) ∈ a.set := mem_set.2 fun i => by
    fin_cases i
    · simpa using mem_set.1 h1 0
    · simpa using mem_set.1 h2 1
  rw [he] at h3
  norm_num at h3

end RnBox

end FactorizationHomology
