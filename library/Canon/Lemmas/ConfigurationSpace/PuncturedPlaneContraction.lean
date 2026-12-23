import Canon.Lemmas.ConfigurationSpace.PuncturedPlaneCover
import Mathlib.Topology.Homotopy.Basic

/-!
# Compact families of points of the covering of the punctured plane contract

A closed half plane without punctures on its edge retracts onto any one interval of the edge, and
contracts onto any of its points, by homotopies that fix the target. In the covering of the plane
without `0, …, n - 1` the copies that a compact family meets form a finite part of a tree, so the
family is pushed out of the highest copy into its parent, again and again, until it lies in the
root, and there it contracts.

## Main definitions

* `PuncturedPlane.retract n j z`: the retraction onto the `j`-th interval.
* `PuncturedPlane.bump σ r t z`: the homotopy from `z` to `r z` inside the half plane of sign `σ`.

## Main results

* `PuncturedPlane.homotopicRel_const`: a map of a compact space to the covering that is constant
  on a subset, with value on the closed upper half of a copy, is homotopic relative to the subset
  to a constant map.
-/

open Filter Topology Set
open scoped unitInterval

namespace PuncturedPlane

variable {n : ℕ}

/-- The retraction of a closed half plane without punctures onto the `j`-th interval. -/
noncomputable def retract (n j : ℕ) (z : ℂ) : ℝ :=
  if n = 0 then z.re
  else if j = 0 then -‖z‖
  else if j = n then ((n : ℝ) - 1) + ‖z - ((n - 1 : ℕ) : ℂ)‖
  else ((j : ℝ) - 1) + ‖z - ((j - 1 : ℕ) : ℂ)‖ /
    (‖z - ((j - 1 : ℕ) : ℂ)‖ + ‖z - (j : ℂ)‖)

/-- The retraction has its values in the `j`-th interval. -/
theorem retract_mem {j : ℕ} (hj : j ≤ n) (z : Points n) :
    ∀ k < n, retract n j z.1 ≠ k ∧ ((k : ℝ) < retract n j z.1 ↔ k < j) := by
  intro k hk
  have hpos : ∀ l, l < n → 0 < ‖z.1 - (l : ℂ)‖ := fun l hl =>
    norm_pos_iff.2 (sub_ne_zero.2 (z.2 l hl))
  rw [retract, if_neg (by omega)]
  split_ifs with h1 h2
  · subst h1
    have h := hpos 0 (by omega)
    rw [Nat.cast_zero, sub_zero] at h
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact ⟨ne_of_lt (by linarith), iff_of_false (by linarith) (Nat.not_lt_zero k)⟩
  · subst h2
    have h := hpos (j - 1) (by omega)
    have hk0 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    exact ⟨ne_of_gt (lt_add_of_le_of_pos (le_sub_iff_add_le.2 hk0) h), iff_of_true (by linarith) hk⟩
  · have ha := hpos (j - 1) (by omega)
    have hb := hpos j (by omega)
    have hq0 : 0 < ‖z.1 - ((j - 1 : ℕ) : ℂ)‖ /
        (‖z.1 - ((j - 1 : ℕ) : ℂ)‖ + ‖z.1 - (j : ℂ)‖) := by positivity
    have hq1 : ‖z.1 - ((j - 1 : ℕ) : ℂ)‖ /
        (‖z.1 - ((j - 1 : ℕ) : ℂ)‖ + ‖z.1 - (j : ℂ)‖) < 1 := by
      rw [div_lt_one (by positivity)]
      exact lt_add_of_pos_right _ hb
    rcases Nat.lt_or_ge k j with h | h
    · have hk0 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact ⟨ne_of_gt (lt_add_of_le_of_pos (le_sub_iff_add_le.2 hk0) hq0), iff_of_true
          (lt_add_of_le_of_pos (le_sub_iff_add_le.2 hk0) hq0)
          h⟩
    · have hk0 : (j : ℝ) ≤ k := by exact_mod_cast h
      exact ⟨ne_of_lt (by linarith), iff_of_false
          ((le_sub_iff_add_le.1 (sub_le_sub hk0 hq1.le)).not_gt) (by omega)⟩

/-- The retraction fixes the `j`-th interval. -/
theorem retract_eq_self (z : Points n) (h : z.1.im = 0) :
    retract n (strip n z.1.re) z.1 = z.1.re := by
  have hz : ((z.1.re : ℝ) : ℂ) = z.1 := Complex.ext rfl (by simp [h])
  have habs : ∀ c : ℕ, ‖z.1 - (c : ℂ)‖ = |z.1.re - c| := fun c => by
    conv_lhs => rw [← hz]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hlt : ∀ k < n, k < strip n z.1.re → (k : ℝ) < z.1.re := fun k hk => (lt_strip_iff hk).1
  have hgt : ∀ k < n, strip n z.1.re ≤ k → z.1.re < k := fun k hk hs =>
    lt_of_le_of_ne (not_lt.1 fun hh => absurd ((lt_strip_iff hk).2 hh) (not_lt.2 hs))
      (re_ne z h k hk)
  have hle := strip_le n z.1.re
  rw [retract]
  split_ifs with h0 h1 h2
  · rfl
  · have := hgt 0 (by omega) h1.le
    have h2 := habs 0
    simp only [Nat.cast_zero, sub_zero] at h2
    rw [Nat.cast_zero] at this
    rw [h2, abs_of_neg this, neg_neg]
  · have := hlt (n - 1) (by omega) (by omega)
    rw [habs, abs_of_pos (sub_pos.2 this), Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    exact add_sub_cancel _ _
  · have h3 := hlt (strip n z.1.re - 1) (by omega) (by omega)
    have h4 := hgt (strip n z.1.re) (by omega) le_rfl
    rw [habs, habs, abs_of_pos (sub_pos.2 h3), abs_of_neg (sub_neg.2 h4),
      Nat.cast_sub (show 1 ≤ strip n z.1.re by omega), Nat.cast_one]
    field_simp
    ring

/-- The retraction is continuous on the plane without the punctures. -/
theorem continuous_retract {j : ℕ} (hj : j ≤ n) :
    Continuous fun z : Points n => retract n j z.1 := by
  unfold retract
  split_ifs with h0 h1 h2
  · fun_prop
  · fun_prop
  · fun_prop
  · refine continuous_const.add (Continuous.div (by fun_prop) (by fun_prop) fun z => ne_of_gt ?_)
    exact add_pos_of_nonneg_of_pos (norm_nonneg _)
      (norm_pos_iff.2 (sub_ne_zero.2 (z.2 j (by omega))))

/-- The sign of a side. -/
def side (b : Bool) : ℝ := bif b then 1 else -1

/-- The straight homotopy from `z` to `r`, bent into the half plane of the side `b`. -/
noncomputable def bump (b : Bool) (r : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  (1 - t) • z + t • r + ((side b * (t * (1 - t) * ‖z - r‖) : ℝ) : ℂ) * Complex.I

/-- At time `0` nothing has moved. -/
theorem bump_zero (b : Bool) (r z : ℂ) : bump b r 0 z = z := by simp [bump]

/-- At time `1` everything is at the target. -/
theorem bump_one (b : Bool) (r z : ℂ) : bump b r 1 z = r := by simp [bump]

/-- The target rests. -/
theorem bump_self (b : Bool) (r : ℂ) (t : ℝ) : bump b r t r = r := by
  simp [bump]
  ring

/-- The bent homotopy stays in the closed half plane and avoids the punctures. -/
theorem bump_mem (b : Bool) {r z : Points n} (hz : 0 ≤ side b * z.1.im)
    (hr : 0 ≤ side b * r.1.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ side b * (bump b r.1 t z.1).im ∧ ∀ k < n, bump b r.1 t z.1 ≠ (k : ℂ) := by
  have him : (bump b r.1 t z.1).im =
      (1 - t) * z.1.im + t * r.1.im + side b * (t * (1 - t) * ‖z.1 - r.1‖) := by
    simp [bump]
  have hs : side b * side b = 1 := by cases b <;> simp [side]
  have hp : side b * (bump b r.1 t z.1).im = (1 - t) * (side b * z.1.im) + t * (side b * r.1.im) +
      t * (1 - t) * ‖z.1 - r.1‖ := by
    rw [him, mul_add, ← mul_assoc (side b) (side b), hs, one_mul]
    ring
  have h1 : 0 ≤ (1 - t) * (side b * z.1.im) := mul_nonneg (by linarith [ht.2]) hz
  have h2 : 0 ≤ t * (side b * r.1.im) := mul_nonneg ht.1 hr
  have h3 : 0 ≤ t * (1 - t) * ‖z.1 - r.1‖ :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (norm_nonneg _)
  refine ⟨by rw [hp]; linarith, fun k hk heq => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · exact z.2 k hk (by rwa [bump_zero] at heq)
  rcases eq_or_ne t 1 with rfl | ht1
  · exact r.2 k hk (by rwa [bump_one] at heq)
  rcases eq_or_ne z.1 r.1 with hzr | hzr
  · exact r.2 k hk (by rwa [hzr, bump_self] at heq)
  have ht0' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have ht1' : t < 1 := lt_of_le_of_ne ht.2 ht1
  have : 0 < t * (1 - t) * ‖z.1 - r.1‖ :=
    mul_pos (mul_pos ht0' (sub_pos.2 ht1')) (norm_pos_iff.2 (sub_ne_zero.2 hzr))
  have him0 : (bump b r.1 t z.1).im = 0 := by rw [heq, Complex.natCast_im]
  rw [him0, mul_zero] at hp
  linarith

/-- The closed half plane of a side, without the punctures. -/
abbrev Half (n : ℕ) (b : Bool) : Type := {z : Points n // 0 ≤ side b * z.1.im}

/-- The label of the sheet over a point of the half plane of a copy. -/
noncomputable def label (P : Bool × FreeGroup (Fin n)) (z : Half n P.1) : FreeGroup (Fin n) :=
  if P.1 then P.2 else P.2 * (lowerShift z.1)⁻¹

/-- The chart of a copy. -/
noncomputable def chart (P : Bool × FreeGroup (Fin n)) (z : Half n P.1) : Cover n :=
  ⟨z.1, label P z⟩

/-- The chart lands in the copy. -/
theorem chart_mem (P : Bool × FreeGroup (Fin n)) (z : Half n P.1) : chart P z ∈ piece n P := by
  obtain ⟨b, g⟩ := P
  have hz := z.2
  cases b
  · refine mem_piece_false.2 ⟨?_, ?_⟩
    · simpa [side, chart] using hz
    · simp [chart, label]
  · exact mem_piece_true.2 ⟨by simpa [side, chart] using hz, rfl⟩

/-- A point of a copy lies over the closed half plane of its side. -/
theorem side_nonneg_of_mem {P : Bool × FreeGroup (Fin n)} {e : Cover n} (he : e ∈ piece n P) :
    0 ≤ side P.1 * e.point.1.im := by
  obtain ⟨b, g⟩ := P
  cases b
  · simpa [side] using (mem_piece_false.1 he).1
  · simpa [side] using (mem_piece_true.1 he).1

/-- A point of a copy is the chart of its projection. -/
theorem chart_point {P : Bool × FreeGroup (Fin n)} {e : Cover n} (he : e ∈ piece n P) :
    chart P ⟨e.point, side_nonneg_of_mem he⟩ = e := by
  obtain ⟨b, g⟩ := P
  refine IsLocalCocycle.Total.ext rfl ?_
  cases b
  · simp [chart, label, ← (mem_piece_false.1 he).2]
  · simp [chart, label, (mem_piece_true.1 he).2]

/-- The chart of a copy is continuous. -/
theorem continuous_chart (P : Bool × FreeGroup (Fin n)) : Continuous (chart P) := by
  refine continuous_def.2 fun O hO => isOpen_iff_mem_nhds.2 fun z hz => ?_
  have h := (continuous_subtype_val : Continuous (Subtype.val : Half n P.1 → Points n))
    |>.continuousAt.eventually (hO _ hz)
  obtain ⟨b, g⟩ := P
  cases b
  · by_cases h0 : z.1.1.im = 0
    · filter_upwards [h, continuous_subtype_val.continuousAt.eventually
        (eventually_strip_re_eq z.1 (re_ne z.1 h0))] with y hy hs
      show (⟨y.1, g * (lowerShift y.1)⁻¹⟩ : Cover n) ∈ O
      convert hy using 2
      simp only [chart, label, Bool.false_eq_true, if_false]
      rw [cocycle_eq_of_strip hs.symm, upperShift, if_pos h0.ge, inv_one, one_mul, lowerShift,
        lowerShift, upperShift, if_pos h0.ge, hs]
      split_ifs <;> simp
    · filter_upwards [h, continuous_subtype_val.continuousAt.eventually (eventually_side h0)]
        with y hy hs
      show (⟨y.1, g * (lowerShift y.1)⁻¹⟩ : Cover n) ∈ O
      have hy1 : y.1.1.im ≤ 0 := by simpa [side] using y.2
      have hz1 : z.1.1.im ≤ 0 := by simpa [side] using z.2
      have hny : ¬ 0 ≤ y.1.1.im := not_le.2 (lt_of_le_of_ne hy1 hs.2)
      have hnz : ¬ 0 ≤ z.1.1.im := not_le.2 (lt_of_le_of_ne hz1 h0)
      convert hy using 2
      simp only [chart, label, Bool.false_eq_true, if_false]
      rw [cocycle_eq_one (iff_of_false hnz hny), lowerShift, lowerShift, if_neg hny, if_neg hnz,
        mul_one]
  · filter_upwards [h] with y hy
    show (⟨y.1, g⟩ : Cover n) ∈ O
    convert hy using 2
    simp only [chart, label, if_true]
    rw [cocycle_eq_one (iff_of_true (by simpa [side] using z.2) (by simpa [side] using y.2)),
      mul_one]

/-- The homotopy inside one copy towards the targets `r`, as a map of the half plane. -/
noncomputable def slide (b : Bool) (r : C(Half n b, Half n b)) (p : I × Half n b) : Half n b :=
  ⟨⟨bump b (r p.2).1.1 p.1 p.2.1.1,
    (bump_mem b p.2.2 (r p.2).2 p.1.2).2⟩, (bump_mem b p.2.2 (r p.2).2 p.1.2).1⟩

/-- The homotopy inside one copy is continuous. -/
theorem continuous_slide (b : Bool) (r : C(Half n b, Half n b)) : Continuous (slide b r) := by
  unfold slide bump
  fun_prop

variable {K : Type*} [TopologicalSpace K]

/-- Sliding inside one closed copy extends by rest on the other closed copies of a finite family,
if the points of the overlap are fixed. -/
theorem exists_homotopicRel_slide (f : C(K, Cover n)) (A : Set K)
    (P : Bool × FreeGroup (Fin n)) (T : Finset (Bool × FreeGroup (Fin n)))
    (hf : ∀ a, f a ∈ piece n P ∨ ∃ Q ∈ T, f a ∈ piece n Q)
    (r : C(Half n P.1, Half n P.1))
    (hfix : ∀ a, ∀ h : f a ∈ piece n P, a ∈ A ∨ (∃ Q ∈ T, f a ∈ piece n Q) →
      r ⟨(f a).point, side_nonneg_of_mem h⟩ = ⟨(f a).point, side_nonneg_of_mem h⟩) :
    ∃ g : C(K, Cover n), f.HomotopicRel g A ∧
      (∀ a, ∀ h : f a ∈ piece n P, g a = chart P (r ⟨(f a).point, side_nonneg_of_mem h⟩)) ∧
      ∀ a, f a ∉ piece n P → g a = f a := by
  classical
  let F : I × K → Cover n := fun p =>
    if h : f p.2 ∈ piece n P then
      chart P (slide P.1 r (p.1, ⟨(f p.2).point, side_nonneg_of_mem h⟩))
    else f p.2
  have hrest : ∀ p : I × K, ((∃ Q ∈ T, f p.2 ∈ piece n Q) ∨ p.2 ∈ A) → F p = f p.2 := by
    intro p hp
    by_cases h : f p.2 ∈ piece n P
    · have hr := hfix p.2 h hp.symm
      have hs : slide P.1 r (p.1, ⟨(f p.2).point, side_nonneg_of_mem h⟩) =
          ⟨(f p.2).point, side_nonneg_of_mem h⟩ := by
        refine Subtype.ext (Subtype.ext ?_)
        simp only [slide, hr, bump_self]
      simp only [F, dif_pos h, hs, chart_point h]
    · simp only [F, dif_neg h]
  let C₁ : Set (I × K) := (fun p => f p.2) ⁻¹' piece n P
  let C₂ : Set (I × K) := (fun p => f p.2) ⁻¹' ⋃ Q ∈ T, piece n Q
  have hC₁ : IsClosed C₁ := (isClosed_piece P).preimage (by fun_prop)
  have hC₂ : IsClosed C₂ :=
    (isClosed_biUnion_finset fun Q _ => isClosed_piece Q).preimage (by fun_prop)
  have hcont : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set (I × K)) = C₁ ∪ C₂ by
      refine (eq_univ_of_forall fun p => ?_).symm
      rcases hf p.2 with h | ⟨Q, hQ, h⟩
      · exact Or.inl h
      · exact Or.inr (mem_iUnion₂.2 ⟨Q, hQ, h⟩)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC₁ hC₂
    · rw [continuousOn_iff_continuous_domRestrict]
      have : C₁.domRestrict F = fun p : C₁ => chart P (slide P.1 r
          (p.1.1, ⟨(f p.1.2).point, side_nonneg_of_mem p.2⟩)) := by
        funext p
        exact dif_pos p.2
      rw [this]
      refine (continuous_chart P).comp ((continuous_slide P.1 r).comp ?_)
      exact (continuous_fst.comp continuous_subtype_val).prodMk
        (((IsLocalCocycle.continuous_point _).comp (f.continuous.comp
          (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
    · refine ContinuousOn.congr (f.continuous.comp continuous_snd).continuousOn fun p hp => ?_
      obtain ⟨Q, hQ, h⟩ := mem_iUnion₂.1 hp
      exact hrest p (Or.inl ⟨Q, hQ, h⟩)
  refine ⟨⟨fun a => F (1, a), hcont.comp (by fun_prop)⟩, ⟨{
    toFun := F
    continuous_toFun := hcont
    map_zero_left := fun a => ?_
    map_one_left := fun a => rfl
    prop' := fun t a ha => hrest (t, a) (Or.inr ha) }⟩, fun a h => ?_, fun a h => ?_⟩
  · by_cases h : f a ∈ piece n P
    · simp only [F, dif_pos h]
      refine (congrArg (chart P) ?_).trans (chart_point h)
      refine Subtype.ext (Subtype.ext ?_)
      simp only [slide, Set.Icc.coe_zero, bump_zero]
    · simp only [F, dif_neg h]
  · simp only [ContinuousMap.coe_mk, F, dif_pos h]
    refine congrArg (chart P) (Subtype.ext (Subtype.ext ?_))
    simp only [slide, Set.Icc.coe_one, bump_one]
  · simp only [ContinuousMap.coe_mk, F, dif_neg h]

/-- A copy that is highest in a finite family can only meet the family through its parent. -/
theorem parent_eq_of_highest {P Q : Bool × FreeGroup (Fin n)} {e : Cover n}
    (hP : e ∈ piece n P) (hQ : e ∈ piece n Q) (hne : P ≠ Q) (hle : height Q ≤ height P) :
    parent P = (Q, strip n e.point.1.re) := by
  rcases eq_or_adjacent hP hQ with h | ⟨-, g, h⟩
  · exact absurd h hne
  have key : ∀ {R : Bool × FreeGroup (Fin n)}, parent R = (P, strip n e.point.1.re) →
      R ≠ (true, 1) → height P < height R := fun hR hR1 => by
    simpa [hR] using height_parent_lt hR1
  have hroot : ∀ g : FreeGroup (Fin n), (false, g) ≠ (true, (1 : FreeGroup (Fin n))) :=
    fun g hg => Bool.false_ne_true (congrArg Prod.fst hg)
  rcases parent_of_adjacent g (strip_le n e.point.1.re) with ⟨hp, hp1⟩ | hp <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp
  · exact absurd (key hp hp1) (not_lt.2 hle)
  · exact absurd (key hp (hroot _)) (not_lt.2 hle)
  · exact hp

/-- The parent of a copy that is not the root meets it along one of the intervals. -/
theorem parent_interval_le (P : Bool × FreeGroup (Fin n)) : (parent P).2 ≤ n := by
  obtain ⟨b, g⟩ := P
  rcases hlast : g.toWord.getLast? with - | ⟨i, c⟩
  · cases b <;> simp [parent, hlast]
  · have := i.isLt
    cases b <;> cases c <;> simp [parent, hlast]

/-- The points of the interval towards the parent lie in the parent. -/
theorem chart_mem_parent {P : Bool × FreeGroup (Fin n)} (hP : P ≠ (true, 1))
    (z : Half n P.1) (him : z.1.1.im = 0) (hs : strip n z.1.1.re = (parent P).2) :
    chart P z ∈ piece n (parent P).1 := by
  obtain ⟨b, g⟩ := P
  rcases hlast : g.toWord.getLast? with - | ⟨i, c⟩
  · cases b
    · simp only [parent, hlast] at hs ⊢
      refine mem_piece_true.2 ⟨him.ge, ?_⟩
      simp [chart, label, lowerShift, him, hs, letter]
    · rw [List.getLast?_eq_none_iff, FreeGroup.toWord_eq_nil_iff] at hlast
      exact absurd (by rw [hlast]) hP
  · cases b <;> cases c <;> simp only [parent, hlast] at hs ⊢
    all_goals simp [mem_piece_true, mem_piece_false, chart, label, lowerShift, him, hs, letter,
      i.isLt]

variable [CompactSpace K]

/-- **Compact families contract.** A map of a compact space to the covering whose value on a
subset `A` is one point over the closed upper half plane is homotopic relative to `A` to the
constant map at that point, when that point is in the root copy. -/
theorem homotopicRel_const (f : C(K, Cover n)) (A : Set K) (e : Cover n)
    (he : e ∈ piece n (true, 1)) (hA : ∀ a ∈ A, f a = e) :
    f.HomotopicRel (ContinuousMap.const K e) A := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_pieces f
  suffices H : ∀ (N : ℕ) (S : Finset (Bool × FreeGroup (Fin n))) (f : C(K, Cover n)),
      (∑ Q ∈ S, height Q) = N → (true, 1) ∈ S → (∀ a, ∃ P ∈ S, f a ∈ piece n P) →
      (∀ a ∈ A, f a = e) →
      f.HomotopicRel (ContinuousMap.const K e) A from
    H _ (insert (true, 1) S) f rfl (Finset.mem_insert_self _ _)
      (fun a => (hS a).imp fun P h => ⟨Finset.mem_insert_of_mem h.1, h.2⟩) hA
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S f hN hroot hS hA
  rcases (S.erase (true, 1)).eq_empty_or_nonempty with hS1 | hS1
  · have hin : ∀ a, f a ∈ piece n (true, 1) := fun a => by
      obtain ⟨P, hP, h⟩ := hS a
      by_cases hP1 : P = (true, 1)
      · rwa [hP1] at h
      · exact absurd (Finset.mem_erase.2 ⟨hP1, hP⟩) (by simp [hS1])
    obtain ⟨g, hg, hg1, -⟩ := exists_homotopicRel_slide f A (true, 1) ∅ (fun a => Or.inl (hin a))
      (ContinuousMap.const _ ⟨e.point, side_nonneg_of_mem he⟩) (fun a h ha => by
        rcases ha with ha | ⟨Q, hQ, -⟩
        · simp [hA a ha]
        · simp at hQ)
    have : g = ContinuousMap.const K e := ContinuousMap.ext fun a => by
      rw [hg1 a (hin a)]
      exact chart_point he
    exact this ▸ hg
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image _ height hS1
  obtain ⟨hP1, hPS⟩ := Finset.mem_erase.1 hP
  have hrootle : height ((true, 1) : Bool × FreeGroup (Fin n)) ≤ height P := by
    simp [height]
  set T := insert (parent P).1 (S.erase P) with hT
  have hj := parent_interval_le P
  let r₀ : Half n P.1 → Half n P.1 := fun z => ⟨⟨(retract n (parent P).2 z.1.1 : ℂ),
      fun k hk h => (retract_mem hj z.1 k hk).1 (by simpa using congrArg Complex.re h)⟩, by simp⟩
  have hr₀ : Continuous r₀ :=
    continuous_induced_rng.2 (continuous_induced_rng.2 (Complex.continuous_ofReal.comp
      ((continuous_retract hj).comp continuous_subtype_val)))
  let r : C(Half n P.1, Half n P.1) := ⟨r₀, hr₀⟩
  obtain ⟨g, hg, hgP, hgN⟩ := exists_homotopicRel_slide f A P (S.erase P)
    (fun a => by
      obtain ⟨Q, hQ, h⟩ := hS a
      by_cases hQP : Q = P
      · exact Or.inl (hQP ▸ h)
      · exact Or.inr ⟨Q, Finset.mem_erase.2 ⟨hQP, hQ⟩, h⟩)
    r (fun a h ha => by
      obtain ⟨Q, hQ, hQa⟩ : ∃ Q ∈ S.erase P, f a ∈ piece n Q := by
        rcases ha with ha | ha
        · exact ⟨(true, 1), Finset.mem_erase.2 ⟨Ne.symm hP1, hroot⟩, by rw [hA a ha]; exact he⟩
        · exact ha
      obtain ⟨hQP, hQS⟩ := Finset.mem_erase.1 hQ
      have hQle : height Q ≤ height P := by
        by_cases hQ1 : Q = (true, 1)
        · rw [hQ1]; exact hrootle
        · exact hmax Q (Finset.mem_erase.2 ⟨hQ1, hQS⟩)
      have hpar := parent_eq_of_highest h hQa (Ne.symm hQP) hQle
      have him : (f a).point.1.im = 0 := by
        rcases eq_or_adjacent h hQa with h' | ⟨h', -⟩
        · exact absurd h'.symm hQP
        · exact h'
      refine Subtype.ext (Subtype.ext ?_)
      show ((retract n (parent P).2 (f a).point.1 : ℝ) : ℂ) = (f a).point.1
      rw [hpar, retract_eq_self (f a).point him]
      exact Complex.ext rfl (by simp [him]))
  have hgA : ∀ a ∈ A, g a = e := fun a ha => by
    obtain ⟨G⟩ := hg
    rw [← hA a ha, ← G.apply_one a]
    exact G.eq_fst 1 ha
  refine hg.trans (ih (∑ Q ∈ T, height Q) ?_ T g rfl
    (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨Ne.symm hP1, hroot⟩)) (fun a => ?_) hgA)
  · rw [← hN, ← Finset.add_sum_erase S height hPS, hT]
    have := height_parent_lt hP1
    by_cases hpar : (parent P).1 ∈ S.erase P
    · rw [Finset.insert_eq_of_mem hpar]
      omega
    · rw [Finset.sum_insert hpar]
      omega
  · by_cases h : f a ∈ piece n P
    · refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
      rw [hgP a h]
      exact chart_mem_parent hP1 _ (by simp [r, r₀]) (by
        simpa [r, r₀] using strip_eq_of_forall (parent_interval_le P) fun k hk =>
          (retract_mem (parent_interval_le P) (f a).point k hk).2)
    · obtain ⟨Q, hQ, hQa⟩ := hS a
      exact ⟨Q, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun hh => h (hh ▸ hQa), hQ⟩),
        by rw [hgN a h]; exact hQa⟩

end PuncturedPlane
