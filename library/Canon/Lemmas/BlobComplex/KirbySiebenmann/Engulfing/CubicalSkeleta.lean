/-
Pushing a set towards the skeleton of the lattice cubes.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Push
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.CutOff
import Canon.Lemmas.PL.SelectionAlgebra

/-!
# Pushing towards the skeleton of the lattice cubes

The faces of the unit cubes with integral corners are preserved by a piecewise-linear homeomorphism
that moves every coordinate towards the next integer.  If a point has at most `p` coordinates that
are half-integers, it comes as near as we like to the faces of dimension `p`.

## Main definitions

* `KirbySiebenmann.latticeFace x`: the smallest face that contains `x`.

## Main results

* `KirbySiebenmann.exists_push_latticeFace`
-/

open Set Topology Filter PLTopology
open scoped NNReal

noncomputable section

namespace KirbySiebenmann

/-! ### The push on the line -/

/-- The function on the line with period one that pushes every number towards the next integer. -/
def latticePull (t : ℝ) : ℝ := 1 / 4 - |t + 1 / 4 - round (t + 1 / 4)|

theorem lipschitzWith_latticePull : LipschitzWith 1 latticePull :=
  .of_le_add fun s t => by
    have h := round_le (t + 1 / 4) (round (s + 1 / 4))
    have h' := abs_sub_abs_le_abs_sub (t + 1 / 4 - round (s + 1 / 4))
      (s + 1 / 4 - round (s + 1 / 4))
    rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, abs_sub_comm t s] at h'
    rw [latticePull, latticePull, Real.dist_eq]
    linarith

theorem abs_sub_round_eq {t : ℝ} {n : ℤ} (h : |t - n| ≤ 1 / 2) : |t - round t| = |t - n| := by
  refine (round_le t n).antisymm ?_
  by_contra! h'
  have h1 : |(n : ℝ) - round t| < 1 := by
    refine (abs_sub_le (n : ℝ) t _).trans_lt ?_
    rw [abs_sub_comm]
    linarith
  have h2 : n = round t := by
    rw [← Int.cast_sub, ← Int.cast_abs] at h1
    have h3 : |n - round t| < 1 := by exact_mod_cast h1
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h3)
  rw [h2] at h'
  exact h'.ne rfl

/-- On the half unit interval at an integer the push is towards this integer. -/
theorem latticePull_eq {t : ℝ} {n : ℤ} (h : |t - n| ≤ 1 / 2) :
    latticePull t = if 0 ≤ t - n then - min (t - n) (1 / 2 - (t - n)) else
      min (n - t) (1 / 2 - (n - t)) := by
  rw [abs_le] at h
  split_ifs with h0
  · rw [latticePull]
    rcases le_total (t - n) (1 / 4) with h1 | h1
    · rw [abs_sub_round_eq (n := n) (by rw [abs_le]; constructor <;> linarith),
        min_eq_left (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [abs_sub_round_eq (n := n + 1) (by rw [abs_le]; push_cast; constructor <;> linarith),
        min_eq_right (by linarith), abs_of_nonpos (by push_cast; linarith)]
      push_cast
      ring
  · rw [latticePull, abs_sub_round_eq (n := n) (by rw [abs_le]; constructor <;> linarith)]
    rcases le_total (-(1 / 4)) (t - n) with h1 | h1
    · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]
      ring

theorem abs_latticePull_le (t : ℝ) (n : ℤ) : |latticePull t| ≤ |t - n| := by
  have h := lipschitzWith_latticePull.dist_le_mul t n
  have h' : latticePull n = 0 := by rw [latticePull_eq (n := n)] <;> simp
  rwa [h', dist_zero_right, NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.dist_eq] at h

/-- The push of `t` with at most the strength `c`. -/
def latticeStep (c t : ℝ) : ℝ := t + max (-c) (min (latticePull t) c) / 2

theorem abs_max_min_le {c v : ℝ} (hc : 0 ≤ c) : |max (-c) (min v c)| ≤ |v| := by
  rcases le_total 0 v with h | h
  · rw [max_eq_right (by linarith [le_min h hc]), abs_of_nonneg (le_min h hc), abs_of_nonneg h]
    exact min_le_left _ _
  · rw [min_eq_left (h.trans hc), abs_of_nonpos (max_le (by linarith) h), abs_of_nonpos h]
    exact neg_le_neg (le_max_right _ _)

/-- A number moves inside the open interval between two integers that contains it. -/
theorem floor_ceil_latticeStep {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    ⌊latticeStep c t⌋ = ⌊t⌋ ∧ ⌈latticeStep c t⌉ = ⌈t⌉ := by
  have hv := abs_max_min_le (v := latticePull t) hc
  rw [latticeStep]
  generalize max (-c) (min (latticePull t) c) = v at hv ⊢
  have h1 := hv.trans (abs_latticePull_le t ⌊t⌋)
  have h2 := hv.trans (abs_latticePull_le t ⌈t⌉)
  have h3 := Int.floor_le t
  have h4 := Int.le_ceil t
  have h5 := Int.lt_floor_add_one t
  have h6 := Int.ceil_lt_add_one t
  rw [abs_of_nonneg (sub_nonneg.2 h3), abs_le] at h1
  rw [abs_of_nonpos (sub_nonpos.2 h4), abs_le] at h2
  rcases h3.eq_or_lt with h | h
  · have : v = 0 := by linarith [h1.1, h1.2]
    simp [this]
  · have h' : t < ⌈t⌉ := by
      refine h4.lt_of_ne fun h' => h.ne ?_
      rw [h', Int.floor_intCast]
    rw [Int.floor_eq_iff, Int.ceil_eq_iff]
    have h7 : (⌈t⌉ : ℝ) ≤ ⌊t⌋ + 1 := by exact_mod_cast Int.ceil_le_floor_add_one t
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A number moves towards the next integer. -/
theorem abs_latticeStep_sub_le {c t : ℝ} (hc : 0 ≤ c) {n : ℤ} (h : |t - n| ≤ 1 / 2) :
    |latticeStep c t - n| ≤ |t - n| - min c (min |t - n| (1 / 2 - |t - n|)) / 2 := by
  rw [latticeStep, latticePull_eq h]
  rw [abs_le] at h
  split_ifs with h0
  · rw [abs_of_nonneg h0]
    generalize hm : min (t - n) (1 / 2 - (t - n)) = m
    have h1 : 0 ≤ m := hm ▸ le_min h0 (by linarith)
    have h2 : m ≤ t - n := hm ▸ min_le_left _ _
    rw [min_eq_left (by linarith), max_neg_neg, abs_of_nonneg (by linarith [min_le_right c m])]
    linarith
  · rw [abs_of_nonpos (a := t - n) (by linarith), neg_sub]
    generalize hm : min (n - t) (1 / 2 - (n - t)) = m
    have h1 : 0 ≤ m := hm ▸ le_min (by linarith) (by linarith)
    have h2 : m ≤ n - t := hm ▸ min_le_left _ _
    rw [max_eq_right (by linarith [le_min h1 hc]), abs_of_nonpos (by linarith [min_le_left m c]),
      min_comm m c]
    linarith

/-! ### The push of the cubes -/

variable {n : ℕ}

/-- The smallest face of the lattice cubes that contains `x`. -/
def latticeFace (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Icc (fun i => (⌊x i⌋ : ℝ)) fun i => (⌈x i⌉ : ℝ)

theorem self_mem_latticeFace (x : Fin n → ℝ) : x ∈ latticeFace x :=
  ⟨fun i => Int.floor_le (x i), fun i => Int.le_ceil (x i)⟩

/-- One step of the push in every coordinate is a homeomorphism. -/
theorem exists_homeomorph_latticeStep {χ : (Fin n → ℝ) → ℝ} (hχ : LipschitzWith 1 χ) :
    ∃ Φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), ∀ x i, Φ x i = latticeStep (χ x) (x i) := by
  have h (i : Fin n) :
      LipschitzWith 1 fun x : Fin n → ℝ => max (-χ x) (min (latticePull (x i)) (χ x)) := by
    have h1 : LipschitzWith 1 fun x : Fin n → ℝ => latticePull (x i) := by
      simpa [Function.comp_def] using lipschitzWith_latticePull.comp (LipschitzWith.eval i)
    simpa using hχ.neg.max (h1.min hχ)
  obtain ⟨Φ, hΦ⟩ := BordismPresentation.GenusZero.exists_homeomorph_id_add (K := 1 / 2)
    (h := fun (x : Fin n → ℝ) i => max (-χ x) (min (latticePull (x i)) (χ x)) / 2)
    (by rw [← NNReal.coe_lt_coe]; norm_num) (.of_dist_le_mul fun x y => by
      refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
      have := (h i).dist_le_mul x y
      rw [Real.dist_eq] at this ⊢
      rw [← sub_div, abs_div, abs_two]
      push_cast at this ⊢
      linarith)
  exact ⟨Φ, fun x i => by rw [hΦ]; rfl⟩

theorem isAffineSelectionAt_latticePull {X V : Type*} [TopologicalSpace X] [AddCommGroup V]
    [Module ℝ V] {κ : X → V} {f : X → ℝ} {x : X} (hf : PL.IsAffineSelectionAt κ f x)
    (hc : ContinuousAt f x) :
    PL.IsAffineSelectionAt κ (fun y => latticePull (f y)) x := by
  have h (k : ℤ) : PL.IsAffineSelectionAt κ (fun y => 1 / 4 - |f y + 1 / 4 - k|) x :=
    (PL.isAffineSelectionAt_const _).sub
      ((hf.add (PL.isAffineSelectionAt_const _)).sub (PL.isAffineSelectionAt_const _)).abs
  refine ((h ⌊f x⌋).of_eventually_or (h (⌊f x⌋ + 1)) ?_)
  filter_upwards [hc (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 4 by norm_num))] with y hy
  rw [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  have h1 := Int.floor_le (f x)
  have h2 := Int.lt_floor_add_one (f x)
  have h3 : round (f y + 1 / 4) = ⌊f x⌋ ∨ round (f y + 1 / 4) = ⌊f x⌋ + 1 := by
    rw [round_eq, Int.floor_eq_iff, Int.floor_eq_iff]
    rcases lt_or_ge (f y + 1 / 4 + 1 / 2) (⌊f x⌋ + 1) with h4 | h4
    · exact .inl ⟨by linarith, h4⟩
    · exact .inr ⟨by push_cast; exact h4, by push_cast; linarith⟩
  exact h3.imp (fun h => by rw [latticePull, h]) fun h => by rw [latticePull, h]

variable {χ : (Fin n → ℝ) → ℝ} {Φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)}

theorem isAffineSelectionAt_latticeStep (hχ : ∀ x, PL.IsAffineSelectionAt id χ x)
    (hΦ : ∀ x i, Φ x i = latticeStep (χ x) (x i)) (x : Fin n → ℝ) :
    PL.IsAffineSelectionAt id Φ x := by
  refine .pi fun i => ?_
  have h : PL.IsAffineSelectionAt id (fun y : Fin n → ℝ => y i) x :=
    PL.isAffineSelectionAt_affine (ι := id) (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  refine (h.add (((hχ x).neg.max ((isAffineSelectionAt_latticePull h
    (continuous_apply i).continuousAt).min (hχ x))).mul_const (1 / 2))).congr_of_eventuallyEq ?_
  exact .of_forall fun y => (hΦ y i).trans (by rw [latticeStep, div_eq_mul_one_div])

/-- The push preserves the faces. -/
theorem latticeFace_iterate (h0 : ∀ x, 0 ≤ χ x) (hΦ : ∀ x i, Φ x i = latticeStep (χ x) (x i))
    (m : ℕ) (x : Fin n → ℝ) : latticeFace (Φ^[m] x) = latticeFace x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, Function.iterate_succ_apply', latticeFace, latticeFace]
    congr 1 <;> ext i
    · rw [hΦ, (floor_ceil_latticeStep (h0 _) _).1]
    · rw [hΦ, (floor_ceil_latticeStep (h0 _) _).2]

/-- A coordinate does not move away from an integer near by. -/
theorem abs_iterate_sub_le (h0 : ∀ x, 0 ≤ χ x) (hΦ : ∀ x i, Φ x i = latticeStep (χ x) (x i))
    {x : Fin n → ℝ} {i : Fin n} {k : ℤ} (hx : |x i - k| ≤ 1 / 2) (m : ℕ) :
    |Φ^[m] x i - k| ≤ |x i - k| := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', hΦ]
    refine (abs_latticeStep_sub_le (h0 _) (ih.trans hx)).trans ((sub_le_self _ ?_).trans ih)
    exact div_nonneg (le_min (h0 _) (le_min (abs_nonneg _) (by linarith [ih.trans hx]))) two_pos.le

/-- A coordinate comes near to the next integer if the push is strong enough. -/
theorem abs_iterate_sub_le_max {c η ε : ℝ} (h0 : ∀ x, 0 ≤ χ x)
    (hΦ : ∀ x i, Φ x i = latticeStep (χ x) (x i)) {x : Fin n → ℝ}
    (hc : ∀ y ∈ latticeFace x, c ≤ χ y) {i : Fin n} {k : ℤ} (hη : 0 ≤ η)
    (hx : |x i - k| ≤ 1 / 2 - η) (m : ℕ) :
    |Φ^[m] x i - k| ≤ max ε (1 / 2 - m * (min c (min ε η) / 2)) := by
  induction m with
  | zero => exact le_max_of_le_right (by simpa using hx.trans (sub_le_self _ hη))
  | succ m ih =>
    have h1 := (abs_iterate_sub_le h0 hΦ (hx.trans (sub_le_self _ hη)) m).trans hx
    have h2 : c ≤ χ (Φ^[m] x) := hc _ (latticeFace_iterate h0 hΦ m x ▸ self_mem_latticeFace _)
    have h3 := abs_latticeStep_sub_le (h0 (Φ^[m] x)) (h1.trans (sub_le_self _ hη))
    rw [Function.iterate_succ_apply', hΦ]
    rcases le_total |Φ^[m] x i - k| ε with h4 | h4
    · refine le_max_of_le_left (h3.trans ((sub_le_self _ ?_).trans h4))
      exact div_nonneg (le_min (h0 _) (le_min (abs_nonneg _) (by linarith))) two_pos.le
    · rcases le_max_iff.1 ih with h5 | h5
      · refine le_max_of_le_left (h3.trans ((sub_le_self _ ?_).trans h5))
        exact div_nonneg (le_min (h0 _) (le_min (abs_nonneg _) (by linarith))) two_pos.le
      · refine le_max_of_le_right (h3.trans ?_)
        have h6 : min c (min ε η) ≤
            min (χ (Φ^[m] x)) (min |Φ^[m] x i - k| (1 / 2 - |Φ^[m] x i - k|)) :=
          min_le_min h2 (min_le_min h4 (by linarith))
        push_cast
        linarith

/-- A coordinate stays near the face that contains the point. -/
theorem eventually_iterate_mem_Ioo (h0 : ∀ x, 0 ≤ χ x) (hΦ : ∀ x i, Φ x i = latticeStep (χ x) (x i))
    (x : Fin n → ℝ) (i : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, ∀ m, Φ^[m] y i ∈ Ioo (⌊x i⌋ - δ) (⌈x i⌉ + δ) := by
  rcases (Int.floor_le (x i)).eq_or_lt with h | h
  · have h1 : (⌈x i⌉ : ℝ) = x i := by rw [← h, Int.ceil_intCast]
    have h2 : ∀ᶠ y in 𝓝 x, |y i - (⌊x i⌋ : ℝ)| < min δ (1 / 2) := by
      have : Continuous fun y : Fin n → ℝ => |y i - (⌊x i⌋ : ℝ)| := by fun_prop
      refine this.continuousAt.eventually_lt continuousAt_const ?_
      rw [h, sub_self, abs_zero]
      positivity
    filter_upwards [h2] with y hy m
    have h3 := (abs_iterate_sub_le h0 hΦ (hy.le.trans (min_le_right _ _)) m).trans_lt
      (hy.trans_le (min_le_left _ _))
    rw [abs_lt] at h3
    rw [h1, ← h] at *
    constructor <;> linarith
  · have h1 : x i < ⌈x i⌉ := by
      refine (Int.le_ceil (x i)).lt_of_ne fun h' => h.ne ?_
      rw [h', Int.floor_intCast]
    filter_upwards [(continuous_apply i).continuousAt (Ioo_mem_nhds h h1)] with y hy m
    have h2 := self_mem_latticeFace (Φ^[m] y)
    rw [latticeFace_iterate h0 hΦ] at h2
    have h3 := h2.1 i
    have h4 := h2.2 i
    have h5 : (⌊x i⌋ : ℝ) ≤ ⌊y i⌋ := by exact_mod_cast Int.le_floor.2 hy.1.le
    have h6 : (⌈y i⌉ : ℝ) ≤ ⌈x i⌉ := by exact_mod_cast Int.ceil_le.2 hy.2.le
    constructor <;> simp only at h3 h4 <;> linarith

theorem eventually_mem_latticeFace (x : Fin n → ℝ) : ∀ᶠ y in 𝓝 x, x ∈ latticeFace y := by
  have h (i : Fin n) : ∀ᶠ y : Fin n → ℝ in 𝓝 x, y i ∈ Ioo (⌈x i⌉ - 1 : ℝ) (⌊x i⌋ + 1) :=
    (continuous_apply i).continuousAt (Ioo_mem_nhds (by linarith [Int.ceil_lt_add_one (x i)])
      (Int.lt_floor_add_one _))
  filter_upwards [eventually_all.2 h] with y hy
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 : ⌊y i⌋ < ⌊x i⌋ + 1 := Int.floor_lt.2 (by exact_mod_cast (hy i).2)
    exact (Int.cast_le.2 (Int.lt_add_one_iff.1 h1)).trans (Int.floor_le _)
  · have h1 : ⌈x i⌉ - 1 < ⌈y i⌉ := Int.lt_ceil.2 (by exact_mod_cast (hy i).1)
    exact (Int.le_ceil _).trans (Int.cast_le.2 (Int.sub_one_lt_iff.1 h1))

/-- The box between two points, each coordinate of which is reached by the push in the end. -/
theorem exists_iterate_mem {x a b : Fin n → ℝ} {C G : Set (Fin n → ℝ)} (hG : IsOpen G)
    (hab : Icc a b ⊆ G) (h : ∀ i, ∀ δ > 0, ∃ m₀ : ℕ, ∀ᶠ y in 𝓝[C] x, ∀ m ≥ m₀,
      Φ^[m] y i ∈ Ioo (a i - δ) (b i + δ)) (hle : a ≤ b) :
    ∃ m₀ : ℕ, ∀ᶠ y in 𝓝[C] x, ∀ m ≥ m₀, Φ^[m] y ∈ G := by
  obtain ⟨δ, hδ, hG'⟩ := isCompact_Icc.exists_thickening_subset_open hG hab
  choose m hm using fun i => h i (δ / 2) (by positivity)
  refine ⟨Finset.univ.sup m, ?_⟩
  filter_upwards [eventually_all.2 hm] with y hy k hk
  refine hG' (Metric.mem_thickening_iff.2
    ⟨fun i => max (a i) (min (Φ^[k] y i) (b i)), ⟨fun i => le_max_left _ _, fun i =>
      max_le (hle i) (min_le_right _ _)⟩, ?_⟩)
  refine ((dist_pi_le_iff (by positivity)).2 fun i => ?_).trans_lt (half_lt_self hδ)
  have h1 := hy i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)
  rw [Real.dist_eq, abs_le]
  rcases le_total (Φ^[k] y i) (b i) with h2 | h2
  · rw [min_eq_left h2]
    rcases le_total (a i) (Φ^[k] y i) with h3 | h3
    · rw [max_eq_right h3]
      constructor <;> linarith
    · rw [max_eq_left h3]
      constructor <;> linarith [h1.1]
  · rw [min_eq_right h2, max_eq_right (hle i)]
    constructor <;> linarith [h1.2]

/-- **Pushing towards the skeleton.**  A compact set `C` is moved into the open set `G` if, for each
of its points `x`, the set `G` contains the smallest face at `x`, or it contains the faces of
dimension `p` there, `x` has at most `p` coordinates that are half-integers and lies far from the
set `R`, which does not move. -/
theorem exists_push_latticeFace {p : ℕ} {C G D R : Set (Fin n → ℝ)} (hC : IsCompact C)
    (hG : IsOpen G) (hD : IsCompact D) (hR : IsClosed R) (hDR : Disjoint D R)
    (h : ∀ x ∈ C, latticeFace x ⊆ G ∨ {i | ∃ k : ℤ, x i = k + 1 / 2}.ncard ≤ p ∧
      (∀ y ∈ latticeFace x, {i | ∀ k : ℤ, y i ≠ k}.ncard ≤ p → y ∈ G) ∧
        ∀ y ∈ C, x ∈ latticeFace y → latticeFace y ⊆ D) :
    ∃ Φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), (∀ x, PL.IsAffineSelectionAt id Φ x) ∧
      (∀ x, latticeFace (Φ x) = latticeFace x) ∧
        (∃ Z, IsCompact Z ∧ Disjoint Z R ∧ ∀ x ∉ Z, Φ x = x) ∧ MapsTo Φ C G := by
  obtain ⟨ψ, hψ, ⟨L, hL⟩, hψ01, hψ1, Z, hZR, hZ, hψ0⟩ :=
    exists_isPiecewiseAffine_eqOn_one hD hR.isOpen_compl hDR.subset_compl_right
  let c : ℝ := (L + 1 : ℝ)⁻¹
  have hc : 0 < c := by positivity
  let χ : (Fin n → ℝ) → ℝ := fun x => c * ψ x
  have h0 (x) : 0 ≤ χ x := mul_nonneg hc.le (hψ01 x).1
  have hχ : LipschitzWith 1 χ := .of_dist_le_mul fun x y => by
    have h1 := hL.dist_le_mul x y
    rw [Real.dist_eq] at h1 ⊢
    rw [← mul_sub, abs_mul, abs_of_pos hc, NNReal.coe_one, one_mul, inv_mul_le_iff₀ (by positivity)]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_latticeStep hχ
  have hPL := isAffineSelectionAt_latticeStep (fun x => (hψ.isAffineSelectionAt x).const_mul c) hΦ
  have key : ∃ m₀ : ℕ, ∀ y ∈ C, ∀ m ≥ m₀, Φ^[m] y ∈ G := by
    refine hC.induction_on (p := fun S => ∃ m₀ : ℕ, ∀ y ∈ S, ∀ m ≥ m₀, Φ^[m] y ∈ G)
      ⟨0, fun _ h => h.elim⟩ (fun S T hST ⟨m, hm⟩ => ⟨m, fun y hy => hm y (hST hy)⟩)
      (fun S T ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨max m m', fun y hy k hk => hy.elim
        (fun hy => hm y hy k ((le_max_left _ _).trans hk))
        fun hy => hm' y hy k ((le_max_right _ _).trans hk)⟩) fun x hx => ?_
    suffices ∃ m₀ : ℕ, ∀ᶠ y in 𝓝[C] x, ∀ m ≥ m₀, Φ^[m] y ∈ G from
      let ⟨m₀, hm⟩ := this
      ⟨_, hm, m₀, fun y hy => hy⟩
    have hA (i : Fin n) (δ : ℝ) (hδ : 0 < δ) : ∃ m₀ : ℕ, ∀ᶠ y in 𝓝[C] x, ∀ m ≥ m₀,
        Φ^[m] y i ∈ Ioo (⌊x i⌋ - δ) (⌈x i⌉ + δ) :=
      ⟨0, (eventually_nhdsWithin_of_eventually_nhds (eventually_iterate_mem_Ioo h0 hΦ x i hδ)).mono
        fun y hy m _ => hy m⟩
    rcases h x hx with h1 | ⟨h1, h2, h3⟩
    · exact exists_iterate_mem hG h1 hA fun i => (Int.floor_le _).trans (Int.le_ceil _)
    · classical
      let T : Set (Fin n) := {i | ∃ k : ℤ, x i = k + 1 / 2}
      let a : Fin n → ℝ := fun i => if i ∈ T then ⌊x i⌋ else round (x i)
      let b : Fin n → ℝ := fun i => if i ∈ T then ⌈x i⌉ else round (x i)
      have hr (i) : (⌊x i⌋ : ℝ) ≤ round (x i) ∧ (round (x i) : ℝ) ≤ ⌈x i⌉ := by
        rw [round_eq]
        exact ⟨Int.cast_le.2 (Int.floor_le_floor (by linarith)), Int.cast_le.2
          (Int.lt_add_one_iff.1 (Int.floor_lt.2 (by push_cast; linarith [Int.le_ceil (x i)])))⟩
      refine exists_iterate_mem (a := a) (b := b) hG (fun y hy => h2 y ⟨fun i => ?_, fun i => ?_⟩
        ((ncard_le_ncard fun i hi => ?_).trans h1)) (fun i δ hδ => ?_) fun i => ?_
      · refine le_trans ?_ (hy.1 i)
        dsimp only [a]
        split_ifs
        exacts [le_rfl, (hr i).1]
      · refine (hy.2 i).trans ?_
        dsimp only [b]
        split_ifs
        exacts [le_rfl, (hr i).2]
      · by_contra hiT
        have h4 := hy.1 i
        have h5 := hy.2 i
        simp only [a, b, if_neg (show i ∉ T from hiT)] at h4 h5
        exact hi _ (h5.antisymm h4)
      · by_cases hi : i ∈ T
        · simpa only [a, b, if_pos hi] using hA i δ hδ
        · simp only [a, b, if_neg hi]
          generalize hk : round (x i) = k
          have h4 : |x i - k| < 1 / 2 := by
            refine (hk ▸ abs_sub_round (x i)).lt_of_ne fun h4 => hi ?_
            rcases eq_or_eq_neg_of_abs_eq h4 with h4 | h4
            · exact ⟨k, by linarith⟩
            · exact ⟨k - 1, by push_cast; linarith⟩
          obtain ⟨η, hη, h5⟩ : ∃ η > 0, |x i - k| < 1 / 2 - η :=
            ⟨(1 / 2 - |x i - k|) / 2, by linarith, by linarith⟩
          have hκ : 0 < min c (min (δ / 2) η) / 2 := by positivity
          obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / 2 / (min c (min (δ / 2) η) / 2))
          rw [div_lt_iff₀ hκ] at hm₀
          have h6 : ∀ᶠ y in 𝓝 x, |y i - (k : ℝ)| < 1 / 2 - η := by
            have : Continuous fun y : Fin n → ℝ => |y i - (k : ℝ)| := by fun_prop
            exact this.continuousAt.eventually_lt continuousAt_const h5
          refine ⟨m₀, ?_⟩
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds h6,
            eventually_nhdsWithin_of_eventually_nhds (eventually_mem_latticeFace x),
            self_mem_nhdsWithin] with y hy6 hyx hyC m hm
          have h7 := abs_iterate_sub_le_max (ε := δ / 2) h0 hΦ (c := c) (fun z hz => by
            simp [χ, hψ1 z (h3 y hyC hyx hz)]) hη.le hy6.le m
          have h8 : (m₀ : ℝ) ≤ m := Nat.cast_le.2 hm
          have h9 := mul_le_mul_of_nonneg_right h8 hκ.le
          have h10 := abs_lt.1 ((h7.trans (max_le le_rfl (by linarith))).trans_lt (half_lt_self hδ))
          constructor <;> linarith [h10.1, h10.2]
      · dsimp only [a, b]
        split_ifs
        exacts [(hr i).1.trans (hr i).2, le_rfl]
  obtain ⟨m, hm⟩ := key
  obtain ⟨Ψ, hΨ, hΨPL⟩ : ∃ Ψ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), (∀ x, Ψ x = Φ^[m] x) ∧
      ∀ x, PL.IsAffineSelectionAt id Ψ x := by
    clear hm
    induction m with
    | zero => exact ⟨.refl _, fun _ => rfl, fun x => PL.isAffineSelectionAt_affine (.id ℝ _)⟩
    | succ m ih =>
      obtain ⟨Ψ, hΨ, hΨPL⟩ := ih
      exact ⟨Ψ.trans Φ, fun x => by rw [Function.iterate_succ_apply', ← hΨ]; rfl, fun x =>
        (hPL (Ψ x)).comp (f' := Ψ) (hΨPL x) Ψ.continuous.continuousAt⟩
  refine ⟨Ψ, hΨPL, fun x => hΨ x ▸ latticeFace_iterate h0 hΦ m x, ⟨Z, hZ,
    disjoint_left.2 fun x hx => hZR hx, fun x hx => ?_⟩, fun x hx => hΨ x ▸ hm x hx m le_rfl⟩
  have h1 : Φ x = x := funext fun i => by simp [hΦ, latticeStep, χ, hψ0 x hx]
  rw [hΨ, Function.iterate_fixed h1]

end KirbySiebenmann
