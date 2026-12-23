/-
Simple polygons inside a set, run through smoothly with rests at the corners.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Connected.Clopen

/-!
# Simple polygons and their smooth parametrisations

Two points of a set joined by a polygon inside the set are joined by a simple one, since a
polygon with fewest edges has no self-intersection.  Run through with a smooth transition on
each edge, a simple polygon is a smooth injective curve; it stops at the corners and moves at
every other time.

## Main definitions and results

* `Skein.MarkedBridge.NullLoop.IsChain`, `IsSimpleChain`: polygons inside a set, simple ones.
* `Skein.MarkedBridge.NullLoop.exists_isChain_of_isOpen`: polygons in connected open sets.
* `Skein.MarkedBridge.NullLoop.IsChain.exists_isSimpleChain`: a simple polygon.
* `Skein.MarkedBridge.NullLoop.polyCurve`: the smooth parametrisation.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Skein.MarkedBridge.NullLoop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vertices `v 0, …, v n` span a polygon inside `A`. -/
def IsChain (A : Set E) (v : ℕ → E) (n : ℕ) : Prop :=
  ∀ i < n, segment ℝ (v i) (v (i + 1)) ⊆ A

/-- Two points are joined by a polygon inside `A`. -/
def IsJoined (A : Set E) (x y : E) : Prop :=
  ∃ v n, v 0 = x ∧ v n = y ∧ IsChain A v n

/-- A segment inside `A` is a polygon inside `A`. -/
theorem IsJoined.of_segment {A : Set E} {x y : E} (h : segment ℝ x y ⊆ A) : IsJoined A x y := by
  refine ⟨fun i => if i = 0 then x else y, 1, by simp, by simp, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  simpa using h

/-- Polygons are concatenated. -/
theorem IsJoined.trans {A : Set E} {x y z : E} (h : IsJoined A x y) (h' : IsJoined A y z) :
    IsJoined A x z := by
  obtain ⟨v, n, hv0, hvn, hv⟩ := h
  obtain ⟨w, m, hw0, hwm, hw⟩ := h'
  refine ⟨fun i => if i ≤ n then v i else w (i - n), n + m, by simpa, ?_, fun i hi => ?_⟩
  · rcases m.eq_zero_or_pos with rfl | hm
    · simpa [hvn, hw0] using hwm
    · show (if n + m ≤ n then v (n + m) else w (n + m - n)) = z
      rw [if_neg (by omega), Nat.add_sub_cancel_left, hwm]
  · rcases lt_trichotomy i n with h | rfl | h
    · simpa [h.le, Nat.succ_le_of_lt h] using hv i h
    · have h1 : ¬i + 1 ≤ i := by omega
      simpa [h1, hvn, ← hw0] using hw 0 (by omega)
    · have h1 : ¬i ≤ n := by omega
      have h2 : ¬i + 1 ≤ n := by omega
      simpa [h1, h2, show i + 1 - n = i - n + 1 by omega] using hw (i - n) (by omega)

/-- A polygon inside a smaller set is one inside a larger set. -/
theorem IsJoined.mono {A A' : Set E} {x y : E} (h : IsJoined A x y) (hA : A ⊆ A') :
    IsJoined A' x y := by
  obtain ⟨v, n, h0, hn, hv⟩ := h
  exact ⟨v, n, h0, hn, fun i hi => (hv i hi).trans hA⟩

/-- Two points of a connected open set are joined by a polygon inside it. -/
theorem exists_isChain_of_isOpen {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) : IsJoined U x y := by
  refine hc.induction₂' (IsJoined U) (fun z hz => ?_) (fun _ _ _ _ _ _ => IsJoined.trans) hx hy
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU z hz
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hε)] with w hw
  have h := ((convex_ball z ε).segment_subset (Metric.mem_ball_self hε) hw).trans hb
  exact ⟨.of_segment h, .of_segment (segment_symm ℝ z w ▸ h)⟩

/-- A simple polygon: the edges are nondegenerate and two of them meet only in a common end. -/
structure IsSimpleChain (A : Set E) (v : ℕ → E) (n : ℕ) : Prop where
  chain : IsChain A v n
  ne : ∀ i < n, v i ≠ v (i + 1)
  disjoint : ∀ i j, i < j → j < n → ∀ x ∈ segment ℝ (v i) (v (i + 1)),
    x ∈ segment ℝ (v j) (v (j + 1)) → j = i + 1 ∧ x = v j

/-- A polygon with a short cut: the vertices `v (i + 1), …, v j` are replaced by one point `x`. -/
theorem IsChain.shortcut {A : Set E} {v : ℕ → E} {n i j : ℕ} (hv : IsChain A v n) (hij : i < j)
    (hj : j < n) {x : E} (h1 : segment ℝ (v i) x ⊆ A) (h2 : segment ℝ x (v (j + 1)) ⊆ A) :
    ∃ w, w 0 = v 0 ∧ w (n + i + 1 - j) = v n ∧ IsChain A w (n + i + 1 - j) := by
  refine ⟨fun k => if k ≤ i then v k else if k = i + 1 then x else v (k + j - i - 1),
    by simp, ?_, fun k hk => ?_⟩
  · simp only
    rw [if_neg (by omega), if_neg (by omega), show n + i + 1 - j + j - i - 1 = n by omega]
  · rcases lt_trichotomy k i with h | rfl | h
    · simpa [h.le, Nat.succ_le_of_lt h] using hv k (by omega)
    · simpa using h1
    · rcases (Nat.succ_le_of_lt h).eq_or_lt with h' | h'
      · obtain rfl : k = i + 1 := h'.symm
        simpa [show i + 1 + 1 + j - i - 1 = j + 1 by omega] using h2
      · have a1 : ¬k ≤ i := by omega
        have a2 : ¬k + 1 ≤ i := by omega
        have a3 : k ≠ i + 1 := by omega
        have a4 : k + 1 ≠ i + 1 := by omega
        simpa [a1, a2, a3, show k ≠ i by omega,
          show k + 1 + j - i - 1 = k + j - i - 1 + 1 by omega] using hv (k + j - i - 1) (by omega)

/-- Two points joined by a polygon inside a set are joined by a simple one. -/
theorem IsJoined.exists_isSimpleChain {A : Set E} {a b : E} (h : IsJoined A a b) :
    ∃ v n, v 0 = a ∧ v n = b ∧ IsSimpleChain A v n := by
  classical
  obtain ⟨v₀, n₀, h00, h0n, h0c⟩ := h
  have he : ∃ n, ∃ v : ℕ → E, v 0 = a ∧ v n = b ∧ IsChain A v n := ⟨n₀, v₀, h00, h0n, h0c⟩
  obtain ⟨v, hv0, hvn, hv⟩ := Nat.find_spec he
  set n := Nat.find he
  have hmin : ∀ (m : ℕ) (w : ℕ → E), w 0 = a → w m = b → IsChain A w m → n ≤ m :=
    fun m w h0 hm hw => Nat.find_min' he ⟨w, h0, hm, hw⟩
  have hcut : ∀ i j, i + 1 < j → j < n → ∀ x, segment ℝ (v i) x ⊆ A →
      segment ℝ x (v (j + 1)) ⊆ A → False := by
    intro i j hij hj x h1 h2
    obtain ⟨w, hw0, hwn, hw⟩ := hv.shortcut (by omega) hj h1 h2
    have := hmin _ w (hw0.trans hv0) (hwn.trans hvn) hw
    omega
  have hdrop : ∀ i, i + 1 < n → ¬segment ℝ (v i) (v (i + 2)) ⊆ A := by
    intro i hi h2
    have := hmin (n - 1) (fun k => if k ≤ i then v k else v (k + 1)) (by simpa) (by
      rw [if_neg (by omega), Nat.sub_add_cancel (by omega), hvn]) fun k hk => by
        rcases lt_trichotomy k i with h | rfl | h
        · simpa [h.le, Nat.succ_le_of_lt h] using hv k (by omega)
        · simpa using h2
        · simpa [show ¬k ≤ i by omega, show ¬k + 1 ≤ i by omega] using hv (k + 1) (by omega)
    omega
  refine ⟨v, n, hv0, hvn, hv, fun i hi he' => ?_, fun i j hij hj x hxi hxj => ?_⟩
  · have := hmin (n - 1) (fun k => if k ≤ i then v k else v (k + 1)) (by simpa) (by
      split_ifs with h
      · rw [show n - 1 = i by omega, he', show i + 1 = n by omega, hvn]
      · rw [Nat.sub_add_cancel (by omega), hvn]) fun k hk => by
        rcases lt_trichotomy k i with h | rfl | h
        · simpa [h.le, Nat.succ_le_of_lt h] using hv k (by omega)
        · simpa [← he'] using (he' ▸ hv (k + 1) (by omega) :
            segment ℝ (v k) (v (k + 1 + 1)) ⊆ A)
        · simpa [show ¬k ≤ i by omega, show ¬k + 1 ≤ i by omega] using hv (k + 1) (by omega)
    omega
  · rcases (Nat.succ_le_of_lt hij).eq_or_lt with h | h
    · subst h
      refine ⟨rfl, by_contra fun hx => hdrop i hj ?_⟩
      -- the two edges lie on one ray from the middle vertex, so one contains the other
      have hxi' : x ∈ segment ℝ (v (i + 1)) (v i) := segment_symm ℝ (v i) _ ▸ hxi
      obtain ⟨s, hs, hse⟩ : ∃ s ∈ Icc (0 : ℝ) 1,
          AffineMap.lineMap (v (i + 1)) (v i) s = x := by
        simpa [segment_eq_image_lineMap] using hxi'
      obtain ⟨t, ht, hte⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
          AffineMap.lineMap (v (i + 1)) (v (i + 2)) t = x := by
        simpa [segment_eq_image_lineMap] using hxj
      have hs0 : s ≠ 0 := by rintro rfl; exact hx (by simpa using hse.symm)
      have ht0 : t ≠ 0 := by rintro rfl; exact hx (by simpa using hte.symm)
      have heq : s • (v i - v (i + 1)) = t • (v (i + 2) - v (i + 1)) := by
        rw [AffineMap.lineMap_apply_module'] at hse hte
        exact add_right_cancel (hse.trans hte.symm)
      rcases le_total (s / t) 1 with hst | hst
      · have hm : v (i + 2) ∈ segment ℝ (v i) (v (i + 1)) := by
          rw [segment_symm, segment_eq_image_lineMap]
          refine ⟨s / t, ⟨div_nonneg hs.1 ht.1, hst⟩, ?_⟩
          rw [AffineMap.lineMap_apply_module', div_eq_inv_mul, mul_smul, heq, smul_smul,
            inv_mul_cancel₀ ht0, one_smul, sub_add_cancel]
        exact ((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hm).trans
          (hv i (by omega))
      · have hm : v i ∈ segment ℝ (v (i + 1)) (v (i + 2)) := by
          rw [segment_eq_image_lineMap]
          refine ⟨t / s, ⟨div_nonneg ht.1 hs.1, ?_⟩, ?_⟩
          · rw [div_le_one (hs.1.lt_of_ne' hs0)]
            exact (one_le_div (ht.1.lt_of_ne' ht0)).1 hst
          · rw [AffineMap.lineMap_apply_module', div_eq_inv_mul, mul_smul, ← heq, smul_smul,
              inv_mul_cancel₀ hs0, one_smul, sub_add_cancel]
        exact ((convex_segment _ _).segment_subset hm (right_mem_segment _ _ _)).trans
          (hv (i + 1) hj)
    · refine (hcut i j h hj x ?_ ?_).elim
      · exact ((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hxi).trans
          (hv i (by omega))
      · exact ((convex_segment _ _).segment_subset hxj (right_mem_segment _ _ _)).trans (hv j hj)

/-- The polygon run through smoothly, the edge `i` during the time from `i` to `i + 1`. -/
def polyCurve (v : ℕ → E) (n : ℕ) (u : ℝ) : E :=
  v 0 + ∑ i ∈ Finset.range n, smoothTransition (u - i) • (v (i + 1) - v i)

/-- The parametrisation is smooth. -/
theorem contDiff_polyCurve (v : ℕ → E) (n : ℕ) : ContDiff ℝ ∞ (polyCurve v n) :=
  contDiff_const.add (ContDiff.sum fun _ _ =>
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const)

/-- Before the time `0` the parametrisation rests at the first vertex. -/
theorem polyCurve_of_nonpos {v : ℕ → E} {n : ℕ} {u : ℝ} (hu : u ≤ 0) :
    polyCurve v n u = v 0 := by
  refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
  rw [smoothTransition.zero_of_nonpos (by linarith [i.cast_nonneg (α := ℝ)]), zero_smul]

/-- During the time from `j` to `j + 1` the parametrisation runs along the edge `j`. -/
theorem polyCurve_eq_lineMap {v : ℕ → E} {n j : ℕ} (hj : j < n) {u : ℝ}
    (hu : u ∈ Icc (j : ℝ) (j + 1)) :
    polyCurve v n u =
      AffineMap.lineMap (v j) (v (j + 1)) (smoothTransition (u - j)) := by
  rw [polyCurve, AffineMap.lineMap_apply_module',
    ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj), Finset.sum_range_succ]
  have h1 : ∑ i ∈ Finset.range j, smoothTransition (u - i) • (v (i + 1) - v i) = v j - v 0 := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast Finset.mem_range.1 hi
    rw [smoothTransition.one_of_one_le (by linarith [hu.1]), one_smul]
  have h2 : ∑ i ∈ Finset.Ico (j + 1) n, smoothTransition (u - i) • (v (i + 1) - v i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    rw [smoothTransition.zero_of_nonpos (by linarith [hu.2]), zero_smul]
  rw [h1, h2]
  abel

/-- After the time `n` the parametrisation rests at the last vertex. -/
theorem polyCurve_of_le {v : ℕ → E} {n : ℕ} {u : ℝ} (hu : (n : ℝ) ≤ u) :
    polyCurve v n u = v n := by
  rw [polyCurve, ← eq_sub_iff_add_eq', ← Finset.sum_range_sub]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ((i : ℝ) + 1) ≤ n := by exact_mod_cast Finset.mem_range.1 hi
  rw [smoothTransition.one_of_one_le (by linarith), one_smul]

/-- The time of an edge at a given instant. -/
theorem exists_edge_time {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) n) :
    ∃ j < n, u ∈ Icc (j : ℝ) (j + 1) := by
  rcases hu.2.eq_or_lt with rfl | h
  · refine ⟨n - 1, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    constructor <;> norm_num
  · exact ⟨⌊u⌋₊, (Nat.floor_lt hu.1).2 h, Nat.floor_le hu.1, (Nat.lt_floor_add_one u).le⟩

/-- The parametrisation of a polygon inside `A` stays in `A`. -/
theorem IsChain.polyCurve_mem {A : Set E} {v : ℕ → E} {n : ℕ} (hv : IsChain A v n) (hn : 0 < n)
    (u : ℝ) : polyCurve v n u ∈ A := by
  rcases le_total u 0 with h | h
  · rw [polyCurve_of_nonpos h]
    exact hv 0 hn (left_mem_segment ℝ _ _)
  rcases le_total (n : ℝ) u with h' | h'
  · rw [polyCurve_of_le h']
    have := hv (n - 1) (by omega) (right_mem_segment ℝ _ _)
    rwa [Nat.sub_add_cancel hn] at this
  obtain ⟨j, hj, hju⟩ := exists_edge_time hn ⟨h, h'⟩
  rw [polyCurve_eq_lineMap hj hju]
  exact hv j hj (segment_eq_image_lineMap ℝ (v j) (v (j + 1)) ▸ mem_image_of_mem _
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩)

/-- A simple polygon is run through injectively. -/
theorem IsSimpleChain.injOn_polyCurve {A : Set E} {v : ℕ → E} {n : ℕ} (hv : IsSimpleChain A v n) :
    InjOn (polyCurve v n) (Icc (0 : ℝ) n) := by
  intro u hu u' hu' he
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Nat.cast_zero, Icc_self, mem_singleton_iff] at hu hu'
    rw [hu, hu']
  obtain ⟨i, hi, hiu⟩ := exists_edge_time hn hu
  obtain ⟨j, hj, hju⟩ := exists_edge_time hn hu'
  -- order the two edges
  suffices key : ∀ i j u u', i ≤ j → j < n → u ∈ Icc (i : ℝ) (i + 1) → u' ∈ Icc (j : ℝ) (j + 1) →
      polyCurve v n u = polyCurve v n u' → u = u' by
    rcases le_total i j with h | h
    · exact key i j u u' h hj hiu hju he
    · exact (key j i u' u h hi hju hiu he.symm).symm
  intro i j u u' hij hj hiu hju he
  have hi : i < n := hij.trans_lt hj
  have hτ : ∀ (k : ℕ) (s : ℝ), s ∈ Icc (k : ℝ) (k + 1) →
      smoothTransition (s - k) ∈ Icc (0 : ℝ) 1 :=
    fun k s _ => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hz : ∀ s, smoothTransition s = 0 → s ≤ 0 := fun s h =>
    le_of_not_gt fun h' => (smoothTransition.pos_of_pos h').ne' h
  have ho : ∀ s, smoothTransition s = 1 → 1 ≤ s := fun s h =>
    le_of_not_gt fun h' => (smoothTransition.lt_one_of_lt_one h').ne h
  rw [polyCurve_eq_lineMap hi hiu, polyCurve_eq_lineMap hj hju] at he
  rcases hij.eq_or_lt with rfl | hlt
  · have h := (AffineMap.lineMap_injective ℝ (hv.ne i hi)) he
    by_contra hne
    have hmono : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b →
        smoothTransition a < smoothTransition b :=
      fun a b ha hb hab => smoothTransition_lt_of_lt ha hb hab
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (hmono (u - i) (u' - i) (by linarith [hiu.1]) (by linarith [hju.2])
        (by linarith)).ne h
    · exact (hmono (u' - i) (u - i) (by linarith [hju.1]) (by linarith [hiu.2])
        (by linarith)).ne' h
  · obtain ⟨rfl, hx⟩ := hv.disjoint i j hlt hj _
      (segment_eq_image_lineMap ℝ (v i) (v (i + 1)) ▸ mem_image_of_mem _ (hτ _ _ hiu))
      (he ▸ segment_eq_image_lineMap ℝ (v j) (v (j + 1)) ▸ mem_image_of_mem _ (hτ _ _ hju))
    have h1 := (AffineMap.lineMap_injective ℝ (hv.ne i hi))
      (hx.trans (AffineMap.lineMap_apply_one (v i) (v (i + 1))).symm)
    have h2 := (AffineMap.lineMap_injective ℝ (hv.ne (i + 1) hj))
      ((he.symm.trans hx).trans (AffineMap.lineMap_apply_zero (v (i + 1)) (v (i + 1 + 1))).symm)
    have := ho _ h1
    have := hz _ h2
    push_cast at hju this
    linarith [hiu.2, hju.1]

/-- At every time strictly between two corners the parametrisation moves along the edge. -/
theorem hasDerivAt_polyCurve {v : ℕ → E} {n j : ℕ} (hj : j < n) {u : ℝ}
    (hu : u ∈ Ioo (j : ℝ) (j + 1)) :
    HasDerivAt (polyCurve v n) (deriv smoothTransition (u - j) • (v (j + 1) - v j)) u := by
  have hd : HasDerivAt smoothTransition (deriv smoothTransition (u - j)) (u - j) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have h := ((hd.comp u ((hasDerivAt_id u).sub_const (j : ℝ))).smul_const
    (v (j + 1) - v j)).add_const (v j)
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
  rw [polyCurve_eq_lineMap hj ⟨hs.1.le, hs.2.le⟩, AffineMap.lineMap_apply_module']
  rfl

end Skein.MarkedBridge.NullLoop
