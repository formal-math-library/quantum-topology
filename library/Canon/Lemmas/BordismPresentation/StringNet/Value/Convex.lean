import Canon.Lemmas.BordismPresentation.StringNet.Value.Ccw
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Clopen

/-!
# Convex pieces of the plane

The frontier points of a convex piece are in distinct directions from each interior point and
their cyclic order is the same from all interior points; a straight cut leaves the frontier of a
piece on the frontiers of the two sides.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open scoped ComplexConjugate

variable {Q : Set ℂ}

/-- Two frontier points in one direction from an interior point are equal. -/
theorem eq_of_sameRay {z a b : ℂ} (hQ : Convex ℝ Q) (hz : z ∈ interior Q) (ha : a ∈ frontier Q)
    (hb : b ∈ frontier Q) (h : SameRay ℝ (a - z) (b - z)) : a = b := by
  by_contra hne
  have haz : a - z ≠ 0 := fun e => ha.2 (by rwa [sub_eq_zero.1 e])
  obtain ⟨r, hr, hrb⟩ := h.exists_nonneg_left haz
  have hr1 : r ≠ 1 := fun e => hne (by rw [e, one_smul] at hrb; simpa using hrb)
  have hr0 : r ≠ 0 := by
    intro e
    rw [e, zero_smul] at hrb
    exact hb.2 (by rwa [sub_eq_zero.1 hrb.symm])
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · refine hb.2 (hQ.openSegment_interior_closure_subset_interior hz ha.1
      ⟨1 - r, r, by linarith, hr.lt_of_ne' hr0, by ring, ?_⟩)
    linear_combination (norm := module) hrb
  · refine ha.2 (hQ.openSegment_interior_closure_subset_interior hz hb.1
      ⟨1 - r⁻¹, r⁻¹, by simp [inv_lt_one_of_one_lt₀ hgt], by positivity, by ring, ?_⟩)
    have : r⁻¹ • (b - z) = a - z := by rw [← hrb, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    linear_combination (norm := module) this

theorem not_sameRay {z a b : ℂ} (hQ : Convex ℝ Q) (hz : z ∈ interior Q) (ha : a ∈ frontier Q)
    (hb : b ∈ frontier Q) (hab : a ≠ b) : ¬ SameRay ℝ (a - z) (b - z) :=
  fun h => hab (eq_of_sameRay hQ hz ha hb h)

theorem continuous_cross {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => cross (f x) (g x) := by
  unfold cross
  fun_prop

theorem isOpen_setOf_ccw (a b c : ℂ) : IsOpen {z | Ccw z a b c} := by
  have h : ∀ p q : ℂ, IsOpen {z : ℂ | 0 < cross (p - z) (q - z)} := fun p q =>
    isOpen_lt continuous_const
      (continuous_cross (continuous_const.sub continuous_id) (continuous_const.sub continuous_id))
  simp only [Ccw, CcwVec, ofPred_or, ofPred_and]
  exact ((h a b).inter (h b c)).union (((h b c).inter (h c a)).union ((h c a).inter (h a b)))

/-- The cyclic order of frontier points is the same from all interior points. -/
theorem ccw_iff_of_interior {z z' a b c : ℂ} (hQ : Convex ℝ Q) (hz : z ∈ interior Q)
    (hz' : z' ∈ interior Q) (ha : a ∈ frontier Q) (hb : b ∈ frontier Q) (hc : c ∈ frontier Q)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Ccw z a b c ↔ Ccw z' a b c := by
  have key : ∀ x ∈ interior Q, Ccw x a b c ∨ Ccw x a c b := fun x hx =>
    CcwVec.total (not_sameRay hQ hx ha hb hab) (not_sameRay hQ hx hb hc hbc)
      (not_sameRay hQ hx ha hc hac)
  have hsub : ∀ {p q r : ℂ}, (∀ x ∈ interior Q, Ccw x p q r ∨ Ccw x p r q) →
      ∀ {x y : ℂ}, x ∈ interior Q → y ∈ interior Q → Ccw x p q r → Ccw y p q r := by
    intro p q r key x y hx hy h
    exact hQ.interior.isPreconnected.subset_left_of_subset_union (isOpen_setOf_ccw p q r)
      (isOpen_setOf_ccw p r q)
      (disjoint_left.2 fun w hw hw' => hw.asymm hw') (fun w hw => key w hw) ⟨x, hx, h⟩ hy
  exact ⟨hsub key hz hz', hsub key hz' hz⟩

/-- The order of a list of frontier points is the same from all interior points. -/
theorem IsCcwList.of_interior {α : Type*} {pos : α → ℂ} {l : List α} {z z' : ℂ}
    (h : IsCcwList z pos l) (hQ : Convex ℝ Q) (hz : z ∈ interior Q) (hz' : z' ∈ interior Q)
    (hl : ∀ a ∈ l, pos a ∈ frontier Q) (hn : (l.map pos).Nodup) : IsCcwList z' pos l := by
  induction h with
  | nil => exact .nil
  | @cons a t h1 h2 ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    refine .cons ?_ (ih (fun x hx => hl x (.tail _ hx)) hn.2)
    have hd : t.Pairwise fun x y => pos x ≠ pos y := List.pairwise_map.1 hn.2
    refine (h1.and hd).imp_of_mem ?_
    intro x y hx hy hxy
    refine (ccw_iff_of_interior hQ hz hz' (hl a List.mem_cons_self) (hl x (.tail _ hx))
      (hl y (.tail _ hy)) ?_ hxy.2 ?_).1 hxy.1
    · exact fun e => hn.1 (e ▸ List.mem_map_of_mem hx)
    · exact fun e => hn.1 (e ▸ List.mem_map_of_mem hy)

/-- The points on the lower side of a line. -/
abbrev lowerSide (n : ℂ) (b : ℝ) : Set ℂ := {z | (conj n * z).re ≤ b}

/-- The points on the upper side of a line. -/
abbrev upperSide (n : ℂ) (b : ℝ) : Set ℂ := {z | b ≤ (conj n * z).re}

theorem upperSide_eq_lowerSide (n : ℂ) (b : ℝ) : upperSide n b = lowerSide (-n) (-b) := by
  ext z
  simp [upperSide, lowerSide]

theorem convex_lowerSide (n : ℂ) (b : ℝ) : Convex ℝ (lowerSide n b) :=
  convex_halfSpace_le
    ⟨fun x y => by simp [mul_add], fun c x => by simp [Complex.mul_re]; ring⟩ b

theorem isClosed_lowerSide (n : ℂ) (b : ℝ) : IsClosed (lowerSide n b) :=
  isClosed_le (by fun_prop) continuous_const

theorem interior_lowerSide {n : ℂ} (hn : n ≠ 0) (b : ℝ) :
    interior (lowerSide n b) = {z | (conj n * z).re < b} := by
  have hop : IsOpenMap fun z : ℂ => (conj n * z).re :=
    Complex.isOpenMap_re.comp
      (Homeomorph.mulLeft₀ (conj n) (by simpa using hn)).isOpenMap
  have h : lowerSide n b = (fun z : ℂ => (conj n * z).re) ⁻¹' Iic b := rfl
  rw [h, ← hop.preimage_interior_eq_interior_preimage (by fun_prop), interior_Iic]
  rfl

theorem interior_upperSide {n : ℂ} (hn : n ≠ 0) (b : ℝ) :
    interior (upperSide n b) = {z | b < (conj n * z).re} := by
  rw [upperSide_eq_lowerSide, interior_lowerSide (neg_ne_zero.2 hn)]
  ext z
  simp

/-- Points on the frontier of a piece that lie in the piece of a cut are on its frontier. -/
theorem mem_frontier_inter {z : ℂ} {T : Set ℂ} (hz : z ∈ frontier Q) (hQ : IsClosed Q)
    (hT : z ∈ T) : z ∈ frontier (Q ∩ T) :=
  ⟨subset_closure ⟨hQ.frontier_subset hz, hT⟩,
    fun h => hz.2 (interior_mono inter_subset_left h)⟩

/-- A point of the line of a cut in the piece is on the frontier of the lower piece. -/
theorem mem_frontier_inter_lowerSide {n z : ℂ} {b : ℝ} (hn : n ≠ 0) (hz : z ∈ Q)
    (hb : (conj n * z).re = b) : z ∈ frontier (Q ∩ lowerSide n b) :=
  ⟨subset_closure ⟨hz, hb.le⟩, fun h => by
    have := interior_mono inter_subset_right h
    rw [interior_lowerSide hn, mem_ofPred_eq, hb] at this
    exact lt_irrefl _ this⟩

/-- A point of the line of a cut in the piece is on the frontier of the upper piece. -/
theorem mem_frontier_inter_upperSide {n z : ℂ} {b : ℝ} (hn : n ≠ 0) (hz : z ∈ Q)
    (hb : (conj n * z).re = b) : z ∈ frontier (Q ∩ upperSide n b) := by
  rw [upperSide_eq_lowerSide]
  exact mem_frontier_inter_lowerSide (neg_ne_zero.2 hn) hz
      (by rw [map_neg, neg_mul, Complex.neg_re, hb])

/-- The frontier of the lower piece of a cut consists of frontier points of the piece and points
of the line. -/
theorem mem_frontier_of_frontier_inter_lowerSide {n z : ℂ} {b : ℝ} (hn : n ≠ 0)
    (hz : z ∈ frontier (Q ∩ lowerSide n b)) :
    (z ∈ frontier Q ∧ (conj n * z).re ≤ b) ∨ (conj n * z).re = b := by
  rcases frontier_inter_subset Q (lowerSide n b) hz with h | h
  · exact .inl ⟨h.1, (isClosed_lowerSide n b).closure_subset h.2⟩
  · right
    have h1 := (isClosed_lowerSide n b).frontier_subset h.2
    have h2 := h.2.2
    rw [interior_lowerSide hn, mem_ofPred_eq, not_lt] at h2
    exact le_antisymm h1 h2

/-- The frontier of the upper piece of a cut consists of frontier points of the piece and points
of the line. -/
theorem mem_frontier_of_frontier_inter_upperSide {n z : ℂ} {b : ℝ} (hn : n ≠ 0)
    (hz : z ∈ frontier (Q ∩ upperSide n b)) :
    (z ∈ frontier Q ∧ b ≤ (conj n * z).re) ∨ (conj n * z).re = b := by
  rw [upperSide_eq_lowerSide] at hz
  simpa [-Complex.mul_re, neg_le_neg_iff, neg_inj] using
    mem_frontier_of_frontier_inter_lowerSide (neg_ne_zero.2 hn) hz

end BordismPresentation.StringNets
