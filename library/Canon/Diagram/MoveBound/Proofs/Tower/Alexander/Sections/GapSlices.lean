/-
The slices of the triangles in the gap of a box.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Box
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.PlainGap

/-!
# Slices near the box of a vertex

At the heights of the box of a vertex the triangles away from the vertex miss the window, those
with the vertex lowest or highest stay inside it, and those with the vertex in the middle cross
its frontier once, at the exit.

## Main results

* `LowDimensionalTopology.Tower.mem_frontier_window`.
* `LowDimensionalTopology.Tower.exists_middle_param`: the slice through an exit along its line.
* `LowDimensionalTopology.Tower.mem_interior_window_of_extreme`: the slices at a lowest or highest vertex.

This file contains auxiliary lemmas only.
-/

open Set Filter Topology Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {T : Finset (Finset Space3)} {c : ℂ} {ρ η : ℝ} {v : Space3} {s : ℝ} {t : Finset Space3}

/-! ### The window -/

/-- Two forms determine a point. -/
theorem eq_of_windowForm_eq (hc : c ≠ 0) {i j : Fin 3} (hij : i ≠ j) {z w : ℂ}
    (hi : windowForm c i z = windowForm c i w) (hj : windowForm c j z = windowForm c j w) :
    z = w := by
  have h1 := sum_windowForm c z
  have h2 := sum_windowForm c w
  have hall : windowForm c 0 z = windowForm c 0 w ∧ windowForm c 1 z = windowForm c 1 w := by
    fin_cases i <;> fin_cases j <;> simp at hij hi hj ⊢ <;> constructor <;> linarith
  simp [windowForm] at hall
  have h : c * z = c * w := Complex.ext (by simpa using hall.1) (by simpa using hall.2)
  exact mul_left_cancel₀ hc h

/-- The frontier of a window: a form reaches the width and none passes it. -/
theorem mem_frontier_window (hρ : 0 < ρ) (hc : c ≠ 0) {z : ℂ} :
    z ∈ frontier (window c ρ v) ↔
      z ∈ window c ρ v ∧ ∃ i, windowForm c i (z - planeProj v) = ρ := by
  simp [mem_frontier_window_iff hc hρ, mem_segment_windowCorner_iff hc hρ]

/-- On a side the next form lies between its values at the corners. -/
theorem windowForm_succ_mem_Icc {i : Fin 3} {z : ℂ} (hz : z ∈ window c ρ v)
    (hi : windowForm c i (z - planeProj v) = ρ) :
    windowForm c (i + 1) (z - planeProj v) ∈ Icc (-2 * ρ) ρ := by
  refine ⟨?_, hz _⟩
  have := hz (i + 2)
  have := sum_windowForm c (z - planeProj v)
  fin_cases i <;> simp at * <;> linarith

/-! ### Vertices and heights -/

/-- Heights of a box are on one side of the other vertices. -/
theorem IsRounding.height_iff (hR : IsRounding T c ρ η) (hv : v ∈ vertices T) {w : Space3}
    (hw : w ∈ vertices T) (hne : w ≠ v) (hs : s ∈ Icc (v 2 - η) (v 2 + η)) :
    w 2 ≠ s ∧ (w 2 < s ↔ w 2 < v 2) ∧ (s < w 2 ↔ v 2 < w 2) := by
  have h := hR.heights w hw v hv hne
  have := hR.height_pos
  obtain ⟨h1, h2⟩ := hs
  rcases lt_abs.1 h with h | h
  · exact ⟨fun e => by linarith, iff_of_false (by linarith) (by linarith),
      iff_of_true (by linarith) (by linarith)⟩
  · exact ⟨fun e => by linarith, iff_of_true (by linarith) (by linarith),
      iff_of_false (by linarith) (by linarith)⟩

/-- The middle height of a box is one of its heights. -/
theorem IsRounding.mem_heights (hR : IsRounding T c ρ η) : v 2 ∈ Icc (v 2 - η) (v 2 + η) := by
  constructor <;> linarith [hR.height_pos]

/-- Sets away from the vertex cross all heights of its box or none. -/
theorem IsRounding.crosses_iff (hR : IsRounding T c ρ η) (hv : v ∈ vertices T) {e : Finset Space3}
    (he : e ⊆ vertices T) (hve : v ∉ e) (hs : s ∈ Icc (v 2 - η) (v 2 + η)) :
    Crosses s e ↔ Crosses (v 2) e := by
  have key := fun w (hw : w ∈ e) => hR.height_iff hv (he hw) (fun h => hve (h ▸ hw)) hs
  exact and_congr (exists_congr fun w => and_congr_right fun hw => (key w hw).2.1)
    (exists_congr fun w => and_congr_right fun hw => (key w hw).2.2)

/-- A crossed pair does not contain the vertex at that height. -/
theorem notMem_of_crosses {e : Finset Space3} (he : e.card = 2) (hc : Crosses (v 2) e) :
    v ∉ e := by
  obtain ⟨⟨x, hx, hxs⟩, y, hy, hys⟩ := hc
  intro hve
  have : ({v, x, y} : Finset Space3).card ≤ 2 :=
    he ▸ Finset.card_le_card (by simp [Finset.insert_subset_iff, hve, hx, hy])
  rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h => by rw [h] at hxs; linarith)] at this
  · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> rw [h] at hxs hys <;> linarith

/-- A triangle with the vertex in the middle. -/
theorem exists_middle (h3 : t.card = 3) (hinj : InjOn (fun x : Space3 => x 2) (t : Set Space3))
    (hvt : v ∈ t) (hc : Crosses (v 2) t) :
    ∃ b a, t = {b, v, a} ∧ b 2 < v 2 ∧ v 2 < a 2 ∧ middle t = v ∧
      crossEdges t (v 2) = {{b, a}} ∧ t.erase v = {b, a} ∧ labelPos t = linePos b a ∧
        labelPos (t.erase v) = labelPos t := by
  obtain ⟨b, m, a, rfl, h₁, h₂⟩ := exists_sorted h3 hinj
  obtain ⟨⟨x, hx, hxs⟩, y, hy, hys⟩ := hc
  have hvm : v = m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvt hx hy
    rcases hvt with rfl | rfl | rfl
    · rcases hx with rfl | rfl | rfl <;> linarith
    · rfl
    · rcases hy with rfl | rfl | rfl <;> linarith
  subst hvm
  obtain ⟨hl, hm, hh⟩ := middle_eq h₁ h₂
  have hbv : b ≠ v := fun h => by simp [h] at h₁
  have hav : a ≠ v := fun h => by simp [h] at h₂
  have herase : ({b, v, a} : Finset Space3).erase v = {b, a} := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩ <;> simp_all
    · rintro (rfl | rfl) <;> simp [hbv, hav]
  have hlab : labelPos ({b, v, a} : Finset Space3) = linePos b a := by rw [labelPos, hl, hh]
  refine ⟨b, a, rfl, h₁, h₂, hm, ?_, herase, hlab, ?_⟩
  · refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_crossEdges.2 ⟨?_,
      Finset.card_pair (fun h => by rw [h] at h₁; linarith),
      ⟨b, by simp, h₁⟩, a, by simp, h₂⟩, fun e he => ?_⟩
    · simp [Finset.insert_subset_iff]
    · obtain ⟨hsub, he2, hec⟩ := mem_crossEdges.1 he
      rw [← herase]
      refine Finset.eq_of_subset_of_card_le
        (fun z hz => Finset.mem_erase.2 ⟨fun h => notMem_of_crosses he2 hec (h ▸ hz), hsub hz⟩) ?_
      rw [he2, Finset.card_erase_of_mem (by simp), h3]
  · rw [herase, hlab, labelPos_pair (h₁.trans h₂)]

/-- Away from the vertex the slice of a triangle misses the window. -/
theorem IsRounding.notMem_window_of_mem_slice (hR : IsRounding T c ρ η) (hv : v ∈ vertices T)
    (ht : t ∈ T) (hvt : v ∉ t) (hs : s ∈ Icc (v 2 - η) (v 2 + η)) {z : ℂ}
    (hz : z ∈ sliceSet (convexHull ℝ (t : Set Space3)) s) : z ∉ window c ρ v := by
  have := hR.far t ht v hv hvt (atLevel s z) hz
    (by rw [atLevel_apply_two, abs_le]; constructor <;> linarith [hs.1, hs.2])
  rwa [planeProj_atLevel] at this

/-- A height of a box crosses the triangles away from the vertex that it meets. -/
theorem IsRounding.crosses_of_mem_slice (hR : IsRounding T c ρ η) (hv : v ∈ vertices T)
    {e : Finset Space3} (he : e ⊆ vertices T) (hve : v ∉ e) (hs : s ∈ Icc (v 2 - η) (v 2 + η))
    {z : ℂ} (hz : z ∈ sliceSet (convexHull ℝ (e : Set Space3)) s) : Crosses (v 2) e := by
  have hne : ∀ x ∈ e, x 2 ≠ s := fun x hx =>
    (hR.height_iff hv (he hx) (fun h => hve (h ▸ hx)) hs).1
  rw [← hR.crosses_iff hv he hve hs]
  by_contra h
  rw [Crosses, not_and_or] at h
  push Not at h
  rw [sliceSet_eq_empty] at hz
  · exact hz
  · exact h.imp (fun h x hx => (h x hx).lt_of_ne' (hne x hx))
      fun h x hx => (h x hx).lt_of_ne (hne x hx)

/-- **The slices at a lowest or highest vertex** stay inside its window. -/
theorem mem_interior_window_of_extreme (hR : IsRounding T c ρ η) (hv : v ∈ vertices T) (ht : t ∈ T)
    (h3 : t.card = 3) (hinj : InjOn (fun x : Space3 => x 2) (t : Set Space3)) (hvt : v ∈ t)
    (hnc : ¬ Crosses (v 2) t) (hs : s ∈ Icc (v 2 - η) (v 2 + η)) {z : ℂ}
    (hz : z ∈ sliceSet (convexHull ℝ (t : Set Space3)) s) : z ∈ interior (window c ρ v) := by
  rw [mem_interior_window hR.ne_zero]
  have habs : |s - v 2| ≤ η := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have hnear : ∀ w ∈ t, w ≠ v → ∀ i, windowForm c i (labelPos {v, w} s - planeProj v) < ρ :=
    fun w hw hne => hR.near _ (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_powersetCard.2
      ⟨by simp [Finset.insert_subset_iff, hvt, hw], Finset.card_pair hne.symm⟩⟩) v (by simp) s habs
  have hseg : ∀ {p q : ℂ}, (∀ i, windowForm c i (p - planeProj v) < ρ) →
      (∀ i, windowForm c i (q - planeProj v) < ρ) → z ∈ segment ℝ p q →
      ∀ i, windowForm c i (z - planeProj v) < ρ := by
    rintro p q hp hq ⟨a, b, ha, hb, hab, rfl⟩ i
    have : a • p + b • q - planeProj v = a • (p - planeProj v) + b • (q - planeProj v) := by
      conv_lhs => rw [← one_smul ℝ (planeProj v), ← hab]
      module
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases ha.lt_or_eq with ha | rfl
    · have : a * ρ + b * ρ = ρ := by rw [← add_mul, hab, one_mul]
      linarith [mul_lt_mul_of_pos_left (hp i) ha, mul_le_mul_of_nonneg_left (hq i).le hb]
    · rw [zero_add] at hab
      simpa [hab] using hq i
  obtain ⟨b, m, a, rfl, h₁, h₂⟩ := exists_sorted h3 hinj
  have hsub := subset_vertices ht
  have hext : (v = b ∨ v = a) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
    rcases hvt with rfl | rfl | rfl
    · exact .inl rfl
    · exact absurd ⟨⟨b, by simp, h₁⟩, a, by simp, h₂⟩ hnc
    · exact .inr rfl
  have hside : ∀ x ∈ ({b, m, a} : Finset Space3), v 2 = s → x 2 = s → x = v := fun x hx hvs hxs =>
    hinj hx hvt (hxs.trans hvs.symm)
  rcases eq_or_ne (v 2) s with hvs | hvs
  · -- only the vertex is at this height
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 (mem_sliceSet.1 hz)
    have hsum : ∑ x ∈ ({b, m, a} : Finset Space3), w x * (x 2 - s) = 0 := by
      have h := congrArg (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ) hwx
      simp only [map_sum, map_smul, smul_eq_mul] at h
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1]
      have hproj : ∀ x : Space3, (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ) x = x 2 :=
        fun x => rfl
      simp only [hproj, atLevel_apply_two] at h
      linarith
    have hzero : ∀ x ∈ ({b, m, a} : Finset Space3), x ≠ v → w x = 0 := by
      intro x hx hxv
      have hterm : w x * (x 2 - s) = 0 := by
        rcases hext with rfl | rfl
        · refine (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (hw0 y hy) ?_).1 hsum x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> linarith
        · refine (Finset.sum_eq_zero_iff_of_nonpos fun y hy =>
            mul_nonpos_of_nonneg_of_nonpos (hw0 y hy) ?_).1 hsum x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> linarith
      exact (mul_eq_zero.1 hterm).resolve_right fun h =>
        hxv (hside x hx hvs (by linarith))
    rw [Finset.sum_eq_single_of_mem v hvt fun x hx hxv => by rw [hzero x hx hxv, zero_smul]] at hwx
    rw [Finset.sum_eq_single_of_mem v hvt fun x hx hxv => hzero x hx hxv] at hw1
    rw [hw1, one_smul] at hwx
    have hzv : z = planeProj v := by rw [hwx, planeProj_atLevel]
    intro i
    simp [hzv, hR.width_pos]
  · rcases hext with rfl | rfl
    · rcases lt_or_gt_of_ne hvs with h | h
      · have hm := (hR.height_iff hv (hsub (by simp : m ∈ ({v, m, a} : Finset Space3)))
          (fun he => by simp [he] at h₁) hs).2.2.2 h₁
        rw [sliceSet_lower h₁ h₂ ⟨h, hm.le⟩] at hz
        refine hseg ?_ ?_ hz
        · rw [← labelPos_pair (h₁.trans h₂)]
          exact hnear a (by simp) fun he => by rw [he] at h₂; linarith
        · rw [← labelPos_pair h₁]
          exact hnear m (by simp) fun he => by simp [he] at h₁
      · rw [sliceSet_eq_empty (.inl fun x hx => ?_)] at hz
        · exact absurd hz (notMem_empty z)
        · simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> linarith
    · rcases lt_or_gt_of_ne hvs with h | h
      · rw [sliceSet_eq_empty (.inr fun x hx => ?_)] at hz
        · exact absurd hz (notMem_empty z)
        · simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> linarith
      · have hm := (hR.height_iff hv (hsub (by simp : m ∈ ({b, m, v} : Finset Space3)))
          (fun he => by simp [he] at h₂) hs).2.1.2 h₂
        rw [sliceSet_upper h₁ h₂ ⟨hm.le, h⟩] at hz
        refine hseg ?_ ?_ hz
        · rw [← labelPos_pair (h₁.trans h₂), Finset.pair_comm]
          exact hnear b (by simp) fun he => by rw [he] at h₁; linarith
        · rw [← labelPos_pair h₂, Finset.pair_comm]
          exact hnear m (by simp) fun he => by simp [he] at h₂

/-- The lines of the slices below the middle vertex are parallel. -/
theorem linePos_sub_lower {b m a : Space3} (h₁ : b 2 < m 2) (s : ℝ) :
    linePos b a s - linePos b m s =
      ((s - b 2) / (m 2 - b 2)) • (linePos b a (m 2) - planeProj m) := by
  rw [linePos_sub_linePos b a m s,
    show linePos b a (m 2) - planeProj m = linePos b a (m 2) - linePos b m (m 2) by
      rw [linePos_right h₁.ne],
    linePos_sub_linePos b a m (m 2), smul_smul, div_mul_cancel₀ _ (sub_ne_zero.2 h₁.ne')]

/-- The lines of the slices above the middle vertex are parallel. -/
theorem linePos_sub_upper {b m a : Space3} (h₁ : m 2 < a 2) (h₂ : b 2 < a 2) (s : ℝ) :
    linePos b a s - linePos m a s =
      ((s - a 2) / (m 2 - a 2)) • (linePos b a (m 2) - planeProj m) := by
  rw [linePos_symm h₂.ne, linePos_symm h₁.ne, linePos_sub_linePos a b m s,
    show linePos a b (m 2) - planeProj m = linePos a b (m 2) - linePos a m (m 2) by
      rw [linePos_right h₁.ne'],
    linePos_sub_linePos a b m (m 2), smul_smul, div_mul_cancel₀ _ (sub_ne_zero.2 h₁.ne)]

/-- A segment between two points of a line. -/
theorem segment_add_smul (E d : ℂ) {r₀ r₁ : ℝ} (h : r₀ ≤ r₁) :
    segment ℝ (E + r₀ • d) (E + r₁ • d) = (fun r : ℝ => E + r • d) '' Icc r₀ r₁ := by
  have : (fun r : ℝ => E + r • d) = AffineMap.lineMap E (E + d) := by
    funext r
    simp [AffineMap.lineMap_apply, add_comm]
  rw [← segment_eq_Icc h, this, image_segment, ← this]

/-- **The slice through an exit**: an interval of the line through the exit, beginning inside the
window and ending at the long edge. -/
theorem exists_middle_param (hR : IsRounding T c ρ η) (hv : v ∈ vertices T) (ht : t ∈ T)
    (h3 : t.card = 3) (hinj : InjOn (fun x : Space3 => x 2) (t : Set Space3)) (hvt : v ∈ t)
    (hc : Crosses (v 2) t) (hs : s ∈ Icc (v 2 - η) (v 2 + η)) :
    0 < windowForm c (exitSide c t) (exitDir t) ∧
      exitPos c ρ t s ∈ frontier (window c ρ v) ∧
      windowForm c (exitSide c t) (exitPos c ρ t s - planeProj v) = ρ ∧
      (∀ i ≠ exitSide c t, windowForm c i (exitPos c ρ t s - planeProj v) < ρ) ∧
      ∃ r₀ r₁ : ℝ, r₀ < 0 ∧ 0 < r₁ ∧ labelPos t s = exitPos c ρ t s + r₁ • exitDir t ∧
        sliceSet (convexHull ℝ (t : Set Space3)) s =
          (fun r : ℝ => exitPos c ρ t s + r • exitDir t) '' Icc r₀ r₁ ∧
        (∀ r : ℝ, r₀ ≤ r → r < 0 → exitPos c ρ t s + r • exitDir t ∈ interior (window c ρ v)) ∧
        ∀ r : ℝ, 0 < r → exitPos c ρ t s + r • exitDir t ∉ window c ρ v := by
  obtain ⟨b, a, hte, h₁, h₂, hm, -, -, hlab, -⟩ := exists_middle h3 hinj hvt hc
  set i₀ := exitSide c t with hi₀
  set d := exitDir t with hd
  set E := exitPos c ρ t s with hE
  have hρ := hR.width_pos
  have habs : |s - v 2| ≤ η := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have hd0 : d = linePos b a (v 2) - planeProj v := by rw [hd, exitDir, hm, hlab]
  have hfd : 0 < windowForm c i₀ d := by
    have := hR.opposite t ht (v 2) (by rw [hm, sub_self, abs_zero]; exact hR.height_pos.le)
    rw [hm] at this
    rw [hd, exitDir, hm, hi₀]
    linarith
  have hfE : windowForm c i₀ (E - planeProj v) = ρ := by
    have := windowForm_exitPos (c := c) (t := t) hfd.ne' ρ s
    rwa [hm] at this
  have hlt : ∀ i ≠ i₀, windowForm c i (E - planeProj v) < ρ := fun i hi => by
    have := hR.exit_lt t ht s (by rwa [hm]) i hi
    rwa [hm] at this
  have hW : E ∈ window c ρ v := fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    exacts [hfE.le, (hlt i hi).le]
  set r₁ := (windowForm c i₀ (labelPos t s - planeProj v) - ρ) / windowForm c i₀ d with hr₁
  have hP : labelPos t s = E + r₁ • d := by
    have := exitPos_apply c ρ t s
    rw [hm, ← hi₀, ← hd, ← hE] at this
    rw [this, add_assoc, ← add_smul, hr₁, ← add_div, sub_add_sub_cancel, sub_self, zero_div,
      zero_smul, add_zero]
  have hr₁pos : 0 < r₁ := by
    have := hR.opposite t ht s (by rwa [hm])
    rw [hm, ← hi₀] at this
    exact div_pos (by linarith) hfd
  -- the other end of the slice is inside
  have hnear : ∀ w ∈ t, w ≠ v → ∀ i, windowForm c i (labelPos {v, w} s - planeProj v) < ρ :=
    fun w hw hne => hR.near _ (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_powersetCard.2
      ⟨by simp [Finset.insert_subset_iff, hvt, hw], Finset.card_pair hne.symm⟩⟩) v (by simp) s habs
  have hbv : b ≠ v := fun h => by simp [h] at h₁
  have hav : a ≠ v := fun h => by simp [h] at h₂
  obtain ⟨q, μ, hq, hμ, hslice⟩ : ∃ (q : ℂ) (μ : ℝ),
      (∀ i, windowForm c i (q - planeProj v) < ρ) ∧ labelPos t s - q = μ • d ∧
        sliceSet (convexHull ℝ (t : Set Space3)) s = segment ℝ q (labelPos t s) := by
    rcases le_or_gt s (v 2) with h | h
    · have hb := (hR.height_iff hv (subset_vertices ht (by simp [hte] : b ∈ t)) hbv hs).2.1.2
        h₁
      refine ⟨linePos b v s, (s - b 2) / (v 2 - b 2), ?_, ?_, ?_⟩
      · rw [← labelPos_pair h₁, Finset.pair_comm]
        exact hnear b (by simp [hte]) hbv
      · rw [hlab, hd0]
        exact linePos_sub_lower h₁ s
      · rw [hlab, hte, sliceSet_lower h₁ h₂ ⟨hb, h⟩, segment_symm]
    · have ha := (hR.height_iff hv (subset_vertices ht (by simp [hte] : a ∈ t)) hav hs).2.2.2
        h₂
      refine ⟨linePos v a s, (s - a 2) / (v 2 - a 2), ?_, ?_, ?_⟩
      · rw [← labelPos_pair h₂]
        exact hnear a (by simp [hte]) hav
      · rw [hlab, hd0]
        exact linePos_sub_upper h₂ (h₁.trans h₂) s
      · rw [hlab, hte, sliceSet_upper h₁ h₂ ⟨h.le, ha⟩, segment_symm]
  have hq' : q = E + (r₁ - μ) • d := by
    rw [sub_smul, ← hμ, hP]
    abel
  have hf : ∀ (i : Fin 3) (r : ℝ), windowForm c i (E + r • d - planeProj v) =
      windowForm c i (E - planeProj v) + r * windowForm c i d := fun i r => by
    rw [add_sub_right_comm, map_add, map_smul, smul_eq_mul]
  have hr₀ : r₁ - μ < 0 := by
    have h := hq i₀
    rw [hq', hf, hfE] at h
    nlinarith
  refine ⟨hfd, (mem_frontier_window hρ hR.ne_zero).2 ⟨hW, i₀, hfE⟩, hfE, hlt, r₁ - μ, r₁, hr₀,
    hr₁pos, hP, ?_, fun r hr hr' => ?_, fun r hr hW' => ?_⟩
  · rw [hslice, hq', hP, segment_add_smul E d (by linarith)]
  · rw [mem_interior_window hR.ne_zero]
    intro i
    have h := hq i
    rw [hq', hf] at h
    rw [hf]
    rcases le_or_gt (windowForm c i d) 0 with hid | hid
    · nlinarith [mul_nonneg (sub_nonneg.2 hr) (neg_nonneg.2 hid)]
    · nlinarith [hW i, mul_pos (neg_pos.2 hr') hid]
  · have := hW' i₀
    rw [hf, hfE] at this
    nlinarith

end LowDimensionalTopology.Tower
