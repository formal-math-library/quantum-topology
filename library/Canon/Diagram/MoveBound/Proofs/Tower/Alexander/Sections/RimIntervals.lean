/-
The intervals of the rim of a window.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.GapSlices

/-!
# Intervals of the rim of a window

The exits and the corners cut each side of the rim of a window into intervals, in an order that
does not change in the box.

## Main definitions

* `LowDimensionalTopology.Tower.sideLabels`, `LowDimensionalTopology.Tower.sideKey`: the cuts of a side and their order.
* `LowDimensionalTopology.Tower.IsNext`, `LowDimensionalTopology.Tower.rimEdges`: neighbours, the coloured intervals.
-/

open Set Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {T : Finset (Finset Space3)} {c : ℂ} {ρ η : ℝ} {v : Space3} {s : ℝ} {t : Finset Space3}

open Classical in
/-- The labels of the cuts of a side of the window: its corners and the exits on it. -/
def sideLabels (T : Finset (Finset Space3)) (c : ℂ) (v : Space3) (i : Fin 3) :
    Finset (Finset Space3 ⊕ Fin 3) :=
  insert (Sum.inr (i + 2)) (insert (Sum.inr i)
    ((T.filter fun t => v ∈ t ∧ Crosses (v 2) t ∧ exitSide c t = i).image Sum.inl))

/-- The coordinate of a cut along a side. -/
def sideKey (c : ℂ) (ρ : ℝ) (v : Space3) (i : Fin 3) (a : Finset Space3 ⊕ Fin 3) (s : ℝ) : ℝ :=
  windowForm c (i + 1) (gapPos c ρ v a s - planeProj v)

/-- Two cuts of a side are neighbours, in this order. -/
def IsNext (T : Finset (Finset Space3)) (c : ℂ) (ρ : ℝ) (v : Space3) (i : Fin 3)
    (a b : Finset Space3 ⊕ Fin 3) : Prop :=
  a ∈ sideLabels T c v i ∧ b ∈ sideLabels T c v i ∧
    sideKey c ρ v i a (v 2) < sideKey c ρ v i b (v 2) ∧
    ∀ x ∈ sideLabels T c v i, sideKey c ρ v i x (v 2) ≤ sideKey c ρ v i a (v 2) ∨
      sideKey c ρ v i b (v 2) ≤ sideKey c ρ v i x (v 2)

open Classical in
/-- The intervals of a side whose midpoint at a height is in a set. -/
def rimEdges (T : Finset (Finset Space3)) (c : ℂ) (ρ : ℝ) (v : Space3) (C : Set ℂ) (s : ℝ)
    (i : Fin 3) : Finset (Finset (Finset Space3 ⊕ Fin 3)) :=
  ((sideLabels T c v i).powersetCard 2).filter fun e => ∃ a b, e = {a, b} ∧
    IsNext T c ρ v i a b ∧ midpoint ℝ (gapPos c ρ v a s) (gapPos c ρ v b s) ∈ C

/-- The cuts of a side. -/
theorem mem_sideLabels {i : Fin 3} {a : Finset Space3 ⊕ Fin 3} :
    a ∈ sideLabels T c v i ↔ a = Sum.inr (i + 2) ∨ a = Sum.inr i ∨
      ∃ t ∈ T, v ∈ t ∧ Crosses (v 2) t ∧ exitSide c t = i ∧ a = Sum.inl t := by
  simp only [sideLabels, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
  refine or_congr_right (or_congr_right ?_)
  constructor
  · rintro ⟨t, ⟨ht, h1, h2, h3⟩, rfl⟩
    exact ⟨t, ht, h1, h2, h3, rfl⟩
  · rintro ⟨t, ht, h1, h2, h3, rfl⟩
    exact ⟨t, ⟨ht, h1, h2, h3⟩, rfl⟩

/-- An exit on a side. -/
theorem inl_mem_sideLabels {i : Fin 3} :
    Sum.inl t ∈ sideLabels T c v i ↔ t ∈ T ∧ v ∈ t ∧ Crosses (v 2) t ∧ exitSide c t = i := by
  simp [mem_sideLabels]

/-- The two corners are on a side. -/
theorem inr_mem_sideLabels {i k : Fin 3} :
    Sum.inr k ∈ sideLabels T c v i ↔ k = i + 2 ∨ k = i := by
  simp [mem_sideLabels]

/-- Two sides share only their corner. -/
theorem eq_inr_of_mem_two_sides {k : Fin 3} {a : Finset Space3 ⊕ Fin 3}
    (h : a ∈ sideLabels T c v k) (h' : a ∈ sideLabels T c v (k + 1)) : a = Sum.inr k := by
  rcases a with t | j
  · have h1 := (inl_mem_sideLabels.1 h).2.2.2
    rw [(inl_mem_sideLabels.1 h').2.2.2] at h1
    fin_cases k <;> simp at h1
  · rw [inr_mem_sideLabels] at h h'
    fin_cases k <;> fin_cases j <;> simp at h h' ⊢

/-- The value of a form at a corner label. -/
theorem windowForm_gapPos_inr (hc : c ≠ 0) (k i : Fin 3) (s : ℝ) :
    windowForm c i (gapPos c ρ v (Sum.inr k) s - planeProj v) =
      if i = k + 2 then -2 * ρ else ρ := by
  simp [gapPos, windowForm_corner hc]

section Sides

variable (hR : IsRounding T c ρ η) (hv : v ∈ vertices T) (h3 : ∀ t ∈ T, t.card = 3)
  (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))

include h3 in
/-- The label of an exit moves as the exit. -/
theorem gapPos_exit (ht : t ∈ T) : gapPos c ρ v (Sum.inl t) = exitPos c ρ t := by
  simp [gapPos, h3 t ht]

include hR hv h3 hheight

/-- A cut is on its side at all heights. -/
theorem windowForm_side {i : Fin 3} {a : Finset Space3 ⊕ Fin 3} (ha : a ∈ sideLabels T c v i)
    (s : ℝ) : windowForm c i (gapPos c ρ v a s - planeProj v) = ρ := by
  rcases mem_sideLabels.1 ha with rfl | rfl | ⟨t, ht, hvt, hct, rfl, rfl⟩
  · rw [windowForm_gapPos_inr hR.ne_zero, if_neg (by fin_cases i <;> decide)]
  · rw [windowForm_gapPos_inr hR.ne_zero, if_neg (by fin_cases i <;> decide)]
  · have hinj := hheight.mono (Finset.coe_subset.2 (subset_vertices ht))
    obtain ⟨hd, -⟩ := exists_middle_param hR hv ht (h3 t ht) hinj hvt hct hR.mem_heights
    obtain ⟨b, a, -, -, -, hm, -⟩ := exists_middle (h3 t ht) hinj hvt hct
    rw [gapPos_exit h3 ht]
    have := windowForm_exitPos (c := c) (t := t) hd.ne' ρ s
    rwa [hm] at this

/-- A cut is on the frontier, and only the corners are at the ends of the coordinate. -/
theorem side_bounds {i : Fin 3} {a : Finset Space3 ⊕ Fin 3} (ha : a ∈ sideLabels T c v i)
    (hs : s ∈ Icc (v 2 - η) (v 2 + η)) :
    gapPos c ρ v a s ∈ frontier (window c ρ v) ∧
      (a = Sum.inr (i + 2) ∧ sideKey c ρ v i a s = -2 * ρ ∨
        a = Sum.inr i ∧ sideKey c ρ v i a s = ρ ∨
        (∃ t, a = Sum.inl t) ∧ sideKey c ρ v i a s ∈ Ioo (-2 * ρ) ρ) := by
  have hρ := hR.width_pos
  have hfr : ∀ k : Fin 3, gapPos c ρ v (Sum.inr k) s ∈ frontier (window c ρ v) := fun k =>
    (mem_frontier_window hρ hR.ne_zero).2 ⟨fun j => by
      rw [windowForm_gapPos_inr hR.ne_zero]; split_ifs <;> linarith,
      k, by rw [windowForm_gapPos_inr hR.ne_zero, if_neg (by fin_cases k <;> decide)]⟩
  rcases mem_sideLabels.1 ha with rfl | rfl | ⟨t, ht, hvt, hct, rfl, rfl⟩
  · exact ⟨hfr _, .inl ⟨rfl, by
      rw [sideKey, windowForm_gapPos_inr hR.ne_zero, if_pos (by fin_cases i <;> decide)]⟩⟩
  · exact ⟨hfr _, .inr (.inl ⟨rfl, by
      rw [sideKey, windowForm_gapPos_inr hR.ne_zero, if_neg (by fin_cases i <;> decide)]⟩)⟩
  · obtain ⟨-, hf, hfE, hlt, -⟩ := exists_middle_param hR hv ht (h3 t ht)
      (hheight.mono (Finset.coe_subset.2 (subset_vertices ht))) hvt hct hs
    rw [sideKey, gapPos_exit h3 ht]
    refine ⟨hf, .inr (.inr ⟨⟨t, rfl⟩, ?_, hlt _ (by
      generalize exitSide c t = i; fin_cases i <;> decide)⟩)⟩
    have h2 := hlt (exitSide c t + 2) (by generalize exitSide c t = i; fin_cases i <;> decide)
    have hsum := sum_windowForm c (exitPos c ρ t s - planeProj v)
    generalize exitSide c t = i at *
    fin_cases i <;> simp at * <;> linarith

/-- **The order along a side does not change.** -/
theorem sideKey_lt {i : Fin 3} {a b : Finset Space3 ⊕ Fin 3} (ha : a ∈ sideLabels T c v i)
    (hb : b ∈ sideLabels T c v i) (h : sideKey c ρ v i a (v 2) < sideKey c ρ v i b (v 2))
    (hs : s ∈ Icc (v 2 - η) (v 2 + η)) : sideKey c ρ v i a s < sideKey c ρ v i b s := by
  have hρ := hR.width_pos
  obtain ⟨-, ha₀⟩ := side_bounds hR hv h3 hheight ha hR.mem_heights
  obtain ⟨-, hb₀⟩ := side_bounds hR hv h3 hheight hb hR.mem_heights
  obtain ⟨-, ha₁⟩ := side_bounds hR hv h3 hheight ha hs
  obtain ⟨-, hb₁⟩ := side_bounds hR hv h3 hheight hb hs
  rcases ha₁ with ⟨rfl, e₁⟩ | ⟨rfl, e₁⟩ | ⟨⟨t, rfl⟩, e₁⟩
  · rcases hb₁ with ⟨rfl, e₂⟩ | ⟨rfl, e₂⟩ | ⟨-, e₂⟩
    · exact absurd h (lt_irrefl _)
    · linarith
    · linarith [e₂.1]
  · rcases ha₀ with ⟨e, -⟩ | ⟨-, e₀⟩ | ⟨⟨t, e⟩, -⟩
    · fin_cases i <;> simp at e
    · rcases hb₀ with ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩
      · linarith
      · linarith
      · linarith [e'.2]
    · exact absurd e (by simp)
  · rcases hb₁ with ⟨rfl, e₂⟩ | ⟨rfl, e₂⟩ | ⟨⟨u, rfl⟩, e₂⟩
    · rcases hb₀ with ⟨-, e'⟩ | ⟨e, -⟩ | ⟨⟨u, e⟩, -⟩
      · rcases ha₀ with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e''⟩
        · exact absurd e (by simp)
        · exact absurd e (by simp)
        · linarith [e''.1]
      · fin_cases i <;> simp at e
      · exact absurd e (by simp)
    · linarith [e₁.2]
    · obtain ⟨ht, hvt, hct, rfl⟩ := inl_mem_sideLabels.1 ha
      obtain ⟨hu, hvu, hcu, hside⟩ := inl_mem_sideLabels.1 hb
      have hinj := fun {t} (ht : t ∈ T) =>
        hheight.mono (Finset.coe_subset.2 (subset_vertices ht))
      obtain ⟨-, -, -, -, -, hmt, -⟩ := exists_middle (h3 t ht) (hinj ht) hvt hct
      obtain ⟨-, -, -, -, -, hmu, -⟩ := exists_middle (h3 u hu) (hinj hu) hvu hcu
      have hne : t ≠ u := fun e => by subst e; exact lt_irrefl _ h
      have := hR.exit_order t ht u hu hne (hmt.trans hmu.symm) hside.symm s
        (by rw [hmt, abs_le]; constructor <;> linarith [hs.1, hs.2])
      rw [hmt] at this
      simp only [sideKey, gapPos_exit h3 ht, gapPos_exit h3 hu] at h ⊢
      simp only [map_sub] at this h ⊢
      nlinarith

/-- Cuts of a side with equal coordinate are equal. -/
theorem sideKey_inj {i : Fin 3} {a b : Finset Space3 ⊕ Fin 3} (ha : a ∈ sideLabels T c v i)
    (hb : b ∈ sideLabels T c v i) (hs : s ∈ Icc (v 2 - η) (v 2 + η))
    (h : sideKey c ρ v i a s = sideKey c ρ v i b s) : a = b := by
  rcases lt_trichotomy (sideKey c ρ v i a (v 2)) (sideKey c ρ v i b (v 2)) with h' | h' | h'
  · exact absurd h (sideKey_lt hR hv h3 hheight ha hb h' hs).ne
  · have hρ := hR.width_pos
    obtain ⟨-, ha₀⟩ := side_bounds hR hv h3 hheight ha hR.mem_heights
    obtain ⟨-, hb₀⟩ := side_bounds hR hv h3 hheight hb hR.mem_heights
    rcases ha₀ with ⟨rfl, e₁⟩ | ⟨rfl, e₁⟩ | ⟨⟨t, rfl⟩, e₁⟩ <;>
      rcases hb₀ with ⟨rfl, e₂⟩ | ⟨rfl, e₂⟩ | ⟨⟨u, rfl⟩, e₂⟩ <;>
      first
        | rfl
        | (exfalso; linarith)
        | (exfalso; linarith [e₁.1, e₁.2])
        | (exfalso; linarith [e₂.1, e₂.2])
        | skip
    obtain ⟨ht, hvt, hct, rfl⟩ := inl_mem_sideLabels.1 ha
    obtain ⟨hu, hvu, hcu, hside⟩ := inl_mem_sideLabels.1 hb
    have hinj := fun {t} (ht : t ∈ T) =>
      hheight.mono (Finset.coe_subset.2 (subset_vertices ht))
    obtain ⟨-, -, -, -, -, hmt, -⟩ := exists_middle (h3 t ht) (hinj ht) hvt hct
    obtain ⟨-, -, -, -, -, hmu, -⟩ := exists_middle (h3 u hu) (hinj hu) hvu hcu
    by_contra hne
    have := hR.exit_order t ht u hu (fun e => hne (e ▸ rfl)) (hmt.trans hmu.symm) hside.symm (v 2)
      (by rw [hmt, sub_self, abs_zero]; exact hR.height_pos.le)
    rw [hmt] at this
    simp only [sideKey, gapPos_exit h3 ht, gapPos_exit h3 hu] at h'
    simp only [map_sub] at this h'
    nlinarith
  · exact absurd h (sideKey_lt hR hv h3 hheight hb ha h' hs).ne'

/-- The order along a side may be read at any height of the box. -/
theorem sideKey_le {i : Fin 3} {a b : Finset Space3 ⊕ Fin 3} (ha : a ∈ sideLabels T c v i)
    (hb : b ∈ sideLabels T c v i) (h : sideKey c ρ v i a (v 2) ≤ sideKey c ρ v i b (v 2))
    (hs : s ∈ Icc (v 2 - η) (v 2 + η)) : sideKey c ρ v i a s ≤ sideKey c ρ v i b s := by
  rcases h.lt_or_eq with h | h
  · exact (sideKey_lt hR hv h3 hheight ha hb h hs).le
  · rw [sideKey_inj hR hv h3 hheight ha hb hR.mem_heights h]

/-- A neighbour below. -/
theorem exists_isNext_left {i : Fin 3} {b : Finset Space3 ⊕ Fin 3}
    (hb : b ∈ sideLabels T c v i) (hne : b ≠ Sum.inr (i + 2)) :
    ∃ a, IsNext T c ρ v i a b ∧ ∀ a', IsNext T c ρ v i a' b → a' = a := by
  classical
  set k := fun x => sideKey c ρ v i x (v 2)
  have hlow : Sum.inr (i + 2) ∈ (sideLabels T c v i).filter fun x => k x < k b := by
    refine Finset.mem_filter.2 ⟨inr_mem_sideLabels.2 (.inl rfl), ?_⟩
    have hρ := hR.width_pos
    have hcorner : k (Sum.inr (i + 2)) = -2 * ρ := by
      simp only [k, sideKey]
      rw [windowForm_gapPos_inr hR.ne_zero, if_pos (by fin_cases i <;> decide)]
    obtain ⟨-, h⟩ := side_bounds hR hv h3 hheight hb hR.mem_heights
    rw [hcorner]
    rcases h with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact absurd e hne
    · simp only [k, e]; linarith
    · exact e.1
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ k ⟨_, hlow⟩
  rw [Finset.mem_filter] at ha
  have hnext : IsNext T c ρ v i a b := by
    refine ⟨ha.1, hb, ha.2, fun x hx => ?_⟩
    rcases lt_or_ge (k x) (k b) with h | h
    exacts [.inl (hmax x (Finset.mem_filter.2 ⟨hx, h⟩)), .inr h]
  refine ⟨a, hnext, fun a' ha' => ?_⟩
  obtain ⟨ha'1, -, ha'3, ha'4⟩ := ha'
  refine sideKey_inj hR hv h3 hheight ha'1 ha.1 hR.mem_heights (le_antisymm ?_ ?_)
  · exact (hnext.2.2.2 a' ha'1).resolve_right (not_le.2 ha'3)
  · exact (ha'4 a ha.1).resolve_right (not_le.2 ha.2)

/-- A neighbour above. -/
theorem exists_isNext_right {i : Fin 3} {a : Finset Space3 ⊕ Fin 3}
    (ha : a ∈ sideLabels T c v i) (hne : a ≠ Sum.inr i) :
    ∃ b, IsNext T c ρ v i a b ∧ ∀ b', IsNext T c ρ v i a b' → b' = b := by
  classical
  set k := fun x => sideKey c ρ v i x (v 2)
  have hhigh : Sum.inr i ∈ (sideLabels T c v i).filter fun x => k a < k x := by
    refine Finset.mem_filter.2 ⟨inr_mem_sideLabels.2 (.inr rfl), ?_⟩
    have hρ := hR.width_pos
    have hcorner : k (Sum.inr i) = ρ := by
      simp only [k, sideKey]
      rw [windowForm_gapPos_inr hR.ne_zero, if_neg (by fin_cases i <;> decide)]
    obtain ⟨-, h⟩ := side_bounds hR hv h3 hheight ha hR.mem_heights
    rw [hcorner]
    rcases h with ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩
    · simp only [k, e]; linarith
    · exact absurd e hne
    · exact e.2
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image _ k ⟨_, hhigh⟩
  rw [Finset.mem_filter] at hb
  have hnext : IsNext T c ρ v i a b := by
    refine ⟨ha, hb.1, hb.2, fun x hx => ?_⟩
    rcases lt_or_ge (k a) (k x) with h | h
    exacts [.inr (hmin x (Finset.mem_filter.2 ⟨hx, h⟩)), .inl h]
  refine ⟨b, hnext, fun b' hb' => ?_⟩
  obtain ⟨-, hb'2, hb'3, hb'4⟩ := hb'
  refine sideKey_inj hR hv h3 hheight hb'2 hb.1 hR.mem_heights (le_antisymm ?_ ?_)
  · exact (hb'4 b hb.1).resolve_left (not_le.2 hb.2)
  · exact (hnext.2.2.2 b' hb'2).resolve_left (not_le.2 hb'3)

/-- **An interval of a side** by the coordinate. -/
theorem mem_segment_side {i : Fin 3} {a b : Finset Space3 ⊕ Fin 3}
    (ha : a ∈ sideLabels T c v i) (hb : b ∈ sideLabels T c v i)
    (h : sideKey c ρ v i a (v 2) < sideKey c ρ v i b (v 2))
    (hs : s ∈ Icc (v 2 - η) (v 2 + η)) {z : ℂ} :
    z ∈ segment ℝ (gapPos c ρ v a s) (gapPos c ρ v b s) ↔
      windowForm c i (z - planeProj v) = ρ ∧
        sideKey c ρ v i a s ≤ windowForm c (i + 1) (z - planeProj v) ∧
        windowForm c (i + 1) (z - planeProj v) ≤ sideKey c ρ v i b s := by
  have hlt := sideKey_lt hR hv h3 hheight ha hb h hs
  have hfa := windowForm_side hR hv h3 hheight ha s
  have hfb := windowForm_side hR hv h3 hheight hb s
  simp only [sideKey, map_sub] at hlt hfa hfb ⊢
  constructor
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    obtain rfl : p = 1 - q := by linarith
    simp only [map_add, map_smul, smul_eq_mul]
    exact ⟨by linear_combination (1 - q) * hfa + q * hfb, by nlinarith, by nlinarith⟩
  · rintro ⟨h0, h1, h2⟩
    set r := (windowForm c (i + 1) z - windowForm c (i + 1) (gapPos c ρ v a s)) /
      (windowForm c (i + 1) (gapPos c ρ v b s) - windowForm c (i + 1) (gapPos c ρ v a s)) with hr
    refine ⟨1 - r, r, ?_, div_nonneg (by linarith) (by linarith), by ring, ?_⟩
    · rw [sub_nonneg, hr, div_le_one (by linarith)]
      linarith
    · refine (eq_of_windowForm_eq hR.ne_zero (i := i) (j := i + 1) (by fin_cases i <;> decide)
        ?_ ?_).symm
      · simp only [map_add, map_smul, smul_eq_mul]
        linear_combination h0 - (1 - r) * hfa - r * hfb
      · have : r * (windowForm c (i + 1) (gapPos c ρ v b s) -
            windowForm c (i + 1) (gapPos c ρ v a s)) =
              windowForm c (i + 1) z - windowForm c (i + 1) (gapPos c ρ v a s) :=
          div_mul_cancel₀ _ (by linarith)
        simp only [map_add, map_smul, smul_eq_mul]
        linear_combination -this

/-- An interval lies on the frontier. -/
theorem segment_subset_frontier {i : Fin 3} {a b : Finset Space3 ⊕ Fin 3}
    (h : IsNext T c ρ v i a b) (hs : s ∈ Icc (v 2 - η) (v 2 + η)) :
    segment ℝ (gapPos c ρ v a s) (gapPos c ρ v b s) ⊆ frontier (window c ρ v) := fun _ hz =>
  (mem_frontier_window hR.width_pos hR.ne_zero).2
    ⟨convex_window.segment_subset
        ((isCompact_window hR.ne_zero).isClosed.frontier_subset
          (side_bounds hR hv h3 hheight h.1 hs).1)
        ((isCompact_window hR.ne_zero).isClosed.frontier_subset
          (side_bounds hR hv h3 hheight h.2.1 hs).1) hz,
      i, ((mem_segment_side hR hv h3 hheight h.1 h.2.1 h.2.2.1 hs).1 hz).1⟩

/-- The only cuts in an interval are its ends. -/
theorem eq_or_eq_of_mem_segment {i : Fin 3} {a b x : Finset Space3 ⊕ Fin 3}
    (h : IsNext T c ρ v i a b) (hx : x ∈ sideLabels T c v i) (hs : s ∈ Icc (v 2 - η) (v 2 + η))
    (hmem : gapPos c ρ v x s ∈ segment ℝ (gapPos c ρ v a s) (gapPos c ρ v b s)) :
    x = a ∨ x = b := by
  obtain ⟨ha, hb, hab, hnext⟩ := h
  obtain ⟨-, h1, h2⟩ := (mem_segment_side hR hv h3 hheight ha hb hab hs).1 hmem
  rcases hnext x hx with h | h
  · exact .inl (sideKey_inj hR hv h3 hheight hx ha hs
      (le_antisymm (sideKey_le hR hv h3 hheight hx ha h hs) h1))
  · exact .inr (sideKey_inj hR hv h3 hheight hx hb hs
      (le_antisymm h2 (sideKey_le hR hv h3 hheight hb hx h hs)))

/-- **The intervals cover the frontier.** -/
theorem exists_isNext_of_mem_frontier (hs : s ∈ Icc (v 2 - η) (v 2 + η)) {z : ℂ}
    (hz : z ∈ frontier (window c ρ v)) :
    ∃ i a b, IsNext T c ρ v i a b ∧ z ∈ segment ℝ (gapPos c ρ v a s) (gapPos c ρ v b s) := by
  classical
  obtain ⟨hW, i, hi⟩ := (mem_frontier_window hR.width_pos hR.ne_zero).1 hz
  obtain ⟨hlo, hhi⟩ := windowForm_succ_mem_Icc hW hi
  set g := windowForm c (i + 1) (z - planeProj v) with hg
  have hkey0 : sideKey c ρ v i (Sum.inr (i + 2)) s = -2 * ρ := by
    rw [sideKey, windowForm_gapPos_inr hR.ne_zero, if_pos (by fin_cases i <;> decide)]
  have hkey1 : sideKey c ρ v i (Sum.inr i) s = ρ := by
    rw [sideKey, windowForm_gapPos_inr hR.ne_zero, if_neg (by fin_cases i <;> decide)]
  obtain ⟨b, hb, hmin⟩ := ((sideLabels T c v i).filter fun x => g ≤ sideKey c ρ v i x s
    ).exists_min_image (fun x => sideKey c ρ v i x s)
    ⟨Sum.inr i, Finset.mem_filter.2 ⟨inr_mem_sideLabels.2 (.inr rfl), hhi.trans_eq hkey1.symm⟩⟩
  rw [Finset.mem_filter] at hb
  by_cases hbot : b = Sum.inr (i + 2)
  · have hne : (Sum.inr (i + 2) : Finset Space3 ⊕ Fin 3) ≠ Sum.inr i := by
      simp only [ne_eq, Sum.inr.injEq]
      fin_cases i <;> decide
    obtain ⟨b', hb', -⟩ := exists_isNext_right hR hv h3 hheight (hbot ▸ hb.1) hne
    refine ⟨i, _, b', hb', (mem_segment_side hR hv h3 hheight hb'.1 hb'.2.1 hb'.2.2.1 hs).2
      ⟨hi, hkey0.trans_le hlo, ?_⟩⟩
    have := sideKey_lt hR hv h3 hheight hb'.1 hb'.2.1 hb'.2.2.1 hs
    exact (hb.2.trans_eq (by rw [hbot])).trans this.le
  · obtain ⟨a, ha, -⟩ := exists_isNext_left hR hv h3 hheight hb.1 hbot
    refine ⟨i, a, b, ha, (mem_segment_side hR hv h3 hheight ha.1 ha.2.1 ha.2.2.1 hs).2
      ⟨hi, not_lt.1 fun h => ?_, hb.2⟩⟩
    exact (hmin a (Finset.mem_filter.2 ⟨ha.1, h.le⟩)).not_gt
      (sideKey_lt hR hv h3 hheight ha.1 ha.2.1 ha.2.2.1 hs)

/-- **Two intervals meet only at a common end.** -/
theorem exists_common_cut {i j : Fin 3} {a b a' b' : Finset Space3 ⊕ Fin 3}
    (h : IsNext T c ρ v i a b) (h' : IsNext T c ρ v j a' b')
    (hne : ({a, b} : Finset (Finset Space3 ⊕ Fin 3)) ≠ {a', b'})
    (hs : s ∈ Icc (v 2 - η) (v 2 + η)) {z : ℂ}
    (hz : z ∈ segment ℝ (gapPos c ρ v a s) (gapPos c ρ v b s))
    (hz' : z ∈ segment ℝ (gapPos c ρ v a' s) (gapPos c ρ v b' s)) :
    ∃ x, x ∈ ({a, b} : Finset (Finset Space3 ⊕ Fin 3)) ∩ {a', b'} ∧ gapPos c ρ v x s = z := by
  obtain ⟨hi, hza, hzb⟩ := (mem_segment_side hR hv h3 hheight h.1 h.2.1 h.2.2.1 hs).1 hz
  obtain ⟨hj, hza', hzb'⟩ := (mem_segment_side hR hv h3 hheight h'.1 h'.2.1 h'.2.2.1 hs).1 hz'
  rcases eq_or_ne i j with rfl | hij
  · rcases h.2.2.2 a' h'.1 with hle | hle
    · rcases h'.2.2.2 a h.1 with hle' | hle'
      · have := sideKey_inj hR hv h3 hheight h.1 h'.1 hR.mem_heights (le_antisymm hle' hle)
        subst this
        by_cases hne' : a = Sum.inr i
        · obtain ⟨-, hh⟩ := side_bounds hR hv h3 hheight h.2.1 hR.mem_heights
          have hlt := h.2.2.1
          rw [hne', sideKey, windowForm_gapPos_inr hR.ne_zero,
            if_neg (by fin_cases i <;> decide)] at hlt
          exfalso
          rcases hh with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
          exacts [by linarith [hR.width_pos], by linarith, by linarith [e.2]]
        obtain ⟨b₀, -, huniq⟩ := exists_isNext_right hR hv h3 hheight h.1 hne'
        rw [huniq b h, huniq b' h'] at hne
        exact absurd rfl hne
      · have hle'' := sideKey_le hR hv h3 hheight h'.2.1 h.1 hle' hs
        have : b' = a := sideKey_inj hR hv h3 hheight h'.2.1 h.1 hs
          (le_antisymm hle'' (hza.trans hzb'))
        subst this
        refine ⟨b', by simp, eq_of_windowForm_eq hR.ne_zero (i := i) (j := i + 1)
          (by fin_cases i <;> decide) ?_ ?_⟩
        · have := windowForm_side hR hv h3 hheight h.1 s
          simp only [map_sub] at this hi
          linarith
        · simp only [sideKey, map_sub] at hza hzb'
          linarith
    · have hle'' := sideKey_le hR hv h3 hheight h.2.1 h'.1 hle hs
      have : b = a' := sideKey_inj hR hv h3 hheight h.2.1 h'.1 hs
        (le_antisymm hle'' (hza'.trans hzb))
      subst this
      refine ⟨b, by simp, eq_of_windowForm_eq hR.ne_zero (i := i) (j := i + 1)
        (by fin_cases i <;> decide) ?_ ?_⟩
      · have := windowForm_side hR hv h3 hheight h.2.1 s
        simp only [map_sub] at this hi
        linarith
      · simp only [sideKey, map_sub] at hzb hza'
        linarith
  · obtain ⟨k, hki, hkj⟩ : ∃ k, (k = i + 2 ∨ k = i) ∧ (k = j + 2 ∨ k = j) := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hpos : gapPos c ρ v (Sum.inr k) s = z := by
      refine eq_of_windowForm_eq hR.ne_zero hij ?_ ?_
      · have := windowForm_side hR hv h3 hheight (inr_mem_sideLabels.2 hki) s
        simp only [map_sub] at this hi
        linarith
      · have := windowForm_side hR hv h3 hheight (inr_mem_sideLabels.2 hkj) s
        simp only [map_sub] at this hj
        linarith
    refine ⟨Sum.inr k, Finset.mem_inter.2 ⟨?_, ?_⟩, hpos⟩
    · simpa using eq_or_eq_of_mem_segment hR hv h3 hheight h (inr_mem_sideLabels.2 hki) hs
        (hpos ▸ hz)
    · simpa using eq_or_eq_of_mem_segment hR hv h3 hheight h' (inr_mem_sideLabels.2 hkj) hs
        (hpos ▸ hz')

omit hR hv h3 hheight in
/-- The coloured intervals. -/
theorem mem_rimEdges {C : Set ℂ} {i : Fin 3} {e : Finset (Finset Space3 ⊕ Fin 3)} :
    e ∈ rimEdges T c ρ v C s i ↔ ∃ a b, e = {a, b} ∧ IsNext T c ρ v i a b ∧
      midpoint ℝ (gapPos c ρ v a s) (gapPos c ρ v b s) ∈ C := by
  simp only [rimEdges, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨a, b, rfl, ⟨ha, hb, hlt, -⟩, -⟩ := h
  exact ⟨by simp [Finset.insert_subset_iff, ha, hb],
    Finset.card_pair fun e => hlt.ne (by rw [e])⟩

/-- A side has no more intervals than cuts. -/
theorem card_rimEdges_le (C : Set ℂ) (i : Fin 3) :
    (rimEdges T c ρ v C s i).card ≤ (sideLabels T c v i).card := by
  refine Finset.card_le_card_of_forall_subsingleton
    (fun e a => ∃ b, IsNext T c ρ v i a b ∧ e = {a, b}) (fun e he => ?_) fun a ha => ?_
  · obtain ⟨a, b, rfl, hab, -⟩ := mem_rimEdges.1 he
    exact ⟨a, hab.1, b, hab, rfl⟩
  · rintro e ⟨-, b, hb, rfl⟩ e' ⟨-, b', hb', rfl⟩
    by_cases hne : a = Sum.inr i
    · exfalso
      obtain ⟨-, hh⟩ := side_bounds hR hv h3 hheight hb.2.1 hR.mem_heights
      have hlt := hb.2.2.1
      rw [hne, sideKey, windowForm_gapPos_inr hR.ne_zero,
        if_neg (by fin_cases i <;> decide)] at hlt
      rcases hh with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
      exacts [by linarith [hR.width_pos], by linarith, by linarith [e.2]]
    · obtain ⟨b₀, -, huniq⟩ := exists_isNext_right hR hv h3 hheight ha hne
      rw [huniq b hb, huniq b' hb']

end Sides

end LowDimensionalTopology.Tower
