/-
The colours of the intervals of the rim of a window.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.GapEdges
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.RimIntervals

/-!
# Colours round a window

At the top of a box a set that changes only across the slice is constant on each interval of the rim
of a window off the slice, and changes at each exit.

## Main results

* `LowDimensionalTopology.Tower.mem_iff_midpoint_of_mem_segment`: an interval has the colour of its midpoint.
* `LowDimensionalTopology.Tower.midpoint_mem_iff_notMem_of_exit`: the colour changes at an exit.

This file contains auxiliary lemmas only.
-/

open Set Filter Topology Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {T : Finset (Finset Space3)} {c : ℂ} {ρ η : ℝ} {v : Space3} {s : ℝ} {t : Finset Space3}

/-- Along a connected set a locally constant property is constant. -/
theorem mem_iff_of_preconnected {A C : Set ℂ} (hA : IsPreconnected A)
    (h : ∀ z ∈ A, ∀ᶠ y in 𝓝 z, (y ∈ C ↔ z ∈ C)) {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) :
    x ∈ C ↔ y ∈ C := by
  have hsub : A ⊆ interior C ∪ interior Cᶜ := fun z hz => by
    by_cases hzC : z ∈ C
    · exact .inl (mem_interior_iff_mem_nhds.2 ((h z hz).mono fun w hw => hw.2 hzC))
    · exact .inr (mem_interior_iff_mem_nhds.2 ((h z hz).mono fun w hw hw' => hzC (hw.1 hw')))
  have key : ∀ {x y}, x ∈ A → y ∈ A → x ∈ C → y ∈ C := fun {x y} hx hy hxC => by
    have hd : Disjoint (interior C) (interior Cᶜ) :=
      disjoint_compl_right.mono interior_subset interior_subset
    have hmem : x ∈ interior C :=
      (hsub hx).resolve_right fun h' => interior_subset h' hxC
    exact interior_subset (hA.subset_left_of_subset_union isOpen_interior isOpen_interior hd hsub
      ⟨x, hx, hmem⟩ hy)
  exact ⟨key hx hy, key hy hx⟩

/-- A pair determines the midpoint of its images. -/
theorem midpoint_eq_of_pair_eq {α : Type*} [DecidableEq α] (f : α → ℂ) {a b a' b' : α}
    (h : ({a, b} : Finset α) = {a', b'}) :
    midpoint ℝ (f a) (f b) = midpoint ℝ (f a') (f b') := by
  have h' : ({a, b} : Set α) = {a', b'} := by
    simpa using congrArg (fun e : Finset α => (e : Set α)) h
  rcases pair_eq_pair_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, midpoint_comm _ _]

/-- The slices of a union are the union of the slices. -/
theorem mem_sliceSet_biUnion {S : Set Space3}
    (hU : S = ⋃ t ∈ T, convexHull ℝ (t : Set Space3)) {z : ℂ} :
    z ∈ sliceSet S s ↔ ∃ t ∈ T, z ∈ sliceSet (convexHull ℝ (t : Set Space3)) s := by
  simp [hU, mem_sliceSet]

/-- The slice of a triangle is closed. -/
theorem isClosed_sliceSet_triangle (t : Finset Space3) (s : ℝ) :
    IsClosed (sliceSet (convexHull ℝ (t : Set Space3)) s) :=
  (t.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage
    (continuous_atLevel.comp (Continuous.prodMk continuous_const continuous_id))

/-- An exit is a cut. -/
theorem exit_mem_sideLabels (ht : t ∈ T) (hvt : v ∈ t) (hc : Crosses (v 2) t) :
    Sum.inl t ∈ sideLabels T c v (exitSide c t) :=
  inl_mem_sideLabels.2 ⟨ht, hvt, hc, rfl⟩

section Gap

variable (hR : IsRounding T c ρ η) (hv : v ∈ vertices T) (h3 : ∀ t ∈ T, t.card = 3)
  (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))

include hR hv h3 hheight

/-- Cuts at one place are equal. -/
theorem eq_of_gapPos_eq_side {i j : Fin 3} {a b : Finset Space3 ⊕ Fin 3}
    (ha : a ∈ sideLabels T c v i) (hb : b ∈ sideLabels T c v j)
    (hs : s ∈ Icc (v 2 - η) (v 2 + η)) (h : gapPos c ρ v a s = gapPos c ρ v b s) : a = b := by
  rcases eq_or_ne i j with rfl | hij
  · exact sideKey_inj hR hv h3 hheight ha hb hs (by rw [sideKey, sideKey, h])
  obtain ⟨k, hki, hkj⟩ : ∃ k, (k = i + 2 ∨ k = i) ∧ (k = j + 2 ∨ k = j) := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hi := windowForm_side hR hv h3 hheight ha s
  have hj := windowForm_side hR hv h3 hheight hb s
  rw [← h] at hj
  have hpos : gapPos c ρ v (Sum.inr k) s = gapPos c ρ v a s := by
    refine eq_of_windowForm_eq hR.ne_zero hij ?_ ?_
    · have := windowForm_side hR hv h3 hheight (inr_mem_sideLabels.2 hki) s
      simp only [map_sub] at this hi
      linarith
    · have := windowForm_side hR hv h3 hheight (inr_mem_sideLabels.2 hkj) s
      simp only [map_sub] at this hj
      linarith
  have h₁ := sideKey_inj hR hv h3 hheight (inr_mem_sideLabels.2 hki) ha hs
    (by rw [sideKey, sideKey, hpos])
  have h₂ := sideKey_inj hR hv h3 hheight (inr_mem_sideLabels.2 hkj) hb hs
    (by rw [sideKey, sideKey, hpos, h])
  exact h₁.symm.trans h₂

/-- An exit in an interval is one of its ends. -/
theorem inl_mem_of_exit_mem_segment {i : Fin 3} {a b : Finset Space3 ⊕ Fin 3}
    (h : IsNext T c ρ v i a b) (ht : t ∈ T) (hvt : v ∈ t) (hc : Crosses (v 2) t)
    (hs : s ∈ Icc (v 2 - η) (v 2 + η))
    (hz : exitPos c ρ t s ∈ segment ℝ (gapPos c ρ v a s) (gapPos c ρ v b s)) :
    Sum.inl t ∈ ({a, b} : Finset (Finset Space3 ⊕ Fin 3)) := by
  obtain ⟨-, -, -, hlt, -⟩ := exists_middle_param hR hv ht (h3 t ht)
    (hheight.mono (Finset.coe_subset.2 (subset_vertices ht))) hvt hc hs
  have hi := ((mem_segment_side hR hv h3 hheight h.1 h.2.1 h.2.2.1 hs).1 hz).1
  have hside : exitSide c t = i := by
    by_contra hne
    exact (hlt i fun e => hne e.symm).ne hi
  simpa using eq_or_eq_of_mem_segment hR hv h3 hheight h
    (inl_mem_sideLabels.2 ⟨ht, hvt, hc, hside⟩) hs (by rwa [gapPos_exit h3 ht])

/-- The coordinate of a cut is between those of the corners. -/
theorem sideKey_mem_Icc {i : Fin 3} {a : Finset Space3 ⊕ Fin 3} (ha : a ∈ sideLabels T c v i) :
    sideKey c ρ v i a (v 2) ∈ Icc (-2 * ρ) ρ := by
  obtain ⟨-, h⟩ := side_bounds hR hv h3 hheight ha hR.mem_heights
  have := hR.width_pos
  rcases h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  exacts [⟨e.ge, by linarith⟩, ⟨by linarith, e.le⟩, Ioo_subset_Icc_self e]

/-- No interval leaves a side. -/
theorem not_isNext_corner {i : Fin 3} {a : Finset Space3 ⊕ Fin 3} :
    ¬ IsNext T c ρ v i (Sum.inr i) a ∧ ¬ IsNext T c ρ v i a (Sum.inr (i + 2)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hb := (sideKey_mem_Icc hR hv h3 hheight h.2.1).2
    have hlt := h.2.2.1
    rw [sideKey, windowForm_gapPos_inr hR.ne_zero, if_neg (by fin_cases i <;> decide)] at hlt
    linarith
  · have ha := (sideKey_mem_Icc hR hv h3 hheight h.1).1
    have hlt := h.2.2.1
    rw [sideKey, sideKey, windowForm_gapPos_inr hR.ne_zero _ (i + 1),
      if_pos (by fin_cases i <;> decide)] at hlt
    rw [sideKey] at ha
    linarith

/-- An inner point of an interval is strictly between in the coordinate. -/
theorem ne_of_mem_openSegment_side {i : Fin 3} {a b : Finset Space3 ⊕ Fin 3}
    (h : IsNext T c ρ v i a b) (hs : s ∈ Icc (v 2 - η) (v 2 + η)) {z : ℂ}
    (hz : z ∈ openSegment ℝ (gapPos c ρ v a s) (gapPos c ρ v b s)) :
    z ≠ gapPos c ρ v a s ∧ z ≠ gapPos c ρ v b s := by
  have hne : gapPos c ρ v a s ≠ gapPos c ρ v b s := fun e => by
    have := sideKey_lt hR hv h3 hheight h.1 h.2.1 h.2.2.1 hs
    rw [sideKey, sideKey, e] at this
    exact lt_irrefl _ this
  exact ⟨fun e => hne ((left_mem_openSegment_iff (𝕜 := ℝ)).1 (e ▸ hz)),
    fun e => hne ((right_mem_openSegment_iff (𝕜 := ℝ)).1 (e ▸ hz))⟩

omit hR hv h3 hheight in
/-- The number of cuts. -/
theorem sum_card_sideLabels : ∑ i, (sideLabels T c v i).card ≤ T.card + 6 := by
  classical
  set M := T.filter fun t => v ∈ t ∧ Crosses (v 2) t with hM
  have hi : ∀ i, (sideLabels T c v i).card ≤ 2 + (M.filter (exitSide c · = i)).card := by
    intro i
    rw [hM, Finset.filter_filter, sideLabels]
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_insert_le (Sum.inr i : Finset Space3 ⊕ Fin 3)
      ((T.filter fun t => v ∈ t ∧ Crosses (v 2) t ∧ exitSide c t = i).image Sum.inl)
    have h2 := Finset.card_image_le (f := (Sum.inl : Finset Space3 → Finset Space3 ⊕ Fin 3))
      (s := T.filter fun t => v ∈ t ∧ Crosses (v 2) t ∧ exitSide c t = i)
    simp only [and_assoc] at *
    omega
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_add_distrib,
    ← Finset.card_eq_sum_card_fiberwise (f := exitSide c) (t := Finset.univ) (by simp)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have : M.card ≤ T.card := Finset.card_filter_le _ _
  omega

omit hv h3 hheight in
/-- A vector along a side is a multiple of the side. -/
theorem exists_smul_side {i : Fin 3} {x : ℂ} (hx : windowForm c i x = 0) :
    ∃ r : ℝ, x = r • (windowCorner c ρ v i - windowCorner c ρ v (i + 2)) := by
  refine ⟨windowForm c (i + 1) x / (3 * ρ),
    eq_of_windowForm_eq hR.ne_zero (i := i) (j := i + 1) (by fin_cases i <;> decide) ?_ ?_⟩ <;>
    rw [map_smul, ← sub_sub_sub_cancel_right (windowCorner c ρ v i) _ (planeProj v), map_sub,
      windowForm_corner hR.ne_zero, windowForm_corner hR.ne_zero, smul_eq_mul]
  · rw [if_neg (by fin_cases i <;> decide), if_neg (by fin_cases i <;> decide), hx]
    ring
  · rw [if_neg (by fin_cases i <;> decide), if_pos (by fin_cases i <;> decide)]
    field_simp [hR.width_pos.ne']
    ring

section Colour

variable {S : Set Space3} (hU : S = ⋃ t ∈ T, convexHull ℝ (t : Set Space3)) {C : Set ℂ}
  (hC : ∀ z ∉ sliceSet S (v 2 + η), ∀ᶠ y in 𝓝 z, (y ∈ C ↔ z ∈ C))

include hU

/-- A point of the slice on the rim of the window is an exit. -/
theorem exists_exit_of_mem_sliceSet {z : ℂ} (hs : s ∈ Icc (v 2 - η) (v 2 + η))
    (hz : z ∈ sliceSet S s) (hf : z ∈ frontier (window c ρ v)) :
    ∃ t ∈ T, v ∈ t ∧ Crosses (v 2) t ∧ z = exitPos c ρ t s ∧ z = gapPos c ρ v (Sum.inl t) s := by
  obtain ⟨t, ht, hzt⟩ := (mem_sliceSet_biUnion hU).1 hz
  obtain ⟨hvt, hct, he⟩ := eq_exitPos_of_mem_frontier hR hv h3 hheight ht hs hzt hf
  exact ⟨t, ht, hvt, hct, he, by rw [he, gapPos_exit h3 ht]⟩

include hC

/-- At the top a point of an interval off the slice has the colour of the midpoint. -/
theorem mem_iff_midpoint_of_mem_segment {i : Fin 3} {a b : Finset Space3 ⊕ Fin 3} {z : ℂ}
    (hn : IsNext T c ρ v i a b)
    (hz : z ∈ segment ℝ (gapPos c ρ v a (v 2 + η)) (gapPos c ρ v b (v 2 + η)))
    (hzs : z ∉ sliceSet S (v 2 + η)) :
    z ∈ C ↔ midpoint ℝ (gapPos c ρ v a (v 2 + η)) (gapPos c ρ v b (v 2 + η)) ∈ C := by
  set σ := v 2 + η with hσdef
  have hσ : σ ∈ Icc (v 2 - η) (v 2 + η) := ⟨by linarith [hR.height_pos], le_rfl⟩
  set P := fun (a : Finset Space3 ⊕ Fin 3) (s : ℝ) => gapPos c ρ v a s with hP
  set M := fun a b => midpoint ℝ (P a σ) (P b σ) with hM
  have hexit {z : ℂ} {s : ℝ} :=
    exists_exit_of_mem_sliceSet hR hv h3 hheight hU (z := z) (s := s)
  refine mem_iff_of_preconnected (convex_segment z (M a b)).isPreconnected (fun w hw => hC w ?_)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  intro hws
  have hM' : M a b ∈ segment ℝ (P a σ) (P b σ) := midpoint_mem_segment _ _
  have hwseg := (convex_segment _ _).segment_subset hz hM' hw
  obtain ⟨t, ht, hvt, hct, he, he'⟩ :=
    hexit hσ hws (segment_subset_frontier hR hv h3 hheight hn hσ hwseg)
  have hab := inl_mem_of_exit_mem_segment hR hv h3 hheight hn ht hvt hct hσ (he ▸ hwseg)
  obtain ⟨p, q, hp, hq, hpq, hw⟩ := hw
  obtain ⟨-, hlo, hhi⟩ := (mem_segment_side hR hv h3 hheight hn.1 hn.2.1 hn.2.2.1 hσ).1 hz
  have hlt := sideKey_lt hR hv h3 hheight hn.1 hn.2.1 hn.2.2.1 hσ
  have hgw : windowForm c (i + 1) (w - planeProj v) =
      p * windowForm c (i + 1) (z - planeProj v) +
        q * ((sideKey c ρ v i a σ + sideKey c ρ v i b σ) / 2) := by
    obtain rfl : p = 1 - q := by linarith
    rw [← hw]
    simp only [hM, hP, midpoint_eq_smul_add, sideKey, map_add, map_sub, map_smul, smul_eq_mul,
      invOf_eq_inv]
    ring
  rcases hq.lt_or_eq with hq | rfl
  · have hkey : windowForm c (i + 1) (w - planeProj v) = sideKey c ρ v i a σ ∨
        windowForm c (i + 1) (w - planeProj v) = sideKey c ρ v i b σ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hab
      rcases hab with e | e <;> rw [he', e] <;> simp [sideKey]
    obtain rfl : p = 1 - q := by linarith
    rcases hkey with e | e <;> nlinarith [mul_nonneg hp (sub_nonneg.2 hlo),
      mul_nonneg hp (sub_nonneg.2 hhi), mul_pos hq (sub_pos.2 hlt)]
  · rw [add_zero] at hpq
    simp only [hpq, one_smul, zero_smul, add_zero] at hw
    exact hzs (hw ▸ hws)

/-- At the top the colour of the rim changes at an exit. -/
theorem midpoint_mem_iff_notMem_of_exit
    (hflip : ∀ z d : ℂ, d ≠ 0 →
      (∀ᶠ y in 𝓝 z, (y ∈ sliceSet S (v 2 + η)) ↔ ∃ r : ℝ, y - z = r • d) →
      ∃ ε > 0, ∀ y ∈ Metric.ball z ε, ∀ y' ∈ Metric.ball z ε,
        0 < ((y - z) / d).im → ((y' - z) / d).im < 0 → (y ∈ C ↔ y' ∉ C))
    {a b : Finset Space3 ⊕ Fin 3} (ht : t ∈ T) (hvt : v ∈ t) (hct : Crosses (v 2) t)
    (hna : IsNext T c ρ v (exitSide c t) a (Sum.inl t))
    (hnb : IsNext T c ρ v (exitSide c t) (Sum.inl t) b) :
    midpoint ℝ (gapPos c ρ v a (v 2 + η)) (gapPos c ρ v (Sum.inl t) (v 2 + η)) ∈ C ↔
      midpoint ℝ (gapPos c ρ v (Sum.inl t) (v 2 + η)) (gapPos c ρ v b (v 2 + η)) ∉ C := by
  set σ := v 2 + η with hσdef
  have hσ : σ ∈ Icc (v 2 - η) (v 2 + η) := ⟨by linarith [hR.height_pos], le_rfl⟩
  set P := fun (a : Finset Space3 ⊕ Fin 3) (s : ℝ) => gapPos c ρ v a s with hP
  set M := fun a b => midpoint ℝ (P a σ) (P b σ) with hM
  have hinj : ∀ {t}, t ∈ T → InjOn (fun x : Space3 => x 2) (t : Set Space3) := fun ht =>
    hheight.mono (Finset.coe_subset.2 (subset_vertices ht))
  have hexit {z : ℂ} {s : ℝ} :=
    exists_exit_of_mem_sliceSet hR hv h3 hheight hU (z := z) (s := s)
  have hcolour {i : Fin 3} {a b : Finset Space3 ⊕ Fin 3} {z : ℂ} :=
    mem_iff_midpoint_of_mem_segment hR hv h3 hheight hU hC (i := i) (a := a) (b := b) (z := z)
  obtain ⟨hfd, hfr, hfE, -, r₀, r₁, hr₀, hr₁, -, hsl, -⟩ :=
    exists_middle_param hR hv ht (h3 t ht) (hinj ht) hvt hct hσ
  set i := exitSide c t
  set E := exitPos c ρ t σ with hE
  set d := exitDir t
  have hd : d ≠ 0 := fun h => by simp [h] at hfd
  have hPt : P (Sum.inl t) σ = E := by simp [hP, hE, gapPos_exit h3 ht]
  set D := windowCorner c ρ v i - windowCorner c ρ v (i + 2) with hD
  have hDi : windowForm c i D = 0 ∧ windowForm c (i + 1) D = 3 * ρ := by
    constructor <;>
      rw [hD, ← sub_sub_sub_cancel_right (windowCorner c ρ v i) _ (planeProj v), map_sub,
        windowForm_corner hR.ne_zero, windowForm_corner hR.ne_zero]
    · rw [if_neg (by generalize i = j; fin_cases j <;> decide),
        if_neg (by generalize i = j; fin_cases j <;> decide)]
      ring
    · rw [if_neg (by generalize i = j; fin_cases j <;> decide),
        if_pos (by generalize i = j; fin_cases j <;> decide)]
      ring
  have him : (D / d).im ≠ 0 := by
    intro h
    have hDd : D = (D / d).re • d := by
      conv_lhs => rw [← div_mul_cancel₀ D hd,
        show D / d = ((D / d).re : ℂ) from Complex.ext rfl (by simpa using h)]
      simp [Complex.real_smul]
    have h0 := hDi.1
    rw [hDd, map_smul, smul_eq_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · rw [h0, zero_smul] at hDd
      have := hDi.2
      rw [hDd, map_zero] at this
      linarith [hR.width_pos]
    · exact hfd.ne' h0
  -- near the exit the slice is its line
  have hother : ∀ᶠ y in 𝓝 E, ∀ u ∈ T, u ≠ t →
      y ∉ sliceSet (convexHull ℝ (u : Set Space3)) σ := by
    refine (Filter.eventually_all_finset T).2 fun u hu => ?_
    rcases eq_or_ne u t with rfl | hne
    · exact Eventually.of_forall fun y h => absurd rfl h
    refine Eventually.mono ((isClosed_sliceSet_triangle u σ).isOpen_compl.mem_nhds
      fun hzu => hne ?_) fun y hy _ => hy
    obtain ⟨hvu, hcu, he⟩ := eq_exitPos_of_mem_frontier hR hv h3 hheight hu hσ hzu hfr
    refine (Sum.inl_injective (eq_of_gapPos_eq_side hR hv h3 hheight
      (exit_mem_sideLabels hu hvu hcu)
      (exit_mem_sideLabels ht hvt hct) hσ ?_))
    rw [gapPos_exit h3 hu, gapPos_exit h3 ht]
    exact he.symm
  have hr : ∀ᶠ y in 𝓝 E, windowForm c i (y - E) / windowForm c i d ∈ Ioo r₀ r₁ :=
    (Continuous.tendsto' (f := fun y => windowForm c i (y - E) / windowForm c i d)
      (by fun_prop) E 0 (by simp)).eventually (Ioo_mem_nhds hr₀ hr₁)
  have hline : ∀ᶠ y in 𝓝 E, (y ∈ sliceSet S σ) ↔ ∃ r : ℝ, y - E = r • d := by
    filter_upwards [hother, hr] with y hy hy'
    constructor
    · intro h
      obtain ⟨u, hu, hyu⟩ := (mem_sliceSet_biUnion hU).1 h
      obtain rfl : u = t := by_contra fun hne => hy u hu hne hyu
      rw [hsl] at hyu
      obtain ⟨r, -, rfl⟩ := hyu
      exact ⟨r, by simp [hE, d]⟩
    · rintro ⟨r, he⟩
      rw [he, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hfd.ne'] at hy'
      refine (mem_sliceSet_biUnion hU).2 ⟨t, ht, ?_⟩
      rw [hsl]
      exact ⟨r, Ioo_subset_Icc_self hy', by simp only [← he, hE]; abel⟩
  obtain ⟨ε, hε, hflip'⟩ := hflip E d hd hline
  have hka := sideKey_lt hR hv h3 hheight hna.1 hna.2.1 hna.2.2.1 hσ
  have hkb := sideKey_lt hR hv h3 hheight hnb.1 hnb.2.1 hnb.2.2.1 hσ
  have hkt : sideKey c ρ v i (Sum.inl t) σ = windowForm c (i + 1) (E - planeProj v) := by
    rw [sideKey, ← hPt]
  rw [hkt] at hka hkb
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ E + δ • D ∈ Metric.ball E ε ∧
      E + (-δ) • D ∈ Metric.ball E ε ∧
      δ * (3 * ρ) < sideKey c ρ v i b σ - windowForm c (i + 1) (E - planeProj v) ∧
      δ * (3 * ρ) < windowForm c (i + 1) (E - planeProj v) - sideKey c ρ v i a σ := by
    have h0 : Tendsto (fun δ : ℝ => δ * (3 * ρ)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h1 : Tendsto (fun δ : ℝ => E + δ • D) (𝓝 0) (𝓝 E) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h2 : Tendsto (fun δ : ℝ => E + (-δ) • D) (𝓝 0) (𝓝 E) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [self_mem_nhdsWithin,
      (h1.eventually (Metric.ball_mem_nhds E hε)).filter_mono nhdsWithin_le_nhds,
      (h2.eventually (Metric.ball_mem_nhds E hε)).filter_mono nhdsWithin_le_nhds,
      (h0.eventually (eventually_lt_nhds (sub_pos.2 hkb))).filter_mono nhdsWithin_le_nhds,
      (h0.eventually (eventually_lt_nhds (sub_pos.2 hka))).filter_mono nhdsWithin_le_nhds]
      with δ a b c d e using ⟨a, b, c, d, e⟩
  obtain ⟨δ, hδ, hp, hm, hδb, hδa⟩ := hsmall.exists
  have hform : ∀ r : ℝ, windowForm c i (E + r • D - planeProj v) = ρ ∧
      windowForm c (i + 1) (E + r • D - planeProj v) =
        windowForm c (i + 1) (E - planeProj v) + r * (3 * ρ) := fun r => by
    simp only [add_sub_right_comm, map_add, map_smul, hDi.1, hDi.2, smul_eq_mul, mul_zero,
      add_zero, hfE, and_self]
  have hδ3 : 0 < δ * (3 * ρ) := mul_pos hδ (by linarith [hR.width_pos])
  have hoff : ∀ {x y w}, IsNext T c ρ v i x y → w ∈ segment ℝ (P x σ) (P y σ) →
      sideKey c ρ v i x σ < windowForm c (i + 1) (w - planeProj v) →
      windowForm c (i + 1) (w - planeProj v) < sideKey c ρ v i y σ →
      (w ∈ C ↔ M x y ∈ C) := by
    intro x y w hn hw h1 h2
    refine hcolour hn hw fun hws => ?_
    obtain ⟨u, hu, hvu, hcu, he, he'⟩ :=
      hexit hσ hws (segment_subset_frontier hR hv h3 hheight hn hσ hw)
    have := inl_mem_of_exit_mem_segment hR hv h3 hheight hn hu hvu hcu hσ (he ▸ hw)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e <;> rw [he', e] at h1 h2
    exacts [lt_irrefl _ h1, lt_irrefl _ h2]
  have hpl := hform δ
  have hmi := hform (-δ)
  have hright : E + δ • D ∈ C ↔ M (Sum.inl t) b ∈ C :=
    hoff hnb ((mem_segment_side hR hv h3 hheight hnb.1 hnb.2.1 hnb.2.2.1 hσ).2
      ⟨hpl.1, by rw [hkt, hpl.2]; linarith, by rw [hpl.2]; linarith⟩)
      (by rw [hkt, hpl.2]; linarith) (by rw [hpl.2]; linarith)
  have hleft : E + (-δ) • D ∈ C ↔ M a (Sum.inl t) ∈ C :=
    hoff hna ((mem_segment_side hR hv h3 hheight hna.1 hna.2.1 hna.2.2.1 hσ).2
      ⟨hmi.1, by rw [hmi.2]; linarith, by rw [hkt, hmi.2]; linarith⟩)
      (by rw [hmi.2]; linarith) (by rw [hkt, hmi.2]; linarith)
  have him' : ∀ r : ℝ, ((E + r • D - E) / d).im = r * (D / d).im := fun r => by
    simp [mul_div_assoc]
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have h := hflip' _ hm _ hp (by rw [him']; nlinarith) (by rw [him']; nlinarith)
    rw [← hright, ← hleft]
    exact h
  · have h := hflip' _ hp _ hm (by rw [him']; nlinarith) (by rw [him']; nlinarith)
    rw [← hright, ← hleft]
    tauto

end Colour

end Gap

end LowDimensionalTopology.Tower
