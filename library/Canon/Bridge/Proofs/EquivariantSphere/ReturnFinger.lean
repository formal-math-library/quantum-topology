/-
The finger of an innermost return arc among collared chords.
-/
import Canon.Bridge.Proofs.EquivariantSphere.EdgePush
import Canon.Lemmas.Manifold3.EquivariantSphere.TriangleCollar
import Mathlib.Topology.Order.IntermediateValue

/-!
# The finger of a return arc

Let the trace meet the triangles at an edge in collared chords and let one chord of the first
triangle join two places of the edge with no place between them.  The points of that chord are
the collar points over the two places up to the height of the collar and one point over each place
between, at a height continuous in the place.  All other chords stay below a level less than one
seen from the two places.  So there is a margin and the chord is a finger.

## Main definitions

* `EquivariantSphere.sideLevel`: the level of a place seen from two places.

## Main results

* `EquivariantSphere.mem_collaredChord_side_iff`: the points of the returning chord.
* `EquivariantSphere.exists_finger`: the finger.
-/

open Set Topology Filter

noncomputable section

namespace EquivariantSphere

variable {V : Type*} [DecidableEq V] {T : Set (Finset V)} {S τ : Set (V → ℝ)} {A B g : V}
  {a b t k r : ℝ} {n : ℕ} {v : ℕ → V}

/-- A point of the edge lies in its cell. -/
theorem edgePoint_mem_cell (hAB : A ≠ B) (ht : t ∈ Icc (0 : ℝ) 1) :
    edgePoint A B t ∈ cell ({A, B} : Finset V) := by
  refine ⟨fun u hu => ?_, fun u => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    simp [edgePoint, hu.1, hu.2]
  · simp only [edgePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    obtain ⟨h0, h1⟩ := ht
    split_ifs <;> linarith
  · rw [Finset.sum_pair hAB]
    simp [edgePoint, hAB, hAB.symm]

/-- The share along the edge is the coordinate at the second end. -/
theorem edgePoint_right (hAB : A ≠ B) (t : ℝ) : edgePoint A B t B = t := by
  simp [edgePoint, hAB.symm]

/-- The points of the edge depend affinely on the share. -/
theorem edgePoint_combination {u w : ℝ} (h : u + w = 1) (a b : ℝ) :
    u • edgePoint A B a + w • edgePoint A B b = edgePoint A B (u * a + w * b) := by
  obtain rfl : u = 1 - w := by linarith
  simp only [edgePoint]
  module

variable (hAB : A ≠ B) (hgA : g ≠ A) (hgB : g ≠ B)
include hAB hgA hgB

/-- A triangle at the edge has three vertices. -/
theorem card_triangle : ({A, B, g} : Finset V).card = 3 :=
  Finset.card_eq_three.2 ⟨A, B, g, hAB, hgA.symm, hgB.symm, rfl⟩

/-- The disc sees a collar point on the radius over its place. -/
theorem discMap_collarPoint (ht : t ∈ Icc (0 : ℝ) 1) (hk : k ≤ 1) :
    discMap {A, B, g} (collarPoint A B g t k) =
      (1 - k) • discMap {A, B, g} (edgePoint A B t) :=
  discMap_radial (card_triangle hAB hgA hgB) (edgePoint_mem_rim hAB hgA hgB ht) (sub_nonneg.2 hk)

/-- A place goes to the circle. -/
theorem norm_discMap_edgePoint (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖discMap {A, B, g} (edgePoint A B t)‖ = 1 :=
  norm_discMap_rim (card_triangle hAB hgA hgB) (edgePoint_mem_rim hAB hgA hgB ht)

/-- Places with one image are equal. -/
theorem eq_of_discMap_edgePoint_eq (ht : t ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (h : discMap {A, B, g} (edgePoint A B t) = discMap {A, B, g} (edgePoint A B a)) : t = a := by
  have := congrFun (injOn_discMap_rim (card_triangle hAB hgA hgB) (edgePoint_mem_rim hAB hgA hgB ht)
    (edgePoint_mem_rim hAB hgA hgB ha) h) B
  simpa only [edgePoint_right hAB] using this

omit hAB hgA hgB in
/-- The level of the place `t` seen from the places `a` and `b`. -/
def sideLevel (A B g : V) (a b t : ℝ) : ℝ :=
  Jordan.chordLevel (discMap {A, B, g} (edgePoint A B a)) (discMap {A, B, g} (edgePoint A B b))
    (discMap {A, B, g} (edgePoint A B t))

/-- The level is continuous along the edge. -/
theorem continuousOn_sideLevel : ContinuousOn (sideLevel A B g a b) (Icc 0 1) := by
  have he : Continuous (edgePoint A B) := by unfold edgePoint; fun_prop
  have hE := (continuousOn_discMap (card_triangle hAB hgA hgB)).comp he.continuousOn
    fun t ht => (edgePoint_mem_rim hAB hgA hgB ht).1
  have hl : Continuous (Jordan.chordLevel (discMap {A, B, g} (edgePoint A B a))
      (discMap {A, B, g} (edgePoint A B b))) := by
    unfold Jordan.chordLevel
    fun_prop
  exact hl.comp_continuousOn hE

variable (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a < b)
include ha hb hab

/-- Two places are independent seen from the barycentre. -/
theorem side_independent :
    ((starRingEnd ℂ) (discMap {A, B, g} (edgePoint A B a)) *
      discMap {A, B, g} (edgePoint A B b)).im ≠ 0 :=
  discMap_side_independent (card_triangle hAB hgA hgB)
    (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    (Finset.card_pair hAB) (edgePoint_mem_cell hAB ha) (edgePoint_mem_cell hAB hb)
    fun h => hab.ne (by simpa only [edgePoint_right hAB] using congrFun h B)

/-- The two places have level one. -/
theorem sideLevel_ends : sideLevel A B g a b a = 1 ∧ sideLevel A B g a b b = 1 :=
  Jordan.chordLevel_left_right (side_independent hAB hgA hgB ha hb hab)

/-- A boundary point at level at least one is a place between. -/
theorem exists_place_of_one_le_level {x : V → ℝ} (hx : x ∈ rim ({A, B, g} : Finset V))
    (h : 1 ≤ Jordan.chordLevel (discMap {A, B, g} (edgePoint A B a))
      (discMap {A, B, g} (edgePoint A B b)) (discMap {A, B, g} x)) :
    ∃ s ∈ Icc a b, x = edgePoint A B s := by
  obtain ⟨u, w, hu, hw, huw, rfl⟩ := mem_segment_of_one_le_chordLevel (card_triangle hAB hgA hgB)
    (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    (Finset.card_pair hAB) (edgePoint_mem_cell hAB ha) (edgePoint_mem_cell hAB hb)
    (fun h => hab.ne (by simpa only [edgePoint_right hAB] using congrFun h B)) hx h
  refine ⟨u * a + w * b, ?_, edgePoint_combination huw a b⟩
  exact (convex_Icc a b) (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hu hw huw

/-- A place between has level at least one, another less. -/
theorem one_le_sideLevel_iff (ht : t ∈ Icc (0 : ℝ) 1) :
    1 ≤ sideLevel A B g a b t ↔ t ∈ Icc a b := by
  have hF := card_triangle hAB hgA hgB
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, hs, he⟩ := exists_place_of_one_le_level hAB hgA hgB ha hb hab
      (edgePoint_mem_rim hAB hgA hgB ht) h
    have := congrFun he B
    rw [edgePoint_right hAB, edgePoint_right hAB] at this
    exact this ▸ hs
  · obtain ⟨u, w, hu, hw, huw, hut⟩ := (segment_eq_Icc hab.le).ge h
    have hP := edgePoint_mem_rim hAB hgA hgB ha
    have hQ := edgePoint_mem_rim hAB hgA hgB hb
    have hX := edgePoint_mem_rim hAB hgA hgB ht
    have hx : edgePoint A B t = u • edgePoint A B a + w • edgePoint A B b := by
      rw [edgePoint_combination huw, show u * a + w * b = t from hut]
    set p := edgePoint A B a
    set q := edgePoint A B b
    set N := ‖planeMap {A, B, g} (edgePoint A B t)‖
    have hN : 0 < N := norm_pos_iff.2 (planeMap_ne_zero hF hX)
    set α := u * ‖planeMap {A, B, g} p‖ / N
    set β := w * ‖planeMap {A, B, g} q‖ / N
    have hcomb : discMap {A, B, g} (edgePoint A B t) =
        α • discMap {A, B, g} p + β • discMap {A, B, g} q := by
      have hp0 := norm_ne_zero_iff.2 (planeMap_ne_zero hF hP)
      have hq0 := norm_ne_zero_iff.2 (planeMap_ne_zero hF hQ)
      simp only [discMap, radius_eq_one_of_mem_rim hX, radius_eq_one_of_mem_rim hP,
        radius_eq_one_of_mem_rim hQ, smul_smul]
      nth_rewrite 2 [hx]
      rw [planeMap_combination, smul_add, smul_smul, smul_smul]
      congr 2 <;> simp only [α, β, N] <;> field_simp
    obtain ⟨h1, h2⟩ := sideLevel_ends hAB hgA hgB ha hb hab
    have hl : sideLevel A B g a b t = α + β := by
      rw [sideLevel, hcomb, Jordan.chordLevel_combination,
        show Jordan.chordLevel (discMap {A, B, g} p) (discMap {A, B, g} q)
          (discMap {A, B, g} p) = 1 from h1,
        show Jordan.chordLevel (discMap {A, B, g} p) (discMap {A, B, g} q)
          (discMap {A, B, g} q) = 1 from h2, mul_one, mul_one]
    have hα : 0 ≤ α := by positivity
    have hβ : 0 ≤ β := by positivity
    calc (1 : ℝ) = ‖discMap {A, B, g} (edgePoint A B t)‖ :=
          (norm_discMap_edgePoint hAB hgA hgB ht).symm
      _ ≤ α + β := by
          rw [hcomb]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, norm_discMap_edgePoint hAB hgA hgB ha,
            norm_discMap_edgePoint hAB hgA hgB hb, mul_one, mul_one,
            Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      _ = sideLevel A B g a b t := hl.symm

/-- **The collar points of the returning chord.** -/
theorem mem_collaredChord_side_iff (hr : 0 < r) (hr1 : r < 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ico (0 : ℝ) 1) :
    (1 - k) • discMap {A, B, g} (edgePoint A B t) ∈
        Jordan.collaredChord r (discMap {A, B, g} (edgePoint A B a))
          (discMap {A, B, g} (edgePoint A B b)) ↔
      ((t = a ∨ t = b) ∧ k ≤ 1 - r) ∨ (t ∈ Icc a b ∧ k = 1 - r / sideLevel A B g a b t) := by
  have hP := norm_discMap_edgePoint hAB hgA hgB ha
  have hQ := norm_discMap_edgePoint hAB hgA hgB hb
  have hX := norm_discMap_edgePoint hAB hgA hgB ht
  obtain ⟨h1, h2⟩ := sideLevel_ends hAB hgA hgB ha hb hab
  have hne : discMap {A, B, g} (edgePoint A B a) ≠ discMap {A, B, g} (edgePoint A B b) := fun h =>
    hab.ne (eq_of_discMap_edgePoint_eq hAB hgA hgB ha hb h)
  have hn : ‖(1 - k) • discMap {A, B, g} (edgePoint A B t)‖ = 1 - k := by
    rw [norm_smul, hX, mul_one, Real.norm_of_nonneg (by linarith [hk.2])]
  constructor
  · intro h
    rcases le_or_gt r (1 - k) with hrk | hrk
    · refine Or.inl ⟨?_, by linarith⟩
      have hc : (1 - k) ≠ 0 := by linarith [hk.2]
      rcases Jordan.eq_smul_of_mem_collaredChord hr hr1.le hP hQ hne h (hn.symm ▸ hrk) with
        e | e <;>
        rw [hn] at e
      exacts [Or.inl (eq_of_discMap_edgePoint_eq hAB hgA hgB ht ha (smul_right_injective ℂ hc e)),
        Or.inr (eq_of_discMap_edgePoint_eq hAB hgA hgB ht hb (smul_right_injective ℂ hc e))]
    · have hz := Jordan.mem_shrunk_of_mem_collaredChord hr1.le hP hQ h (hn.symm ▸ hrk.le)
      obtain ⟨u, w, -, -, huw, he⟩ := hz
      have hl := congrArg (Jordan.chordLevel (discMap {A, B, g} (edgePoint A B a))
        (discMap {A, B, g} (edgePoint A B b))) he
      simp only [Jordan.chordLevel_combination, Jordan.chordLevel_smul] at hl
      change u * (r * sideLevel A B g a b a) + w * (r * sideLevel A B g a b b) =
        (1 - k) * sideLevel A B g a b t at hl
      rw [h1, h2, mul_one, ← add_mul, huw, one_mul] at hl
      have hk1 : 0 < 1 - k := by linarith [hk.2]
      have hℓ : 1 ≤ sideLevel A B g a b t := by
        by_contra hlt
        have := mul_lt_mul_of_pos_left (not_le.1 hlt) hk1
        linarith
      refine Or.inr ⟨(one_le_sideLevel_iff hAB hgA hgB ha hb hab ht).1 hℓ, ?_⟩
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff (by linarith)]
      exact hl
  · rintro (⟨ht', hkr⟩ | ⟨ht', rfl⟩)
    · have hs : (1 - k) ∈ Icc r 1 := ⟨by linarith, by linarith [hk.1]⟩
      rcases ht' with rfl | rfl
      · exact Or.inl (Or.inl ((Jordan.mem_segment_radius_iff hr1.le).2 ⟨_, hs, rfl⟩))
      · refine Or.inr ?_
        rw [segment_symm]
        exact (Jordan.mem_segment_radius_iff hr1.le).2 ⟨_, hs, rfl⟩
    · have hℓ := (one_le_sideLevel_iff hAB hgA hgB ha hb hab ht).2 ht'
      obtain ⟨α, β, he, hsum, hpos⟩ := Jordan.exists_combination_chordLevel hP hQ
        (side_independent hAB hgA hgB ha hb hab) (discMap {A, B, g} (edgePoint A B t))
      obtain ⟨hα, hβ⟩ := hpos hX.le hℓ
      have hs : α + β = sideLevel A B g a b t := hsum
      refine Or.inl (Or.inr ⟨α / sideLevel A B g a b t, β / sideLevel A B g a b t,
        by positivity, by positivity, by rw [← add_div, hs, div_self (by linarith)], ?_⟩)
      rw [sub_sub_cancel, he, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2 <;> ring

/-- The returning chord is made of collar points. -/
theorem exists_collarPoint_of_mem_collaredChord (hr : 0 < r) (hr1 : r < 1) {p : V → ℝ}
    (hp : p ∈ cell ({A, B, g} : Finset V))
    (h : discMap {A, B, g} p ∈ Jordan.collaredChord r (discMap {A, B, g} (edgePoint A B a))
      (discMap {A, B, g} (edgePoint A B b))) :
    ∃ t ∈ Icc a b, ∃ k ∈ Ico (0 : ℝ) 1, collarPoint A B g t k = p ∧
      (((t = a ∨ t = b) ∧ k ≤ 1 - r) ∨ (t ∈ Icc a b ∧ k = 1 - r / sideLevel A B g a b t)) := by
  have hF := card_triangle hAB hgA hgB
  have hI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  -- it suffices to find the point in the disc
  suffices key : ∃ t ∈ Icc a b, ∃ k ∈ Ico (0 : ℝ) 1,
      discMap {A, B, g} p = (1 - k) • discMap {A, B, g} (edgePoint A B t) by
    obtain ⟨t, ht, k, hk, he⟩ := key
    refine ⟨t, ht, k, hk, (bijOn_discMap hF).injOn
      (collarPoint_mem_cell hAB hgA hgB (hI ht) (Ico_subset_Icc_self hk)) hp ?_,
      (mem_collaredChord_side_iff hAB hgA hgB ha hb hab hr hr1 (hI ht) hk).1 (he ▸ h)⟩
    rw [discMap_collarPoint hAB hgA hgB (hI ht) hk.2.le, he]
  obtain ⟨hl1, hl2⟩ := sideLevel_ends hAB hgA hgB ha hb hab
  set P := discMap {A, B, g} (edgePoint A B a)
  set Q := discMap {A, B, g} (edgePoint A B b)
  have hP : ‖P‖ = 1 := norm_discMap_edgePoint hAB hgA hgB ha
  have hQ : ‖Q‖ = 1 := norm_discMap_edgePoint hAB hgA hgB hb
  rcases h with (h | h) | h
  · obtain ⟨s, hs, he⟩ := (Jordan.mem_segment_radius_iff hr1.le).1 h
    exact ⟨a, left_mem_Icc.2 hab.le, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      by rw [sub_sub_cancel]; exact he.symm⟩
  swap
  · rw [segment_symm] at h
    obtain ⟨s, hs, he⟩ := (Jordan.mem_segment_radius_iff hr1.le).1 h
    exact ⟨b, right_mem_Icc.2 hab.le, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      by rw [sub_sub_cancel]; exact he.symm⟩
  obtain ⟨u, w, hu, hw, huw, he⟩ := h
  have hD := side_independent hAB hgA hgB ha hb hab
  change ((starRingEnd ℂ) P * Q).im ≠ 0 at hD
  set E : ℝ → ℂ := fun t => discMap {A, B, g} (edgePoint A B t)
  set f : ℝ → ℝ := fun t =>
    ((starRingEnd ℂ) P * E t).im / ((starRingEnd ℂ) P * Q).im / sideLevel A B g a b t
  have hE : ContinuousOn E (Icc a b) := by
    refine ((continuousOn_discMap hF).comp ?_
      fun t ht => (edgePoint_mem_rim hAB hgA hgB ht).1).mono hI
    exact Continuous.continuousOn (by unfold edgePoint; fun_prop)
  have hℓ : ∀ t ∈ Icc a b, 1 ≤ sideLevel A B g a b t := fun t ht =>
    (one_le_sideLevel_iff hAB hgA hgB ha hb hab (hI ht)).2 ht
  have hf : ContinuousOn f (Icc a b) := by
    refine (ContinuousOn.div_const ?_ _).div ((continuousOn_sideLevel hAB hgA hgB).mono hI)
      fun t ht => by linarith [hℓ t ht]
    exact Complex.continuous_im.comp_continuousOn (continuousOn_const.mul hE)
  obtain ⟨t, ht, hft⟩ : w ∈ f '' Icc a b := by
    refine intermediate_value_Icc hab.le hf ⟨?_, ?_⟩
    · change ((starRingEnd ℂ) P * P).im / ((starRingEnd ℂ) P * Q).im /
        sideLevel A B g a b a ≤ w
      simpa [Complex.mul_im, mul_comm] using hw
    · simp only [f, E]
      rw [div_self hD, hl2, div_one]
      linarith
  obtain ⟨α, β, hEt, hsum, -⟩ := Jordan.exists_combination_chordLevel hP hQ hD (E t)
  have hs : α + β = sideLevel A B g a b t := hsum
  have hpos : 0 < sideLevel A B g a b t := by linarith [hℓ t ht]
  have hβ : ((starRingEnd ℂ) P * E t).im = β * ((starRingEnd ℂ) P * Q).im := by
    rw [hEt]
    simp only [mul_add, Complex.add_im, Complex.mul_im, Complex.real_smul, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hwβ : β / sideLevel A B g a b t = w := by
    rw [← hft]
    simp only [f, hβ, mul_div_assoc, div_self hD, mul_one]
  have huα : α / sideLevel A B g a b t = u := by
    rw [eq_sub_of_add_eq hs, sub_div, div_self hpos.ne', hwβ]
    linarith
  refine ⟨t, ht, 1 - r / sideLevel A B g a b t, ⟨?_, ?_⟩, ?_⟩
  · linarith [(div_le_one hpos).2 (hr1.le.trans (hℓ t ht))]
  · linarith [div_pos hr hpos]
  · rw [sub_sub_cancel, ← he, show discMap {A, B, g} (edgePoint A B t) = E t from rfl, hEt,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← huα, ← hwβ]
    congr 2 <;> ring

omit ha hb hab in
/-- A radial point of a collared chord lies over an end or below the levels of the ends. -/
theorem level_le_of_mem_collaredChord (hr : 0 < r) (hr1 : r < 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ico (0 : ℝ) 1) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) {L : ℝ}
    (hxt : discMap {A, B, g} (edgePoint A B t) ≠ x)
    (hyt : discMap {A, B, g} (edgePoint A B t) ≠ y) {P Q : ℂ}
    (hxL : Jordan.chordLevel P Q x ≤ L) (hyL : Jordan.chordLevel P Q y ≤ L)
    (h : (1 - k) • discMap {A, B, g} (edgePoint A B t) ∈ Jordan.collaredChord r x y) :
    (1 - k) * Jordan.chordLevel P Q (discMap {A, B, g} (edgePoint A B t)) ≤ r * L := by
  have hn : ‖(1 - k) • discMap {A, B, g} (edgePoint A B t)‖ = 1 - k := by
    rw [norm_smul, norm_discMap_edgePoint hAB hgA hgB ht, mul_one,
      Real.norm_of_nonneg (by linarith [hk.2])]
  have hc : (1 - k) ≠ 0 := by linarith [hk.2]
  rcases le_or_gt r (1 - k) with hrk | hrk
  · rcases Jordan.eq_smul_of_mem_collaredChord hr hr1.le hx hy hxy h (hn.symm ▸ hrk) with e | e <;>
      rw [hn] at e
    exacts [absurd (smul_right_injective ℂ hc e) hxt, absurd (smul_right_injective ℂ hc e) hyt]
  · obtain ⟨u, w, hu, hw, huw, he⟩ :=
      Jordan.mem_shrunk_of_mem_collaredChord hr1.le hx hy h (hn.symm ▸ hrk.le)
    rw [← Jordan.chordLevel_smul, ← he]
    simp only [Jordan.chordLevel_combination, Jordan.chordLevel_smul]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxL hr.le) hu
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyL hr.le) hw
    have h3 : u * (r * L) + w * (r * L) = r * L := by rw [← add_mul, huw, one_mul]
    linarith

omit hAB hgA hgB ha hb in
/-- **The finger of an innermost return.** -/
theorem exists_finger (hv : IsEdgeCycle T A B n v) (hnear : IsRadialNear T S τ) (hr : 0 < r)
    (hr1 : r < 1) (C : Finset V → Set ((V → ℝ) × (V → ℝ)))
    (hCfin : (C {A, B, v 0}).Finite)
    (hend : ∀ i < n, ∀ c ∈ C {A, B, v i},
      c.1 ∈ rim ({A, B, v i} : Finset V) ∧ c.2 ∈ rim ({A, B, v i} : Finset V) ∧ c.1 ≠ c.2)
    (hτ : ∀ i < n, ∀ p ∈ cell ({A, B, v i} : Finset V), p ∈ τ ↔ ∃ c ∈ C {A, B, v i},
      discMap {A, B, v i} p ∈
        Jordan.collaredChord r (discMap {A, B, v i} c.1) (discMap {A, B, v i} c.2))
    (hmarks : {t ∈ Icc (0 : ℝ) 1 | edgePoint A B t ∈ τ}.Finite)
    (ha0 : 0 < a) (hb1 : b < 1) (haτ : edgePoint A B a ∈ τ) (hbτ : edgePoint A B b ∈ τ)
    (hbetween : ∀ t ∈ Ioo a b, edgePoint A B t ∉ τ)
    (hmain : (edgePoint A B a, edgePoint A B b) ∈ C {A, B, v 0})
    (hother : ∀ c ∈ C {A, B, v 0},
      c = (edgePoint A B a, edgePoint A B b) ∨ c = (edgePoint A B b, edgePoint A B a) ∨
        (c.1 ∉ ({edgePoint A B a, edgePoint A B b} : Set (V → ℝ)) ∧
          c.2 ∉ ({edgePoint A B a, edgePoint A B b} : Set (V → ℝ)))) :
    ∃ d : Finger, d.a = a ∧ d.b = b ∧
      (∀ i < n, ∀ ρ ∈ Ioc (1 - d.η) 1, ∀ x ∈ rim ({A, B, v i, v (i + 1)} : Finset V),
        radial {A, B, v i, v (i + 1)} ρ x ∈ S ↔ x ∈ τ) ∧
      (∀ i < n, i ≠ 0 → ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ w ∈ Icc 0 d.w,
        collarPoint A B (v i) t w ∈ τ ↔ t = d.a ∨ t = d.b) ∧
      (∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ w ∈ Icc 0 (d.φ t + d.δ),
        collarPoint A B (v 0) t w ∈ τ ↔ d.Hairpin t w) ∧
      ∀ p ∈ cell ({A, B, v 0} : Finset V),
        (∃ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∃ w ∈ Icc 0 (d.φ t + d.δ),
          d.Hairpin t w ∧ collarPoint A B (v 0) t w = p) ↔
        discMap {A, B, v 0} p ∈ Jordan.collaredChord r (discMap {A, B, v 0} (edgePoint A B a))
          (discMap {A, B, v 0} (edgePoint A B b)) := by
  classical
  have hAB := hv.ne
  have hn : 0 < n := by linarith [hv.three_le]
  have hgA := hv.ne_left 0 hn
  have hgB := hv.ne_right 0 hn
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, by linarith⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hb1.le⟩
  obtain ⟨hla, hlb⟩ := sideLevel_ends hAB hgA hgB ha hb hab
  -- the collar over a place below the height of the collar
  have hcol : ∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc 0 (1 - r),
      (collarPoint A B (v i) t w ∈ τ ↔ edgePoint A B t ∈ τ) := by
    intro i hi
    have hgA := hv.ne_left i hi
    have hgB := hv.ne_right i hi
    have hF := card_triangle hAB hgA hgB
    have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc 0 (1 - r), (collarPoint A B (v i) t w ∈ τ ↔
        ∃ c ∈ C {A, B, v i}, discMap {A, B, v i} (edgePoint A B t) = discMap {A, B, v i} c.1 ∨
          discMap {A, B, v i} (edgePoint A B t) = discMap {A, B, v i} c.2) := by
      intro t ht w hw
      rw [hτ i hi _ (collarPoint_mem_cell hAB hgA hgB ht ⟨hw.1, by linarith [hw.2]⟩),
        discMap_collarPoint hAB hgA hgB ht (by linarith [hw.2])]
      refine exists_congr fun c => and_congr_right fun hc => ?_
      obtain ⟨h1, h2, h12⟩ := hend i hi c hc
      have hn : ‖(1 - w) • discMap {A, B, v i} (edgePoint A B t)‖ = 1 - w := by
        rw [norm_smul, norm_discMap_edgePoint hAB hgA hgB ht, mul_one,
          Real.norm_of_nonneg (by linarith [hw.2])]
      have hs : (1 - w) ∈ Icc r 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
      have hc0 : (1 - w) ≠ 0 := by linarith [hw.2]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases Jordan.eq_smul_of_mem_collaredChord hr hr1.le (norm_discMap_rim hF h1)
          (norm_discMap_rim hF h2) (fun e => h12 (injOn_discMap_rim hF h1 h2 e)) h
          (hn.symm ▸ hs.1) with e | e <;> rw [hn] at e
        exacts [Or.inl (smul_right_injective ℂ hc0 e), Or.inr (smul_right_injective ℂ hc0 e)]
      · rcases h with h | h <;> rw [h]
        · exact Or.inl (Or.inl ((Jordan.mem_segment_radius_iff hr1.le).2 ⟨_, hs, rfl⟩))
        · refine Or.inr ?_
          rw [segment_symm]
          exact (Jordan.mem_segment_radius_iff hr1.le).2 ⟨_, hs, rfl⟩
    intro t ht w hw
    rw [key t ht w hw, ← key t ht 0 ⟨le_rfl, by linarith⟩, collarPoint_zero]
  have hmark : ∀ t ∈ Icc a b, edgePoint A B t ∈ τ → t = a ∨ t = b := fun t ht h => by
    by_contra hne
    rw [not_or] at hne
    exact hbetween t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩ h
  -- the ends of the chords are in the trace
  have hendτ : ∀ c ∈ C {A, B, v 0}, c.1 ∈ τ ∧ c.2 ∈ τ := fun c hc => by
    obtain ⟨h1, h2, -⟩ := hend 0 hn c hc
    exact ⟨(hτ 0 hn _ h1.1).2 ⟨c, hc, Or.inl (Or.inl (left_mem_segment ℝ _ _))⟩,
      (hτ 0 hn _ h2.1).2 ⟨c, hc, Or.inr (right_mem_segment ℝ _ _)⟩⟩
  -- the other chords stay below a level
  set others : Set ((V → ℝ) × (V → ℝ)) :=
    {c ∈ C {A, B, v 0} | c.1 ∉ ({edgePoint A B a, edgePoint A B b} : Set (V → ℝ)) ∧
      c.2 ∉ ({edgePoint A B a, edgePoint A B b} : Set (V → ℝ))} with hothers
  set lev := fun x => Jordan.chordLevel (discMap {A, B, v 0} (edgePoint A B a))
    (discMap {A, B, v 0} (edgePoint A B b)) (discMap {A, B, v 0} x) with hlev
  have hlt : ∀ c ∈ others, lev c.1 < 1 ∧ lev c.2 < 1 := by
    rintro c ⟨hc, hc1, hc2⟩
    obtain ⟨h1, h2, -⟩ := hend 0 hn c hc
    constructor <;> by_contra h <;> rw [not_lt] at h
    · obtain ⟨s, hs, e⟩ := exists_place_of_one_le_level hAB hgA hgB ha hb hab h1 h
      rcases hmark s hs (e ▸ (hendτ c hc).1) with rfl | rfl
      exacts [hc1 (Or.inl e), hc1 (Or.inr e)]
    · obtain ⟨s, hs, e⟩ := exists_place_of_one_le_level hAB hgA hgB ha hb hab h2 h
      rcases hmark s hs (e ▸ (hendτ c hc).2) with rfl | rfl
      exacts [hc2 (Or.inl e), hc2 (Or.inr e)]
  obtain ⟨L, hL0, hL1, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ L < 1 ∧ ∀ c ∈ others, lev c.1 ≤ L ∧ lev c.2 ≤ L := by
    have h : ∀ᶠ L in 𝓝[<] (1 : ℝ), 0 ≤ L ∧ L < 1 ∧ ∀ c ∈ others, lev c.1 ≤ L ∧ lev c.2 ≤ L := by
      have hfin : others.Finite := hCfin.subset (sep_subset _ _)
      refine (eventually_nhdsWithin_of_eventually_nhds (Ici_mem_nhds one_pos)).and
        (eventually_mem_nhdsWithin.and (hfin.eventually_all.2 fun c hc => ?_))
      obtain ⟨h1, h2⟩ := hlt c hc
      exact (eventually_nhdsWithin_of_eventually_nhds (Ici_mem_nhds h1)).and
        (eventually_nhdsWithin_of_eventually_nhds (Ici_mem_nhds h2))
    exact h.exists
  set cc := (1 + L) / 2 with hcc
  -- the level along the whole line
  set ℓ : ℝ → ℝ := fun t => sideLevel A B (v 0) a b (projIcc 0 1 zero_le_one t) with hℓ
  have hℓc : Continuous ℓ := (continuousOn_sideLevel hAB hgA hgB).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc 0 1 zero_le_one t).2
  have hℓeq : ∀ t ∈ Icc (0 : ℝ) 1, ℓ t = sideLevel A B (v 0) a b t := fun t ht => by
    simp only [hℓ, projIcc_of_mem zero_le_one ht]
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, ℓ t ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (continuousOn_sideLevel hAB hgA hgB (a := a) (b := b))).bddAbove
    exact ⟨M, fun t => hM (mem_image_of_mem _ (projIcc 0 1 zero_le_one t).2)⟩
  have hIab : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hℓ1 : ∀ t ∈ Icc a b, 1 ≤ ℓ t := fun t ht => by
    rw [hℓeq t (hIab ht)]
    exact (one_le_sideLevel_iff hAB hgA hgB ha hb hab (hIab ht)).2 ht
  have hM1 : 1 ≤ M := (hℓ1 a (left_mem_Icc.2 hab.le)).trans (hM a)
  -- the height
  set cl : ℝ → ℝ := fun t => max a (min b t) with hcl
  have hclm : ∀ t, cl t ∈ Icc a b := fun t =>
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclid : ∀ t ∈ Icc a b, cl t = t := fun t ht => by
    simp only [hcl, min_eq_right ht.2, max_eq_right ht.1]
  set φ : ℝ → ℝ := fun t => 1 - r / ℓ (cl t) with hφ
  have hφc : Continuous φ := continuous_const.sub (continuous_const.div
    (hℓc.comp (by fun_prop)) fun t => by linarith [hℓ1 _ (hclm t)])
  have hφab : ∀ t ∈ Icc a b, φ t = 1 - r / sideLevel A B (v 0) a b t := fun t ht => by
    simp only [hφ, hclid t ht, hℓeq t (hIab ht)]
  have hφle : ∀ t, φ t ≤ 1 - r / M := fun t =>
    sub_le_sub_left (div_le_div_of_nonneg_left hr.le (by linarith [hℓ1 _ (hclm t)]) (hM _)) 1
  have hφge : ∀ t, 1 - r ≤ φ t := fun t =>
    sub_le_sub_left (div_le_self hr.le (hℓ1 _ (hclm t))) 1
  have hφends : φ a = 1 - r ∧ φ b = 1 - r := by
    rw [hφab a (left_mem_Icc.2 hab.le), hφab b (right_mem_Icc.2 hab.le), hla, hlb, div_one]
    exact ⟨rfl, rfl⟩
  -- the margins
  obtain ⟨ε, hε, hεa, hεb, hεU⟩ : ∃ ε > 0, ε ≤ a ∧ b + ε ≤ 1 ∧ ∀ t ∈ Ioo (a - ε) (b + ε),
      cc < ℓ t ∧ (edgePoint A B t ∈ τ → t = a ∨ t = b) := by
    set U := {t : ℝ | cc < ℓ t} ∩ ({t ∈ Icc (0 : ℝ) 1 | edgePoint A B t ∈ τ} \ {a, b})ᶜ
    have hU : IsOpen U := (isOpen_lt continuous_const hℓc).inter
      (hmarks.subset sdiff_subset).isClosed.isOpen_compl
    have hsub : Icc a b ⊆ U := fun t ht =>
      ⟨(by linarith [hcc] : cc < 1).trans_le (hℓ1 t ht), fun h => h.2 (by
        rcases hmark t ht h.1.2 with rfl | rfl <;> simp)⟩
    obtain ⟨ε, hε, hεU⟩ := isCompact_Icc.exists_cthickening_subset_open hU hsub
    refine ⟨min ε (min a (1 - b)), lt_min hε (lt_min ha0 (by linarith)),
      (min_le_right _ _).trans (min_le_left _ _),
      by linarith [(min_le_right ε (min a (1 - b))).trans (min_le_right _ _)], fun t ht => ?_⟩
    have hmem : t ∈ U := by
      refine hεU (Metric.mem_cthickening_of_dist_le t (cl t) ε _ (hclm t) ?_)
      rw [Real.dist_eq, abs_le]
      have := min_le_left ε (min a (1 - b))
      simp only [hcl]
      constructor <;> rcases le_total t a with h | h <;> rcases le_total b t with h' | h' <;>
        first
          | (rw [min_eq_left h', max_eq_right hab.le]; linarith [ht.1, ht.2])
          | (rw [min_eq_right h', max_eq_left h]; linarith [ht.1, ht.2])
          | (rw [min_eq_right h', max_eq_right h]; linarith [ht.1, ht.2])
    refine ⟨hmem.1, fun h => ?_⟩
    by_contra hne
    refine hmem.2 ⟨⟨?_, h⟩, by simpa using hne⟩
    have h1 := (min_le_right ε (min a (1 - b))).trans (min_le_left _ _)
    have h2 := (min_le_right ε (min a (1 - b))).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨η, hη, hη1, hηρ⟩ : ∃ η > 0, η ≤ 1 ∧ ∀ i < n,
      ∀ ρ ∈ Ioc (1 - η) 1, ∀ x ∈ rim ({A, B, v i, v (i + 1)} : Finset V),
        radial {A, B, v i, v (i + 1)} ρ x ∈ S ↔ x ∈ τ := by
    have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ 1 ∧ ∀ i ∈ Iio n,
        ∀ ρ ∈ Ioc (1 - η) 1, ∀ x ∈ rim ({A, B, v i, v (i + 1)} : Finset V),
          radial {A, B, v i, v (i + 1)} ρ x ∈ S ↔ x ∈ τ := by
      refine eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
        (Iic_mem_nhds one_pos)).and ((finite_Iio n).eventually_all.2 fun i hi => ?_))
      obtain ⟨ρ, hρ, hρS⟩ := hnear.2 _ (hv.mem i hi)
      refine (eventually_nhdsWithin_of_eventually_nhds
        (Iic_mem_nhds (show (0 : ℝ) < 1 - ρ by linarith [hρ.2]))).mono fun η hη t ht =>
          hρS t ⟨?_, ht.2⟩
      linarith [ht.1, show η ≤ 1 - ρ from hη]
    exact h.exists
  set δ := r / M * ((cc - L) / 2) with hδ
  have hMr : 0 < r / M := div_pos hr (by linarith)
  have hδ0 : 0 < δ := mul_pos hMr (by linarith [hcc])
  have hδr : δ < r / M := by
    refine (mul_lt_iff_lt_one_right hMr).2 ?_
    linarith [hcc]
  have hδM : δ * M = r * ((cc - L) / 2) := by
    rw [hδ, mul_right_comm, div_mul_cancel₀ _ (by linarith)]
  let d : Finger :=
    { a := a, b := b, ε := ε, η := η, w := min (η / 2) (1 - r), δ := δ, φ := φ, a_lt_b := hab
      ε_pos := hε, ε_le := hεa, b_add_ε := hεb, η_le := hη1
      w_pos := lt_min (by linarith) (by linarith)
      two_w_le := by linarith [min_le_left (η / 2) (1 - r)]
      δ_pos := hδ0, continuous_φ := hφc, φ_pos := fun t => by linarith [hφge t]
      φ_add_lt := fun t => by linarith [hφle t] }
  refine ⟨d, rfl, rfl, hηρ, fun i hi _ t ht w hw => ?_, fun t ht w hw => ?_, fun p hp => ?_⟩
  · have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hcol i hi t ht01 w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩]
    exact ⟨(hεU t ht).2, by rintro (rfl | rfl) <;> assumption⟩
  · change t ∈ Ioo (a - ε) (b + ε) at ht
    change w ∈ Icc 0 (φ t + δ) at hw
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hw1 : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1, by linarith [hw.2, hφle t]⟩
    have hpin : (((t = a ∨ t = b) ∧ w ≤ 1 - r) ∨
        (t ∈ Icc a b ∧ w = 1 - r / sideLevel A B (v 0) a b t)) ↔ d.Hairpin t w := by
      refine or_congr (and_congr_right fun h => ?_) (and_congr_right fun h => by rw [← hφab t h])
      rcases h with rfl | rfl
      exacts [by rw [← hφends.1], by rw [← hφends.2]]
    rw [hτ 0 hn _ (collarPoint_mem_cell hAB hgA hgB ht01 ⟨hw1.1, hw1.2.le⟩),
      discMap_collarPoint hAB hgA hgB ht01 hw1.2.le, ← hpin,
      ← mem_collaredChord_side_iff hAB hgA hgB ha hb hab hr hr1 ht01 hw1]
    refine ⟨fun ⟨c, hc, h⟩ => ?_, fun h => ⟨_, hmain, h⟩⟩
    rcases hother c hc with rfl | rfl | ⟨hc1, hc2⟩
    · exact h
    · exact collaredChord_comm r _ _ ▸ h
    exfalso
    obtain ⟨h1, h2, h12⟩ := hend 0 hn c hc
    have hF := card_triangle hAB hgA hgB
    have hne : ∀ x ∈ rim ({A, B, v 0} : Finset V),
        x ∉ ({edgePoint A B a, edgePoint A B b} : Set (V → ℝ)) → x ∈ τ →
        discMap {A, B, v 0} (edgePoint A B t) ≠ discMap {A, B, v 0} x := fun x hx hxn hxτ e => by
      have he := injOn_discMap_rim hF (edgePoint_mem_rim hAB hgA hgB ht01) hx e
      rcases (hεU t ht).2 (he ▸ hxτ) with rfl | rfl
      exacts [hxn (Or.inl he.symm), hxn (Or.inr he.symm)]
    obtain ⟨hL1', hL2'⟩ := hL c ⟨hc, hc1, hc2⟩
    have hle := level_le_of_mem_collaredChord hAB hgA hgB hr hr1 ht01 hw1
      (norm_discMap_rim hF h1) (norm_discMap_rim hF h2)
      (fun e => h12 (injOn_discMap_rim hF h1 h2 e)) (hne _ h1 hc1 (hendτ c hc).1)
      (hne _ h2 hc2 (hendτ c hc).2) hL1' hL2' h
    change (1 - w) * sideLevel A B (v 0) a b t ≤ r * L at hle
    rw [← hℓeq t ht01] at hle
    have hlo := (hεU t ht).1
    have hcc0 : 0 < cc := by linarith [hcc]
    have hrt : r * cc ≤ r / ℓ (cl t) * ℓ t := by
      by_cases htab : t ∈ Icc a b
      · rw [hclid t htab, div_mul_cancel₀ _ (by linarith)]
        exact mul_le_of_le_one_right hr.le (by linarith [hcc])
      · have : ℓ (cl t) = 1 := by
          rcases not_and_or.1 htab with h | h <;> rw [not_le] at h
          · simp only [hcl, min_eq_right (h.le.trans hab.le), max_eq_left h.le, hℓeq a ha, hla]
          · simp only [hcl, min_eq_left h.le, max_eq_right hab.le, hℓeq b hb, hlb]
        rw [this, div_one]
        exact mul_le_mul_of_nonneg_left hlo.le hr.le
    have hwφ : r / ℓ (cl t) - δ ≤ 1 - w := by
      have := hw.2
      simp only [hφ] at this
      linarith
    have h3 := mul_le_mul_of_nonneg_right hwφ (by linarith : 0 ≤ ℓ t)
    have h4 := mul_le_mul_of_nonneg_left (hM t) hδ0.le
    have h5 : 0 < r * ((cc - L) / 2) := mul_pos hr (by linarith [hcc])
    rw [sub_mul] at h3
    linarith [mul_sub r cc L]
  · constructor
    · rintro ⟨t, ht, w, hw, hH, rfl⟩
      change t ∈ Ioo (a - ε) (b + ε) at ht
      change w ∈ Icc 0 (φ t + δ) at hw
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hw1 : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1, by linarith [hw.2, hφle t]⟩
      rw [discMap_collarPoint hAB hgA hgB ht01 hw1.2.le,
        mem_collaredChord_side_iff hAB hgA hgB ha hb hab hr hr1 ht01 hw1]
      rcases hH with ⟨h, hk⟩ | ⟨h, hk⟩
      · refine Or.inl ⟨h, ?_⟩
        rcases h with rfl | rfl
        exacts [hφends.1 ▸ hk, hφends.2 ▸ hk]
      · exact Or.inr ⟨h, hk.trans (hφab t h)⟩
    · intro h
      obtain ⟨t, ht, k, hk, he, hcase⟩ :=
        exists_collarPoint_of_mem_collaredChord hAB hgA hgB ha hb hab hr hr1 hp h
      refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, k, ⟨hk.1, ?_⟩, ?_, he⟩
      · change k ≤ φ t + δ
        rcases hcase with ⟨-, hk'⟩ | ⟨-, hk'⟩
        · linarith [hφge t]
        · linarith [hφab t ht]
      · rcases hcase with ⟨h', hk'⟩ | ⟨h', hk'⟩
        · refine Or.inl ⟨h', ?_⟩
          rcases h' with rfl | rfl
          exacts [hk'.trans hφends.1.ge, hk'.trans hφends.2.ge]
        · exact Or.inr ⟨h', hk'.trans (hφab t h').symm⟩

end EquivariantSphere

end
