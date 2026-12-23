/-
Cuts of the sketch of the sphere with two bulk insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Sketch

/-!
# Cuts of the sketch of the two-point sphere

Outside three short intervals, on which columns and second ribbons of pairs cross, everything lies
in the plane of the centres. The sketch is cut between any two of its events.

## Main results

* `DefectTQFT.FRS.SphereSketch.depth_eq_half`: where the ribbons lie in the plane.
* `DefectTQFT.FRS.SphereSketch.isCut_sketch`, `DefectTQFT.FRS.SphereSketch.isWindow_sketch`: the
  cuts and the windows between them.
-/

open CategoryTheory MonoidalCategory Set Real Filter
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

/-- The levels of the cuts: below everything; after each cap; after the crossing of the columns;
for each pole after the pair, the crossing of its second ribbon and the field; after each edge. -/
def levels : Set ℝ :=
  {-6, -(22 / 5), -(16 / 5), -2, -(3 / 2), -(13 / 10), -(7 / 10), 19 / 40, 7 / 10, 13 / 10, 8 / 5,
    19 / 10}

/-- The levels keep clear of the intervals on which ribbons move. -/
theorem levels_gaps {a : ℝ} (ha : a ∈ levels) :
    (a < -(13 / 5) ∨ -(12 / 5) < a) ∧
      (∀ b, a < poleLevel b + scale → a < poleLevel b - 1 / 5) ∧
      (∀ b, a < poleLevel b - 9 / 20 ∨ poleLevel b - 7 / 20 < a) ∧
      (poleLevel false + 2 * scale < a → -(4 / 5) < a) := by
  simp only [levels, mem_insert_iff, mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Bool.forall_bool, poleLevel, scale, Bool.false_eq_true, if_false, if_true] <;>
    norm_num

/-- Below the crossing at the bottom the lift on the columns is their height. -/
theorem lift_bottomPlace (b above : Bool) {Z : ℝ} (h : Z ≤ -(13 / 5)) :
    lift (bottomPlace b above) Z = level above (segment b Z) := by
  have hε : scale = 1 / 100 := rfl
  have hg : ∀ b', segment b' Z ≤ -1 := fun b' => segment_le_iff.2 (h.trans (by
    cases b' <;> norm_num [poleLevel, hε]))
  have hw : ∀ b', 2 / 5 * (scale * gap (segment b' Z)) = 1 / 250 := fun b' => by
    rw [gap_of_le ((hg b').trans (by norm_num)), hε]
    norm_num
  have own : poleLift b (bottomPlace b above) Z = level above (segment b Z) := by
    rw [← columnPlace_of_le b above h]
    refine poleLift_column b above ?_
    rw [hw, columnPlace_of_le b _ h, columnPlace_of_le b _ h]
    cases b <;> cases above <;> norm_num [bottomPlace, hε]
  have other : poleLift (!b) (bottomPlace b above) Z = 0 := poleLift_eq_zero fun a => by
    rw [hw, columnPlace_of_le _ _ h]
    cases b <;> cases above <;> cases a <;> norm_num [bottomPlace, hε]
  have hsum : poleLift true (bottomPlace b above) Z + poleLift false (bottomPlace b above) Z =
      level above (segment b Z) := by
    cases b <;> simp only [Bool.not_false, Bool.not_true] at other <;> rw [own, other] <;> simp
  rw [lift, hsum, level_of_le above (hg b)]
  cases above
  · rw [smoothStep_of_ge (by norm_num) (show -(63 / 10 : ℝ) ≤ bottomPlace b false by
      cases b <;> norm_num [bottomPlace, hε])]
    simp [side]
    ring
  · rw [smoothStep_of_le (by norm_num) (show bottomPlace b true ≤ -(13 / 2 : ℝ) by
      cases b <;> norm_num [bottomPlace])]
    simp [side]
    ring

/-- **Where nothing crosses the ribbons lie in the plane of the centres.** -/
theorem depth_eq_half (r : Ribbon) {Z : ℝ} (h : Z ∈ Icc r.ends.1 r.ends.2)
    (h₁ : Z ≤ -(13 / 5) ∨ -(12 / 5) ≤ Z)
    (h₂ : ∀ b, Z ≤ poleLevel b - 9 / 20 ∨ poleLevel b - 7 / 20 ≤ Z) : r.depth Z = 1 / 2 := by
  suffices hl : lift (r.place Z) Z = r.elevation Z by simp [Ribbon.depth, drawDepth, hl]
  have hε : scale = 1 / 100 := rfl
  rcases r with ⟨b, above⟩ | b | b | b <;> simp only [Ribbon.ends, mem_Icc] at h
  · rcases h₁ with hZ | hZ
    · simp only [Ribbon.place, Ribbon.elevation]
      rw [columnPlace_of_le b above hZ]
      exact lift_bottomPlace b above hZ
    · exact Ribbon.column_lift b above hZ
  · exact lift_middle b (by linarith [h.1]) (by linarith [h.2])
  · rcases h₂ b with hZ | hZ
    · exact Ribbon.leg_lift_of_le b (by linarith [h.1]) hZ
    · exact Ribbon.leg_lift_of_ge b hZ
  · exact Ribbon.out_lift b (by linarith [h.1])

/-- At the levels of the cuts the ribbons stand still. -/
theorem eventually_place (r : Ribbon) {a : ℝ} (ha : a ∈ levels) (h₁ : r.ends.1 < a)
    (h₂ : a < r.ends.2) : ∀ᶠ Z in 𝓝 a, r.place Z = r.place a := by
  obtain ⟨g1, g2, g3, g4⟩ := levels_gaps ha
  have hε : scale = 1 / 100 := rfl
  rcases r with ⟨b, above⟩ | b | b | b <;> simp only [Ribbon.place]
  · rcases g1 with h | h
    · filter_upwards [Iio_mem_nhds h] with Z hZ
      rw [columnPlace_of_le b above (le_of_lt hZ), columnPlace_of_le b above h.le]
    · have hb : a < poleLevel b - 1 / 5 := g2 b (by
        cases above <;> simp only [Ribbon.ends] at h₂ <;> exact h₂)
      filter_upwards [Ioo_mem_nhds h hb] with Z hZ
      rw [Rect.column_stand b above hZ.1.le hZ.2.le, Rect.column_stand b above h.le hb.le]
  · have hb : a < poleLevel b - 1 / 5 := g2 b (by simpa [Ribbon.ends] using h₂)
    filter_upwards [Iio_mem_nhds hb] with Z hZ
    rw [middlePlace_of_le b (le_of_lt hZ), middlePlace_of_le b hb.le]
  · rcases g3 b with h | h
    · filter_upwards [Iio_mem_nhds h] with Z hZ
      rw [legPlace_of_le b (le_of_lt hZ), legPlace_of_le b h.le]
    · filter_upwards [Ioi_mem_nhds h] with Z hZ
      rw [legPlace_of_ge b (le_of_lt hZ), legPlace_of_ge b h.le]
  · cases b
    · have h := g4 (by simpa [Ribbon.ends] using h₁)
      filter_upwards [Ioi_mem_nhds h] with Z hZ
      rw [outPlace_south_of_ge (le_of_lt hZ), outPlace_south_of_ge h.le]
    · exact .of_forall fun Z => by rw [outPlace_north, outPlace_north]

theorem Ribbon.attached (r : Ribbon) :
    (∃ c : Rect, r ∈ c.above) ∧ ∃ c : Rect, r ∈ c.below := by
  rcases r with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    exact ⟨by decide, by decide⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]
  {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (a : 𝟙_ C ⟶ l true ⊗ l false)
  (c : 𝟙_ C ⟶ r true ⊗ r false)

/-- **The sketch is cut at the levels.** -/
theorem isCut_sketch {t : ℝ} (ht : t ∈ levels) : (sketch A φ a c).IsCut t where
  ends s := by
    change s.ends.1 ≠ t ∧ s.ends.2 ≠ t
    simp only [levels, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases s with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      norm_num [Ribbon.ends, poleLevel, scale]
  rects k := by
    change t ∉ Icc k.sides.2.1 k.sides.2.2
    simp only [levels, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      norm_num [Rect.sides, poleLevel, scale]
  vertical s h₁ h₂ := by
    change s.ends.1 < t at h₁
    change t < s.ends.2 at h₂
    show s.depth t = 1 / 2 ∧
      ∀ᶠ Z in 𝓝 t, screen (s.place Z) = screen (s.place t) ∧ s.depth Z = s.depth t
    obtain ⟨g1, -, g3, -⟩ := levels_gaps ht
    have hnear : ∀ᶠ Z in 𝓝 t, (Z ≤ -(13 / 5) ∨ -(12 / 5) ≤ Z) ∧
        ∀ b, Z ≤ poleLevel b - 9 / 20 ∨ poleLevel b - 7 / 20 ≤ Z := by
      refine (g1.elim (fun h => (eventually_le_nhds h).mono fun _ => Or.inl)
        fun h => (eventually_ge_nhds h).mono fun _ => Or.inr).and (eventually_all.2 fun b => ?_)
      exact (g3 b).elim (fun h => (eventually_le_nhds h).mono fun _ => Or.inl)
        fun h => (eventually_ge_nhds h).mono fun _ => Or.inr
    have hd : ∀ᶠ Z in 𝓝 t, s.depth Z = 1 / 2 := by
      filter_upwards [hnear, Icc_mem_nhds h₁ h₂] with Z hZ hI
      exact depth_eq_half s hI hZ.1 hZ.2
    exact ⟨hd.self_of_nhds, (hd.and (eventually_place s ht h₁ h₂)).mono fun Z hZ =>
      ⟨by rw [hZ.2], hZ.1.trans hd.self_of_nhds.symm⟩⟩

/-- **The windows between the levels.** -/
theorem isWindow_sketch {t t' : ℝ} (ht : t ∈ levels) (ht' : t' ∈ levels) (h : t < t') :
    (sketch A φ a c).IsWindow t t' where
  lt := h
  low := isCut_sketch A φ a c ht
  high := isCut_sketch A φ a c ht'
  attached_start s _ _ := s.attached.1
  attached_finish s _ _ := s.attached.2

end DefectTQFT.FRS.SphereSketch

end
