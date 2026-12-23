/-
Windows of the sketch of two fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapSketch.Windows
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsSketch.Models
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Beside

/-!
# Windows of the sketch of two fields

The sketch is cut below and above the crossing of its four lines and above its caps; its upper
window shows two caps side by side.

## Main results

* `DefectTQFT.FRS.isWindow_fieldsSketch`: the windows.
* `DefectTQFT.FRS.isShiftedCopy_fieldsSketch_true`: the caps in the upper window.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The heights at which the sketch of two fields is cut. -/
def fieldsLevels : Set ℝ :=
  {-3, 1 / 4, 7}

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]
  {U V U' V' : C} (F : Feet) (f : (U ⊗ A) ⊗ V ⟶ A) (g : (U' ⊗ A) ⊗ V' ⟶ A)

theorem isCut_fieldsSketch {a : ℝ} (ha : a ∈ fieldsLevels) :
    (fieldsSketch A F f g).IsCut a where
  ends := by
    rintro ⟨b, r⟩
    show (FieldsRibbon.levels (b, r)).1 ≠ a ∧ (FieldsRibbon.levels (b, r)).2 ≠ a
    simp only [fieldsLevels, mem_insert_iff, mem_singleton_iff] at ha
    cases r <;> simp only [FieldsRibbon.levels, CapRibbon.levels] <;>
      rcases ha with rfl | rfl | rfl <;> norm_num
  rects := by
    rintro ⟨b, c⟩
    show a ∉ Icc c.rect.2.1 c.rect.2.2
    simp only [fieldsLevels, mem_insert_iff, mem_singleton_iff] at ha
    cases c <;> simp only [CapCoupon.rect] <;> rcases ha with rfl | rfl | rfl <;> norm_num
  vertical := by
    rintro ⟨b, r⟩ h1 h2
    show FieldsRibbon.depth (b, r) a = 1 / 2 ∧ _
    simp only [fieldsLevels, mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | ha
    · change (FieldsRibbon.levels (b, r)).1 < -3 at h1
      have hs : ∀ᶠ y in 𝓝 (-3 : ℝ), smoothStep (-2) (-1) y = 0 ∧ r.place y = r.ends.1 :=
        mem_of_superset (Iio_mem_nhds (show (-3 : ℝ) < -2 by norm_num)) fun y hy =>
          ⟨smoothStep_of_le (by norm_num) (le_of_lt hy),
            r.place_of_le (le_trans (le_of_lt hy) (by norm_num))⟩
      have hd : ∀ᶠ y in 𝓝 (-3 : ℝ), FieldsRibbon.depth (b, r) y = 1 / 2 := hs.mono fun y hy => by
        cases b <;> cases r <;> simp only [FieldsRibbon.levels, CapRibbon.levels] at h1 <;>
          first
            | (exfalso; linarith)
            | simp [FieldsRibbon.depth, CapRibbon.depth, moveLift, hy.1]
      refine ⟨hd.self_of_nhds, (hs.and hd).mono fun y hy =>
        ⟨?_, hy.2.trans hd.self_of_nhds.symm⟩⟩
      show FieldsRibbon.place F (b, r) y = FieldsRibbon.place F (b, r) (-3)
      simp only [FieldsRibbon.place, hy.1.1, hy.1.2, hs.self_of_nhds.1, hs.self_of_nhds.2]
    · have hcap : a ∈ capLevels := by rcases ha with rfl | rfl <;> simp [capLevels]
      have hgt : -1 < a := by linarith [(capLevels_bounds hcap).1]
      obtain ⟨e1, e2⟩ := FieldsRibbon.eventually_of_gt F (b, r) hgt
      have h := r.eventually_still (capLevels_bounds hcap).2.2
      refine ⟨e2.eq_of_nhds.trans h.self_of_nhds.2, ((h.and e1).and e2).mono ?_⟩
      rintro y ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩
      refine ⟨?_, ?_⟩
      · show FieldsRibbon.place F (b, r) y = FieldsRibbon.place F (b, r) a
        rw [hy3, e1.eq_of_nhds]
        exact congrArg (capHalf b) hy1
      · show FieldsRibbon.depth (b, r) y = FieldsRibbon.depth (b, r) a
        rw [hy4, e2.eq_of_nhds]
        exact hy2.trans h.self_of_nhds.2.symm

theorem isWindow_fieldsSketch {a b : ℝ} (ha : a ∈ fieldsLevels) (hb : b ∈ fieldsLevels)
    (hab : a < b) : (fieldsSketch A F f g).IsWindow a b where
  lt := hab
  low := isCut_fieldsSketch A F f g ha
  high := isCut_fieldsSketch A F f g hb
  attached_start := by
    rintro ⟨s, r⟩ h1 -
    change a < (FieldsRibbon.levels (s, r)).1 at h1
    have ha' : -3 ≤ a := by
      simp only [fieldsLevels, mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl <;> norm_num
    rcases r.attached.1 with h | ⟨c, hc⟩
    · exfalso
      cases r <;> simp only [FieldsRibbon.levels, CapRibbon.levels] at h1 h <;> linarith
    · exact ⟨(s, c), List.mem_map.2 ⟨r, hc, rfl⟩⟩
  attached_finish := by
    rintro ⟨s, r⟩ - h2
    change (FieldsRibbon.levels (s, r)).2 < b at h2
    have hb' : b ≤ 7 := by
      simp only [fieldsLevels, mem_insert_iff, mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl <;> norm_num
    rcases r.attached.2 with h | ⟨c, hc⟩
    · exfalso
      rw [(FieldsRibbon.levels_eq (s, r)).1, h] at h2
      linarith
    · exact ⟨(s, c), List.mem_map.2 ⟨r, hc, rfl⟩⟩

/-- The upper window shows the left cap in the left half. -/
theorem isShiftedCopy_fieldsSketch_false :
    (fieldsSketch A F f g).IsShiftedCopy (capSketch A f) (fun r => (false, r)) (fun c => (false, c))
      0 (1 / 4) 7 where
  spans r := by
    refine ⟨?_, congrArg (min 7) (FieldsRibbon.levels_eq (false, r)).1⟩
    show max (1 / 4) (FieldsRibbon.levels (false, r)).1 = max (1 / 4) r.levels.1
    cases r <;> norm_num [FieldsRibbon.levels, CapRibbon.levels]
  colour r := by cases r <;> rfl
  curve r t ht := by
    obtain ⟨e1, e2⟩ :=
      FieldsRibbon.eventually_of_gt F (false, r) (show (-1 : ℝ) < t by linarith [ht.1])
    exact ⟨e1.trans (Eventually.of_forall fun y => by simp [capSketch, capHalf, capHalfStart]), e2⟩
  rect c := by simp [fieldsSketch, capSketch, capHalf, capHalfStart]
  morph c := by cases c <;> rfl

/-- The upper window shows the right cap in the right half. -/
theorem isShiftedCopy_fieldsSketch_true :
    (fieldsSketch A F f g).IsShiftedCopy (capSketch A g) (fun r => (true, r)) (fun c => (true, c))
      (1 / 2) (1 / 4) 7 where
  spans r := by
    refine ⟨?_, congrArg (min 7) (FieldsRibbon.levels_eq (true, r)).1⟩
    show max (1 / 4) (FieldsRibbon.levels (true, r)).1 = max (1 / 4) r.levels.1
    cases r <;> norm_num [FieldsRibbon.levels, CapRibbon.levels]
  colour r := by cases r <;> rfl
  curve r t ht := by
    obtain ⟨e1, e2⟩ :=
      FieldsRibbon.eventually_of_gt F (true, r) (show (-1 : ℝ) < t by linarith [ht.1])
    exact ⟨e1.trans (Eventually.of_forall fun y => by simp [capSketch, capHalf, capHalfStart]), e2⟩
  rect c := by simp [fieldsSketch, capSketch, capHalf, capHalfStart]
  morph c := by cases c <;> rfl

end DefectTQFT.FRS

end
