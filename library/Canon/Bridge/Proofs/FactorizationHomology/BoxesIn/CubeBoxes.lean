import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.KeptSpaces
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Boxes in disjoint cubes

Several copies of `ℝⁿ` are disjoint cubes in `ℝⁿ`: the copy `i` becomes the cube with sides
`(2 i, 2 i + 1)`. The boxes of a copy become the boxes in its cube, and hyperplanes perpendicular
to the axes become such hyperplanes.

## Main definitions

* `FactorizationHomology.slab`: the line as an interval `(2 i, 2 i + 1)`.
* `FactorizationHomology.cubeBox`: boxes in a copy as boxes in the cube.
* `FactorizationHomology.cubeMarks`: the hyperplanes of two copies.

## Main results

* `FactorizationHomology.cubeBox_le_cubeBox_iff`, `FactorizationHomology.exists_cubeBox_eq_of_le`:
  inclusions of boxes in cubes.
* `FactorizationHomology.meets_cubeBox_iff`: flats that boxes in cubes meet.
-/

open Set

noncomputable section

namespace FactorizationHomology

/-- The line as the interval `(2 i, 2 i + 1)`. -/
def slab (i : ℕ) (t : ℝ) : ℝ :=
  2 * i + Real.sigmoid t

theorem strictMono_slab (i : ℕ) : StrictMono (slab i) := fun _ _ h =>
  (add_lt_add_iff_left _).2 (Real.sigmoid_lt h)

theorem lt_slab (i : ℕ) (t : ℝ) : 2 * i < slab i t :=
  lt_add_of_pos_right _ (Real.sigmoid_pos t)

theorem slab_lt (i : ℕ) (t : ℝ) : slab i t < 2 * i + 1 :=
  (add_lt_add_iff_left _).2 (Real.sigmoid_lt_one t)

theorem range_slab (i : ℕ) : range (slab i) = Ioo (2 * i : ℝ) (2 * i + 1) := by
  refine (range_comp (fun t : ℝ => 2 * i + t) Real.sigmoid).trans ?_
  rw [Real.range_sigmoid, image_const_add_Ioo, add_zero]

theorem image_slab_Ioo (i : ℕ) (a b : ℝ) : slab i '' Ioo a b = Ioo (slab i a) (slab i b) := by
  refine (strictMono_slab i).image_Ioo_subset.antisymm fun t ht => ?_
  obtain ⟨s, rfl⟩ : t ∈ range (slab i) := range_slab i ▸
    ⟨(lt_slab i a).trans ht.1, ht.2.trans (slab_lt i b)⟩
  exact ⟨s, ⟨(strictMono_slab i).lt_iff_lt.1 ht.1, (strictMono_slab i).lt_iff_lt.1 ht.2⟩, rfl⟩

/-- Points of two intervals `(2 i, 2 i + 1)` that lie between each other are in the same one. -/
theorem eq_of_slab_le_slab {i j : ℕ} {a b c : ℝ} (h : slab j a ≤ slab i b)
    (h' : slab i b ≤ slab j c) : i = j := by
  have h₁ := (lt_slab j a).trans_le (h.trans (slab_lt i b).le)
  have h₂ := (lt_slab i b).trans_le (h'.trans (slab_lt j c).le)
  norm_cast at h₁ h₂
  omega

variable {n : ℕ}

/-- A box in the copy `i` as a box in the cube `i`. -/
def cubeBox (i : ℕ) (b : RnBox n) : RnBox n :=
  .ofEnds (fun d => slab i (b.lo d)) (fun d => slab i (b.hi d)) fun d =>
    strictMono_slab i (b.lo_lt_hi d)

theorem set_cubeBox (i : ℕ) (b : RnBox n) :
    (cubeBox i b).set = (fun x d => slab i (x d)) '' b.set := by
  ext y
  simp only [RnBox.set, cubeBox, RnBox.lo_ofEnds, RnBox.hi_ofEnds, ← image_slab_Ioo]
  constructor
  · intro hy
    choose x hx e using fun d => hy d trivial
    exact ⟨x, fun d _ => hx d, funext e⟩
  · rintro ⟨x, hx, rfl⟩ d -
    exact ⟨_, hx d trivial, rfl⟩

/-- Boxes in different cubes are disjoint. -/
theorem eq_of_mem_cubeBox (hn : 1 ≤ n) {i j : ℕ} {b c : RnBox n} {y : Fin n → ℝ}
    (hy : y ∈ (cubeBox i b).set) (hy' : y ∈ (cubeBox j c).set) : i = j := by
  rw [set_cubeBox] at hy hy'
  obtain ⟨x, -, rfl⟩ := hy
  obtain ⟨z, -, hz⟩ := hy'
  have h := congrFun hz ⟨0, hn⟩
  exact eq_of_slab_le_slab h.le h.ge

theorem cubeBox_le_cubeBox_iff (hn : 1 ≤ n) {i j : ℕ} {b c : RnBox n} :
    cubeBox i b ≤ cubeBox j c ↔ i = j ∧ b ≤ c := by
  simp only [RnBox.le_iff, cubeBox, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
  constructor
  · intro h
    obtain rfl := eq_of_slab_le_slab (h ⟨0, hn⟩).1 (((strictMono_slab i).monotone
      (b.lo_lt_hi _).le).trans (h ⟨0, hn⟩).2)
    exact ⟨rfl, fun d => ⟨(strictMono_slab i).le_iff_le.1 (h d).1,
      (strictMono_slab i).le_iff_le.1 (h d).2⟩⟩
  · rintro ⟨rfl, h⟩ d
    exact ⟨(strictMono_slab i).monotone (h d).1, (strictMono_slab i).monotone (h d).2⟩

/-- The boxes in a box of a cube are boxes of this cube. -/
theorem exists_cubeBox_eq_of_le {i : ℕ} {b c : RnBox n} (h : c ≤ cubeBox i b) :
    ∃ a ≤ b, cubeBox i a = c := by
  simp only [RnBox.le_iff, cubeBox, RnBox.lo_ofEnds, RnBox.hi_ofEnds] at h
  have key (d : Fin n) (t : ℝ) (h₁ : c.lo d ≤ t) (h₂ : t ≤ c.hi d) : ∃ s, slab i s = t := by
    rw [← mem_range, range_slab]
    exact ⟨(lt_slab i _).trans_le ((h d).1.trans h₁), (h₂.trans (h d).2).trans_lt (slab_lt i _)⟩
  choose l hl using fun d => key d (c.lo d) le_rfl (c.lo_lt_hi d).le
  choose u hu using fun d => key d (c.hi d) (c.lo_lt_hi d).le le_rfl
  refine ⟨.ofEnds l u fun d => (strictMono_slab i).lt_iff_lt.1 ?_, fun d => ?_, ?_⟩
  · rw [hl, hu]
    exact c.lo_lt_hi d
  · rw [RnBox.lo_ofEnds, RnBox.hi_ofEnds]
    exact ⟨(strictMono_slab i).le_iff_le.1 ((h d).1.trans_eq (hl d).symm),
      (strictMono_slab i).le_iff_le.1 ((hu d).trans_le (h d).2)⟩
  · ext d
    · simp [cubeBox, hl]
    · simp [cubeBox, hu]

/-- The hyperplanes of two copies of `ℝⁿ`, in the cubes. -/
def cubeMarks (S : Fin n → Finset ℝ) (d : Fin n) : Finset ℝ :=
  letI := Classical.decEq ℝ
  (S d).image (slab 0) ∪ (S d).image (slab 1)

theorem exists_of_mem_cubeMarks {S : Fin n → Finset ℝ} {i : ℕ} {b : RnBox n} {d : Fin n} {s : ℝ}
    (hs : s ∈ cubeMarks S d) (h₁ : (cubeBox i b).lo d < s) (h₂ : s < (cubeBox i b).hi d) :
    ∃ t ∈ S d, slab i t = s ∧ b.lo d < t ∧ t < b.hi d := by
  classical
  rw [cubeBox, RnBox.lo_ofEnds] at h₁
  rw [cubeBox, RnBox.hi_ofEnds] at h₂
  obtain ⟨j, t, ht, rfl⟩ : ∃ j, ∃ t ∈ S d, slab j t = s := by
    rcases Finset.mem_union.1 hs with hs | hs
    all_goals exact ⟨_, Finset.mem_image.1 hs⟩
  obtain rfl := eq_of_slab_le_slab h₁.le h₂.le
  exact ⟨t, ht, rfl, (strictMono_slab _).lt_iff_lt.1 h₁, (strictMono_slab _).lt_iff_lt.1 h₂⟩

theorem meets_cubeBox_iff {S : Fin n → Finset ℝ} {T : Set (Fin n)} {i : ℕ} (hi : i < 2)
    {b : RnBox n} : (cubeBox i b).Meets (cubeMarks S) T ↔ b.Meets S T := by
  classical
  refine forall₂_congr fun d _ => ⟨fun ⟨s, hs, h₁, h₂⟩ => ?_, fun ⟨t, ht, h₁, h₂⟩ => ?_⟩
  · obtain ⟨t, ht, -, h⟩ := exists_of_mem_cubeMarks hs h₁ h₂
    exact ⟨t, ht, h⟩
  · simp only [cubeBox, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
    refine ⟨slab i t, ?_, strictMono_slab i h₁, strictMono_slab i h₂⟩
    interval_cases i
    exacts [Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)]

theorem RnBox.MeetsOnce.cubeBox {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))} {b : RnBox n}
    (hb : b.MeetsOnce S 𝒯) {i : ℕ} (hi : i < 2) : (cubeBox i b).MeetsOnce (cubeMarks S) 𝒯 :=
  fun T hT h d hd s hs s' hs' h₁ h₂ h₁' h₂' => by
    obtain ⟨t, ht, rfl, ht₁, ht₂⟩ := exists_of_mem_cubeMarks hs h₁ h₂
    obtain ⟨t', ht', rfl, ht₁', ht₂'⟩ := exists_of_mem_cubeMarks hs' h₁' h₂'
    rw [hb T hT ((meets_cubeBox_iff hi).1 h) d hd t ht t' ht' ht₁ ht₂ ht₁' ht₂']

end FactorizationHomology
