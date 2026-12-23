/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Grid.Rect
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Rectangles of a toroidal grid as subsets of the torus

The grid diagram lies on the torus `T = (ℝ / nℤ)²`, with the vertical circles `x = i` and the
horizontal circles `y = i`. Manolescu, Ozsváth, Szabó and Thurston take embedded rectangles in `T`
whose edges are arcs of these circles: the images of planar rectangles on which the projection to
`T` is injective. The rectangles of the library are exactly these subsets.

## Main results

* `Checks.GridRect.region_injective`, `Checks.GridRect.range_region`: the rectangles of the library
  are in bijection with the embedded rectangles of the torus.
-/

namespace Checks.GridRect

open Set Grid

variable {n : ℕ}

/-- The torus of a grid of size `n`. -/
abbrev Torus (n : ℕ) : Type := AddCircle (n : ℝ) × AddCircle (n : ℝ)

/-- The projection of the plane to the torus. -/
def proj (n : ℕ) (p : ℝ × ℝ) : Torus n := (p.1, p.2)

/-- A subset of the torus is an **embedded rectangle with edges on the grid circles** when it is the
injective image of a planar rectangle, the left and the right edge of which lie on vertical circles
and the lower and the upper one on horizontal circles. -/
def IsEmbeddedRectangle (R : Set (Torus n)) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ c < d ∧ InjOn (proj n) (Icc a b ×ˢ Icc c d) ∧
    R = proj n '' (Icc a b ×ˢ Icc c d) ∧
      (∃ i j k l : Fin n, (a : AddCircle (n : ℝ)) = ((i : ℕ) : ℝ) ∧
        (b : AddCircle (n : ℝ)) = ((j : ℕ) : ℝ) ∧ (c : AddCircle (n : ℝ)) = ((k : ℕ) : ℝ) ∧
          (d : AddCircle (n : ℝ)) = ((l : ℕ) : ℝ))

/-- The end of the arc that runs rightwards from the circle `i` to the circle `j`, in the line. -/
def arcEnd (i j : Fin n) : ℕ := if i < j then j else j + n

/-- The end of an arc lies behind its beginning. -/
theorem lt_arcEnd (i j : Fin n) : (i : ℕ) < arcEnd i j := by
  unfold arcEnd
  split <;> omega

/-- An arc between different circles does not go all the way round. -/
theorem arcEnd_lt {i j : Fin n} (h : i ≠ j) : arcEnd i j < i + n := by
  unfold arcEnd
  split <;> omega

/-- The arc of a circle of the grid from `i` to `j`, in the positive sense. -/
def arc (i j : Fin n) : Set (AddCircle (n : ℝ)) :=
  (fun s : ℝ => (s : AddCircle (n : ℝ))) '' Icc ((i : ℕ) : ℝ) (arcEnd i j)

/-- The subset of the torus that a rectangle of the library stands for. -/
def region (r : RectB n) : Set (Torus n) :=
  arc r.left r.right ×ˢ arc r.bottom r.top

/-- Two real numbers have the same class when they differ by a multiple of `n`. -/
theorem coe_eq_coe_iff {s t : ℝ} :
    (s : AddCircle (n : ℝ)) = t ↔ ∃ m : ℤ, t = s + m * n := by
  rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]
  exact exists_congr fun m => ⟨fun h => by linarith, fun h => by linarith⟩

/-- The real numbers over an arc. -/
theorem coe_mem_arc_iff {i j : Fin n} {s : ℝ} :
    (s : AddCircle (n : ℝ)) ∈ arc i j ↔
      ∃ m : ℤ, ((i : ℕ) : ℝ) ≤ s + m * n ∧ s + m * n ≤ arcEnd i j := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨m, rfl⟩ := coe_eq_coe_iff.1 h.symm
    exact ⟨m, ht⟩
  · rintro ⟨m, hm⟩
    exact ⟨s + m * n, hm, (coe_eq_coe_iff.2 ⟨m, rfl⟩).symm⟩

/-- A positive multiple of `n` is at least `n`. -/
theorem le_of_mul_pos {m : ℤ} (h : 0 < (m : ℝ) * n) : (n : ℝ) ≤ m * n := by
  have hm : 0 < (m : ℝ) := pos_of_mul_pos_left h n.cast_nonneg
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [n.cast_nonneg (α := ℝ)]

/-- Different members of `Fin n` are different modulo `n`. -/
theorem eq_of_eq_add_mul {i i' : Fin n} {m : ℤ} (h : ((i : ℕ) : ℤ) = (i' : ℕ) + m * n) :
    i = i' := by
  have h₁ := congrArg (· % (n : ℤ)) h
  simp only [Int.add_mul_emod_self_right] at h₁
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h₁
  exact Fin.ext (by omega)

/-- The start of an arc is the only grid point on it such that the arc does not go on before it. -/
theorem left_eq_of_arc_subset {i j i' j' : Fin n} (h' : i' ≠ j') (h : arc i j = arc i' j') :
    i = i' := by
  have h₀ : ((((i' : ℕ) : ℝ)) : AddCircle (n : ℝ)) ∈ arc i' j' :=
    coe_mem_arc_iff.2 ⟨0, by simp, by simpa using (lt_arcEnd i' j').le⟩
  rw [← h] at h₀
  obtain ⟨m, hm, hm'⟩ := coe_mem_arc_iff.1 h₀
  rcases hm.eq_or_lt with hm | hm
  · exact eq_of_eq_add_mul (m := m) (by exact_mod_cast hm)
  have hm₁ : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) + m * n := by exact_mod_cast hm
  have h₁ : ((((i' : ℕ) : ℝ) - 1 / 2 : ℝ) : AddCircle (n : ℝ)) ∈ arc i j :=
    coe_mem_arc_iff.2 ⟨m, by linarith, by linarith⟩
  rw [h] at h₁
  obtain ⟨q, hq, hq'⟩ := coe_mem_arc_iff.1 h₁
  have h₂ := le_of_mul_pos (n := n) (m := q) (by linarith)
  have h₃ : (arcEnd i' j' : ℝ) + 1 ≤ (i' : ℕ) + n := by exact_mod_cast arcEnd_lt h'
  linarith

/-- The end of an arc lies on its second circle. -/
theorem exists_arcEnd_eq (i j : Fin n) : ∃ m : ℤ, (arcEnd i j : ℤ) = (j : ℕ) + m * n := by
  unfold arcEnd
  split
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- An arc determines its end. -/
theorem right_eq_of_arc_subset {i j i' j' : Fin n} (h' : i' ≠ j') (h : arc i j = arc i' j') :
    j = j' := by
  have h₀ : ((arcEnd i' j' : ℝ) : AddCircle (n : ℝ)) ∈ arc i' j' :=
    coe_mem_arc_iff.2 ⟨0, by simpa using (lt_arcEnd i' j').le, by simp⟩
  rw [← h] at h₀
  obtain ⟨m, hm, hm'⟩ := coe_mem_arc_iff.1 h₀
  rcases hm'.eq_or_lt with hm' | hm'
  · obtain ⟨q, hq⟩ := exists_arcEnd_eq i j
    obtain ⟨q', hq'⟩ := exists_arcEnd_eq i' j'
    have e : (arcEnd i' j' : ℤ) + m * n = arcEnd i j := by exact_mod_cast hm'
    exact eq_of_eq_add_mul (m := q' + m - q) (by linarith)
  have hm₁ : (arcEnd i' j' : ℝ) + m * n + 1 ≤ arcEnd i j := by exact_mod_cast hm'
  have h₁ : (((arcEnd i' j' : ℝ) + 1 / 2 : ℝ) : AddCircle (n : ℝ)) ∈ arc i j :=
    coe_mem_arc_iff.2 ⟨m, by linarith, by linarith⟩
  rw [h] at h₁
  obtain ⟨q, hq, hq'⟩ := coe_mem_arc_iff.1 h₁
  have h₂ := le_of_mul_pos (n := n) (m := -q) (by push_cast; linarith)
  have h₃ : (arcEnd i' j' : ℝ) + 1 ≤ (i' : ℕ) + n := by exact_mod_cast arcEnd_lt h'
  push_cast at h₂
  linarith

/-- An arc has points. -/
theorem arc_nonempty (i j : Fin n) : (arc i j).Nonempty :=
  ⟨_, ((i : ℕ) : ℝ), ⟨le_rfl, by exact_mod_cast (lt_arcEnd i j).le⟩, rfl⟩

/-- **Different rectangles of the library are different subsets of the torus.** -/
theorem region_injective : Function.Injective (region : RectB n → Set (Torus n)) := by
  intro r r' h
  obtain ⟨h₁, h₂⟩ := (prod_eq_prod_iff_of_nonempty
    ((arc_nonempty r.left r.right).prod (arc_nonempty r.bottom r.top))).1 h
  obtain ⟨a, b, c, d, hab, hcd⟩ := r
  obtain ⟨a', b', c', d', hab', hcd'⟩ := r'
  obtain rfl := left_eq_of_arc_subset hab' h₁
  obtain rfl := right_eq_of_arc_subset hab' h₁
  obtain rfl := left_eq_of_arc_subset hcd' h₂
  obtain rfl := right_eq_of_arc_subset hcd' h₂
  rfl

/-- The subset of a rectangle is the image of a rectangle of the plane. -/
theorem region_eq (r : RectB n) : region r = proj n ''
    (Icc ((r.left : ℕ) : ℝ) (arcEnd r.left r.right) ×ˢ
      Icc ((r.bottom : ℕ) : ℝ) (arcEnd r.bottom r.top)) :=
  (prodMap_image_prod _ _ _ _).symm

/-- The projection is injective on a rectangle with sides shorter than `n`. -/
theorem injOn_proj {a b c d : ℝ} (hab : b < a + n) (hcd : d < c + n) :
    InjOn (proj n) (Icc a b ×ˢ Icc c d) := by
  have key {a b s t : ℝ} (h : b < a + n) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
      (hst : (s : AddCircle (n : ℝ)) = t) : s = t := by
    obtain ⟨m, rfl⟩ := coe_eq_coe_iff.1 hst
    obtain hm | hm | hm := lt_trichotomy ((m : ℝ) * n) 0
    · have := le_of_mul_pos (n := n) (m := -m) (by push_cast; linarith)
      push_cast at this
      linarith [hs.1, hs.2, ht.1, ht.2]
    · rw [hm, add_zero]
    · linarith [hs.1, hs.2, ht.1, ht.2, le_of_mul_pos hm]
  rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ h
  exact Prod.ext (key hab hs hs' (congrArg Prod.fst h)) (key hcd ht ht' (congrArg Prod.snd h))

/-- An arc of the torus that is embedded and ends on grid circles is an arc of the library. -/
theorem exists_arc_eq {a b : ℝ} (hab : a < b) (h : b < a + n) {i j : Fin n}
    (hi : (a : AddCircle (n : ℝ)) = ((i : ℕ) : ℝ)) (hj : (b : AddCircle (n : ℝ)) = ((j : ℕ) : ℝ)) :
    i ≠ j ∧ (fun s : ℝ => (s : AddCircle (n : ℝ))) '' Icc a b = arc i j := by
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨m, rfl⟩ := coe_eq_coe_iff.1 (hi.trans hj.symm)
    linarith [le_of_mul_pos (n := n) (m := m) (by linarith)]
  obtain ⟨m, hm⟩ := coe_eq_coe_iff.1 hi
  obtain ⟨q, hq⟩ := coe_eq_coe_iff.1 hj
  obtain ⟨q', hq'⟩ := exists_arcEnd_eq i j
  have hq' : (arcEnd i j : ℝ) = (j : ℕ) + q' * n := by exact_mod_cast hq'
  have h₁ : ((i : ℕ) : ℝ) < arcEnd i j := by exact_mod_cast lt_arcEnd i j
  have h₂ : (arcEnd i j : ℝ) < (i : ℕ) + n := by exact_mod_cast arcEnd_lt hij
  have hb : b + m * n = arcEnd i j := by
    have e : (arcEnd i j : ℝ) - (b + m * n) = ((q + q' - m : ℤ) : ℝ) * n := by
      push_cast
      linarith
    obtain hr | hr | hr := lt_trichotomy (((q + q' - m : ℤ) : ℝ) * n) 0
    · have := le_of_mul_pos (n := n) (m := -(q + q' - m)) (by push_cast at hr ⊢; linarith)
      push_cast at this e
      linarith
    · linarith
    · linarith [le_of_mul_pos hr]
  refine ⟨hij, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact coe_mem_arc_iff.2 ⟨m, by linarith [hs.1], by linarith [hs.2]⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s - m * n, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      coe_eq_coe_iff.2 ⟨m, (sub_add_cancel _ _).symm⟩⟩

/-- **The rectangles of the library are the embedded rectangles of the torus** with edges on the
grid circles. -/
theorem range_region : range (region : RectB n → Set (Torus n)) = {R | IsEmbeddedRectangle R} := by
  ext R
  constructor
  · rintro ⟨r, rfl⟩
    have end_eq (i j : Fin n) : ((arcEnd i j : ℝ) : AddCircle (n : ℝ)) = ((j : ℕ) : ℝ) := by
      obtain ⟨m, hm⟩ := exists_arcEnd_eq i j
      exact (coe_eq_coe_iff.2 ⟨m, by exact_mod_cast hm⟩).symm
    refine ⟨_, _, _, _, by exact_mod_cast lt_arcEnd r.left r.right,
      by exact_mod_cast lt_arcEnd r.bottom r.top, injOn_proj ?_ ?_, region_eq r,
      r.left, r.right, r.bottom, r.top, rfl, end_eq _ _, rfl, end_eq _ _⟩
    · exact_mod_cast arcEnd_lt r.left_ne_right
    · exact_mod_cast arcEnd_lt r.bottom_ne_top
  · rintro ⟨a, b, c, d, hab, hcd, hinj, rfl, i, j, k, l, hi, hj, hk, hl⟩
    have hb : b < a + n := by
      by_contra! h
      have := @hinj (a, c) ⟨⟨le_rfl, hab.le⟩, le_rfl, hcd.le⟩ (a + n, c)
        ⟨⟨le_add_of_nonneg_right n.cast_nonneg, h⟩, le_rfl, hcd.le⟩
        (Prod.ext (coe_eq_coe_iff.2 ⟨1, by simp⟩) rfl)
      have hn : (n : ℝ) = 0 := by simpa using congrArg Prod.fst this
      exact i.pos.ne' (by exact_mod_cast hn)
    have hd : d < c + n := by
      by_contra! h
      have := @hinj (a, c) ⟨⟨le_rfl, hab.le⟩, le_rfl, hcd.le⟩ (a, c + n)
        ⟨⟨le_rfl, hab.le⟩, le_add_of_nonneg_right n.cast_nonneg, h⟩
        (Prod.ext rfl (coe_eq_coe_iff.2 ⟨1, by simp⟩))
      have hn : (n : ℝ) = 0 := by simpa using congrArg Prod.snd this
      exact i.pos.ne' (by exact_mod_cast hn)
    obtain ⟨hij, e₁⟩ := exists_arc_eq hab hb hi hj
    obtain ⟨hkl, e₂⟩ := exists_arc_eq hcd hd hk hl
    refine ⟨⟨i, j, k, l, hij, hkl⟩, ?_⟩
    rw [region, ← e₁, ← e₂]
    exact (prodMap_image_prod _ _ _ _).symm

end Checks.GridRect
