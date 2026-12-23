/-
Markings of the circle by morphisms of a category.
-/
import Canon.Lemmas.Circle.Offset
import Canon.Lemmas.CategoryTheory.ArrowWord
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Markings of the circle

A marking of the circle by a category `C` has finitely many points, and an object of `C` on each
component of their complement.  A morphism labels each point, from the object just before it to
the object just after it in the orientation.

## Main definitions

* `BlobComplex.Circle.Marking C`: the markings.
* `BlobComplex.Circle.Marking.before`, `after`: the objects next to a point of the circle.
* `BlobComplex.Circle.Marking.segment`: the composite of the labels along a segment.
-/

open CategoryTheory Set UnitAddCircle

universe u v

noncomputable section

namespace BlobComplex.Circle

open Classical

/-- A **marking** of the oriented circle `ℝ/ℤ` by the objects of `C`: a finite set `points` and
an object on each component of its complement, that is a locally constant function there.  With
no points it is one object.  It is the part of a field on the circle other than the morphisms at
the points: the cells and the objects on the intervals.

See more: morrison-walker-blob-complex p.26
Convention: a marking is the cell decomposition of a field with its object labels; the morphism labels are not part of it but form the tensor factors of the marking in the space of fields, each along the orientation of `ℝ/ℤ` by increasing real numbers, as there is no involution to reverse one. -/
structure Marking (C : Type u) where
  /-- The marked points. -/
  points : Finset UnitAddCircle
  /-- The objects on the components of the complement. -/
  label : LocallyConstant ((↑points : Set UnitAddCircle)ᶜ : Set UnitAddCircle) C

namespace Marking

variable {C : Type u} (M : Marking C) {x y : UnitAddCircle} {s t : ℝ}

/-- The object at a point outside the marked points. -/
def at' (x : UnitAddCircle) (h : x ∉ M.points) : C :=
  M.label ⟨x, by simpa using h⟩

theorem at'_congr (h : x = y) (hx : x ∉ M.points) : M.at' x hx = M.at' y (h ▸ hx) := by
  subst h; rfl

/-- No marked point lies in the set `I` of offsets from `x`. -/
def Free (x : UnitAddCircle) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, x + (t : UnitAddCircle) ∉ M.points

theorem free_mono {I J : Set ℝ} (h : J ⊆ I) (hI : M.Free x I) : M.Free x J :=
  fun t ht => hI t (h ht)

/-- On an interval without marked points the object is constant. -/
theorem at'_eq_of_free {I : Set ℝ} (hI : IsPreconnected I) (h : M.Free x I) (hs : s ∈ I)
    (ht : t ∈ I) : M.at' (x + ↑s) (h s hs) = M.at' (x + ↑t) (h t ht) := by
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 hI
  have hc : Continuous fun u : I =>
      (⟨x + ((u : ℝ) : UnitAddCircle), by simpa using h u u.2⟩ :
        ((↑M.points : Set UnitAddCircle)ᶜ : Set UnitAddCircle)) :=
    ((continuous_add_coe x).comp continuous_subtype_val).subtype_mk _
  exact (M.label.isLocallyConstant.comp_continuous hc).apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩

/-- The distance from `x` to the next marked point, cut off at `1`. -/
def gapAfter (x : UnitAddCircle) : ℝ :=
  (insert 1 ((M.points.image (offset x)).filter fun t => 0 < t)).min' (Finset.insert_nonempty _ _)

theorem gapAfter_pos (x : UnitAddCircle) : 0 < M.gapAfter x := by
  rw [gapAfter, Finset.lt_min'_iff]
  simp +contextual

theorem gapAfter_le_one (x : UnitAddCircle) : M.gapAfter x ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem free_gapAfter (x : UnitAddCircle) : M.Free x (Ioo 0 (M.gapAfter x)) := fun t ht hp => by
  have h1 := M.gapAfter_le_one x
  have hm : t ∈ insert 1 ((M.points.image (offset x)).filter fun t => 0 < t) :=
    Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨_, hp, offset_add ht.1.le (by linarith [ht.2])⟩, ht.1⟩)
  exact absurd (Finset.min'_le _ _ hm) (not_le.2 ht.2)

/-- The distance to `x` from the previous marked point, cut off at `1`. -/
def gapBefore (x : UnitAddCircle) : ℝ :=
  (insert 1 ((M.points.image fun p => offset p x).filter fun t => 0 < t)).min'
    (Finset.insert_nonempty _ _)

theorem gapBefore_pos (x : UnitAddCircle) : 0 < M.gapBefore x := by
  rw [gapBefore, Finset.lt_min'_iff]
  simp +contextual

theorem gapBefore_le_one (x : UnitAddCircle) : M.gapBefore x ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem free_gapBefore (x : UnitAddCircle) : M.Free x (Ioo (-M.gapBefore x) 0) := fun t ht hp => by
  have h1 := M.gapBefore_le_one x
  have hm : -t ∈ insert 1 ((M.points.image fun p => offset p x).filter fun t => 0 < t) :=
    Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨_, hp, offset_eq (by linarith [ht.2]) (by linarith [ht.1])
        (by rw [add_coe_add, add_neg_cancel]; simp)⟩, by linarith [ht.2]⟩)
  have hle : M.gapBefore x ≤ -t := Finset.min'_le _ _ hm
  linarith [ht.1]

/-- The object on the component just after `x` in the orientation. -/
def after (x : UnitAddCircle) : C :=
  M.at' (x + ↑(M.gapAfter x / 2))
    (M.free_gapAfter x _ ⟨half_pos (M.gapAfter_pos x), half_lt_self (M.gapAfter_pos x)⟩)

/-- The object on the component just before `x` in the orientation. -/
def before (x : UnitAddCircle) : C :=
  M.at' (x + ↑(-(M.gapBefore x / 2))) (M.free_gapBefore x _
    ⟨by linarith [M.gapBefore_pos x], by linarith [M.gapBefore_pos x]⟩)

theorem after_eq (h : M.Free x (Ioo 0 s)) (ht : t ∈ Ioo 0 s) :
    M.after x = M.at' (x + ↑t) (h t ht) := by
  have hf : M.Free x (Ioo 0 (max s (M.gapAfter x))) := fun u hu => by
    rcases lt_max_iff.1 hu.2 with h' | h'
    · exact h u ⟨hu.1, h'⟩
    · exact M.free_gapAfter x u ⟨hu.1, h'⟩
  exact M.at'_eq_of_free isPreconnected_Ioo hf
    ⟨half_pos (M.gapAfter_pos x), lt_max_of_lt_right (half_lt_self (M.gapAfter_pos x))⟩
    ⟨ht.1, lt_max_of_lt_left ht.2⟩

theorem before_eq (h : M.Free x (Ioo (-s) 0)) (ht : t ∈ Ioo (-s) 0) :
    M.before x = M.at' (x + ↑t) (h t ht) := by
  have hg := M.gapBefore_pos x
  have hf : M.Free x (Ioo (-max s (M.gapBefore x)) 0) := fun u hu => by
    rcases lt_max_iff.1 (neg_lt.1 hu.1) with h' | h'
    · exact h u ⟨neg_lt.1 h', hu.2⟩
    · exact M.free_gapBefore x u ⟨neg_lt.1 h', hu.2⟩
  exact M.at'_eq_of_free isPreconnected_Ioo hf
    ⟨by linarith [le_max_right s (M.gapBefore x)], by linarith⟩
    ⟨by linarith [ht.1, le_max_left s (M.gapBefore x)], ht.2⟩

/-- Off the marked points the object after is the object there. -/
theorem after_of_notMem (h : x ∉ M.points) : M.after x = M.at' x h := by
  have hf : M.Free x (Ico 0 (M.gapAfter x)) := fun u hu => by
    rcases hu.1.lt_or_eq with h' | rfl
    · exact M.free_gapAfter x u ⟨h', hu.2⟩
    · simpa using h
  have e := M.at'_eq_of_free isPreconnected_Ico hf
    ⟨(half_pos (M.gapAfter_pos x)).le, half_lt_self (M.gapAfter_pos x)⟩
    ⟨le_rfl, M.gapAfter_pos x⟩
  exact e.trans (M.at'_congr (by simp) _)

/-- Off the marked points the object before is the object there. -/
theorem before_of_notMem (h : x ∉ M.points) : M.before x = M.at' x h := by
  have hg := M.gapBefore_pos x
  have hf : M.Free x (Ioc (-M.gapBefore x) 0) := fun u hu => by
    rcases hu.2.lt_or_eq with h' | rfl
    · exact M.free_gapBefore x u ⟨hu.1, h'⟩
    · simpa using h
  have e := M.at'_eq_of_free isPreconnected_Ioc hf
    (s := -(M.gapBefore x / 2)) ⟨by linarith, by linarith⟩
    (t := 0) ⟨by linarith, le_rfl⟩
  exact e.trans (M.at'_congr (by simp) _)

/-- The ends of an interval without marked points see the same object. -/
theorem after_eq_before {a b : ℝ} (hab : a < b) (h : M.Free x (Ioo a b)) :
    M.after (x + ↑a) = M.before (x + ↑b) := by
  have h₁ : M.Free (x + ↑a) (Ioo 0 (b - a)) := fun u hu => by
    rw [add_coe_add]; exact h _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h₂ : M.Free (x + ↑b) (Ioo (-(b - a)) 0) := fun u hu => by
    rw [add_coe_add]; exact h _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [M.after_eq h₁ (t := (b - a) / 2) ⟨by linarith, by linarith⟩,
    M.before_eq h₂ (t := -((b - a) / 2)) ⟨by linarith, by linarith⟩]
  exact M.at'_congr (by rw [add_coe_add, add_coe_add]; congr 2; ring) _

/-! ### Segments -/

/-- The offsets from `x` of the marked points in the segment of length `ℓ` from `x`, in the
order of the orientation. -/
def inner (x : UnitAddCircle) (ℓ : ℝ) : List ℝ :=
  ((M.points.image (offset x)).filter fun t => t < ℓ).sort

theorem mem_inner {ℓ : ℝ} : t ∈ M.inner x ℓ ↔ (∃ p ∈ M.points, offset x p = t) ∧ t < ℓ := by
  simp [inner]

theorem add_mem_points_of_mem_inner {ℓ : ℝ} (h : t ∈ M.inner x ℓ) :
    x + (t : UnitAddCircle) ∈ M.points := by
  obtain ⟨⟨p, hp, rfl⟩, -⟩ := M.mem_inner.1 h
  rwa [add_offset]

/-- The marked point with the `i`th offset. -/
def innerPoint (x : UnitAddCircle) (ℓ : ℝ) (i : Fin (M.inner x ℓ).length) : ↥M.points :=
  ⟨x + ↑((M.inner x ℓ).get i), M.add_mem_points_of_mem_inner ((M.inner x ℓ).get_mem i)⟩

theorem inner_get_pos {ℓ : ℝ} (hx : x ∉ M.points) (i : Fin (M.inner x ℓ).length) :
    0 < (M.inner x ℓ).get i := by
  obtain ⟨⟨p, hp, e⟩, -⟩ := M.mem_inner.1 ((M.inner x ℓ).get_mem i)
  rw [← e]
  exact offset_pos fun h => hx (h ▸ hp)

theorem inner_get_lt {ℓ : ℝ} (i : Fin (M.inner x ℓ).length) : (M.inner x ℓ).get i < ℓ :=
  (M.mem_inner.1 ((M.inner x ℓ).get_mem i)).2

theorem inner_strictMono (x : UnitAddCircle) (ℓ : ℝ) : StrictMono (M.inner x ℓ).get :=
  (Finset.sortedLT_sort _).strictMono_get

/-- A marked offset below the length is one of the offsets in the segment. -/
theorem exists_get_eq {ℓ : ℝ} (ht₀ : 0 ≤ t) (htℓ : t < ℓ) (hℓ : ℓ ≤ 1)
    (h : x + (t : UnitAddCircle) ∈ M.points) : ∃ i, (M.inner x ℓ).get i = t :=
  List.mem_iff_get.1 (M.mem_inner.2 ⟨⟨_, h, offset_add ht₀ (by linarith)⟩, htℓ⟩)

/-- The objects between consecutive marked points of a segment. -/
def stop (x : UnitAddCircle) (ℓ : ℝ) : Fin ((M.inner x ℓ).length + 1) → C :=
  Fin.cons (M.after x) fun i => M.after (M.innerPoint x ℓ i)

theorem stop_castSucc {ℓ : ℝ} (hx : x ∉ M.points) (hℓ : ℓ ≤ 1)
    (i : Fin (M.inner x ℓ).length) :
    M.stop x ℓ i.castSucc = M.before (M.innerPoint x ℓ i) := by
  obtain ⟨i, hi⟩ := i
  have hlt := M.inner_get_lt (x := x) (ℓ := ℓ) ⟨i, hi⟩
  cases i with
  | zero =>
    show M.after x = _
    have hpos := M.inner_get_pos hx (ℓ := ℓ) ⟨0, hi⟩
    have hf : M.Free x (Ioo 0 ((M.inner x ℓ).get ⟨0, hi⟩)) := fun u hu hp => by
      obtain ⟨j, hj⟩ := M.exists_get_eq hu.1.le (hu.2.trans hlt) hℓ hp
      have : (M.inner x ℓ).get ⟨0, hi⟩ ≤ (M.inner x ℓ).get j :=
        (M.inner_strictMono x ℓ).monotone (show (0 : ℕ) ≤ (j : ℕ) from Nat.zero_le _)
      linarith [hu.2]
    have e := M.after_eq_before hpos hf
    simpa [innerPoint] using e
  | succ i =>
    show M.after (M.innerPoint x ℓ ⟨i, by omega⟩) = _
    refine M.after_eq_before (M.inner_strictMono x ℓ (show (⟨i, by omega⟩ : Fin _) < ⟨i + 1, hi⟩
      from Nat.lt_succ_self i)) fun u hu hp => ?_
    have h0 := M.inner_get_pos hx (ℓ := ℓ) ⟨i, by omega⟩
    obtain ⟨j, hj⟩ := M.exists_get_eq (h0.trans hu.1).le (hu.2.trans hlt) hℓ hp
    have h1 : (⟨i, by omega⟩ : Fin _) < j := by
      rw [← (M.inner_strictMono x ℓ).lt_iff_lt, hj]; exact hu.1
    have h2 : j < (⟨i + 1, hi⟩ : Fin _) := by
      rw [← (M.inner_strictMono x ℓ).lt_iff_lt, hj]; exact hu.2
    simp only [Fin.lt_def] at h1 h2
    omega

theorem stop_last {ℓ : ℝ} (hx : x ∉ M.points) (h0 : 0 ≤ ℓ) (hℓ : ℓ < 1)
    (hy : x + (ℓ : UnitAddCircle) ∉ M.points) :
    M.stop x ℓ (Fin.last _) = M.after (x + ↑ℓ) := by
  rw [M.after_of_notMem hy, ← M.before_of_notMem hy]
  by_cases hr : (M.inner x ℓ).length = 0
  · have : (Fin.last (M.inner x ℓ).length) = 0 := Fin.ext hr
    rw [this]
    show M.after x = _
    rcases h0.lt_or_eq with h0 | rfl
    · have e := M.after_eq_before (x := x) h0 fun u hu hp => by
        obtain ⟨j, -⟩ := M.exists_get_eq hu.1.le hu.2 hℓ.le hp
        have := j.isLt
        omega
      simpa using e
    · rw [M.after_of_notMem hx, M.before_of_notMem hy]
      exact M.at'_congr (by simp) _
  · have hl : (Fin.last (M.inner x ℓ).length) =
        Fin.succ ⟨(M.inner x ℓ).length - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hl, stop, Fin.cons_succ]
    refine M.after_eq_before (M.inner_get_lt _) fun u hu hp => ?_
    obtain ⟨j, hj⟩ := M.exists_get_eq
      ((M.inner_get_pos hx _).trans hu.1).le hu.2 hℓ.le hp
    have h1 : (⟨(M.inner x ℓ).length - 1, by omega⟩ : Fin _) < j := by
      rw [← (M.inner_strictMono x ℓ).lt_iff_lt, hj]; exact hu.1
    have := j.isLt
    simp only [Fin.lt_def] at h1
    omega

variable [Category.{v} C]

/-- The labels of a marking: a morphism at each point, from the object before to the one
after. -/
abbrev Labels : Type v :=
  ∀ p : ↥M.points, M.before (p : UnitAddCircle) ⟶ M.after (p : UnitAddCircle)

/-- The composite of the labels along the segment of length `ℓ` from `x`, in the order of the
orientation; it is an identity if there is no marked point in it. -/
def segment (x : UnitAddCircle) (ℓ : ℝ) (hx : x ∉ M.points) (h0 : 0 ≤ ℓ) (hℓ : ℓ < 1)
    (hy : x + (ℓ : UnitAddCircle) ∉ M.points) (f : M.Labels) :
    M.after x ⟶ M.after (x + ↑ℓ) :=
  chainComp (M.stop x ℓ) (fun i => eqToHom (M.stop_castSucc hx hℓ.le i) ≫ f (M.innerPoint x ℓ i)) ≫
    eqToHom (M.stop_last hx h0 hℓ hy)

end Marking

end BlobComplex.Circle
