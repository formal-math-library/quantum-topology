/-
Fields on the circle and their evaluation along an arc.
-/
import Canon.BlobComplex.Circle.Marking
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Fields on the circle and evaluation along an arc

A field on an arc with given objects at its ends is a formal linear combination of markings
labelled by morphisms of a `k`-linear category; evaluation sends a marking to the composite of its
labels.  As the composite is linear in each label, a field on the circle is taken as a linear
combination of markings that is linear in each label.

## Main definitions

* `BlobComplex.Circle.Arc`: the arcs.
* `BlobComplex.Circle.ArcMarking J a b`: the markings of an arc, labelled by morphisms.
* `BlobComplex.Circle.Fields k C`: the space of fields.
* `BlobComplex.Circle.evaluate k J a b`: evaluation of the fields on the arc `J`.
* `BlobComplex.Circle.evaluateWithin k J`: evaluation applied to the part in `J` of a field on
  the circle.
-/

open CategoryTheory Function TensorProduct DirectSum UnitAddCircle
open CategoryTheory.ArrowWord (mk)

universe u v w

noncomputable section

namespace BlobComplex.Circle

open Classical

/-- An **arc** of the oriented circle `ℝ/ℤ`: a closed subset homeomorphic to the interval, given
by its first point in the orientation and its length, strictly between `0` and `1`; this is a
blob of the circle.

See more: morrison-walker-blob-complex p.20
Convention: the source's closed balls are taken in the circle `ℝ/ℤ`, oriented by increasing real numbers, and given by their first point and length, which determine them; the whole circle is none. -/
@[ext]
structure Arc where
  /-- The first point. -/
  start : UnitAddCircle
  /-- The length. -/
  length : ℝ
  length_pos : 0 < length
  length_lt_one : length < 1

namespace Arc

/-- The points of an arc. -/
def toSet (J : Arc) : Set UnitAddCircle :=
  (fun t : ℝ => J.start + (t : UnitAddCircle)) '' Set.Icc 0 J.length

/-- The last point of an arc. -/
abbrev finish (J : Arc) : UnitAddCircle := J.start + ↑J.length

/-- The middle of an arc. -/
abbrev mid (J : Arc) : UnitAddCircle := J.start + ↑(J.length / 2)

theorem offset_finish (J : Arc) : offset J.start J.finish = J.length :=
  offset_add J.length_pos.le J.length_lt_one

theorem offset_mid (J : Arc) : offset J.start J.mid = J.length / 2 :=
  offset_add (half_pos J.length_pos).le (by linarith [J.length_pos, J.length_lt_one])

theorem mem_toSet {J : Arc} {x : UnitAddCircle} :
    x ∈ J.toSet ↔ offset J.start x ≤ J.length := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [offset_add ht.1 (ht.2.trans_lt J.length_lt_one)]
    exact ht.2
  · exact fun h => ⟨_, ⟨offset_nonneg _ _, h⟩, add_offset _ _⟩

/-- The offset and the length of a smaller arc fit into the larger one. -/
theorem offset_add_length_le {S T : Arc} (h : S.toSet ⊆ T.toSet) :
    offset T.start S.start + S.length ≤ T.length := by
  have hS := S.length_pos
  have ha : offset T.start S.start ≤ T.length :=
    mem_toSet.1 (h (mem_toSet.2 (show offset S.start S.start ≤ S.length by simp [hS.le])))
  by_contra hlt
  have ha₀ := offset_nonneg T.start S.start
  have hT := T.length_lt_one
  obtain ⟨u, hu₁, hu₂⟩ := exists_between
    (lt_min (not_le.1 hlt) hT : T.length < min (offset T.start S.start + S.length) 1)
  have hm : S.start + ↑(u - offset T.start S.start) ∈ S.toSet :=
    ⟨_, ⟨by linarith, by linarith [min_le_left (offset T.start S.start + S.length) 1]⟩, rfl⟩
  have hu₃ := min_le_right (offset T.start S.start + S.length) 1
  have ho : offset T.start (S.start + ↑(u - offset T.start S.start)) = u :=
    offset_eq (by linarith) (by linarith) (by
      have key := add_coe_add T.start (offset T.start S.start) (u - offset T.start S.start)
      rw [add_sub_cancel, add_offset] at key
      exact key.symm)
  have := mem_toSet.1 (h hm)
  rw [ho] at this
  linarith

/-- An arc is determined by its points. -/
theorem eq_of_toSet_eq {S T : Arc} (h : S.toSet = T.toSet) : S = T := by
  have h₁ := offset_add_length_le h.subset
  have h₂ := offset_add_length_le h.superset
  have := offset_nonneg T.start S.start
  have := offset_nonneg S.start T.start
  ext
  · exact offset_eq_zero_iff.1 (by linarith)
  · linarith

end Arc

/-- The shape of a marking of an arc `J` with the object `a` at its first end and `b` at its last:
finitely many interior points, given by their increasing distances from the first end, and the
objects on the intervals between them. -/
def ArcShape {C : Type u} (J : Arc) (a b : C) : Type u :=
  {P : (n : ℕ) × (Fin n → ℝ) × (Fin (n + 1) → C) //
    StrictMono P.2.1 ∧ (∀ i, P.2.1 i ∈ Set.Ioo 0 J.length) ∧ P.2.2 0 = a ∧
      P.2.2 (Fin.last P.1) = b}

namespace ArcShape

variable {C : Type u} {J : Arc} {a b : C}

/-- The number of points. -/
abbrev num (P : ArcShape J a b) : ℕ := P.1.1

/-- The distances of the points from the first end. -/
abbrev pos (P : ArcShape J a b) : Fin P.num → ℝ := P.1.2.1

/-- The objects on the intervals, in the order of the orientation. -/
abbrev obj (P : ArcShape J a b) : Fin (P.num + 1) → C := P.1.2.2

theorem obj_zero (P : ArcShape J a b) : P.obj 0 = a := P.2.2.2.1

theorem obj_last (P : ArcShape J a b) : P.obj (Fin.last P.num) = b := P.2.2.2.2

end ArcShape

/-- A **marking of an arc** `J` with the object `a` at its first end and `b` at its last:
finitely many points inside, each labelled by a morphism of the category from the object on the
interval before it to the object on the interval after it, the intervals being labelled by objects
that are `a` and `b` at the two ends.

See more: morrison-walker-blob-complex p.26
See more: morrison-walker-blob-complex p.17
See more: morrison-walker-blob-complex p.14
Convention: oriented manifolds (p.14): each point is oriented along the arc, one representative of each field modulo `a ↦ a*` with reversed point (p.17), and there is no involution to reverse a label; a point is given by its distance from the first end; formal linear combinations of markings are `ArcFields`. -/
structure ArcMarking {C : Type u} [Category.{v} C] (J : Arc) (a b : C) where
  /-- The points and the objects between them. -/
  shape : ArcShape J a b
  /-- The morphisms at the points. -/
  label : ∀ i : Fin shape.num, shape.obj i.castSucc ⟶ shape.obj i.succ

section ArcFields

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- The fields on an arc with the objects `a` and `b` at its two ends: the formal linear
combinations of its markings with these ends. -/
abbrev ArcFields (J : Arc) (a b : C) : Type (max u v w) :=
  ArcMarking J a b →₀ k

variable {J : Arc} {a b : C}

/-- A marking of an arc as a field on it. -/
def ArcMarking.field (P : ArcMarking J a b) : ArcFields k J a b :=
  Finsupp.single P 1

/-- The composite of the labels of a marking of an arc. -/
def ArcMarking.composite (P : ArcMarking J a b) : a ⟶ b :=
  eqToHom P.shape.obj_zero.symm ≫ chainComp P.shape.obj P.label ≫ eqToHom P.shape.obj_last

/-- **Evaluation** `e` of the fields on an arc `J` with the objects `a` and `b` at its ends, into
the morphisms from `a` to `b`: on a marking it composes the labels of the points in the order of
the orientation, and gives the identity if there is no point; it is extended linearly to the
formal linear combinations of markings.

See more: morrison-walker-blob-complex p.17
See more: morrison-walker-blob-complex p.26
See more: morrison-walker-blob-complex p.14
Convention: oriented manifolds (p.14): all labels point along the circle's orientation, which is what the source needs `*` for; modulo `a ↦ a*` with reversed point (p.17) each field has one such representative, so any linear category serves; composites are taken from the object `a` at the first end. -/
def evaluate (J : Arc) (a b : C) : ArcFields k J a b →ₗ[k] (a ⟶ b) :=
  Finsupp.linearCombination k ArcMarking.composite

theorem evaluate_field (P : ArcMarking J a b) :
    evaluate k J a b (P.field k) = P.composite := by
  simp [evaluate, ArcMarking.field]

end ArcFields

namespace Marking

variable {C : Type u} (M : Marking C)

/-- No marked point is an end of the arc. -/
def Avoids (J : Arc) : Prop := J.start ∉ M.points ∧ J.finish ∉ M.points

/-- The shape of the part of a marking in an arc whose ends it avoids. -/
def restrict (J : Arc) (hJ : M.Avoids J) : ArcShape J (M.after J.start) (M.after J.finish) :=
  ⟨⟨(M.inner J.start J.length).length, (M.inner J.start J.length).get, M.stop J.start J.length⟩,
    M.inner_strictMono _ _, fun i => ⟨M.inner_get_pos hJ.1 i, M.inner_get_lt i⟩, rfl,
    M.stop_last hJ.1 J.length_pos.le J.length_lt_one hJ.2⟩

/-- The marked points outside the arc and its middle. -/
def collapsePoints (J : Arc) : Finset UnitAddCircle :=
  insert J.mid (M.points.filter fun p => J.length < offset J.start p)

theorem mid_mem_collapsePoints (J : Arc) : J.mid ∈ M.collapsePoints J := Finset.mem_insert_self _ _

theorem mem_collapsePoints {J : Arc} {p : UnitAddCircle} :
    p ∈ M.collapsePoints J ↔ p = J.mid ∨ p ∈ M.points ∧ J.length < offset J.start p := by
  simp [collapsePoints]

theorem notMem_points_of_notMem {J : Arc} {p : UnitAddCircle} (hp : p ∉ M.collapsePoints J)
    (h : ¬offset J.start p ≤ J.length) : p ∉ M.points := fun hm =>
  hp (M.mem_collapsePoints.2 (Or.inr ⟨hm, not_le.1 h⟩))

/-- The objects of the collapsed marking: on the arc the object at the first point up to the
middle and that at the last point from there. -/
def collapseLabel (J : Arc)
    (x : ((↑(M.collapsePoints J) : Set UnitAddCircle)ᶜ : Set UnitAddCircle)) : C :=
  if h : offset J.start x.1 ≤ J.length then
    if offset J.start x.1 < J.length / 2 then M.after J.start else M.after J.finish
  else M.at' x.1 (M.notMem_points_of_notMem (fun hm => x.2 hm) h)

theorem eventually_collapseLabel_eq (J : Arc) (hJ : M.Avoids J)
    (x : ((↑(M.collapsePoints J) : Set UnitAddCircle)ᶜ : Set UnitAddCircle)) :
    ∀ᶠ y in nhds x, M.collapseLabel J y = M.collapseLabel J x := by
  obtain ⟨t, ht₀, ht₁, hxt⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ J.start + (t : UnitAddCircle) = x.1 :=
    ⟨_, offset_nonneg _ _, offset_lt_one _ _, add_offset _ _⟩
  have hx : x.1 ∉ M.collapsePoints J := fun hm => x.2 hm
  have hot : offset J.start x.1 = t := offset_eq ht₀ ht₁ hxt
  have hL₀ := J.length_pos
  have hL₁ := J.length_lt_one
  suffices key : ∃ ε > 0, ∀ u ∈ Set.Ioo (t - ε) (t + ε), ∀ hu,
      M.collapseLabel J ⟨J.start + ↑u, hu⟩ = M.collapseLabel J x by
    obtain ⟨ε, hε, key⟩ := key
    have hopen : IsOpen ((fun u : ℝ => J.start + (u : UnitAddCircle)) '' Set.Ioo (t - ε) (t + ε)) :=
      ((Homeomorph.addLeft J.start).isOpenMap.comp QuotientAddGroup.isOpenMap_coe) _ isOpen_Ioo
    filter_upwards [continuous_subtype_val.continuousAt
      (hopen.mem_nhds ⟨t, ⟨by linarith, by linarith⟩, hxt⟩)] with y hy
    obtain ⟨u, hu, hyu⟩ := hy
    have := key u hu (by simp only at hyu; rw [hyu]; exact y.2)
    convert this using 2
    exact Subtype.ext hyu.symm
  rcases lt_trichotomy t J.length with htL | htL | htL
  · rcases ht₀.lt_or_eq with h0 | h0
    · -- inside the arc, away from the middle
      have hne : t ≠ J.length / 2 := fun e =>
        hx (M.mem_collapsePoints.2 (Or.inl (by rw [← hxt, e, Arc.mid])))
      refine ⟨min (min t (J.length - t)) |t - J.length / 2|,
        lt_min (lt_min h0 (by linarith)) (abs_pos.2 (sub_ne_zero.2 hne)), fun u hu _ => ?_⟩
      have h1 := min_le_left (min t (J.length - t)) |t - J.length / 2|
      have h2 := min_le_right (min t (J.length - t)) |t - J.length / 2|
      have h3 := min_le_left t (J.length - t)
      have h4 := min_le_right t (J.length - t)
      unfold collapseLabel
      simp only [hot, offset_add (show (0 : ℝ) ≤ u by linarith [hu.1])
        (show u < 1 by linarith [hu.2]), show u ≤ J.length by linarith [hu.2], htL.le, dif_pos]
      rcases lt_or_gt_of_ne hne with hh | hh
      · rw [if_pos hh, if_pos]
        rw [abs_of_neg (by linarith)] at h2 hu
        linarith [hu.2]
      · rw [if_neg hh.not_gt, if_neg]
        rw [abs_of_pos (by linarith)] at h2 hu
        linarith [hu.1]
    · -- at the first point
      subst h0
      have hs : x.1 = J.start := by rw [← hxt]; simp
      have hg := M.gapBefore_pos J.start
      refine ⟨min (min (M.gapBefore J.start) (J.length / 2)) (1 - J.length),
        lt_min (lt_min hg (by linarith)) (by linarith), fun u hu hup => ?_⟩
      have h1 := min_le_left (min (M.gapBefore J.start) (J.length / 2)) (1 - J.length)
      have h2 := min_le_right (min (M.gapBefore J.start) (J.length / 2)) (1 - J.length)
      have h3 := min_le_left (M.gapBefore J.start) (J.length / 2)
      have h4 := min_le_right (M.gapBefore J.start) (J.length / 2)
      have e0 : M.collapseLabel J x = M.after J.start := by
        unfold collapseLabel
        rw [dif_pos (by rw [hot]; linarith), if_pos (by rw [hot]; linarith)]
      rw [e0]
      unfold collapseLabel
      rcases le_or_gt 0 u with h | h
      · simp only [offset_add h (show u < 1 by linarith [hu.2]),
          show u ≤ J.length by linarith [hu.2], dif_pos,
          show u < J.length / 2 by linarith [hu.2], if_pos]
      · have ho : offset J.start (J.start + ↑u) = u + 1 :=
          offset_eq (by linarith [hu.1]) (by linarith) (by rw [coe_add_one])
        rw [dif_neg (by rw [ho]; linarith [hu.1]), M.after_of_notMem hJ.1,
          ← M.before_of_notMem hJ.1]
        exact (M.before_eq (M.free_gapBefore J.start) ⟨by linarith [hu.1], h⟩).symm
  · -- at the last point
    subst htL
    have hf : x.1 = J.finish := hxt.symm
    have hg := M.gapAfter_pos J.finish
    refine ⟨min (min (M.gapAfter J.finish) (J.length / 2)) (1 - J.length),
      lt_min (lt_min hg (by linarith)) (by linarith), fun u hu hup => ?_⟩
    have h1 := min_le_left (min (M.gapAfter J.finish) (J.length / 2)) (1 - J.length)
    have h2 := min_le_right (min (M.gapAfter J.finish) (J.length / 2)) (1 - J.length)
    have h3 := min_le_left (M.gapAfter J.finish) (J.length / 2)
    have h4 := min_le_right (M.gapAfter J.finish) (J.length / 2)
    have e0 : M.collapseLabel J x = M.after J.finish := by
      unfold collapseLabel
      rw [dif_pos hot.le, if_neg (by rw [hot]; linarith)]
    rw [e0]
    unfold collapseLabel
    have ho := offset_add (x := J.start) (show (0 : ℝ) ≤ u by linarith [hu.1])
      (show u < 1 by linarith [hu.2])
    rcases le_or_gt u J.length with h | h
    · simp only [ho, h, dif_pos, show ¬u < J.length / 2 by linarith [hu.1], if_false]
    · rw [dif_neg (by rw [ho]; linarith),
        M.after_eq (M.free_gapAfter J.finish) (t := u - J.length)
          ⟨by linarith, by linarith [hu.2]⟩]
      exact M.at'_congr (by rw [Arc.finish, add_coe_add, add_sub_cancel]) _
  · -- outside the arc
    have hxp : x.1 ∉ M.points := M.notMem_points_of_notMem hx (by rw [hot]; linarith)
    have hga := M.gapAfter_pos x.1
    have hgb := M.gapBefore_pos x.1
    refine ⟨min (min (M.gapAfter x.1) (M.gapBefore x.1)) (min (t - J.length) (1 - t)),
      lt_min (lt_min hga hgb) (lt_min (by linarith) (by linarith)), fun u hu hup => ?_⟩
    have h1 := min_le_left (min (M.gapAfter x.1) (M.gapBefore x.1)) (min (t - J.length) (1 - t))
    have h2 := min_le_right (min (M.gapAfter x.1) (M.gapBefore x.1)) (min (t - J.length) (1 - t))
    have h3 := min_le_left (M.gapAfter x.1) (M.gapBefore x.1)
    have h4 := min_le_right (M.gapAfter x.1) (M.gapBefore x.1)
    have h5 := min_le_left (t - J.length) (1 - t)
    have h6 := min_le_right (t - J.length) (1 - t)
    have e : J.start + (u : UnitAddCircle) = x.1 + ↑(u - t) := by
      rw [← hxt, add_coe_add, add_sub_cancel]
    unfold collapseLabel
    rw [dif_neg (by rw [offset_add (by linarith [hu.1]) (by linarith [hu.2])]; linarith [hu.1]),
      dif_neg (by rw [hot]; linarith)]
    rcases lt_trichotomy u t with h | rfl | h
    · exact (M.at'_congr e _).trans ((M.before_eq (M.free_gapBefore x.1)
        ⟨by linarith [hu.1], by linarith⟩).symm.trans (M.before_of_notMem hxp))
    · exact M.at'_congr (e.trans (by simp)) _
    · exact (M.at'_congr e _).trans ((M.after_eq (M.free_gapAfter x.1)
        ⟨by linarith, by linarith [hu.2]⟩).symm.trans (M.after_of_notMem hxp))

/-- The marking in which the points inside an arc are replaced by its middle. -/
def collapse (J : Arc) (hJ : M.Avoids J) : Marking C where
  points := M.collapsePoints J
  label := ⟨M.collapseLabel J,
    (IsLocallyConstant.iff_eventually_eq _).2 (M.eventually_collapseLabel_eq J hJ)⟩

variable {M} {J : Arc} {hJ : M.Avoids J} {x : UnitAddCircle} {t : ℝ}

theorem collapse_at'_left (h : offset J.start x < J.length / 2) (hx : x ∉ (M.collapse J hJ).points) :
    (M.collapse J hJ).at' x hx = M.after J.start := by
  show M.collapseLabel J ⟨x, _⟩ = _
  rw [collapseLabel, dif_pos (by linarith [J.length_pos]), if_pos h]

theorem collapse_at'_right (h₁ : J.length / 2 ≤ offset J.start x)
    (h₂ : offset J.start x ≤ J.length) (hx : x ∉ (M.collapse J hJ).points) :
    (M.collapse J hJ).at' x hx = M.after J.finish := by
  show M.collapseLabel J ⟨x, _⟩ = _
  rw [collapseLabel, dif_pos h₂, if_neg h₁.not_gt]

/-- A point outside the interior of the arc is marked after collapsing exactly if it was. -/
theorem mem_collapse_points_iff (h : x = J.start ∨ J.length ≤ offset J.start x) :
    x ∈ (M.collapse J hJ).points ↔ x ∈ M.points := by
  show x ∈ M.collapsePoints J ↔ _
  rw [M.mem_collapsePoints]
  constructor
  · rintro (rfl | ⟨h', -⟩)
    · rw [J.offset_mid] at h
      rcases h with h | h
      · have := J.offset_mid
        rw [h, offset_self] at this
        linarith [J.length_pos]
      · linarith [J.length_pos]
    · exact h'
  · intro hp
    rcases h with rfl | h
    · exact absurd hp hJ.1
    · refine Or.inr ⟨hp, h.lt_of_ne fun e => hJ.2 ?_⟩
      rwa [Arc.finish, e, add_offset]

/-- Collapsing does not change the objects outside the interior of the arc. -/
theorem collapse_at' (h : x = J.start ∨ J.length ≤ offset J.start x)
    (hx : x ∉ (M.collapse J hJ).points) :
    (M.collapse J hJ).at' x hx = M.at' x (fun hp => hx ((mem_collapse_points_iff h).2 hp)) := by
  rcases h with rfl | h
  · rw [collapse_at'_left (by rw [offset_self]; exact half_pos J.length_pos),
      M.after_of_notMem hJ.1]
  · rcases h.lt_or_eq with h | h
    · show M.collapseLabel J ⟨x, _⟩ = _
      rw [collapseLabel, dif_neg h.not_ge]
    · rw [collapse_at'_right (by linarith [J.length_pos]) h.ge, M.after_of_notMem hJ.2]
      exact M.at'_congr (by rw [Arc.finish, h, add_offset]) _

theorem collapse_after_mid : (M.collapse J hJ).after J.mid = M.after J.finish := by
  have h₀ := J.length_pos
  have h₁ := J.length_lt_one
  have ho : ∀ u ∈ Set.Ioo 0 (J.length / 2),
      offset J.start (J.mid + ↑u) = J.length / 2 + u := fun u hu =>
    offset_eq (by linarith [hu.1]) (by linarith [hu.2]) (by rw [Arc.mid, add_coe_add])
  have hf : (M.collapse J hJ).Free J.mid (Set.Ioo 0 (J.length / 2)) := fun u hu hp => by
    rcases M.mem_collapsePoints.1 hp with e | ⟨-, e⟩
    · have := ho u hu
      rw [e, J.offset_mid] at this
      linarith [hu.1]
    · rw [ho u hu] at e
      linarith [hu.2]
  rw [(M.collapse J hJ).after_eq hf (t := J.length / 4) ⟨by linarith, by linarith⟩]
  apply collapse_at'_right <;> rw [ho _ ⟨by linarith, by linarith⟩] <;> linarith

theorem collapse_before_mid : (M.collapse J hJ).before J.mid = M.after J.start := by
  have h₀ := J.length_pos
  have h₁ := J.length_lt_one
  have ho : ∀ u ∈ Set.Ioo (-(J.length / 2)) 0,
      offset J.start (J.mid + ↑u) = J.length / 2 + u := fun u hu =>
    offset_eq (by linarith [hu.1]) (by linarith [hu.2]) (by rw [Arc.mid, add_coe_add])
  have hf : (M.collapse J hJ).Free J.mid (Set.Ioo (-(J.length / 2)) 0) := fun u hu hp => by
    rcases M.mem_collapsePoints.1 hp with e | ⟨-, e⟩
    · have := ho u hu
      rw [e, J.offset_mid] at this
      linarith [hu.2]
    · rw [ho u hu] at e
      linarith [hu.2]
  rw [(M.collapse J hJ).before_eq hf (t := -(J.length / 4)) ⟨by linarith, by linarith⟩]
  apply collapse_at'_left
  rw [ho _ ⟨by linarith, by linarith⟩]
  linarith

theorem collapse_after (h : J.length < offset J.start x) :
    (M.collapse J hJ).after x = M.after x := by
  have hε : 0 < min ((M.collapse J hJ).gapAfter x)
      (min (M.gapAfter x) (1 - offset J.start x)) :=
    lt_min (gapAfter_pos _ _) (lt_min (gapAfter_pos _ _) (by linarith [offset_lt_one J.start x]))
  obtain ⟨u, hu₀, hu⟩ := exists_between hε
  simp only [lt_min_iff] at hu
  rw [(M.collapse J hJ).after_eq (free_gapAfter _ _) ⟨hu₀, hu.1⟩,
    M.after_eq (free_gapAfter _ _) ⟨hu₀, hu.2.1⟩]
  apply collapse_at'
  refine Or.inr ?_
  rw [offset_eq (t := offset J.start x + u) (by linarith [offset_nonneg J.start x])
    (by linarith [hu.2.2]) (by rw [← add_coe_add, add_offset])]
  linarith

theorem collapse_before (h : J.length < offset J.start x) :
    (M.collapse J hJ).before x = M.before x := by
  have hε : 0 < min ((M.collapse J hJ).gapBefore x)
      (min (M.gapBefore x) (offset J.start x - J.length)) :=
    lt_min (gapBefore_pos _ _) (lt_min (gapBefore_pos _ _) (by linarith))
  obtain ⟨u, hu₀, hu⟩ := exists_between hε
  simp only [lt_min_iff] at hu
  rw [(M.collapse J hJ).before_eq (free_gapBefore _ _) (t := -u) ⟨by linarith [hu.1], by linarith⟩,
    M.before_eq (free_gapBefore _ _) (t := -u) ⟨by linarith [hu.2.1], by linarith⟩]
  apply collapse_at'
  refine Or.inr ?_
  rw [offset_eq (t := offset J.start x + -u) (by linarith [hu.2.2, J.length_pos])
    (by linarith [offset_lt_one J.start x]) (by rw [← add_coe_add, add_offset])]
  linarith [hu.2.2]

variable (M) in
/-- The place of a marked point after collapsing. -/
def collapseMap (J : Arc) (hJ : M.Avoids J) (p : ↥M.points) : ↥(M.collapse J hJ).points :=
  if h : J.length < offset J.start p.1 then ⟨p, M.mem_collapsePoints.2 (Or.inr ⟨p.2, h⟩)⟩
  else ⟨J.mid, M.mid_mem_collapsePoints J⟩

variable [Category.{v} C]

variable (M) in
/-- The labels of the collapsed marking with a given morphism at the middle: the old ones
elsewhere. -/
def collapseLabelsWith (J : Arc) (hJ : M.Avoids J) (m : M.after J.start ⟶ M.after J.finish)
    (f : M.Labels) : (M.collapse J hJ).Labels :=
  fun q => if h : q.1 = J.mid then
      eqToHom (by rw [h, collapse_before_mid]) ≫ m ≫ eqToHom (by rw [h, collapse_after_mid])
    else
      eqToHom (collapse_before ((M.mem_collapsePoints.1 q.2).resolve_left h).2) ≫
        f ⟨q.1, ((M.mem_collapsePoints.1 q.2).resolve_left h).1⟩ ≫
        eqToHom (collapse_after ((M.mem_collapsePoints.1 q.2).resolve_left h).2).symm

variable (M) in
/-- The labels of the collapsed marking: the composite at the middle, the old ones elsewhere. -/
def collapseLabels (J : Arc) (hJ : M.Avoids J) (f : M.Labels) : (M.collapse J hJ).Labels :=
  M.collapseLabelsWith J hJ (M.segment J.start J.length hJ.1 J.length_pos.le J.length_lt_one hJ.2 f) f

/-- Changing a label outside a segment does not change the composite along it. -/
theorem segment_update_of_le [DecidableEq ↥M.points] (ℓ : ℝ) (hx : x ∉ M.points) (h0 : 0 ≤ ℓ) (hℓ : ℓ < 1)
    (hy : x + (ℓ : UnitAddCircle) ∉ M.points) (f : M.Labels) (p : ↥M.points)
    (hp : ℓ ≤ offset x p.1) (v : M.before p.1 ⟶ M.after p.1) :
    M.segment x ℓ hx h0 hℓ hy (update f p v) = M.segment x ℓ hx h0 hℓ hy f := by
  unfold segment
  congr 2
  funext i
  rw [update_of_ne]
  rintro rfl
  have := M.inner_get_lt (x := x) (ℓ := ℓ) i
  rw [innerPoint, offset_add (M.inner_get_pos hx i).le (by linarith)] at hp
  linarith

/-- Changing a label inside a segment changes the composite by pre- and postcomposition. -/
theorem exists_segment_update [DecidableEq ↥M.points] (ℓ : ℝ) (hx : x ∉ M.points) (h0 : 0 ≤ ℓ) (hℓ : ℓ < 1)
    (hy : x + (ℓ : UnitAddCircle) ∉ M.points) (f : M.Labels) (p : ↥M.points)
    (hp : offset x p.1 < ℓ) :
    ∃ (a : M.after x ⟶ M.before p.1) (b : M.after p.1 ⟶ M.after (x + (ℓ : UnitAddCircle))),
      ∀ v : M.before p.1 ⟶ M.after p.1,
        M.segment x ℓ hx h0 hℓ hy (update f p v) = a ≫ v ≫ b := by
  have hex : ∃ q ∈ M.points, offset x q = offset x p.1 := ⟨p.1, p.2, rfl⟩
  have hmem : offset x p.1 ∈ M.inner x ℓ := by rw [mem_inner]; exact ⟨hex, hp⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
  obtain rfl : M.innerPoint x ℓ i = p := Subtype.ext (by
    show x + ↑((M.inner x ℓ).get i) = p.1
    rw [hi, add_offset])
  have hinj : Function.Injective (M.innerPoint x ℓ) := fun j l e => by
    refine (M.inner_strictMono x ℓ).injective ?_
    have := congrArg (fun q : ↥M.points => offset x q.1) e
    simpa only [innerPoint, offset_add (M.inner_get_pos hx _).le
      ((M.inner_get_lt _).trans hℓ)] using this
  obtain ⟨a, b, h⟩ := exists_chainComp_update (M.stop x ℓ)
    (fun j => eqToHom (M.stop_castSucc hx hℓ.le j) ≫ f (M.innerPoint x ℓ j)) i
  refine ⟨a ≫ eqToHom (M.stop_castSucc hx hℓ.le i),
    b ≫ eqToHom (M.stop_last hx h0 hℓ hy), fun v => ?_⟩
  have e : (fun j => eqToHom (M.stop_castSucc hx hℓ.le j) ≫
      update f (M.innerPoint x ℓ i) v (M.innerPoint x ℓ j)) =
      update (fun j => eqToHom (M.stop_castSucc hx hℓ.le j) ≫ f (M.innerPoint x ℓ j)) i
        (eqToHom (M.stop_castSucc hx hℓ.le i) ≫ v) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [update_of_ne hj, update_of_ne (hinj.ne hj)]
  unfold segment
  erw [e, h]
  erw [Category.assoc, Category.assoc, Category.assoc]
  exact (Category.assoc _ _ _).symm

/-- Only the label at the image of a point depends on the label at it. -/
theorem collapseLabels_update_of_ne [DecidableEq ↥M.points] (f : M.Labels) (p : ↥M.points)
    (v : M.before p.1 ⟶ M.after p.1) (q : ↥(M.collapse J hJ).points)
    (hq : q ≠ M.collapseMap J hJ p) :
    M.collapseLabels J hJ (update f p v) q = M.collapseLabels J hJ f q := by
  unfold collapseLabels collapseLabelsWith
  split_ifs with h
  · have hp : J.length ≤ offset J.start p.1 := by
      by_contra hlt
      exact hq (by rw [collapseMap, dif_neg (fun h' => hlt h'.le)]; exact Subtype.ext h)
    rw [segment_update_of_le _ _ _ _ _ f p hp v]
  · rw [update_of_ne]
    rintro rfl
    exact hq (by rw [collapseMap, dif_pos ((M.mem_collapsePoints.1 q.2).resolve_left h).2])

/-- The label at the image of a point depends on the label at it by pre- and postcomposition. -/
theorem exists_collapseLabels_update [DecidableEq ↥M.points] (f : M.Labels) (p : ↥M.points) :
    ∃ (a : (M.collapse J hJ).before (M.collapseMap J hJ p).1 ⟶ M.before p.1)
      (b : M.after p.1 ⟶ (M.collapse J hJ).after (M.collapseMap J hJ p).1),
      ∀ v : M.before p.1 ⟶ M.after p.1,
        M.collapseLabels J hJ (update f p v) (M.collapseMap J hJ p) = a ≫ v ≫ b := by
  suffices ∀ q, q = M.collapseMap J hJ p →
      ∃ (a : (M.collapse J hJ).before q.1 ⟶ M.before p.1)
        (b : M.after p.1 ⟶ (M.collapse J hJ).after q.1),
        ∀ v : M.before p.1 ⟶ M.after p.1,
          M.collapseLabels J hJ (update f p v) q = a ≫ v ≫ b from this _ rfl
  intro q hq
  unfold collapseMap at hq
  unfold collapseLabels collapseLabelsWith
  split_ifs at hq with h
  · subst hq
    have hne : p.1 ≠ J.mid := fun e => by
      rw [e, J.offset_mid] at h
      linarith [J.length_pos]
    exact ⟨eqToHom (collapse_before h), eqToHom (collapse_after h).symm, fun v => by
      rw [dif_neg hne]; simp⟩
  · subst hq
    have hne : offset J.start p.1 < J.length := (not_lt.1 h).lt_of_ne fun e =>
      hJ.2 (by rw [Arc.finish, ← e, add_offset]; exact p.2)
    obtain ⟨a, b, hab⟩ := exists_segment_update J.length hJ.1 J.length_pos.le J.length_lt_one
      hJ.2 f p hne
    refine ⟨eqToHom collapse_before_mid ≫ a,
      b ≫ eqToHom (collapse_after_mid.trans (by rw [Arc.finish])).symm, fun v => ?_⟩
    rw [dif_pos rfl]
    have := hab v
    grind

end Marking

section Linear

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- The fields on the circle: the sum, over the markings, of the tensor products over the marked
points of the morphisms from the object before to the object after; a marking without points
contributes `k`. -/
abbrev Fields : Type (max u v w) :=
  ⨁ M : Marking C, ⨂[k] p : ↥M.points, (M.before p.1 ⟶ M.after p.1)

variable {C}

/-- The field with given labels on a marking, as a multilinear map in the labels. -/
def Marking.field (M : Marking C) :
    MultilinearMap k (fun p : ↥M.points => M.before p.1 ⟶ M.after p.1) (Fields k C) :=
  (DirectSum.lof k _ _ M).compMultilinearMap (PiTensorProduct.tprod k)

/-- The part of a labelled marking in an arc whose ends it avoids, as a marking of that arc. -/
def Marking.restrictMarking (M : Marking C) (J : Arc) (hJ : M.Avoids J) (f : M.Labels) :
    ArcMarking J (M.after J.start) (M.after J.finish) :=
  ⟨M.restrict J hJ, fun i =>
    eqToHom (M.stop_castSucc hJ.1 J.length_lt_one.le i) ≫ f (M.innerPoint J.start J.length i)⟩

/-- The labels of a marking in an arc whose ends it avoids, as a field on that arc. -/
def Marking.restrictField (M : Marking C) (J : Arc) (hJ : M.Avoids J) (f : M.Labels) :
    ArcFields k J (M.after J.start) (M.after J.finish) :=
  (M.restrictMarking J hJ f).field k

theorem Marking.evaluate_restrictField (M : Marking C) (J : Arc) (hJ : M.Avoids J) (f : M.Labels) :
    evaluate k J _ _ (M.restrictField k J hJ f) =
      M.segment J.start J.length hJ.1 J.length_pos.le J.length_lt_one hJ.2 f := by
  rw [restrictField, evaluate_field]
  exact Category.id_comp _

/-- Evaluation inside a field of the circle, `χ ∘ e` tensored with the identity on the labels
outside `J`: the part in `J` becomes one point at the middle labelled by its evaluation.  So a
summand of the target is the data outside `J` tensored with the morphisms between the objects at
the two ends.  Markings with a point at an end of `J` go to zero. -/
def evaluateWithin (J : Arc) : Fields k C →ₗ[k] Fields k C :=
  DirectSum.toModule k _ _ fun M =>
    if h : M.Avoids J then
      PiTensorProduct.lift ((DirectSum.lof k _ _ (M.collapse J h)).compMultilinearMap
        (CategoryTheory.Linear.mergeTensor k (M.collapseMap J h)
          (fun f => M.collapseLabelsWith J h (evaluate k J _ _ (M.restrictField k J h f)) f)
          (fun f p v q hq => by
            simp only [Marking.evaluate_restrictField]
            exact Marking.collapseLabels_update_of_ne f p v q hq)
          (fun f p => by
            simp only [Marking.evaluate_restrictField]
            exact Marking.exists_collapseLabels_update f p)))
    else 0

theorem evaluateWithin_field {J : Arc} {M : Marking C} (h : M.Avoids J) (f : M.Labels) :
    evaluateWithin k J (M.field k f) = (M.collapse J h).field k (M.collapseLabels J h f) := by
  simp [evaluateWithin, Marking.field, h, Marking.evaluate_restrictField, Marking.collapseLabels]

theorem evaluateWithin_field_of_not {J : Arc} {M : Marking C} (h : ¬M.Avoids J) (f : M.Labels) :
    evaluateWithin k J (M.field k f) = 0 := by
  simp [evaluateWithin, Marking.field, h]

end Linear

end BlobComplex.Circle
