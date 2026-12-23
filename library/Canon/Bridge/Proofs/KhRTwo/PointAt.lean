/-
Marked points of a drawn code named by parameters of the link.
-/
import Canon.Bridge.Proofs.KhRTwo.Compare
import Canon.Bridge.Proofs.KhRTwo.Drawings

/-!
# Marked points at parameters

The last crossing before a parameter of a drawn link names an edge of the code, and a component
without crossings is a free circle.  So every parameter names a marked point, which is kept between
crossings, and colours of the edges and free circles are colours of the ends of strands that are
kept between crossings.

## Main definitions

* `KhRTwo.IsLast`: a strand passes the last crossing before a parameter.
* `KhRTwo.pointAt`: the marked point at a parameter.

## Main results

* `KhRTwo.pointAt_eq_of_gap`: it is kept between crossings.
* `KhRTwo.exists_markColour_eq`: colours of edges are colours of ends.
-/

noncomputable section

open Set
open Canon.LinkHomology (MarkedPoint)

namespace KhRTwo

variable {Z : Canon.DrawnDiagram} {x y : Fin Z.diagram.numCrossings × Bool}
  {i : Fin Z.link.numComponents} {u v : ℝ}

/-- The strand `x` passes the last crossing before the parameter `u` of the component `i`. -/
def IsLast (x : Fin Z.diagram.numCrossings × Bool) (i : Fin Z.link.numComponents) (u : ℝ) : Prop :=
  ∃ t ≤ u, Canon.SameParam (Z.drawing.strand x) (i, t) ∧ ∀ w ∈ Ioc t u, ¬Z.link.IsDoublePoint (i, w)

/-- A parameter of a component with a crossing comes after a last one. -/
theorem exists_isLast (h : (Z.drawing.strand x).1 = i) (u : ℝ) : ∃ y, IsLast (Z := Z) y i u := by
  let t : {y // (Z.drawing.strand y).1 = i} → ℝ := fun y =>
    (Z.drawing.strand y).2 + ⌊u - (Z.drawing.strand y).2⌋
  have : Nonempty {y // (Z.drawing.strand y).1 = i} := ⟨x, h⟩
  obtain ⟨⟨y, hy⟩, hmax⟩ := Finite.exists_max t
  refine ⟨y, t ⟨y, hy⟩, by linarith [Int.floor_le (u - (Z.drawing.strand y).2)], ⟨hy, _, rfl⟩,
    fun w hw hd => hw.1.not_ge ?_⟩
  obtain ⟨z, hz, k, hk⟩ := (isDoublePoint_iff_strand Z.drawing).1 hd
  refine le_trans ?_ (hmax ⟨z, hz⟩)
  obtain rfl : w = (Z.drawing.strand z).2 + k := hk
  have : k ≤ ⌊u - (Z.drawing.strand z).2⌋ := Int.le_floor.2 (by linarith [hw.2])
  exact add_le_add le_rfl (by exact_mod_cast this)

/-- It is one strand. -/
theorem IsLast.unique (hx : IsLast x i u) (hy : IsLast y i u) : x = y := by
  obtain ⟨s, hs, hxs, hgs⟩ := hx
  obtain ⟨t, ht, hyt, hgt⟩ := hy
  obtain rfl : s = t := le_antisymm
    (le_of_not_gt fun h => hgt s ⟨h, hs⟩ ((isDoublePoint_iff_strand _).2 ⟨x, hxs⟩))
    (le_of_not_gt fun h => hgs t ⟨h, ht⟩ ((isDoublePoint_iff_strand _).2 ⟨y, hyt⟩))
  exact eq_of_sameParam hxs hyt

/-- The edge from the last crossing ends at the next one. -/
theorem IsLast.edge_eq (hy : IsLast y i u) (hx : Canon.SameParam (Z.drawing.strand x) (i, v))
    (huv : u < v) (h : ∀ w ∈ Ioo u v, ¬Z.link.IsDoublePoint (i, w)) :
    Z.diagram.edge (y.1, Z.diagram.outSlot y.1 y.2) = (x.1, Z.diagram.inSlot x.1 x.2) := by
  obtain ⟨t, ht, ⟨rfl, k, hk⟩, hgap⟩ := hy
  obtain rfl : t = (Z.drawing.strand y).2 + k := hk
  obtain ⟨c, b, he, hcomp, δ, hδ, -, ⟨l, hl⟩, hgap'⟩ := Z.drawing.next y.1 y.2
  have hz : Canon.SameParam (Z.drawing.strand (c, b))
      ((Z.drawing.strand y).1, (Z.drawing.strand y).2 + k + δ) :=
    ⟨hcomp, l + k, by push_cast; linarith⟩
  suffices hv : (Z.drawing.strand y).2 + k + δ = v by
    obtain rfl : (c, b) = x := eq_of_sameParam hz (hv ▸ hx)
    exact he
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
  · refine hgap' (v - k) ⟨by linarith, by linarith⟩ ?_
    rw [← isDoublePoint_add_int k, sub_add_cancel]
    exact (isDoublePoint_iff_strand _).2 ⟨x, hx⟩
  · rcases le_or_gt ((Z.drawing.strand y).2 + k + δ) u with hu | hu
    · exact hgap _ ⟨by linarith, hu⟩ ((isDoublePoint_iff_strand _).2 ⟨_, hz⟩)
    · exact h _ ⟨hu, hlt⟩ ((isDoublePoint_iff_strand _).2 ⟨_, hz⟩)

/-- The marked point of the arc through a parameter: the slot by which the arc leaves its last
crossing, or the free circle. -/
def pointAt (Z : Canon.DrawnDiagram) (i : Fin Z.link.numComponents) (u : ℝ) :
    MarkedPoint Z.diagram.toUnorientedDiagram :=
  open Classical in
  if h : ∃ x, IsLast (Z := Z) x i u then .inl (h.choose.1, Z.diagram.outSlot h.choose.1 h.choose.2)
  else .inr (Z.drawing.freeCircle.symm ⟨i, fun _ hx => h (exists_isLast hx u)⟩)

/-- After a crossing it is the slot by which the strand leaves. -/
theorem pointAt_of_isLast (h : IsLast x i u) :
    pointAt Z i u = .inl (x.1, Z.diagram.outSlot x.1 x.2) := by
  have hx : ∃ x, IsLast (Z := Z) x i u := ⟨x, h⟩
  rw [pointAt, dif_pos hx, hx.choose_spec.unique h]

/-- On a free circle it is the circle. -/
theorem pointAt_freeCircle (k : Fin Z.diagram.numFreeCircles) (u : ℝ) :
    pointAt Z (Z.drawing.freeCircle k).1 u = .inr k := by
  rw [pointAt, dif_neg fun ⟨x, _, _, hx, _⟩ => (Z.drawing.freeCircle k).2 x hx.1]
  exact congrArg Sum.inr (Z.drawing.freeCircle.symm_apply_apply k)

/-- A component is a free circle, or a parameter on it comes after a last crossing. -/
theorem exists_freeCircle_or_isLast (i : Fin Z.link.numComponents) (u : ℝ) :
    (∃ k, (Z.drawing.freeCircle k).1 = i) ∨ ∃ x, IsLast (Z := Z) x i u := by
  by_cases h : ∃ x, (Z.drawing.strand x).1 = i
  · exact .inr (exists_isLast h.choose_spec u)
  · exact .inl ⟨Z.drawing.freeCircle.symm ⟨i, fun x hx => h ⟨x, hx⟩⟩, by simp⟩

/-- A slot comes from the last crossing. -/
theorem exists_isLast_of_pointAt_eq {z : Fin Z.diagram.numCrossings × Fin 4}
    (h : pointAt Z i u = .inl z) : ∃ x, IsLast x i u ∧ z = (x.1, Z.diagram.outSlot x.1 x.2) := by
  rcases exists_freeCircle_or_isLast i u with ⟨k, rfl⟩ | ⟨x, hx⟩
  · exact absurd ((pointAt_freeCircle k u).symm.trans h) Sum.inr_ne_inl
  · exact ⟨x, hx, Sum.inl_injective (h.symm.trans (pointAt_of_isLast hx))⟩

/-- A free circle is its component. -/
theorem freeCircle_of_pointAt_eq {k : Fin Z.diagram.numFreeCircles} (h : pointAt Z i u = .inr k) :
    (Z.drawing.freeCircle k).1 = i := by
  rcases exists_freeCircle_or_isLast i u with ⟨j, rfl⟩ | ⟨x, hx⟩
  · rw [← Sum.inr_injective ((pointAt_freeCircle j u).symm.trans h)]
  · exact absurd ((pointAt_of_isLast hx).symm.trans h) Sum.inl_ne_inr

/-- It has period one. -/
theorem pointAt_add_int (i : Fin Z.link.numComponents) (u : ℝ) (k : ℤ) :
    pointAt Z i (u + k) = pointAt Z i u := by
  rcases exists_freeCircle_or_isLast i u with ⟨j, rfl⟩ | ⟨x, hx⟩
  · rw [pointAt_freeCircle, pointAt_freeCircle]
  · rw [pointAt_of_isLast hx]
    obtain ⟨t, ht, ⟨hi, l, hl⟩, h⟩ := hx
    refine pointAt_of_isLast ⟨t + k, by gcongr, ⟨hi, l + k, ?_⟩, fun w hw => ?_⟩
    · rw [show t = _ + l from hl, Int.cast_add, add_assoc]
    · rw [← sub_add_cancel w (k : ℝ), isDoublePoint_add_int]
      exact h _ ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- Without crossings on the way the marked point is the same. -/
theorem pointAt_eq_of_gap (huv : u ≤ v) (h : ∀ w ∈ Ioc u v, ¬Z.link.IsDoublePoint (i, w)) :
    pointAt Z i v = pointAt Z i u := by
  rcases exists_freeCircle_or_isLast i u with ⟨j, rfl⟩ | ⟨x, hx⟩
  · rw [pointAt_freeCircle, pointAt_freeCircle]
  · rw [pointAt_of_isLast hx]
    obtain ⟨t, ht, hxt, hgap⟩ := hx
    exact pointAt_of_isLast ⟨t, ht.trans huv, hxt, fun w hw =>
      (le_or_gt w u).elim (fun hwu => hgap w ⟨hw.1, hwu⟩) fun hwu => h w ⟨hwu, hw.2⟩⟩

open Classical in
/-- **Colours of arcs are colours of ends** that are kept between crossings. -/
theorem exists_markColour_eq (f : MarkedPoint Z.diagram.toUnorientedDiagram → Bool)
    (hf : ∀ x, f (.inl (Z.diagram.edge x)) = f (.inl x)) :
    ∃ col circ, Z.link.IsEndColouring col circ ∧ ∀ p, markColour Z col circ p = f p := by
  let col : Canon.PictureEnd → Bool := fun e => decide (∃ i u, f (pointAt Z i u) = true ∧
    if e.2 then Z.link.curve i u = e.1
    else ∃ v > u, Z.link.curve i v = e.1 ∧ ∀ w ∈ Ioo u v, ¬Z.link.IsDoublePoint (i, w))
  have hafter : ∀ i u, col (Z.link.curve i u, true) = f (pointAt Z i u) := by
    refine fun i u => Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ⟨?_, fun h => ⟨i, u, h, rfl⟩⟩)
    rintro ⟨j, w, hw, hj⟩
    obtain ⟨rfl, k, rfl⟩ := Z.link.eq_imp _ _ _ _ hj
    rwa [pointAt_add_int]
  have hbefore : ∀ i {u v}, u < v → (∀ w ∈ Ioo u v, ¬Z.link.IsDoublePoint (i, w)) →
      col (Z.link.curve i v, false) = f (pointAt Z i u) := by
    refine fun i u v huv h => Bool.eq_iff_iff.2
      (decide_eq_true_iff.trans ⟨?_, fun h' => ⟨i, u, h', v, huv, rfl, h⟩⟩)
    rintro ⟨j, w, hw, r, hwr, hj, hgap⟩
    obtain ⟨rfl, k, rfl⟩ := Z.link.eq_imp _ _ _ _ hj
    rw [← hw, ← pointAt_add_int j w k]
    refine congrArg f ?_
    rcases le_total u (w + k) with h' | h'
    · exact (pointAt_eq_of_gap h' fun a ha => h a ⟨ha.1, ha.2.trans_lt (by gcongr)⟩).symm
    · refine pointAt_eq_of_gap h' fun a ha => ?_
      rw [← sub_add_cancel a (k : ℝ), isDoublePoint_add_int]
      exact hgap _ ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hthrough : ∀ i s b, ¬Z.link.IsDoublePoint (i, s) →
      col (Z.link.curve i s, b) = f (pointAt Z i s) := by
    intro i s b h
    cases b
    · rcases exists_freeCircle_or_isLast i s with ⟨k, rfl⟩ | ⟨x, t, ht, hxt, hgap⟩
      · rw [hbefore _ (sub_one_lt s) fun w _ => not_isDoublePoint_freeCircle _ k w,
          pointAt_freeCircle, pointAt_freeCircle]
      · rw [pointAt_eq_of_gap ht hgap]
        exact hbefore i (ht.lt_of_ne fun e => h (e ▸ (isDoublePoint_iff_strand _).2 ⟨x, hxt⟩))
          fun w hw => hgap w (Ioo_subset_Ioc_self hw)
    · exact hafter i s
  let circ : Set (EuclideanSpace ℝ (Fin 3)) → Bool := fun C =>
    decide (∃ p ∈ C, col (p, true) = true)
  have hcirc : ∀ k, circ (Z.drawing.circleSet k) = f (.inr k) := by
    refine fun k => Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ⟨?_, fun h => ⟨_, ⟨0, rfl⟩, ?_⟩⟩)
    · rintro ⟨_, ⟨u, rfl⟩, h⟩
      rwa [hafter, pointAt_freeCircle] at h
    · rwa [hafter, pointAt_freeCircle]
  refine ⟨col, circ, ⟨fun i s δ hδ h => ?_, fun i s h => ?_, fun i s b h => ?_⟩, ?_⟩
  · rw [hafter, hbefore i (lt_add_of_pos_right s hδ) h]
  · rw [hthrough i s _ h, hthrough i s _ h]
  · rcases exists_freeCircle_or_isLast i s with ⟨k, rfl⟩ | ⟨x, t, -, hxt, -⟩
    · rw [hthrough _ s b (h s), pointAt_freeCircle]
      exact (hcirc k).symm
    · exact absurd ((isDoublePoint_iff_strand _).2 ⟨x, hxt⟩) (h t)
  have hout : ∀ x, f (pointAt Z (Z.drawing.strand x).1 (Z.drawing.strand x).2) =
      f (.inl (x.1, Z.diagram.outSlot x.1 x.2)) := fun x => congrArg f
    (pointAt_of_isLast ⟨_, le_rfl, ⟨rfl, 0, by simp⟩, by simp⟩)
  rintro (z | k)
  swap
  · exact hcirc k
  obtain ⟨x, hz | hz⟩ := exists_outSlot Z.diagram z
  · rw [hz, ← hout, ← hafter]
    exact congrArg col (slotEnd_outSlot Z.drawing x)
  · obtain ⟨c, b, he, hcomp, δ, hδ, -, ⟨k, hk⟩, hgap⟩ := Z.drawing.next x.1 x.2
    rw [← hz, Z.diagram.edge_edge] at he
    rw [← hf, hz, ← hout, ← hbefore _ (lt_add_of_pos_right _ hδ) hgap, hk, curve_add_int, he]
    exact congrArg col ((slotEnd_inSlot Z.drawing (c, b)).trans (by rw [hcomp]))

end KhRTwo

end
