/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.StripTangle.RowRelations
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Drawn
import Canon.Lemmas.Tangle.BandAssembly

/-!
# Slabs of a moving picture that keep their rows

A family of tangles whose projections are immersed moves a picture by isotopies of the strip and the
second and third Reidemeister moves.  Near any time of a generic family, the rows that are read
between two regular levels change by regular moves only.

## Main definitions

* `TangleB.slabRows`: the rows of a word of slabs, without directions.
* `TangleB.IsRowStable`: near a time, the rows between two levels change by regular moves only.

## Main results

* `TangleB.isRowStable_of_isProjImmersed`: this holds for any two regular levels of an immersed
  member of a generic family.
-/

open Autonomous.WordCat (Slab Gen IsPath)
open Diagram Diagram.Sliced
open Filter Set
open FurtherTheory.CylinderValues (slabPicture)
open FurtherNotions.UndirectedTangle (isSliced_pictureRows map_slabPicture_map pictureRow pictureRows
  pictureRows_append pictureRows_wider)
open TangleB.RibbonCat (sig exists_isPath_of_map)
open scoped Topology

namespace TangleB

variable {a c : ℕ} {G : ℝ → TangleB a c} {e p q r : ℝ} {l l' : List Bool} {W W' : List (Slab sig)}

/-! ### The rows of a word of slabs -/

/-- The rows of a word of slabs, from the top down, without the directions of the strands. -/
def slabRows (W : List (Slab sig)) : List (List Elementary) := pictureRows (W.map slabPicture)

theorem slabRows_append (W W' : List (Slab sig)) :
    slabRows (W ++ W') = slabRows W' ++ slabRows W := by
  rw [slabRows, List.map_append, pictureRows_append, slabRows, slabRows]

theorem slabRows_map (L R : List Bool) (W : List (Slab sig)) :
    slabRows (W.map (Slab.addLeft L ∘ Slab.addRight R)) =
      (slabRows W).map (pad L.length R.length) := by
  rw [slabRows, map_slabPicture_map, pictureRows_wider, slabRows]

theorem isSliced_slabRows (h : IsPath l W l') : IsSliced (slabRows W) l.length l'.length :=
  isSliced_pictureRows h

/-- Words whose rows differ by regular moves may be put between vertical strands. -/
theorem regularEq_slabRows_map {L R m m' : List Bool}
    (h : ∀ l l', IsPath l W l' → IsPath l W' l' →
      RegularEq l.length l'.length (slabRows W) (slabRows W'))
    (hW : IsPath (L ++ (m ++ R)) (W.map (Slab.addLeft L ∘ Slab.addRight R)) (L ++ (m' ++ R)))
    (hW' : IsPath (L ++ (m ++ R)) (W'.map (Slab.addLeft L ∘ Slab.addRight R)) (L ++ (m' ++ R))) :
    RegularEq (L ++ (m ++ R)).length (L ++ (m' ++ R)).length
      (slabRows (W.map (Slab.addLeft L ∘ Slab.addRight R)))
      (slabRows (W'.map (Slab.addLeft L ∘ Slab.addRight R))) := by
  obtain ⟨k, hk, hW⟩ := exists_isPath_of_map hW
  obtain ⟨k', hk', hW'⟩ := exists_isPath_of_map hW'
  obtain rfl : m' = k := List.append_cancel_right (List.append_cancel_left hk)
  obtain rfl : m' = k' := List.append_cancel_right (List.append_cancel_left hk')
  simpa [slabRows_map, Nat.add_assoc] using
    (h _ _ hW hW').inside [] [] L.length R.length rfl rfl rfl rfl

/-- Two pieces far apart pass one another. -/
theorem regularEq_interchange (L K R : List Bool) (g g' : Gen sig) :
    RegularEq (L ++ (g.dom ++ (K ++ (g'.dom ++ R)))).length
      (L ++ (g.cod ++ (K ++ (g'.cod ++ R)))).length
      (slabRows [⟨L, g, K ++ (g'.dom ++ R)⟩, ⟨L ++ (g.cod ++ K), g', R⟩])
      (slabRows [⟨L ++ (g.dom ++ K), g', R⟩, ⟨L, g, K ++ (g'.cod ++ R)⟩]) := by
  have key : ∀ g : Gen sig, ∃ e : Elementary, e.ends false = g.dom.length ∧
      e.ends true = g.cod.length ∧ ∀ l r : List Bool,
        pictureRow (slabPicture ⟨l, g, r⟩) = pad l.length r.length [e] := fun g => by
    rcases g with ⟨p, s, t⟩ | s | s
    exacts [⟨FurtherNotions.UndirectedTangle.cross p, by cases p <;> rfl, by cases p <;> rfl,
        fun _ _ => rfl⟩,
      ⟨.min, rfl, rfl, fun _ _ => rfl⟩, ⟨.max, rfl, rfl, fun _ _ => rfl⟩]
  obtain ⟨e, h₁, h₂, h⟩ := key g
  obtain ⟨e', h₁', h₂', h'⟩ := key g'
  simpa [slabRows, pictureRows, h, h', h₁, h₂, h₁', h₂', Nat.add_assoc] using
    (regularEq_exchange L.length K.length R.length e e').symm

/-! ### Slabs that keep their rows -/

/-- Near the time `e` the rows of the family `G` between the heights `p` and `q` change by regular
moves only: the two levels are regular at the time `e`, and the rows that are read between them at
the nearby times in Morse position differ by regular moves from those of one word. -/
def IsRowStable (G : ℝ → TangleB a c) (e p q : ℝ) : Prop :=
  ∃ (l l' : List Bool) (W₀ : List (Slab sig)), (G e).IsLevelWord 0 (G e).width p l ∧
    (G e).IsLevelWord 0 (G e).width q l' ∧ ∀ᶠ u in 𝓝 e, IsMorseAt G u →
      ∃ W, (G u).IsWordIn 0 (G u).width p q [] W ∧
        RegularEq l.length l'.length (slabRows W) (slabRows W₀)

/-- Two such slabs one above the other. -/
theorem IsRowStable.trans (h : IsRowStable G e p q) (h' : IsRowStable G e q r) (hpq : p ≤ q)
    (hqr : q ≤ r) : IsRowStable G e p r := by
  obtain ⟨l, m, W₀, hl, hm, h⟩ := h
  obtain ⟨m', l', V₀, hm', hl', h'⟩ := h'
  obtain rfl := hm.unique hm'
  refine ⟨l, l', W₀ ++ V₀, hl, hl', ?_⟩
  filter_upwards [h, h'] with u hu hu' hmu
  obtain ⟨W, hW, e⟩ := hu hmu
  obtain ⟨V, hV, e'⟩ := hu' hmu
  exact ⟨W ++ V, hW.append hpq hqr hV, by simpa [slabRows_append] using e.stack e'⟩

/-- A slab that reads one of two words near the time `e`, whose rows differ by regular moves. -/
theorem isRowStable_of_eventually_or (hG : IsSmoothFamily G) (hpq : p ≤ q) (hp : 0 ≤ p)
    (hq : q ≤ (G e).height) (hl : (G e).IsLevelWord 0 (G e).width p l)
    (hl' : (G e).IsLevelWord 0 (G e).width q l')
    (hw : ∀ᶠ u in 𝓝 e, IsMorseAt G u → (G u).IsWordIn 0 (G u).width p q [] W ∨
      (G u).IsWordIn 0 (G u).width p q [] W')
    (h : IsPath l W l' → IsPath l W' l' →
      RegularEq l.length l'.length (slabRows W) (slabRows W')) : IsRowStable G e p q := by
  -- the two levels keep their words near the time `e`
  have hlev : ∀ z ∈ Icc p q, ∀ l₀, (G e).IsLevelWord 0 (G e).width z l₀ →
      ∀ᶠ u in 𝓝 e, (G u).IsLevelWord 0 (G u).width z l₀ := fun z hz l₀ h₀ =>
    (((Continuous.prodMk_left z).tendsto e).eventually (h₀.eventually hG)).mono
      fun u hu => hG.width_eq e u ▸ hu ⟨hp.trans hz.1, hz.2.trans hq⟩
  have key : ∀ᶠ u in 𝓝 e, ∀ V, (G u).IsWordIn 0 (G u).width p q [] V → IsPath l V l' := by
    filter_upwards [hlev p (left_mem_Icc.2 hpq) l hl, hlev q (right_mem_Icc.2 hpq) l' hl']
      with u h₁ h₂ V hV
    exact hV.isPath hpq hp (hG.height_eq e u ▸ hq) h₁ h₂
  by_cases hW : IsPath l W l'
  · refine ⟨l, l', W, hl, hl', ?_⟩
    filter_upwards [hw, key] with u hu hk hm
    obtain hu | hu := hu hm
    exacts [⟨W, hu, .refl (isSliced_slabRows hW)⟩, ⟨W', hu, (h hW (hk _ hu)).symm⟩]
  · refine ⟨l, l', W', hl, hl', ?_⟩
    filter_upwards [hw, key] with u hu hk hm
    obtain hu | hu := hu hm
    exacts [absurd (hk _ hu) hW, ⟨W', hu, .refl (isSliced_slabRows (hk _ hu))⟩]

/-- A slab all of whose levels are regular or carry one node. -/
theorem isRowStable_of_forall_level (hG : IsSmoothFamily G) (hpq : p ≤ q) (hp : 0 ≤ p)
    (hq : q ≤ (G e).height) (hl : ∃ l, (G e).IsLevelWord 0 (G e).width p l)
    (hl' : ∃ l, (G e).IsLevelWord 0 (G e).width q l)
    (h : ∀ z ∈ Icc p q, (∃ l, (G e).IsLevelWord 0 (G e).width z l) ∨
      ∃ s, (G e).IsLayerAt 0 (G e).width z s) : IsRowStable G e p q := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨l', hl'⟩ := hl'
  obtain ⟨W, hW⟩ := exists_isWordIn hpq hp hq hl hl' h
  refine isRowStable_of_eventually_or (W := W) (W' := W) hG hpq hp hq hl hl' ?_
    fun h _ => .refl (isSliced_slabRows h)
  filter_upwards [hW.eventually hG hpq hp hq] with u hu _
  exact .inl (hG.width_eq e u ▸ hu)

/-- From the window of an event to the slab of its level. -/
theorem IsWordPairAt.exists_isRowStable {x : ℝ × ℝ} (h : IsWordPairAt G e x W W')
    (hG : IsSmoothFamily G) (hnot : ¬IsMorseAt G e) (hx : 0 < x.1 ∧ x.1 < (G e).width)
    (hz : 0 < x.2 ∧ x.2 < (G e).height) {L R : List Bool} (hL : (G e).IsStrandWord 0 x.1 x.2 L)
    (hR : (G e).IsStrandWord x.1 (G e).width x.2 R)
    (hrel : ∀ l l', IsPath l W l' → IsPath l W' l' →
      RegularEq l.length l'.length (slabRows W) (slabRows W')) :
    ∃ δ > 0, ∀ p q : ℝ, x.2 - δ < p → p < x.2 → x.2 < q → q < x.2 + δ → IsRowStable G e p q := by
  obtain ⟨ε₀, hε₀, hframe⟩ := h.exists_frame hG hx hz hL hR
  obtain ⟨h0x₀, hx₁W, δ, hδ, hslab⟩ := hframe (x.1 - ε₀ / 2) (x.1 + ε₀ / 2) (by linarith)
    (by linarith) (by linarith) (by linarith)
  refine ⟨δ, hδ, fun p q hp hpz hzq hq => ?_⟩
  have hpq : p ≤ q := (hpz.trans hzq).le
  obtain ⟨⟨hp0, hqH⟩, hside, hstat, hdyn⟩ := hslab p q hp hpz hzq hq
  obtain ⟨lp, hlp⟩ := hstat p (left_mem_Icc.2 hpq) hpz.ne
  obtain ⟨lq, hlq⟩ := hstat q (right_mem_Icc.2 hpq) hzq.ne'
  have hfull : ∀ z ∈ Icc p q, ∀ l, (G e).IsLevelWord (x.1 - ε₀ / 2) (x.1 + ε₀ / 2) z l →
      (G e).IsLevelWord 0 (G e).width z (L ++ (l ++ R)) := fun z hz l hl =>
    (hside z hz).1.append (hl.append (hside z hz).2 (by linarith) hx₁W) h0x₀ (by linarith)
  refine isRowStable_of_eventually_or hG hpq hp0.le hqH.le (hfull p (left_mem_Icc.2 hpq) lp hlp)
    (hfull q (right_mem_Icc.2 hpq) lq hlq) (W := W.map (Slab.addLeft L ∘ Slab.addRight R))
    (W' := W'.map (Slab.addLeft L ∘ Slab.addRight R)) ?_ (regularEq_slabRows_map hrel)
  filter_upwards [hdyn] with u hu hmu
  refine (hu.2 (fun hue => hnot (hue ▸ hmu)) hmu).imp ?_ ?_ <;> intro hw <;>
    exact hw.frame h0x₀ (by linarith) (hG.width_eq e u ▸ hx₁W) hpq hp0.le
      (hG.height_eq e u ▸ hqH.le) hu.1 (fun m hm => absurd hm List.not_mem_nil)

/-- Thin slabs round an exceptional level: at a time with nondegenerate defects and generic heights
at which the projection is immersed, a tangency, a triple point, a birth or death of a maximum and a
minimum, a crossing that passes a maximum or a minimum, or two nodes at one height. -/
theorem exists_isRowStable_of_exceptional (hG : IsSmoothFamily G)
    (hd : HasNondegenerateDefects G e) (hh : HasGenericHeights G e) (hi : (G e).IsProjImmersed)
    {z : ℝ} (hz : 0 < z ∧ z < (G e).height)
    (hex : ¬((∃ l, (G e).IsLevelWord 0 (G e).width z l) ∨
      ∃ s, (G e).IsLayerAt 0 (G e).width z s)) :
    ∃ δ > 0, ∀ p q : ℝ, z - δ < p → p < z → z < q → q < z + δ → IsRowStable G e p q := by
  rcases hh.level_cases hG z with h | ⟨x, hx, rfl, L, R, hL, hR⟩ |
    ⟨x, y, rfl, hy, hxy, g, g', L, K, R, hg, hg', hL, hK, hR⟩
  · exact absurd h hex
  · have hnot : ¬IsMorseAt G e := fun hm => hm.not_isHeightDefectOver x hx
    have hx1 : 0 < x.1 ∧ x.1 < (G e).width := by
      obtain ⟨j₀, hj₀, hq, -⟩ := hx.isNodeOver.exists_mem_jets
      exact hq ▸ (G e).fst_mem_Ioo_of_mem_jets hj₀
    rcases (hh.isHeightEventAt hG hd hx).2 with ⟨k, t₀, hcusp, -⟩ |
      ⟨k₁, t₁, k₂, t₂, htan, rfl, hz₁, hz₂⟩ | ⟨k, t, htri, rfl, hzl⟩ | ⟨k, t₀, hbirth, rfl⟩ |
      ⟨k₁, t₁, k₂, t₂, hcc, rfl⟩
    · refine absurd ?_ (hi _ ((G e).comp_mem_jets k hcusp.mem))
      rw [comp_eq_familyCurve, ← deriv_projCurve]
      exact hcusp.deriv_eq_zero
    · obtain ⟨p, s, t, h⟩ := htan.exists_isWordPairAt hG hz₁ hz₂ hz
      refine h.exists_isRowStable hG hnot hx1 hz hL hR fun l l' _ h => ?_
      obtain ⟨rfl, -, rfl⟩ := h
      exact (RegularEq.inv p).symm
    · obtain ⟨p, q, r, s₁, s₂, s₃, hdepth, h⟩ := htri.exists_isWordPairAt hG hzl hz
      refine h.exists_isRowStable hG hnot hx1 hz hL hR fun l l' h _ => ?_
      obtain ⟨rfl, -, -, rfl⟩ := h
      exact .braid p q r hdepth
    · obtain ⟨b, h | h⟩ := hbirth.exists_isWordPairAt hG hz
      · refine h.exists_isRowStable hG hnot hx1 hz hL hR fun l l' _ h => ?_
        obtain ⟨rfl, -, rfl⟩ := h
        exact RegularEq.zig.symm
      · refine h.exists_isRowStable hG hnot hx1 hz hL hR fun l l' _ h => ?_
        obtain ⟨rfl, -, rfl⟩ := h
        exact RegularEq.zag.symm
    · obtain ⟨p, s, t, h | h⟩ := hcc.exists_isWordPairAt hG
      · refine h.exists_isRowStable hG hnot hx1 hz hL hR fun l l' h _ => ?_
        obtain ⟨rfl, -, rfl⟩ := h
        exact .turnMax p
      · refine h.exists_isRowStable hG hnot hx1 hz hL hR fun l l' h _ => ?_
        obtain ⟨rfl, -, rfl⟩ := h
        exact .turnMin p
  · obtain ⟨δ, hδ, h⟩ :=
      exists_isWordIn_width_of_isNode_isNode hG hg hg' hxy hy.symm hL hK hR hz
    refine ⟨min δ (min x.2 ((G e).height - x.2)),
      lt_min hδ (lt_min hz.1 (sub_pos.2 hz.2)), fun p q hp hpz hzq hq => ?_⟩
    have h₁ := min_le_left δ (min x.2 ((G e).height - x.2))
    have h₂ := (min_le_right δ (min x.2 ((G e).height - x.2))).trans (min_le_left _ _)
    have h₃ := (min_le_right δ (min x.2 ((G e).height - x.2))).trans (min_le_right _ _)
    have hpq : p ≤ q := (hpz.trans hzq).le
    obtain ⟨hreg, hw⟩ := h p q (by linarith) hpz hzq (by linarith)
    obtain ⟨l, hl⟩ := hreg p (left_mem_Icc.2 hpq) hpz.ne
    obtain ⟨l', hl'⟩ := hreg q (right_mem_Icc.2 hpq) hzq.ne'
    refine isRowStable_of_eventually_or hG hpq (by linarith) (by linarith) hl hl' hw fun h _ => ?_
    obtain ⟨rfl, -, rfl⟩ := h
    simpa [Slab.src, Slab.tgt] using regularEq_interchange L K R g g'

/-- **The rows between two regular levels change by regular moves**, near a time with nondegenerate
defects and generic heights at which the projection is immersed. -/
theorem isRowStable_of_isProjImmersed (hG : IsSmoothFamily G) (hd : HasNondegenerateDefects G e)
    (hh : HasGenericHeights G e) (hi : (G e).IsProjImmersed) (hpq : p < q) (hp : 0 ≤ p)
    (hq : q ≤ (G e).height) (hl : ∃ l, (G e).IsLevelWord 0 (G e).width p l)
    (hl' : ∃ l, (G e).IsLevelWord 0 (G e).width q l) : IsRowStable G e p q := by
  set R : Set ℝ := {z | ∃ l, (G e).IsLevelWord 0 (G e).width z l}
  set E : Set ℝ := {z | ¬((∃ l, (G e).IsLevelWord 0 (G e).width z l) ∨
    ∃ s, (G e).IsLayerAt 0 (G e).width z s)}
  have hfin := hh.finite_setOf_not_isLevelWord hG hd
  have hR : ∀ p q : ℝ, p < q → ∃ r ∈ Ioo p q, r ∈ R := fun p q hpq => by
    obtain ⟨r, hr, h⟩ := (Ioo_infinite hpq).exists_notMem_finite hfin
    exact ⟨r, hr, not_not.1 h⟩
  -- slabs without exceptional level
  have hfree : ∀ p q : ℝ, p ≤ q → p ∈ R → q ∈ R → 0 ≤ p → q ≤ (G e).height →
      (∀ z ∈ Ioo p q, z ∉ E) → IsRowStable G e p q := by
    intro p q hpq hp hq h0 hH hno
    refine isRowStable_of_forall_level hG hpq h0 hH hp hq fun z hz => ?_
    obtain rfl | h₁ := eq_or_lt_of_le hz.1
    · exact .inl hp
    obtain rfl | h₂ := eq_or_lt_of_le hz.2
    · exact .inl hq
    exact not_not.1 (hno z ⟨h₁, h₂⟩)
  refine slab_induction (E := E) (R := R) (P := fun p q => 0 ≤ p → q ≤ (G e).height →
    IsRowStable G e p q) (hfin.subset fun z hz h => hz (.inl h)) hR ?_ ?_ hpq hl hl' hp hq
  · intro p q hpq hp hq hs h0 hH
    by_cases hem : ∀ z ∈ Ioo p q, z ∉ E
    · exact hfree p q hpq.le hp hq h0 hH hem
    push Not at hem
    obtain ⟨z, hz, hzE⟩ := hem
    obtain ⟨δ, hδ, hthin⟩ := exists_isRowStable_of_exceptional hG hd hh hi
      ⟨h0.trans_lt hz.1, hz.2.trans_le hH⟩ hzE
    obtain ⟨p', hp', hpR⟩ := hR (max p (z - δ)) z (max_lt hz.1 (by linarith))
    obtain ⟨q', hq', hqR⟩ := hR z (min q (z + δ)) (lt_min hz.2 (by linarith))
    have hpp : p < p' := (le_max_left _ _).trans_lt hp'.1
    have hqq : q' < q := hq'.2.trans_le (min_le_left _ _)
    have h₁ : IsRowStable G e p p' := hfree p p' hpp.le hp hpR h0
      (hp'.2.le.trans (hz.2.le.trans hH)) fun y hy hyE => hy.2.not_ge <| hp'.2.le.trans
        (hs ⟨hzE, hz⟩ ⟨hyE, hy.1, hy.2.trans (hp'.2.trans hz.2)⟩).le
    have h₂ : IsRowStable G e q' q := hfree q' q hqq.le hqR hq (h0.trans (hz.1.trans hq'.1).le) hH
      fun y hy hyE => hy.1.not_ge <|
        (hs ⟨hyE, (hz.1.trans hq'.1).trans hy.1, hy.2⟩ ⟨hzE, hz⟩).le.trans hq'.1.le
    exact (h₁.trans (hthin p' q' ((le_max_right _ _).trans_lt hp'.1) hp'.2 hq'.1
      (hq'.2.trans_le (min_le_right _ _))) hpp.le (hp'.2.trans hq'.1).le).trans h₂
      (hpp.trans (hp'.2.trans hq'.1)).le hqq.le
  · exact fun p q r hpq hqr _ _ _ h₁ h₂ h0 hH =>
      (h₁ h0 (hqr.le.trans hH)).trans (h₂ (h0.trans hpq.le) hH) hpq.le hqr.le

end TangleB
