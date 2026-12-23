/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.SheetPaths

/-!
# The degrees of the paths to the sides and slits of the coupons

Degrees on the cut book that are those of the map seen by the viewer give the paths below the
slots to the near side of a coupon the element of the coupon, the path to the left end of the slit
at which an arc starts the label of the slot, both read against the paths to the base point at the
corners, and the lower half of the slit the difference of the paths at the two corners.

## Main results

* `FurtherProofs.HQFTComparison.deg_toMiddle`, `deg_toEdge`: to the near side of a coupon.
* `FurtherProofs.HQFTComparison.deg_toLeftEnd`: from the base point to the left end.
* `FurtherProofs.HQFTComparison.deg_lowerHalf`: from the left end to the right end.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior HQFTExterior
open DefectTQFT.SurgeryHQFT (PathDegree mapDegree)
open DefectTQFT.SurgeryHQFT.OpenBook
open Complex (I)

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) (γ : ∀ z, Path x z)

/-- The path seen by the viewer has the degree of the path of the filling, between the classes of
the homotopy at its ends. -/
theorem mapDegree_viewed {u v : ↥P.graph.supportᶜ} (q : Path u v) :
    (mapDegree φ γ Q.viewed).deg q = (pathClass φ γ (Q.homotopy.evalAt u))⁻¹ *
      ((mapDegree φ γ P.map).deg q * pathClass φ γ (Q.homotopy.evalAt v)) := by
  rw [mapDegree_mul_evalAt φ γ Q.homotopy q, inv_mul_cancel_left]

theorem pathClass_cornerPath (a : P.graph.Arc) (b : Bool) :
    pathClass φ γ (cornerPath P (.inr (a, b))) =
      (mapDegree φ γ P.map).deg (rimCurve P.graph (.inr (a, b))) *
        (pathClass φ γ (P.colouring.arcTrack a))⁻¹ := by
  show pathClass φ γ (Path.trans _ _) = _
  rw [pathClass_trans, ← pathClass_symm, pathClass_eq_mapDegree φ γ P.map
    ((rimCurve P.graph (.inr (a, b))).map P.map.continuous) (rimCurve P.graph (.inr (a, b)))
    fun _ => rfl]
  rfl

theorem pathClass_cornerPath_pole (c : Fin P.graph.coupons) :
    pathClass φ γ (cornerPath P (.inl (c, false))) =
      (pathClass φ γ (P.colouring.couponTrack c))⁻¹ := by
  show pathClass φ γ (Path.trans _ _) = _
  rw [pathClass_trans, ← pathClass_symm,
    pathClass_eq_one_of_const φ γ ((rimCurve P.graph (.inl (c, false))).map P.map.continuous)
      fun _ => rfl, one_mul]
  rfl

variable (hγ : γ x = Path.refl x) {ρ : PathDegree (CutBook Q.word Q.layout.rects) G}
  (hρ : ∀ {u v} (q : Path u v) {u' v' : ↥P.graph.supportᶜ} (q' : Path u' v'),
    (∀ t, bookPlace Q (q t) = q' t) → ρ.deg q = (mapDegree φ γ Q.viewed).deg q')

include hγ hρ

/-- **From the base point to the middle of the near side of a coupon.** -/
theorem deg_toMiddle (c : Fin P.graph.coupons) {q₂ : punctured Q.slots}
    (hq₂ : (q₂ : ℂ) = edgePoint Q c (1 / 2) 1) (i₂ : (q₂ : ℂ).im < 0)
    (i₀ : (basePt Q.slots : ℂ).im < 0) :
    (ρ.comap (pageFront Q.word Q.layout.rects)).deg (straightBelow (basePt Q.slots) q₂ i₀ i₂) =
      Q.shift c * pathClass φ γ (P.colouring.couponTrack c) *
        pathClass φ γ (Q.homotopy.evalAt (P.graph.couponBase c)) := by
  set front := pageFront Q.word Q.layout.rects
  have hsize := firstSlot_add_size_le Q c
  have hr : (1 : ℝ) ≤ P.graph.size c := Nat.one_le_cast.2 (P.graph.size_pos c)
  have hf : (0 : ℝ) ≤ P.firstSlot Q.segments c := Nat.cast_nonneg _
  set m : ℝ := (P.firstSlot Q.segments c : ℝ) - 3 / 8 + ((P.graph.size c : ℝ) - 1 / 4) / 2 with hm
  let q₁ : punctured Q.slots := ⟨(m : ℂ) - I, mem_punctured_of_im_ne (by simp)⟩
  have hq₂' : (q₂ : ℂ) = (m : ℂ) - (1 / 8 : ℝ) * I := by
    rw [hq₂, edgePoint, hm]
    push_cast
    ring
  have i₁ : (q₁ : ℂ).im < 0 := by simp [q₁]
  set high := straightBelow (basePt Q.slots) q₁ i₀ i₁
  set col := straightBelow q₁ q₂ i₁ i₂
  have split : (ρ.comap front).deg (straightBelow (basePt Q.slots) q₂ i₀ i₂) =
      ρ.deg (high.map front.continuous) * ρ.deg (col.map front.continuous) := by
    simp only [← PathDegree.comap_deg, ← (ρ.comap front).deg_trans]
    refine (ρ.comap front).deg_eq_of_starConvex (s := {z | z.im < 0})
      ((convex_halfSpace_im_lt 0).starConvex (x := -I) (by simp))
      (fun z hz => mem_punctured_of_im_ne (ne_of_lt hz)) _ _ rfl rfl
      (fun s => straight_mem_of_im_neg i₀ i₂ s) fun s => ?_
    rw [Path.trans_apply]
    split_ifs <;> exact straight_mem_of_im_neg (by assumption) (by assumption) _
  -- the line high on the viewer's side
  have hhigh : ∀ s, ∃ h : bookPlace Q (front (high s)) ∈ P.graph.supportᶜ,
      Q.viewed ⟨_, h⟩ = x := fun s => by
    have e : (high s : ℂ) = ((s : ℝ) * m : ℝ) - I := by
      refine (straight_apply _ _ _ s).trans ?_
      simp [basePt, q₁]
      ring
    have hle : (s : ℝ) * m ≤ Q.slots - 1 / 2 ∧ -1 ≤ (s : ℝ) * m := by
      constructor <;> nlinarith [s.2.1, s.2.2]
    have hp : (high s : ℂ) ∈ page Q.slots :=
      mem_page_of_below (by rw [e]; simpa using hle.1) (by rw [e]; simpa using hle.2)
        (by rw [e]; simp) (by rw [e]; simp; norm_num)
    have ht : (toPage Q.slots (high s) : ℂ) = ((s : ℝ) * m : ℝ) - I := (toPage_of_mem hp).trans e
    exact exists_bookPlace_high Q (y := (toPage Q.slots (high s), ⟨0, le_rfl, zero_le_one⟩))
      ⟨by rw [ht]; simpa using hle.2, by rw [ht]; simpa using hle.1⟩ (by rw [ht]; simp)
  have hcol : ∀ s : unitInterval, bookPlace Q (front (col s)) =
      Q.surgery (Knot.stereoInv (spacePoint Q.slots ((m : ℂ) - (1 - 7 / 8 * s : ℝ) * I) 0)) :=
    fun s => by
    have e : (col s : ℂ) = (m : ℂ) - (1 - 7 / 8 * s : ℝ) * I := by
      refine (straight_apply _ _ _ s).trans ?_
      simp [q₁, hq₂']
      ring
    have hp : (col s : ℂ) ∈ page Q.slots := by
      refine mem_page_of_below ?_ ?_ ?_ ?_ <;> rw [e] <;> simp <;> linarith [s.2.1, s.2.2]
    have ht := (toPage_of_mem hp).trans e
    refine (bookPlace_column Q c (y := (toPage Q.slots (col s), ⟨0, le_rfl, zero_le_one⟩)) rfl s.2
      ht).trans ?_
    rw [show ((toPage Q.slots (col s) : page Q.slots) : ℂ) = _ from ht]
  obtain ⟨p, hp, hshift⟩ := Q.shift_eq c
  have mhigh : ∀ s, bookPlace Q (front (high s)) ∈ P.graph.supportᶜ := fun s => (hhigh s).1
  have mcol : ∀ s : unitInterval, bookPlace Q (front (col s)) ∈ P.graph.supportᶜ := fun s => by
    rw [hcol s]
    exact (hp s).1
  let u₁ : ↥P.graph.supportᶜ := ⟨bookPlace Q (front q₁), by simpa using mhigh 1⟩
  obtain ⟨l₁, hl₁⟩ := exists_placedPath (g := bookPlace Q) (high.map front.continuous) mhigh
    ⟨bookPlace Q (front (basePt Q.slots)), by simpa using mhigh 0⟩ u₁ rfl rfl
  obtain ⟨l₂, hl₂⟩ := exists_placedPath (g := bookPlace Q) (col.map front.continuous) mcol u₁
    (P.graph.couponBase c) rfl
    (bookPlace_pageFront_edge Q c (by norm_num) (by norm_num) hq₂)
  have d₁ : (mapDegree φ γ Q.viewed).deg l₁ = 1 :=
    mapDegree_eq_one_of_const φ γ _ l₁ (z := x) fun s => by
      obtain ⟨h, e⟩ := hhigh s
      exact (congrArg Q.viewed (Subtype.ext (hl₁ s).symm)).trans e
  have d₂ : (mapDegree φ γ Q.viewed).deg l₂ = pathClass φ γ p :=
    (pathClass_eq_deg_of_liesAlong φ γ hp l₂ fun s => (hl₂ s).symm.trans (hcol s)).symm
  rw [split, hρ _ l₁ hl₁, hρ _ l₂ hl₂, d₁, d₂, ← hshift, pathClass_of_loop φ γ hγ, pathClass_trans,
    pathClass_trans, pathClass_symm, pathClass_symm]
  group

/-- **From the bottom to the near side of a coupon.** -/
theorem deg_toEdge (c : Fin P.graph.coupons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {q : punctured Q.slots} (hq : (q : ℂ) = edgePoint Q c u 1)
    (p : Path (vertexPt (n := Q.slots) .bottom) q) (hp : ∀ t, (p t : ℂ).im < 0)
    {v : ↥P.graph.supportᶜ}
    (l : Path v ⟨rimVertex P.graph (.inl (c, false)), rimVertex_mem P.graph _⟩)
    (hv : bookPlace Q (pageFront Q.word Q.layout.rects q) = v)
    (hl : ∀ t, (l t : P.bare.W) = P.graph.coupon c (boxMix (u, 1 / 2, 1) (poleBox false) t)) :
    (ρ.comap (pageFront Q.word Q.layout.rects)).deg p =
      (ρ.comap (pageFront Q.word Q.layout.rects)).deg (bottomPath Q.slots) * Q.shift c *
        pathClass φ γ (P.colouring.couponTrack c) * ((mapDegree φ γ P.map).deg l)⁻¹ *
          pathClass φ γ (Q.homotopy.evalAt v) := by
  set front := pageFront Q.word Q.layout.rects
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  let q₂ : punctured Q.slots := ⟨edgePoint Q c (1 / 2) 1,
    mem_punctured_of_im_ne (by rw [im_edgePoint]; norm_num)⟩
  have i₀ : (basePt Q.slots : ℂ).im < 0 := by simp [basePt]
  have i₂ : (q₂ : ℂ).im < 0 := by simp [q₂, im_edgePoint]; norm_num
  have iq : (q : ℂ).im < 0 := by rw [hq, im_edgePoint]; norm_num
  have hB := im_vertexPt_bottom (n := Q.slots)
  set side := straightBelow q₂ q i₂ iq
  have split : (ρ.comap front).deg p = (ρ.comap front).deg (bottomPath Q.slots) *
      ((ρ.comap front).deg (straightBelow (basePt Q.slots) q₂ i₀ i₂) *
        ρ.deg (side.map front.continuous)) := by
    simp only [← PathDegree.comap_deg, ← (ρ.comap front).deg_trans]
    refine (ρ.comap front).deg_eq_of_starConvex (s := {z | z.im < 0})
      ((convex_halfSpace_im_lt 0).starConvex (x := -I) (by simp))
      (fun z hz => mem_punctured_of_im_ne (ne_of_lt hz)) _ _ rfl rfl hp fun s => ?_
    rw [Path.trans_apply]
    split_ifs
    · exact straight_mem_of_im_neg hB (by simp [basePt]) _
    · rw [Path.trans_apply]
      split_ifs <;> exact straight_mem_of_im_neg (by assumption) (by assumption) _
  have hside : ∀ s, bookPlace Q (front (side s)) ∈ P.graph.coupon c '' upperBox := fun s => by
    have hs : (1 - (s : ℝ)) * (1 / 2) + s * u ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [s.2.1, s.2.2, hu.1, hu.2]
    refine ⟨((1 - (s : ℝ)) * (1 / 2) + s * u, 1 / 2, 1),
      ⟨⟨hs, by norm_num, by norm_num⟩, by norm_num⟩,
      (bookPlace_pageFront_edge Q c hs (by norm_num) ?_).symm⟩
    refine (straight_apply _ _ _ s).trans ?_
    simp [q₂, hq, edgePoint]
    ring
  obtain ⟨l', hl'⟩ := exists_placedPath (g := bookPlace Q) (side.map front.continuous)
    (fun s => by
      obtain ⟨b, hb, e⟩ := hside s
      exact (show bookPlace Q (front (side s)) = _ from e.symm) ▸
        coupon_upperBox_notMem P.graph c hb)
    (P.graph.couponBase c) v (bookPlace_pageFront_edge Q c hhalf (by norm_num) rfl) hv
  have hll : (mapDegree φ γ P.map).deg l' * (mapDegree φ γ P.map).deg l = 1 := by
    have m₂ : poleBox false ∈ FieldTheoryResults.SurgeryHQFT.box := poleBox_mem false
    rw [← PathDegree.deg_trans, ← (mapDegree φ γ P.map).deg_refl (P.graph.couponBase c)]
    refine deg_eq_of_mem_image P.graph _ (P.graph.isBoxEmbedding_coupon c) starConvex_upperBox
      (fun _ h => h.1) (fun _ h => coupon_upperBox_notMem P.graph c h) _ _ rfl rfl (fun t => ?_)
      fun _ => ⟨_, ⟨m₂, by norm_num [poleBox]⟩, rfl⟩
    rw [Path.trans_apply]
    split_ifs
    · rw [← hl']
      exact hside _
    · exact ⟨_, ⟨boxMix_mem ⟨hu, by norm_num, by norm_num⟩ m₂ _, by simp [boxMix, poleBox]⟩,
        (hl _).symm⟩
  rw [split, deg_toMiddle Q γ hγ hρ c rfl i₂ i₀, hρ _ l' hl', mapDegree_viewed Q γ l',
    eq_inv_of_mul_eq_one_left hll]
  group

/-- **From the base point to the left end of the slit of an arc.** -/
theorem deg_toLeftEnd (a : P.graph.Arc) :
    (ρ.comap (pageFront Q.word Q.layout.rects)).deg (leg (Q.slot a)) *
        (ρ.comap (pageFront Q.word Q.layout.rects)).deg (quarterPath (Q.slot a)) =
      (Q.topAt (Q.slot a)).1 * (pathClass φ γ (cornerPath P (.inr (a, false))))⁻¹ *
        pathClass φ γ (Q.homotopy.evalAt
          ⟨rimVertex P.graph (.inr (a, false)), rimVertex_mem P.graph _⟩) := by
  obtain ⟨c, j⟩ := a
  set k := Q.slot ⟨c, j⟩
  set front := pageFront Q.word Q.layout.rects
  set δ : ℝ := 1 / 20 + stripWidth / 2 with hδ
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have hsize := firstSlot_add_size_le Q c
  have hr : (1 : ℝ) ≤ P.graph.size c := Nat.one_le_cast.2 (P.graph.size_pos c)
  have hf : (0 : ℝ) ≤ P.firstSlot Q.segments c := Nat.cast_nonneg _
  have hj : (j.val : ℝ) + 1 ≤ P.graph.size c := by exact_mod_cast j.isLt
  have hj₀ : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hk : (k.val : ℂ) = (P.firstSlot Q.segments c : ℂ) + ((j : ℕ) : ℂ) := coe_slot Q ⟨c, j⟩
  let q₂ : punctured Q.slots := ⟨edgePoint Q c (1 / 2) 1,
    mem_punctured_of_im_ne (by rw [im_edgePoint]; norm_num)⟩
  let q₃ : punctured Q.slots := overSlot k (-δ) (by rw [hδ, hw]; norm_num)
  have i₀ : (basePt Q.slots : ℂ).im < 0 := by simp [basePt]
  have i₂ : (q₂ : ℂ).im < 0 := by simp [q₂, im_edgePoint]; norm_num
  have i₃ : (q₃ : ℂ).im < 0 := by
    simp [q₃, overSlot, hδ, hw]; norm_num
  have i₄ : (endPt k false : ℂ).im < 0 := by
    simp [endPt, endOffset, Model.slitDir]
  set low := straightBelow q₂ q₃ i₂ i₃
  set hole := straightBelow q₃ (endPt k false) i₃ i₄
  have split : (ρ.comap front).deg (leg k) * (ρ.comap front).deg (quarterPath k) =
      (ρ.comap front).deg (straightBelow (basePt Q.slots) q₂ i₀ i₂) *
        (ρ.deg (low.map front.continuous) * ρ.deg (hole.map front.continuous)) := by
    simp only [← PathDegree.comap_deg, ← (ρ.comap front).deg_trans]
    refine (ρ.comap front).deg_eq_of_starConvex (s := {z | z.im < 0})
      ((convex_halfSpace_im_lt 0).starConvex (x := -I) (by simp))
      (fun z hz => mem_punctured_of_im_ne (ne_of_lt hz)) _ _ rfl rfl (fun s => ?_) fun s => ?_
    · rw [Path.trans_apply]
      split_ifs <;> exact straight_mem_of_im_neg (by simp [basePt, overSlot]; try norm_num)
        (by simp [overSlot, endPt, endOffset, Model.slitDir]; try norm_num) _
    · rw [Path.trans_apply]
      split_ifs
      · exact straight_mem_of_im_neg i₀ i₂ _
      · rw [Path.trans_apply]
        split_ifs <;> exact straight_mem_of_im_neg (by assumption) (by assumption) _
  have hlow : ∀ s, bookPlace Q (front (low s)) ∈ P.graph.coupon c '' upperBox := fun s => by
    have e : (low s : ℂ) = (P.firstSlot Q.segments c : ℂ) +
        ((((1 - s : ℝ) * (((P.graph.size c : ℝ) - 1) / 2) + s * j : ℝ) : ℂ) -
          ((1 - s : ℝ) * (1 / 8) + s * δ : ℝ) * I) := by
      refine (straight_apply _ _ _ s).trans ?_
      simp [q₂, q₃, overSlot, edgePoint, hk]
      ring
    set z : ℂ := (((1 - s : ℝ) * (((P.graph.size c : ℝ) - 1) / 2) + s * j : ℝ) : ℂ) -
      ((1 - s : ℝ) * (1 / 8) + s * δ : ℝ) * I
    have hre : z.re ∈ Icc (0 : ℝ) ((P.graph.size c : ℝ) - 1) := by
      simp [z]
      constructor <;> nlinarith [s.2.1, s.2.2]
    have him : z.im ∈ Icc (-(1 / 8) : ℝ) (-δ) := by
      simp [z, hδ, hw]
      constructor <;> nlinarith [s.2.1, s.2.2]
    have hfar : ∀ l : Fin (P.graph.size c), δ ≤ ‖z - (l : ℕ)‖ := fun l =>
      le_trans (by simp; linarith [neg_le_abs z.im, him.2]) (Complex.abs_im_le_norm _)
    have hz : z ∈ couponPage (P.graph.size c) :=
      ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩,
        abs_le.2 ⟨him.1, by linarith [him.2, show δ = 9 / 160 by rw [hδ, hw]; norm_num]⟩,
        fun l => le_trans (by rw [hδ, hw]; norm_num) (hfar l)⟩
    have hp : (low s : ℂ) ∈ page Q.slots := by
      refine mem_page_of_below ?_ ?_ ?_ ?_ <;> rw [e] <;> simp <;>
        linarith [hre.1, hre.2, him.1, him.2, show δ = 9 / 160 by rw [hδ, hw]; norm_num]
    rw [bookPlace_pageFront Q c ((toPage_of_mem hp).trans e) hz]
    exact rimPoint_mem_couponUpper P.graph c hz
      (by linarith [him.2, show δ = 9 / 160 by rw [hδ, hw]; norm_num]) hfar
  have hhole : ∀ s, bookPlace Q (front (hole s)) ∈ P.graph.arc ⟨c, j⟩ '' upperBox := fun s => by
    set v : ℂ := (1 - (s : ℝ) : ℂ) * (((-δ : ℝ) : ℂ) * I) + (s : ℂ) * endOffset false
    have e : (hole s : ℂ) = k.val + v := by
      refine (straight_apply _ _ _ s).trans ?_
      simp [q₃, overSlot, endPt, v]
      ring
    have hv : v.im < 0 := by
      have h' : (hole s : ℂ).im < 0 := straight_mem_of_im_neg i₃ i₄ s
      rw [e] at h'
      simpa using h'
    have hn : ‖v‖ ≤ δ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_endOffset, Complex.norm_I, Complex.norm_real,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg s.2.1, Real.norm_of_nonneg (by linarith [s.2.2]), norm_neg,
        Real.norm_of_nonneg (by rw [hδ, hw]; norm_num)]
      nlinarith [s.2.1, s.2.2, show δ = 9 / 160 by rw [hδ, hw]; norm_num]
    obtain ⟨t, ht, hp, h₁, h₂⟩ := exists_toPage_near_hole k (v := v)
      (fun h => by simp [h] at hv) (by linarith [show δ = 9 / 160 by rw [hδ, hw]; norm_num]) e
    have h₂' : ‖t • v‖ ≤ δ := h₂.trans (max_le (by rw [hδ, hw]; norm_num) hn)
    have hz := add_mem_couponPage j h₁
      (by linarith [show δ = 9 / 160 by rw [hδ, hw]; norm_num])
    rw [bookPlace_pageFront Q c (hp.trans (by rw [hk, add_assoc])) hz]
    refine rimPoint_mem_arcUpper P.graph c (b := false) j hz ?_
      (by rw [add_sub_cancel_left]; exact h₂')
    simpa using mul_neg_of_pos_of_neg ht hv
  -- the two points on the graph
  have e₂ : bookPlace Q (front q₂) = P.graph.couponBase c :=
    bookPlace_pageFront_edge Q c (by norm_num) (by norm_num) rfl
  have hi : bookPlace Q (front q₃) = P.graph.arc ⟨c, j⟩ (1 / 2, 1, 1) := by
    have hn : ‖((-δ : ℝ) : ℂ) * I‖ = δ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_neg,
        Real.norm_of_nonneg (by rw [hδ, hw]; norm_num)]
    have hsq : squared (((-δ : ℝ) : ℂ) * I) = ⟨0, -(1 / 8)⟩ := by
      rw [hδ, hw]
      apply Complex.ext <;> norm_num [squared]
    rw [bookPlace_pageFront Q c (z := ((j : ℕ) : ℂ) + ((-δ : ℝ) : ℂ) * I)
      ((toPage_of_mem (slot_add_mem_page k (o := ((-δ : ℝ) : ℂ) * I)
        (by rw [hn, hδ, hw]; norm_num) (by rw [hn, hδ, hw]; norm_num))).trans
          (by simp [q₃, overSlot, hk, add_assoc]))
      (add_mem_couponPage j (by rw [hn, hδ, hw]; norm_num) (by rw [hn, hδ, hw]; norm_num)),
      rimPoint_of_tube P.graph c false (j := j) (by rw [add_sub_cancel_left, hn])]
    refine congrArg (P.graph.arc ⟨c, j⟩) ?_
    rw [add_sub_cancel_left, tubeBox, hsq, hn, hδ, hw]
    simp [sheetSign]
    norm_num
  -- lifts
  have mlow : ∀ s, bookPlace Q (front (low s)) ∈ P.graph.supportᶜ := fun s => by
    obtain ⟨b, hb, e⟩ := hlow s
    exact e ▸ coupon_upperBox_notMem P.graph c hb
  have mhole : ∀ s, bookPlace Q (front (hole s)) ∈ P.graph.supportᶜ := fun s => by
    obtain ⟨b, hb, e⟩ := hhole s
    exact e ▸ arc_upperBox_notMem P.graph _ hb
  let u₃ : ↥P.graph.supportᶜ := ⟨bookPlace Q (front q₃), by simpa using mlow 1⟩
  obtain ⟨l₃, hl₃⟩ := exists_placedPath (g := bookPlace Q) (low.map front.continuous) mlow
    (P.graph.couponBase c) u₃ e₂ rfl
  obtain ⟨l₄, hl₄⟩ := exists_placedPath (g := bookPlace Q) (hole.map front.continuous) mhole u₃
    ⟨rimVertex P.graph (.inr (⟨c, j⟩, false)), rimVertex_mem P.graph _⟩ rfl
    (bookPlace_pageFront_end Q ⟨c, j⟩ false)
  -- the element of the detour
  obtain ⟨p₀, hp₀, hin⟩ := P.colouring.inElem_eq c j
  have m₁ : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ FieldTheoryResults.SurgeryHQFT.box :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  have hport := portPlace_mem_Ioo j (s := (1 / 2 : ℝ)) (by norm_num)
  have m₂ : (portPlace (P.graph.size c) j (1 / 2), (0 : ℝ), (1 : ℝ)) ∈ FieldTheoryResults.SurgeryHQFT.box :=
    ⟨Ioo_subset_Icc_self hport, by norm_num, by norm_num⟩
  have hbase : P.graph.coupon c (portPlace (P.graph.size c) j (1 / 2), 0, 1) =
      P.graph.arc ⟨c, j⟩ (1 / 2, 1, 1) := by
    obtain ⟨ε, hε, h⟩ := P.graph.arc_start ⟨c, j⟩
    simpa using (h (1 / 2) ⟨by norm_num, by norm_num⟩ 1 (by norm_num) 0 (by simpa using hε)).symm
  let l₀ : Path (P.graph.couponBase c) (P.graph.arcBase ⟨c, j⟩) :=
    (boxCurve P.graph (P.graph.isBoxEmbedding_coupon c) m₁ m₂
      (couponMix_notMem P.graph c m₁ m₂ rfl one_ne_zero)).cast (Subtype.ext rfl)
      (Subtype.ext hbase.symm)
  have d₀ : pathClass φ γ p₀ = (mapDegree φ γ P.map).deg l₀ :=
    pathClass_eq_deg_of_liesAlong φ γ hp₀ l₀ fun s => congrArg (P.graph.coupon c) (by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [boxMix] <;> ring)
  have key := deg_lowerSheet P.graph (mapDegree φ γ P.map) ⟨c, j⟩ l₃ l₄ rfl
    (s := 1 / 2) (z := 1) (by norm_num) (by norm_num) hi (fun t => hl₃ t ▸ hlow t)
    (fun t => hl₄ t ▸ hhole t) (p := l₀)
    fun t => ⟨_, ⟨boxMix_mem m₁ m₂ t, by simp [boxMix]⟩, rfl⟩
  rw [split, deg_toMiddle Q γ hγ hρ c rfl i₂ i₀, hρ _ l₃ hl₃, hρ _ l₄ hl₄,
    mapDegree_viewed Q γ l₃, mapDegree_viewed Q γ l₄, topAt_slot Q ⟨c, j⟩, pathClass_cornerPath,
    ← hin, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm, d₀, ← key]
  group

omit hγ in
/-- **The lower half of the slit of an arc.** -/
theorem deg_lowerHalf (a : P.graph.Arc) :
    (ρ.comap (pageFront Q.word Q.layout.rects)).deg
        (rowPath Q.word (.inl (Q.slot a, false)) 1 2) =
      (pathClass φ γ (Q.homotopy.evalAt
          ⟨rimVertex P.graph (.inr (a, false)), rimVertex_mem P.graph _⟩))⁻¹ *
        pathClass φ γ (cornerPath P (.inr (a, false))) *
        (pathClass φ γ (cornerPath P (.inr (a, true))))⁻¹ *
        pathClass φ γ (Q.homotopy.evalAt
          ⟨rimVertex P.graph (.inr (a, true)), rimVertex_mem P.graph _⟩) := by
  set k := Q.slot a
  set front := pageFront Q.word Q.layout.rects
  set half := rowPath Q.word (.inl (k, false)) 1 2
  have him : ∀ t, bookPlace Q (front (half t)) ∈
      P.graph.arc a '' sidedBox (Ioo 0 1) true := fun t => by
    obtain ⟨y, hy, hn, e⟩ := coe_rowPath_arc Q.word k false t
    simp only [cond_false] at hn e
    set o : ℂ := Model.slitDir * ⟨((t : ℝ) * 2 - 1) / 20, -y⟩ with ho
    have hpg : (toPage Q.slots (half t) : ℂ) =
        (P.firstSlot Q.segments a.1 : ℂ) + (((a.2 : ℕ) : ℂ) + o) := by
      rw [← add_assoc, ← coe_slot]
      exact (toPage_of_mem (e ▸ slot_add_mem_page k hn.ge (by rw [hn]; norm_num))).trans e
    rw [bookPlace_pageFront Q a.1 hpg
      (add_mem_couponPage a.2 hn.ge (by rw [hn]; norm_num)),
      rimPoint_of_tube P.graph a.1 false (j := a.2)
        (by rw [add_sub_cancel_left, hn]; norm_num [stripWidth]), add_sub_cancel_left]
    refine ⟨_, ⟨tubeBox_mem false hn.ge (by rw [hn]; norm_num [stripWidth]), ?_⟩, rfl⟩
    rcases lt_or_ge o.im 0 with h | h
    · left
      have := mul_im_squared_pos h.ne
      simp only [tubeBox]
      nlinarith
    · right
      have ho₀ : o ≠ 0 := fun e => by rw [e] at hn; simp at hn
      have hre : 0 < o.re := by
        simp [ho, Model.slitDir] at h ⊢
        by_contra hc
        have hy₀ : y = 0 := by nlinarith
        have hx₀ : ((t : ℝ) * 2 - 1) / 20 = 0 := by subst hy₀; linarith
        exact ho₀ (by rw [ho, hx₀, hy₀]; simp [Complex.ext_iff])
      refine ⟨?_, ?_⟩
      · simp only [cond_true, tubeBox, squared, Complex.smul_re, smul_eq_mul]
        have := maxPart_pos ho₀
        have : 0 < 1 / (8 * max |o.re| |o.im|) * o.re := by positivity
        linarith
      · simp [tubeBox, hn]
        norm_num
  have hu : bookPlace Q (front (endPt k false)) = rimVertex P.graph (.inr (a, false)) :=
    bookPlace_pageFront_end Q a false
  have hv : bookPlace Q (front (endPt k true)) = rimVertex P.graph (.inr (a, true)) :=
    bookPlace_pageFront_end Q a true
  let q : Path (endPt k false) (endPt k true) := half.cast
    (Subtype.ext (((coe_tri_zero_vertex Q.word (.inl (k, false)) 1).trans
      (show _ = (k.val : ℂ) + endOffset false from rowPoint_end k false)).symm))
    (Subtype.ext (((coe_tri_zero_vertex Q.word (.inl (k, false)) 2).trans
      (show _ = (k.val : ℂ) + endOffset true from rowPoint_end k true)).symm))
  obtain ⟨l, hl⟩ := exists_placedPath (g := bookPlace Q) (q.map front.continuous)
    (fun t => by
      obtain ⟨b, hb, e⟩ := him t
      exact (show bookPlace Q (front (q t)) = _ from e.symm) ▸ arc_sidedBox_notMem P.graph a hb)
    ⟨rimVertex P.graph (.inr (a, false)), rimVertex_mem P.graph _⟩
    ⟨rimVertex P.graph (.inr (a, true)), rimVertex_mem P.graph _⟩ hu hv
  have key := deg_lowerHole P.graph (mapDegree φ γ P.map) a l rfl rfl
    fun t => by rw [← hl t]; exact him t
  rw [← (ρ.comap front).deg_eq_of_apply_eq q half fun _ => rfl, PathDegree.comap_deg, hρ _ l hl,
    mapDegree_viewed Q γ l, pathClass_cornerPath, pathClass_cornerPath, ← key]
  group

end FurtherProofs.HQFTComparison

end
