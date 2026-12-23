/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.SheetPaths
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.FirstArc

/-!
# Round the first slot of a coupon on the page

Off the line of the slots, or left of the first slot of a coupon up to half a slot, the page is
star convex.  In this part a path from the far long side of the coupon round the first slot to the
near one is carried off the graph to the way round the first arc.

## Main results

* `FurtherProofs.HQFTComparison.starConvex_besideSlot`: the part of the page.
* `FurtherProofs.HQFTComparison.exists_path_roundFirst`: the path.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior HQFTExterior
open DefectTQFT.SurgeryHQFT (PathDegree)
open DefectTQFT.SurgeryHQFT.OpenBook
open Complex (I)

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

/-- The points off the line of the slots, and those left of a slot by less than a half. -/
def besideSlot (k : ℕ) : Set ℂ :=
  {z | z.im ≠ 0 ∨ z.re ∈ Ioo ((k : ℝ) - 1 / 2) k}

/-- It is star convex. -/
theorem starConvex_besideSlot (k : ℕ) :
    StarConvex ℝ (((k : ℝ) - 1 / 4 : ℝ) : ℂ) (besideSlot k) := by
  intro z hz a b ha hb hab
  simp only [besideSlot, Set.mem_ofPred_eq, Complex.add_im, Complex.smul_im, Complex.ofReal_im,
    smul_eq_mul, mul_zero, zero_add, Complex.add_re, Complex.smul_re, Complex.ofReal_re]
  rcases hb.eq_or_lt with rfl | hb
  · exact Or.inr (by rw [add_zero] at hab; subst hab; constructor <;> norm_num)
  rcases hz with h | ⟨h₀, h₁⟩
  · exact Or.inl (mul_ne_zero hb.ne' h)
  · refine Or.inr ⟨?_, ?_⟩ <;>
      nlinarith [mul_lt_mul_of_pos_left h₀ hb, mul_lt_mul_of_pos_left h₁ hb]

/-- It holds no slot. -/
theorem besideSlot_subset_punctured (k n : ℕ) : besideSlot k ⊆ punctured n := by
  rintro z (h | ⟨h₀, h₁⟩) l rfl
  · simp at h
  · simp only [Complex.natCast_re] at h₀ h₁
    have a : l.val < k := by exact_mod_cast h₁
    have b : (l.val : ℝ) + 1 ≤ k := by exact_mod_cast a
    linarith

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The first slot of a coupon. -/
theorem coe_firstSlot (c : Fin P.graph.coupons) :
    ((Q.slot (firstArc P.graph c)).val : ℂ) = (P.firstSlot Q.segments c : ℂ) := by
  rw [coe_slot]
  simp [firstArc]

/-- The height at which the first arc leaves the coupon. -/
def portHeight : ℝ :=
  1 / 20 + stripWidth / 2

theorem portHeight_eq : portHeight = 9 / 160 := by
  norm_num [portHeight, stripWidth]

/-- The point over the first slot where the first arc leaves the coupon. -/
def portPoint (c : Fin P.graph.coupons) (z : ℝ) (hz : |z| = 1) : punctured Q.slots :=
  overSlot (Q.slot (firstArc P.graph c)) (-z * portHeight) (by
    rw [portHeight_eq]
    exact mul_ne_zero (by intro e; simp [neg_eq_zero.1 e] at hz) (by norm_num))

/-- **It is the port of the first arc.** -/
theorem bookPlace_portPoint (c : Fin P.graph.coupons) {z : ℝ} (hz : |z| = 1) :
    bookPlace Q (pageFront Q.word Q.layout.rects (portPoint Q c z hz)) =
      P.graph.arc (firstArc P.graph c) (1 / 2, 1, z) := by
  set o : ℂ := ((-z * portHeight : ℝ) : ℂ) * I with ho
  have hn : ‖o‖ = portHeight := by
    rw [ho, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_neg, hz, one_mul, abs_of_nonneg (by rw [portHeight_eq]; norm_num)]
  have hsq : squared o = ⟨0, -z / 8⟩ := by
    rw [squared, ho]
    apply Complex.ext <;> simp [abs_mul, abs_neg, hz, portHeight_eq]
    ring
  have hj : ((((⟨0, P.graph.size_pos c⟩ : Fin (P.graph.size c)) : ℕ) : ℂ) + o) = o := by simp
  rw [bookPlace_pageFront Q c (z := o) ((toPage_of_mem (slot_add_mem_page
      (Q.slot (firstArc P.graph c)) (o := o) (by rw [hn, portHeight_eq]; norm_num)
      (by rw [hn, portHeight_eq]; norm_num))).trans
        (by simp [portPoint, overSlot, coe_firstSlot, ho]))
      (hj ▸ add_mem_couponPage _ (by rw [hn, portHeight_eq]; norm_num)
        (by rw [hn, portHeight_eq]; norm_num)),
    rimPoint_of_tube P.graph c false (j := ⟨0, P.graph.size_pos c⟩)
      (by simp [hn, portHeight])]
  refine congrArg (P.graph.arc (firstArc P.graph c)) ?_
  simp [tubeBox, hsq, hn, sheetSign, portHeight, stripWidth]
  constructor <;> ring

/-- A segment from a long side to the port on its side runs in the coupon, on that side of the
line of the slots. -/
theorem bookPlace_sideLine (c : Fin P.graph.coupons) {u z s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hz : |z| = 1) (hs : s ∈ Icc (0 : ℝ) 1) {p : punctured Q.slots}
    (hp : (p : ℂ) = (1 - s : ℂ) * edgePoint Q c u z + (s : ℂ) * (portPoint Q c z hz : ℂ)) :
    (p : ℂ).im * z < 0 ∧ ∃ v ∈ couponPage (P.graph.size c),
      (∀ j : Fin (P.graph.size c), 1 / 20 + stripWidth / 2 ≤ ‖v - (j : ℕ)‖) ∧ v.im * z < 0 ∧
      bookPlace Q (pageFront Q.word Q.layout.rects p) = rimPoint P.graph c false v := by
  set a : ℝ := (1 - s) * (1 / 8) + s * portHeight with ha
  set v : ℂ := ⟨(1 - s) * (-3 / 8 + u * ((P.graph.size c : ℝ) - 1 / 4)), -z * a⟩ with hv
  have hr : (1 : ℝ) ≤ P.graph.size c := Nat.one_le_cast.2 (P.graph.size_pos c)
  have hf : (0 : ℝ) ≤ P.firstSlot Q.segments c := Nat.cast_nonneg _
  have hsize := firstSlot_add_size_le Q c
  have hz2 : z * z = 1 := by rw [← abs_mul_abs_self, hz, one_mul]
  have hδ := portHeight_eq
  have hmem : portHeight ≤ a ∧ a ≤ 1 / 8 := by
    rw [ha, hδ]
    constructor <;> nlinarith [hs.1, hs.2]
  have hvim : |v.im| = a := by
    rw [hv, abs_mul, abs_neg, hz, one_mul, abs_of_nonneg (by linarith [hmem.1])]
  have e : (p : ℂ) = (P.firstSlot Q.segments c : ℂ) + v := by
    rw [hp]
    apply Complex.ext <;>
      simp [hv, ha, portPoint, overSlot, coe_firstSlot, edgePoint] <;> ring
  have hvz : v.im * z < 0 := by
    rw [hv]
    nlinarith [hmem.1]
  have hre : v.re ∈ Icc (-3 / 8 : ℝ) ((P.graph.size c : ℝ) - 5 / 8) := by
    simp only [hv]
    have h₁ : -3 / 8 + u * ((P.graph.size c : ℝ) - 1 / 4) ∈
        Icc (-3 / 8 : ℝ) ((P.graph.size c : ℝ) - 5 / 8) := by
      constructor <;> nlinarith [hu.1, hu.2]
    constructor <;> nlinarith [h₁.1, h₁.2, hs.1, hs.2]
  have hfar : ∀ j : Fin (P.graph.size c), 1 / 20 + stripWidth / 2 ≤ ‖v - (j : ℕ)‖ := fun j =>
    le_trans (by simpa [hvim, portHeight] using hmem.1) (Complex.abs_im_le_norm _)
  have hpage : v ∈ couponPage (P.graph.size c) :=
    ⟨hre, hvim.trans_le hmem.2, fun j => le_trans (by norm_num [stripWidth]) (hfar j)⟩
  refine ⟨by rw [e]; simpa using hvz, v, hpage, hfar, hvz,
    bookPlace_pageFront Q c ((toPage_of_mem ?_).trans e) hpage⟩
  rw [e]
  refine mem_page_of_band ?_ ?_ ?_ fun l => le_trans ?_ (Complex.abs_im_le_norm _)
  · simp; linarith [hre.2]
  · simp; linarith [hre.1]
  · simp [hvim]; linarith [hmem.2]
  · simp [hvim]; linarith [hmem.1]

/-- A point near the first slot, off the line of the slots or left of it inside the circle, is
beside the middle of the first arc. -/
theorem bookPlace_nearFirst (c : Fin P.graph.coupons) {v : ℂ} (hn : ‖v‖ ≤ portHeight)
    (him : v.im ≠ 0 ∨ v.re < 0 ∧ ‖v‖ ≤ 1 / 20) {p : punctured Q.slots}
    (hp : (p : ℂ) = (P.firstSlot Q.segments c : ℂ) + v) :
    bookPlace Q (pageFront Q.word Q.layout.rects p) ∈
      P.graph.arc (firstArc P.graph c) '' sidedBox (Ioo 0 1) false := by
  have hv : v ≠ 0 := fun e => by rcases him with h | ⟨h, -⟩ <;> simp [e] at h
  obtain ⟨t, ht, hpt, h₁, h₂⟩ := exists_toPage_near_hole (Q.slot (firstArc P.graph c)) (v := v) hv
    (hn.trans (by rw [portHeight_eq]; norm_num)) (hp.trans (by rw [coe_firstSlot]))
  have h₂' : ‖t • v‖ ≤ portHeight := h₂.trans (max_le (by rw [portHeight_eq]; norm_num) hn)
  have hz := add_mem_couponPage (⟨0, P.graph.size_pos c⟩ : Fin (P.graph.size c)) h₁
    (h₂'.trans (by rw [portHeight_eq]; norm_num))
  rw [bookPlace_pageFront Q c (hpt.trans (by rw [coe_firstSlot]; simp)) hz]
  refine rimPoint_mem_arcLeft P.graph c _ hz ?_ (by rw [add_sub_cancel_left]; exact h₂')
  rcases him with h | ⟨h, hc⟩
  · exact Or.inl (by simpa [ht.ne'] using h)
  · refine Or.inr ⟨by simpa using mul_neg_of_pos_of_neg ht h, ?_⟩
    rw [add_sub_cancel_left]
    exact le_antisymm (h₂.trans (max_le le_rfl hc)) h₁

/-- **The path round the first slot of a coupon**, carried off the graph: it has the degree of the
curve from the top of the coupon round its first arc, between the curves along the long sides. -/
theorem exists_path_roundFirst (ν : PathDegree (↥P.graph.supportᶜ) G) (c : Fin P.graph.coupons)
    {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    {q₁ q₀ : punctured Q.slots} (hq₁ : (q₁ : ℂ) = edgePoint Q c u₁ (-1))
    (hq₀ : (q₀ : ℂ) = edgePoint Q c u₀ 1) {v₁ v₀ : ↥P.graph.supportᶜ}
    (hv₁ : bookPlace Q (pageFront Q.word Q.layout.rects q₁) = v₁)
    (hv₀ : bookPlace Q (pageFront Q.word Q.layout.rects q₀) = v₀)
    (l₁ : Path v₁ ⟨rimVertex P.graph (.inl (c, true)), rimVertex_mem P.graph _⟩)
    (l₀ : Path v₀ (P.graph.couponBase c))
    (g₁ : ∀ t, (l₁ t : P.bare.W) ∈ P.graph.coupon c '' lowerBox)
    (g₀ : ∀ t, (l₀ t : P.bare.W) ∈ P.graph.coupon c '' upperBox) :
    ∃ (p : Path q₁ q₀) (p' : Path v₁ v₀),
      (∀ t, (p t : ℂ) ∈ besideSlot (P.firstSlot Q.segments c)) ∧
      (∀ t, bookPlace Q (pageFront Q.word Q.layout.rects (p t)) = p' t) ∧
      ν.deg p' = ν.deg l₁ * ν.deg (topCurve P.graph c) * (ν.deg l₀)⁻¹ := by
  set front := pageFront Q.word Q.layout.rects
  set f : ℕ := P.firstSlot Q.segments c with hf
  have hδ := portHeight_eq
  have hone : |(-1 : ℝ)| = 1 := by simp
  let A₁ := portPoint Q c (-1) hone
  let A₀ := portPoint Q c 1 abs_one
  have hA : ∀ (z : ℝ) (hz : |z| = 1),
      (portPoint Q c z hz : ℂ) = (f : ℂ) + ((-z * portHeight : ℝ) : ℂ) * I := fun z hz => by
    simp [portPoint, overSlot, coe_firstSlot, hf]
  let L : punctured Q.slots := ⟨(f : ℂ) - (1 / 20 : ℝ),
    besideSlot_subset_punctured f _ (Or.inr (by simp; norm_num))⟩
  -- the straight pieces
  have mside : ∀ {q : punctured Q.slots} {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hz : |z| = 1)
      (_ : (q : ℂ) = edgePoint Q c u z) (s : unitInterval),
      (1 - (s : ℝ) : ℂ) * q + (s : ℂ) * (portPoint Q c z hz : ℂ) ∈ punctured Q.slots := by
    intro q u z hu hz hq s
    refine mem_punctured_of_im_ne fun e => ?_
    have h : (1 - (s : ℝ) : ℂ) * q + (s : ℂ) * (portPoint Q c z hz : ℂ) =
        (f : ℂ) + ⟨(1 - (s : ℝ)) * (-3 / 8 + u * ((P.graph.size c : ℝ) - 1 / 4)),
          -z * ((1 - (s : ℝ)) * (1 / 8) + (s : ℝ) * portHeight)⟩ := by
      rw [hq, hA]
      apply Complex.ext <;> simp [edgePoint, hf] <;> ring
    rw [h] at e
    simp at e
    rcases e with e | e
    · simp [e] at hz
    · nlinarith [s.2.1, s.2.2]
  have mhole : ∀ (z : ℝ) (hz : |z| = 1) (s : unitInterval), ∃ v : ℂ,
      (1 - (s : ℝ) : ℂ) * (portPoint Q c z hz : ℂ) + (s : ℂ) * L = (f : ℂ) + v ∧
        ‖v‖ ≤ portHeight ∧ (v.im ≠ 0 ∨ v.re < 0 ∧ ‖v‖ ≤ 1 / 20) := fun z hz s => by
    refine ⟨⟨-((s : ℝ) / 20), (1 - (s : ℝ)) * (-z * portHeight)⟩, ?_, ?_, ?_⟩
    · rw [hA]
      apply Complex.ext <;> simp [L]
      ring
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [abs_mul, abs_neg, hz, abs_div, abs_of_nonneg s.2.1, one_mul,
        abs_of_nonneg (sub_nonneg.2 s.2.2),
        abs_of_nonneg (show (0 : ℝ) ≤ portHeight by linarith),
        abs_of_nonneg (show (0 : ℝ) ≤ 20 by norm_num)]
      nlinarith [s.2.1, s.2.2]
    · rcases s.2.2.eq_or_lt with e | e
      · refine Or.inr ⟨?_, ?_⟩
        · simp [e]
        · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          simp [e]
      · refine Or.inl (mul_ne_zero (sub_pos.2 e).ne' (mul_ne_zero ?_ (by linarith)))
        exact neg_ne_zero.2 fun e => by simp [e] at hz
  have mhole' : ∀ (z : ℝ) (hz : |z| = 1) (s : unitInterval),
      (1 - (s : ℝ) : ℂ) * (portPoint Q c z hz : ℂ) + (s : ℂ) * L ∈ besideSlot f := fun z hz s => by
    obtain ⟨v, e, hn, him⟩ := mhole z hz s
    rw [e]
    rcases him with h | ⟨h, h'⟩
    · exact Or.inl (by simpa using h)
    · have := abs_le.1 ((Complex.abs_re_le_norm v).trans h')
      exact Or.inr (by simp; constructor <;> linarith)
  let P₁ := straight q₁ A₁ (mside hu₁ hone hq₁)
  let H₁ := straight A₁ L fun s => besideSlot_subset_punctured f _ (mhole' _ hone s)
  let H₀ := straight A₀ L fun s => besideSlot_subset_punctured f _ (mhole' _ abs_one s)
  let P₀ := straight q₀ A₀ (mside hu₀ abs_one hq₀)
  -- the pieces off the graph
  have b₁ : ∀ s, (P₁ s : ℂ) ∈ besideSlot f ∧
      bookPlace Q (front (P₁ s)) ∈ P.graph.coupon c '' lowerBox := fun s => by
    obtain ⟨hs, v, hv, hfar, hvz, e⟩ := bookPlace_sideLine Q c hu₁ hone s.2 (p := P₁ s)
      ((straight_apply _ _ _ s).trans (by rw [hq₁]))
    exact ⟨Or.inl fun h => by simp [h] at hs,
      e ▸ rimPoint_mem_couponLower P.graph c hv (by linarith) hfar⟩
  have b₀ : ∀ s, (P₀ s : ℂ) ∈ besideSlot f ∧
      bookPlace Q (front (P₀ s)) ∈ P.graph.coupon c '' upperBox := fun s => by
    obtain ⟨hs, v, hv, hfar, hvz, e⟩ := bookPlace_sideLine Q c hu₀ abs_one s.2 (p := P₀ s)
      ((straight_apply _ _ _ s).trans (by rw [hq₀]))
    exact ⟨Or.inl fun h => by simp [h] at hs,
      e ▸ rimPoint_mem_couponUpper P.graph c hv (by linarith) hfar⟩
  have bH : ∀ s, ((H₁.trans H₀.symm) s : ℂ) ∈ besideSlot f ∧
      bookPlace Q (front ((H₁.trans H₀.symm) s)) ∈
        P.graph.arc (firstArc P.graph c) '' sidedBox (Ioo 0 1) false := fun s => by
    rw [Path.trans_apply]
    split_ifs
    · obtain ⟨v, e, hn, him⟩ := mhole _ hone _
      exact ⟨mhole' _ hone _, bookPlace_nearFirst Q c hn him e⟩
    · obtain ⟨v, e, hn, him⟩ := mhole _ abs_one _
      exact ⟨mhole' _ abs_one _, bookPlace_nearFirst Q c hn him e⟩
  have off₁ : ∀ s, bookPlace Q (front (P₁ s)) ∈ P.graph.supportᶜ := fun s => by
    obtain ⟨b, hb, e⟩ := (b₁ s).2
    exact e ▸ coupon_lowerBox_notMem P.graph c hb
  have off₀ : ∀ s, bookPlace Q (front (P₀ s)) ∈ P.graph.supportᶜ := fun s => by
    obtain ⟨b, hb, e⟩ := (b₀ s).2
    exact e ▸ coupon_upperBox_notMem P.graph c hb
  let i₁ : ↥P.graph.supportᶜ := ⟨bookPlace Q (front A₁), by simpa using off₁ 1⟩
  let i₀ : ↥P.graph.supportᶜ := ⟨bookPlace Q (front A₀), by simpa using off₀ 1⟩
  obtain ⟨e₁, he₁⟩ := exists_placedPath (g := bookPlace Q) (P₁.map front.continuous) off₁ v₁ i₁
    hv₁ rfl
  obtain ⟨e₀, he₀⟩ := exists_placedPath (g := bookPlace Q) (P₀.map front.continuous) off₀ v₀ i₀
    hv₀ rfl
  obtain ⟨eH, heH⟩ := exists_placedPath (g := bookPlace Q) ((H₁.trans H₀.symm).map front.continuous)
    (fun s => by
      obtain ⟨b, hb, e⟩ := (bH s).2
      exact (show bookPlace Q (front ((H₁.trans H₀.symm) s)) = _ from e.symm) ▸
        arc_sidedBox_notMem P.graph _ hb) i₁ i₀ rfl rfl
  refine ⟨(P₁.trans (H₁.trans H₀.symm)).trans P₀.symm, (e₁.trans eH).trans e₀.symm,
    fun t => ?_, fun t => ?_, ?_⟩
  · rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      exacts [(b₁ _).1, (bH _).1]
    · exact (b₀ _).1
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      exacts [he₁ _, heH _]
    · exact he₀ _
  · rw [ν.deg_trans, ν.deg_trans]
    exact deg_roundFirst P.graph ν c e₁ eH e₀.symm l₁ l₀ (bookPlace_portPoint Q c hone)
      (bookPlace_portPoint Q c abs_one) (fun t => he₁ t ▸ (b₁ t).2) (fun t => heH t ▸ (bH t).2)
      (fun t => (show bookPlace Q (front (P₀ (unitInterval.symm t))) = _ from he₀ _) ▸
        (b₀ (unitInterval.symm t)).2) g₁ g₀

end FurtherProofs.HQFTComparison

end
