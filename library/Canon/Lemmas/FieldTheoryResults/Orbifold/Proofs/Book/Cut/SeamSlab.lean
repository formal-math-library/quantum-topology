/-
The slab at the seam on the screen of a book.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookDiagram
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SeamScene

/-!
# The slab at the seam

Figures in space are changed in a slab of times at the seam by exchanging the pieces there.  A
figure of straight points near the seam is shown in the box of the screen by one affine map of the
time and one map of the page, and the strands of the slots there are vertical ribbons.

## Main definitions

* `FieldTheoryResults.Orbifold.IsOffSlab`: a point of space has no time in the slab.
* `FieldTheoryResults.Orbifold.seamBox`: the place in the box of a straight point in the slab.
* `FieldTheoryResults.Orbifold.slotLines`: the vertical ribbons at the slots.

## Main results

* `FieldTheoryResults.Orbifold.figure_exchange`: the exchange.
* `FieldTheoryResults.Orbifold.map_seamBox`: the round closure of a figure in the slab.
* `FieldTheoryResults.Orbifold.map_slotLines`: the round closure of the slots.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory RibbonGraphB Manifold
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (spot seamPoint seamPlace seamSlope slant
  straightPos screenPage screen flatScreen flatPage contDiff_straightPoint timeAt)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule slots PageStrand)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A point of space has no time in the slab between `a` and `b`. -/
def IsOffSlab (a b : ℝ) (x : ℝ × ℝ × ℝ) : Prop :=
  ∀ j : ℤ, timeAt x + j ∉ Ioo a b

theorem isOffSlab_spot_iff {a b : ℝ} {n : ℕ} {z : ℂ} (hz : z.re < n) (t : ℝ) :
    IsOffSlab a b (spot n z t) ↔ ∀ j : ℤ, t + j ∉ Ioo a b := by
  obtain ⟨k, hk⟩ := Coordinates.exists_timeAt_spot hz t
  simp only [IsOffSlab, hk]
  refine ⟨fun h j => ?_, fun h j => ?_⟩
  · have := h (j - k)
    rwa [Int.cast_sub, add_assoc, add_sub_cancel] at this
  · have := h (k + j)
    rwa [Int.cast_add, ← add_assoc] at this

/-- A time of the turn outside the slab has no translate in it. -/
theorem isOffSlab_of_notMem {a b t : ℝ} (ha : 0 ≤ a) {n : ℕ} {z : ℂ} (hz : z.re < n)
    (ht₀ : b - 1 ≤ t) (ht₁ : t ≤ 1) (ht : t ∉ Ioo a b) : IsOffSlab a b (spot n z t) := by
  refine (isOffSlab_spot_iff hz t).2 fun j hj => ?_
  rcases lt_trichotomy j 0 with h | rfl | h
  · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    linarith [hj.1]
  · exact ht (by simpa using hj)
  · have : (1 : ℝ) ≤ j := by exact_mod_cast h
    linarith [hj.2]

section Exchange

variable {C : Type u} [Category.{v} C]

/-- **The exchange in a slab.**  When `d`, `lo` and `hi` make up `l` and `f`, and `lo` is the
only part in the slab, then `d`, `hi` and a replacement `g ⊔ s` of `lo` make up `l` and `f` cut
off the slab with `g` added, as soon as `s` is the part of `l` in the slab. -/
theorem figure_exchange {P : ℝ × ℝ × ℝ → Prop} {d lo hi l f f' g s : Figure C}
    (heq : d ⊔ (lo ⊔ hi) = l ⊔ f) (hd : ∀ z ∈ d.1, P z.1) (hhi : ∀ z ∈ hi.1, P z.1)
    (hlo : ∀ z ∈ lo.1, P z.1 → z ∈ d.1 ∪ hi.1) (hf' : f'.1 = {z ∈ f.1 | P z.1})
    (hf'₂ : f'.2 = f.2) (hs : s.1 ⊆ l.1) (hl : ∀ z ∈ l.1, ¬P z.1 → z ∈ s.1)
    (hlo₂ : lo.2 = ∅) (hhi₂ : hi.2 = ∅) (hl₂ : l.2 = ∅) (hs₂ : s.2 = ∅) :
    d ⊔ (g ⊔ s) ⊔ hi = l ⊔ (f' ⊔ g) := by
  have h₁ : d.1 ∪ (lo.1 ∪ hi.1) = l.1 ∪ f.1 := congrArg Prod.fst heq
  have h₂ : d.2 ∪ (lo.2 ∪ hi.2) = l.2 ∪ f.2 := congrArg Prod.snd heq
  rw [hlo₂, hhi₂, hl₂, union_empty, union_empty, empty_union] at h₂
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · show z ∈ d.1 ∪ (g.1 ∪ s.1) ∪ hi.1 ↔ z ∈ l.1 ∪ (f'.1 ∪ g.1)
    rw [hf']
    constructor
    · have key : P z.1 → z ∈ d.1 ∪ (lo.1 ∪ hi.1) → z ∈ l.1 ∪ ({z ∈ f.1 | P z.1} ∪ g.1) :=
        fun hP hz => (h₁ ▸ hz).imp id fun hz => Or.inl ⟨hz, hP⟩
      rintro ((hz | hz | hz) | hz)
      · exact key (hd z hz) (Or.inl hz)
      · exact Or.inr (Or.inr hz)
      · exact Or.inl (hs hz)
      · exact key (hhi z hz) (Or.inr (Or.inr hz))
    · have key : P z.1 → z ∈ l.1 ∪ f.1 → z ∈ d.1 ∪ (g.1 ∪ s.1) ∪ hi.1 := fun hP hz => by
        rcases h₁.symm ▸ hz with hz | hz | hz
        · exact Or.inl (Or.inl hz)
        · exact (hlo z hz hP).imp Or.inl id
        · exact Or.inr hz
      rintro (hz | ⟨hz, hP⟩ | hz)
      · by_cases hP : P z.1
        · exact key hP (Or.inl hz)
        · exact Or.inl (Or.inr (Or.inr (hl z hz hP)))
      · exact key hP (Or.inr hz)
      · exact Or.inl (Or.inr (Or.inl hz))
  · show d.2 ∪ (g.2 ∪ s.2) ∪ hi.2 = l.2 ∪ (f'.2 ∪ g.2)
    rw [hhi₂, hl₂, hs₂, hf'₂, union_empty, union_empty, empty_union, h₂]

end Exchange

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack}

/-- The place in the box of a straight point in the slab between `t₂` and the margin. -/
def seamBox (E : BookScene C) (t₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((seamRead E (straightPoint p)).1, (seamRead E (straightPoint p)).2,
    (E.margin - p.2.2) / (E.margin - t₂))

/-- The place at the seam is read from the flattened screen. -/
theorem seamRead_eq (E : BookScene C) (z : ℂ) :
    seamRead E z = ((C.correct E.margin E.seamTime E.seamRoom E.saturation
        (screen n E.margin (toSpace z 0))).1,
      (C.correct E.margin E.seamTime E.seamRoom E.saturation
        (screen n E.margin (toSpace z 0))).2.1) := by
  set q := C.correct E.margin E.seamTime E.seamRoom E.saturation
    (screen n E.margin (toSpace z 0)) with hq
  have e := Coordinates.screenPage_flatScreen n E.margin (fun i => seamPoint n (.inl i))
    (seamSlope n) E.seamTime E.seamRoom E.saturation C.point
    (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration
    (screen n E.margin (toSpace z 0))
  rw [Coordinates.screenTime_screen n E.one_sub_pos.ne', Coordinates.screenPage_screen] at e
  change screenPage n q = flatPage _ _ _ _ _ _ _ _ _ _ 0 (slant (straightPos n z)) at e
  rw [seamRead, ← e]
  refine Prod.ext ?_ ?_ <;> simp [screenPage]
  ring

theorem differentiable_seamBox (E : BookScene C) (t₂ : ℝ) :
    Differentiable ℝ (seamBox E t₂) := by
  have h : Differentiable ℝ fun p : ℝ × ℝ × ℝ =>
      C.correct E.margin E.seamTime E.seamRoom E.saturation
        (screen n E.margin (toSpace (straightPoint p) 0)) :=
    (E.contDiff_correct.differentiable (by simp)).comp
      (((Coordinates.contDiff_screen n _).differentiable (by simp)).comp (by
        unfold toSpace straightPoint
        fun_prop))
  have e : seamBox E t₂ = fun p : ℝ × ℝ × ℝ => ((C.correct E.margin E.seamTime E.seamRoom
      E.saturation (screen n E.margin (toSpace (straightPoint p) 0))).1,
      (C.correct E.margin E.seamTime E.seamRoom E.saturation
        (screen n E.margin (toSpace (straightPoint p) 0))).2.1,
      (E.margin - p.2.2) / (E.margin - t₂)) := funext fun p => by
    simp [seamBox, seamRead_eq]
  rw [e]
  exact (differentiable_fst.comp h).prodMk ((differentiable_fst.comp
    (differentiable_snd.comp h)).prodMk (by fun_prop))

/-- The conditions on a height of the closing part for a slab at the seam. -/
structure IsSlab (E : BookScene C) (τ : ℝ → ℝ) (a t₂ : ℝ) : Prop where
  pos : 0 < a
  le_one : a ≤ 1
  start_pos : 0 < t₂
  start_lt : t₂ < E.margin
  eq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ u' in 𝓝 u, τ (1 + a * u') = E.margin - (E.margin - t₂) * u'

theorem exists_isSlab (E : BookScene C) :
    ∃ (m : ℕ) (t₂ : ℝ), IsSlab E E.boxTime ((1 / 2) ^ m) t₂ := by
  obtain ⟨b, hb, hτ⟩ := E.boxTime_eq
  have hμ := E.margin_pos
  have h2 := E.one_sub_pos
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (y := (1 / 2 : ℝ))
    (show 0 < min b (E.margin / (1 - 2 * E.margin)) from lt_min hb (div_pos hμ h2)) (by norm_num)
  set a : ℝ := (1 / 2) ^ m
  have ha : 0 < a := by positivity
  have ha₂ : a * (1 - 2 * E.margin) < E.margin :=
    (lt_div_iff₀ h2).1 (hm.trans_le (min_le_right _ _))
  refine ⟨m, E.margin - a * (1 - 2 * E.margin),
    { pos := ha
      le_one := pow_le_one₀ (by norm_num) (by norm_num)
      start_pos := by linarith
      start_lt := by nlinarith
      eq := fun u hu => ?_ }⟩
  have hau : a * u ≤ a := mul_le_of_le_one_right ha.le hu.2
  filter_upwards [(show Continuous fun u' : ℝ => 1 + a * u' by fun_prop).continuousAt
    |>.preimage_mem_nhds (Ioo_mem_nhds (show -b < 1 + a * u by nlinarith [hu.1])
      (show 1 + a * u < 1 + b by linarith [hm.trans_le (min_le_left _ _)]))] with u' hu'
  rw [hτ _ hu']
  ring

variable {E : BookScene C} {τ : ℝ → ℝ} {a t₂ : ℝ}

/-- **The round closure of a figure in the slab** is its image by a map that reads the seam. -/
theorem map_seamBox {D : Type u} [Category.{v} D] (hB : IsBox ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ)
    (hS : IsSlab E τ a t₂) {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (G : Figure D)
    (hK : ∀ p : ℝ × ℝ × ℝ, (∃ z ∈ G.1, z.1 = p) ∨ (∃ q ∈ G.2, ∃ e, q.1 e = p) →
      p.2.2 ∈ Icc t₂ E.margin ∧ ∀ᶠ x in 𝓝 p, K x = spot n (flatPage (fun i => seamPoint n (.inl i))
        (seamSlope n) E.seamTime E.seamRoom E.saturation C.point
        (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration x.2.2
        (slant (straightPos n (straightPoint x)))) x.2.2) :
    ((G.map (seamBox E t₂)).map (stretchHeight 1 a)).map
        (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ) = G.map K := by
  have hbd : Differentiable ℝ (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ) :=
    differentiable_boxMap hB
  have hne : E.margin - t₂ ≠ 0 := (sub_pos.2 hS.start_lt).ne'
  have key : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc t₂ E.margin →
      boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ ∘ stretchHeight 1 a ∘ seamBox E t₂ =ᶠ[𝓝 p]
        fun x => spot n (flatPage (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime
          E.seamRoom E.saturation C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes
          C.width C.duration x.2.2 (slant (straightPos n (straightPoint x)))) x.2.2 :=
      fun p hp => by
    have hc : Continuous fun x : ℝ × ℝ × ℝ => (E.margin - x.2.2) / (E.margin - t₂) := by fun_prop
    have hu : (E.margin - p.2.2) / (E.margin - t₂) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hp.2]) (sub_pos.2 hS.start_lt).le,
        (div_le_one (sub_pos.2 hS.start_lt)).2 (by linarith [hp.1])⟩
    have ht : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 p, |x.2.2| ≤ E.seamTime / 2 :=
      ((continuous_snd.comp continuous_snd).abs.continuousAt.eventually_lt continuousAt_const
        (show |p.2.2| < E.seamTime / 2 by
          rw [abs_of_pos (hS.start_pos.trans_le hp.1)]
          linarith [hp.2, E.margin_lt])).mono fun x hx => hx.le
    filter_upwards [hc.continuousAt.eventually (hS.eq _ hu), ht] with x hx ht
    refine boxMap_seamRead E τ (straightPoint x) ht (hx.trans ?_)
    rw [mul_div_cancel₀ _ hne]
    ring
  rw [Figure.map_map (differentiable_seamBox E t₂) (differentiable_stretchHeight 1 a),
    Figure.map_map ((differentiable_stretchHeight 1 a).comp (differentiable_seamBox E t₂)) hbd]
  refine Figure.map_congr (fun z hz => ?_) fun q hq e => ?_
  · obtain ⟨ht, he⟩ := hK z.1 (Or.inl ⟨z, hz, rfl⟩)
    exact (key _ ht).trans (EventuallyEq.symm he)
  · obtain ⟨ht, he⟩ := hK (q.1 e) (Or.inr ⟨q, hq, e, rfl⟩)
    exact (key _ ht).eq_of_nhds.trans he.self_of_nhds.symm

/-- The vertical ribbons at the slots, run downwards. -/
def slotLines {D : Type u} [Category.{v} D] (colS : PageStrand n → D) : Figure D :=
  ⨆ k : Fin n, curveFigureOn (Icc (0 : ℝ) 1)
    (fun u => ((seamPlace n (.inr k)).1, (seamPlace n (.inr k)).2, u)) (fun _ => (1, 0, 0))
    (outward false) (colS (.inr k))

/-- The strand of a slot near the seam. -/
theorem boxRing_seamPlace_slot (k : Fin n) (t : ℝ) :
    boxRing ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 (seamPlace n (.inr k)) t =
      spot n (seamPoint n (.inr k)) t := by
  have h0 : (seamPoint n (.inr k)).im = 0 := by
    simp [seamPoint, Stages.restPath, slots, Coordinates.straightPos_eq, slant]
  rw [boxRing, Coordinates.boxMap_eq_spot]
  refine congrArg (fun u => spot n u t) (Complex.ext ?_ ?_) <;>
    simp [screenPage, seamPlace, h0]
  ring

/-- **The round closure of the slots in the slab.** -/
theorem map_slotLines {D : Type u} [Category.{v} D]
    (hB : IsBox ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ) (hS : IsSlab E τ a t₂)
    {S' : Fin n → ℝ → ℝ × ℝ × ℝ} (hS' : ∀ k, Differentiable ℝ (S' k))
    (heq : ∀ k, ∀ t ∈ Icc t₂ E.margin, S' k t = spot n (seamPoint n (.inr k)) t)
    (colS : PageStrand n → D) :
    ((slotLines colS).map (stretchHeight 1 a)).map (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ) =
      ⨆ k, curveFigureOn (Icc t₂ E.margin) (S' k) (fun _ => (0, 0, 1)) 1 (colS (.inr k)) := by
  have hbd : Differentiable ℝ (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ) :=
    differentiable_boxMap hB
  rw [Figure.map_map (differentiable_stretchHeight 1 a) hbd, slotLines, Figure.map_iSup]
  refine iSup_congr fun k => ?_
  rw [map_curveFigureOn_eqOn (γ' := fun u => S' k (E.margin - (E.margin - t₂) * u))
    (ν' := fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) zero_lt_one (by fun_prop)
    ((hS' k).comp (by fun_prop))
    (fun u _ => (hbd.comp (differentiable_stretchHeight 1 a)) _) ?_ ?_]
  · have := curveFigure_comp_affine_rev hS.start_lt (S' k)
      (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) (-1) (colS (.inr k))
    rw [neg_neg] at this
    rw [show outward false = (-1 : ℝ) by simp [outward]]
    exact this
  · intro u hu
    show boxMap _ (3 / 4) 1 τ ((seamPlace n (.inr k)).1, (seamPlace n (.inr k)).2, 1 + a * u) = _
    rw [boxMap_eq_boxRing, (hS.eq u hu).self_of_nhds, Prod.mk.eta, boxRing_seamPlace_slot]
    exact (heq k _ ⟨by nlinarith [hu.2, hS.start_lt], by nlinarith [hu.1, hS.start_lt]⟩).symm
  · intro u _
    refine ⟨1, one_pos, 0, ?_⟩
    rw [zero_smul, add_zero, fderiv_comp _ (hbd _) (differentiable_stretchHeight 1 a _),
      ContinuousLinearMap.comp_apply, (hasFDerivAt_stretchHeight 1 a _).fderiv]
    simpa using fderiv_boxMap_fst hB _

end FieldTheoryResults.Orbifold

end
