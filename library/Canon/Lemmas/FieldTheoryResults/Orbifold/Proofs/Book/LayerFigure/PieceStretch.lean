/-
The branches of a piece that are stretches of branches of the diagram.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.GermLeg
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.PieceFront

/-!
# Stretched branches

A branch of a diagram that meets the open slab between two heights shows in the piece between
them as one branch: its part in the slab, stretched.  Order, crossings and horizontal points of
branches carry over.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.stretchLevel`: the stretched height.
* `DefectTQFT.FrobeniusNetwork.IsStretch`: a branch of the piece is the stretched part of one.

## Main results

* `RibbonGraphB.Diagram.Branch.exists_clip`: the part of a branch between two heights.
* `DefectTQFT.FrobeniusNetwork.IsPiece.exists_stretch`: the stretched branch.
* `DefectTQFT.FrobeniusNetwork.IsStretch.leftOn`, `crosses`, `notMem`: what carries over.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Diagram.Branch

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- Heights along a branch are ordered as times, up to its direction. -/
theorem height_le_iff (β : Branch D) {s t : ℝ} (hs : s ∈ Icc β.start β.stop)
    (ht : t ∈ Icc β.start β.stop) :
    β.height s ≤ β.height t ↔ if β.up then s ≤ t else t ≤ s := by
  cases hu : β.up
  · have h := β.strictMonoOn.le_iff_le ht hs
    simpa [hu, outward] using h
  · have h := β.strictMonoOn.le_iff_le hs ht
    simpa [hu, outward] using h

theorem bottom_lt_top (β : Branch D) : β.bottom < β.top := by
  have h := β.strictMonoOn (left_mem_Icc.2 β.start_lt_stop.le)
    (right_mem_Icc.2 β.start_lt_stop.le) β.start_lt_stop
  cases hu : β.up <;> simpa [bottom, top, hu, outward] using h

/-- Every height from the bottom to the top is passed. -/
theorem exists_time_Icc (β : Branch D) {z : ℝ} (hz : z ∈ Icc β.bottom β.top) :
    ∃ s ∈ Icc β.start β.stop, β.height s = z := by
  obtain ⟨g, -, hg⟩ := β.exists_inverse (z := β.bottom) (z' := β.top) Subset.rfl
  exact ⟨g z, hg z hz⟩

/-- **The part of a branch between two heights.** -/
theorem exists_clip (β : Branch D) {a b : ℝ} (hab : a < b) (h₀ : β.bottom < b) (h₁ : a < β.top) :
    ∃ γ : Branch D, γ.ribbon = β.ribbon ∧ γ.letter = β.letter ∧
      Icc γ.start γ.stop = {s ∈ Icc β.start β.stop | β.height s ∈ Icc a b} ∧
      γ.bottom = max a β.bottom ∧ γ.top = min b β.top := by
  have hbt := β.bottom_lt_top
  have hlt : max a β.bottom < min b β.top := max_lt (lt_min hab h₁) (lt_min h₀ hbt)
  obtain ⟨t₀, ht₀, e₀⟩ := β.exists_time_Icc (z := max a β.bottom)
    ⟨le_max_right _ _, hlt.le.trans (min_le_right _ _)⟩
  obtain ⟨t₁, ht₁, e₁⟩ := β.exists_time_Icc (z := min b β.top)
    ⟨(le_max_right _ _).trans hlt.le, min_le_right _ _⟩
  have hiff : ∀ s ∈ Icc β.start β.stop, β.height s ∈ Icc a b ↔
      β.height t₀ ≤ β.height s ∧ β.height s ≤ β.height t₁ := fun s hs => by
    have hm := β.height_mem hs
    rw [e₀, e₁, max_le_iff, le_min_iff]
    exact ⟨fun h => ⟨⟨h.1, hm.1⟩, h.2, hm.2⟩, fun h => ⟨h.1.1, h.2.1⟩⟩
  cases hu : β.up
  · have hto : t₁ < t₀ := lt_of_not_ge fun h => (e₀ ▸ e₁ ▸ hlt).not_ge
      ((β.height_le_iff ht₁ ht₀).2 (by simpa [hu] using h))
    refine ⟨{ ribbon := β.ribbon, start := t₁, stop := t₀, start_lt_stop := hto
              subset := (Icc_subset_Icc ht₁.1 ht₀.2).trans β.subset
              up := false
              height_deriv := fun s hs => hu ▸ β.height_deriv s
                ⟨ht₁.1.trans_lt hs.1, hs.2.trans_le ht₀.2⟩ }, rfl, ?_, ?_, ?_, ?_⟩
    · simp [letter, sign, hu]
    · ext s
      refine ⟨fun hs => ?_, fun ⟨hs, h⟩ => ?_⟩
      · have hs' : s ∈ Icc β.start β.stop := ⟨ht₁.1.trans hs.1, hs.2.trans ht₀.2⟩
        refine ⟨hs', (hiff s hs').2 ?_⟩
        rw [β.height_le_iff ht₀ hs', β.height_le_iff hs' ht₁]
        simpa [hu, and_comm] using hs
      · rw [hiff s hs, β.height_le_iff ht₀ hs, β.height_le_iff hs ht₁] at h
        simpa [hu, and_comm] using h
    · simpa [bottom, height] using e₀
    · simpa [top, height] using e₁
  · have hto : t₀ < t₁ := lt_of_not_ge fun h => (e₀ ▸ e₁ ▸ hlt).not_ge
      ((β.height_le_iff ht₁ ht₀).2 (by simpa [hu] using h))
    refine ⟨{ ribbon := β.ribbon, start := t₀, stop := t₁, start_lt_stop := hto
              subset := (Icc_subset_Icc ht₀.1 ht₁.2).trans β.subset
              up := true
              height_deriv := fun s hs => hu ▸ β.height_deriv s
                ⟨ht₀.1.trans_lt hs.1, hs.2.trans_le ht₁.2⟩ }, rfl, ?_, ?_, ?_, ?_⟩
    · simp [letter, sign, hu]
    · ext s
      refine ⟨fun hs => ?_, fun ⟨hs, h⟩ => ?_⟩
      · have hs' : s ∈ Icc β.start β.stop := ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩
        refine ⟨hs', (hiff s hs').2 ?_⟩
        rw [β.height_le_iff ht₀ hs', β.height_le_iff hs' ht₁]
        simpa [hu] using hs
      · rw [hiff s hs, β.height_le_iff ht₀ hs, β.height_le_iff hs ht₁] at h
        simpa [hu] using h
    · simpa [bottom, height] using e₀
    · simpa [top, height] using e₁

/-- Where a branch is not horizontal it moves in its direction, at the ends too. -/
theorem outward_mul_deriv_pos (β : Branch D) {s : ℝ} (hs : s ∈ Icc β.start β.stop)
    (h : (deriv (D.strand β.ribbon) s).2.2 ≠ 0) :
    0 < outward β.up * (deriv (D.strand β.ribbon) s).2.2 := by
  set f := fun u => outward β.up * (deriv (D.strand β.ribbon) u).2.2
  have hc : Continuous f := continuous_const.mul
    ((D.strand_contDiff β.ribbon).continuous_deriv (by simp)).snd.snd
  have hmem : s ∈ closure (Ioo β.start β.stop) := by rwa [closure_Ioo β.start_lt_stop.ne]
  refine lt_of_le_of_ne ?_ (mul_ne_zero (outward_ne_zero _) h).symm
  exact closure_minimal (fun u hu => (β.height_deriv u hu).le)
    (isClosed_le continuous_const hc) hmem

end RibbonGraphB.Diagram.Branch

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y A B : Boundary C} {T : Diagram X Y} {E : Diagram A B} {a b : ℝ}

/-- The height `z` stretched from `[a, b]` to `[0, 1]`. -/
def stretchLevel (a b z : ℝ) : ℝ :=
  (z - a) / (b - a)

@[simp] theorem stretchLevel_left : stretchLevel a b a = 0 := by simp [stretchLevel]

theorem stretchLevel_right (hab : a < b) : stretchLevel a b b = 1 :=
  div_self (sub_pos.2 hab).ne'

theorem stretchLevel_strictMono (hab : a < b) : StrictMono (stretchLevel a b) := fun _ _ h =>
  div_lt_div_of_pos_right (by linarith) (sub_pos.2 hab)

theorem stretchLevel_mem_Icc (hab : a < b) {p q z : ℝ} :
    stretchLevel a b z ∈ Icc (stretchLevel a b p) (stretchLevel a b q) ↔ z ∈ Icc p q := by
  simp [mem_Icc, (stretchLevel_strictMono hab).le_iff_le]

/-- Times on one ribbon with one point have one velocity. -/
theorem deriv_strand_eq_of_eq (D : Diagram A B) {r r' : Fin D.graph.ribbons} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (e : D.strand r s = D.strand r' s') :
    deriv (D.strand r) s = deriv (D.strand r') s' := by
  obtain ⟨rfl, rfl | ⟨hann, hd⟩⟩ := D.strand_injective r r' s s' hs hs' e
  · rfl
  have hper : ∀ x, deriv (D.strand r) (x + 1) = deriv (D.strand r) x := fun x => by
    rw [← deriv_comp_add_const, funext (D.annular_periodic r hann).1]
  rcases abs_choice (s - s') with h | h <;> rw [h] at hd
  · rw [show s = s' + 1 by linarith, hper]
  · rw [show s' = s + 1 by linarith, hper]

/-- A point of a piece is horizontal exactly over a horizontal point. -/
theorem IsPiece.deriv_height_eq_zero_iff (h : IsPiece T E a b) (hab : a < b)
    {r : Fin T.graph.ribbons} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r' : Fin E.graph.ribbons}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (e : T.strand r t = scaleHeight a b (E.strand r' s)) :
    (deriv (T.strand r) t).2.2 = 0 ↔ (deriv (E.strand r') s).2.2 = 0 := by
  obtain ⟨r'', s'', hs'', -, e', -, ⟨x, hx, hv⟩, -⟩ := h.exists_point r ht
  have hd := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv
  simp only [deriv_strand_eq_of_eq E hs'' hs (scaleHeight_injective hab (e'.symm.trans e)),
    Prod.smul_snd, smul_eq_mul, slabDeriv_apply] at hd
  constructor
  · intro h0
    simpa [h0, hx.ne', outward_ne_zero, (sub_pos.2 hab).ne'] using hd.symm
  · intro h0
    simpa [h0, outward_ne_zero] using hd

/-- **The branch `β'` of the piece is the part of `β` in the slab, stretched.** -/
structure IsStretch (a b : ℝ) (β : Branch E) (β' : Branch T) : Prop where
  letter : β'.letter = β.letter
  bottom : β'.bottom = stretchLevel a b (max a β.bottom)
  top : β'.top = stretchLevel a b (min b β.top)
  exists_point : ∀ t ∈ Icc β'.start β'.stop, ∃ s ∈ Icc β.start β.stop, β.height s ∈ Icc a b ∧
    T.strand β'.ribbon t = scaleHeight a b (E.strand β.ribbon s)
  exists_reparam : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧
    ∀ s ∈ Icc β.start β.stop, β.height s ∈ Icc a b → τ s ∈ Icc β'.start β'.stop ∧
      T.strand β'.ribbon (τ s) = scaleHeight a b (E.strand β.ribbon s)

/-- **A branch that meets the open slab has a stretch in the piece.** -/
theorem IsPiece.exists_stretch (h : IsPiece T E a b) (hab : a < b)
    (hann : ∀ r, T.graph.annular r = false) (β : Branch E) (h₀ : β.bottom < b)
    (h₁ : a < β.top) : ∃ β' : Branch T, IsStretch a b β β' := by
  obtain ⟨γ, hr, hl, hI, hb, ht⟩ := β.exists_clip hab h₀ h₁
  have hsub : ∀ s ∈ Icc γ.start γ.stop,
      s ∈ Icc β.start β.stop ∧ β.height s ∈ Icc a b := fun s hs => hI.le hs
  have hmem : ∀ s ∈ Icc γ.start γ.stop, (E.strand γ.ribbon s).2.2 ∈ Icc a b := fun s hs => by
    rw [hr]
    exact (hsub s hs).2
  obtain ⟨ρ, τ₁, hτ₁, -, hpt⟩ := h.exists_arc hann γ.ribbon γ.start_lt_stop.le γ.subset hmem
  obtain ⟨β', τ, -, himg, hτ, hl', hb', ht'⟩ :=
    h.exists_branch hab hann γ (hb ▸ le_max_left _ _) (ht ▸ min_le_left _ _)
  have key : ∀ s ∈ Icc γ.start γ.stop, ρ = β'.ribbon ∧ τ₁ s = τ s := fun s hs => by
    have hm : τ s ∈ Icc β'.start β'.stop := himg ▸ mem_image_of_mem τ hs
    obtain ⟨h₁', h₂' | ⟨h₂', -⟩⟩ := T.strand_injective ρ β'.ribbon _ _ (hpt s hs).1
      (β'.subset hm) ((hpt s hs).2.1.trans (hτ s hs).symm)
    · exact ⟨h₁', h₂'⟩
    · simp [hann] at h₂'
  obtain rfl : ρ = β'.ribbon := (key _ (left_mem_Icc.2 γ.start_lt_stop.le)).1
  refine ⟨β', hl'.trans hl, hb'.trans (by rw [hb]; rfl), ht'.trans (by rw [ht]; rfl),
    fun t ht => ?_, τ₁, hτ₁, fun s hs hm => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := himg.symm ▸ ht
    exact ⟨s, (hsub s hs).1, (hsub s hs).2, hr ▸ hτ s hs⟩
  · have hs' : s ∈ Icc γ.start γ.stop := hI.ge ⟨hs, hm⟩
    refine ⟨(key s hs').2 ▸ himg ▸ mem_image_of_mem τ hs', ?_⟩
    rw [(hpt s hs').2.1, hr]

namespace IsStretch

variable {β γ : Branch E} {β' γ' : Branch T}

theorem height_eq (hβ : IsStretch a b β β') {t : ℝ} (ht : t ∈ Icc β'.start β'.stop) :
    ∃ s ∈ Icc β.start β.stop, β.height s ∈ Icc a b ∧
      β'.height t = stretchLevel a b (β.height s) ∧
      (T.strand β'.ribbon t).2.1 = (E.strand β.ribbon s).2.1 ∧
      (T.strand β'.ribbon t).1 = (E.strand β.ribbon s).1 := by
  obtain ⟨s, hs, hm, e⟩ := hβ.exists_point t ht
  exact ⟨s, hs, hm, congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e,
    by rw [e]; rfl, by rw [e]; rfl⟩

/-- **Order carries over.** -/
theorem leftOn (hab : a < b) (hβ : IsStretch a b β β') (hγ : IsStretch a b γ γ') {S S' : Set ℝ}
    (hl : β.LeftOn S γ) (hS : ∀ z ∈ Icc a b, stretchLevel a b z ∈ S' → z ∈ S) :
    β'.LeftOn S' γ' := fun t ht t' ht' hm e => by
  obtain ⟨s, hs, hsab, es, ey, -⟩ := hβ.height_eq ht
  obtain ⟨s', hs', -, es', ey', -⟩ := hγ.height_eq ht'
  rw [es] at hm e
  rw [es'] at e
  rw [ey, ey']
  exact hl s hs s' hs' (hS _ hsab hm) ((stretchLevel_strictMono hab).injective e)

/-- **Crossings carry over.** -/
theorem crosses (h : IsPiece T E a b) (hab : a < b) (hβ : IsStretch a b β β') {z : ℝ}
    (hz : z ∈ Icc a b) (hc : β.Crosses z) : β'.Crosses (stretchLevel a b z) := by
  obtain ⟨⟨s, hs, e⟩, hpos⟩ := hc
  obtain ⟨τ, -, hτ⟩ := hβ.exists_reparam
  obtain ⟨hm, ep⟩ := hτ s hs (e ▸ hz)
  refine ⟨⟨τ s, hm, ?_⟩, fun t ht et => ?_⟩
  · rw [Branch.height, ep, ← e]
    rfl
  obtain ⟨s', hs', -, ep'⟩ := hβ.exists_point t ht
  refine β'.outward_mul_deriv_pos ht ((h.deriv_height_eq_zero_iff hab (β'.subset ht)
    (β.subset hs') ep').not.2 (right_ne_zero_of_mul (hpos s' hs' ?_).ne'))
  exact (stretchLevel_strictMono hab).injective
    ((congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ep').symm.trans et)

/-- **Heights that a branch avoids are avoided.** -/
theorem notMem (hab : a < b) (hβ : IsStretch a b β β') {z : ℝ} (hz : z ∉ Icc β.bottom β.top) :
    stretchLevel a b z ∉ Icc β'.bottom β'.top := by
  rw [hβ.bottom, hβ.top, stretchLevel_mem_Icc hab]
  exact fun hm => hz ⟨(le_max_right _ _).trans hm.1, hm.2.trans (min_le_right _ _)⟩

/-- An end of a stretched branch is over a horizontal point only if it is over a horizontal end. -/
theorem deriv_end_ne_zero (h : IsPiece T E a b) (hab : a < b) (hβ : IsStretch a b β β') {t : ℝ}
    (ht : t ∈ Icc β'.start β'.stop) {S S' : Set ℝ}
    (hS : ∀ z ∈ Icc a b, stretchLevel a b z ∈ S' → z ∈ S) (hm : β'.height t ∈ S')
    (hends : ∀ s, s = β.start ∨ s = β.stop → β.height s ∈ S →
      (deriv (E.strand β.ribbon) s).2.2 ≠ 0) :
    (deriv (T.strand β'.ribbon) t).2.2 ≠ 0 := by
  obtain ⟨s, hs, hsab, e⟩ := hβ.exists_point t ht
  rw [Branch.height, e] at hm
  refine (h.deriv_height_eq_zero_iff hab (β'.subset ht) (β.subset hs) e).not.2 ?_
  by_cases hend : s = β.start ∨ s = β.stop
  · exact hends s hend (hS _ hsab hm)
  · push Not at hend
    exact right_ne_zero_of_mul (β.height_deriv s
      ⟨hs.1.lt_of_ne hend.1.symm, hs.2.lt_of_ne hend.2⟩).ne'

end IsStretch

end DefectTQFT.FrobeniusNetwork

end
