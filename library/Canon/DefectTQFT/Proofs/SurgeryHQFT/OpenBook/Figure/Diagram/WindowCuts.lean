/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Joins
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowGerm
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowRatio
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowSlabs

/-!
# The double points in the band of a window

In the band of a germ that follows a plan, with branches from the coupon that meet no other leg,
the picture has double points only in the zones of the crossings of the plan, each on the side of
its crossing.  So windows about those zones alone hold all of them.  The branches from the coupon
of the germ of a window are such: they are seen as the linear image of the legs of the spider,
which keep to their quarters.

## Main definitions

* `Cell.HasApartCores`: the branches from the coupon meet no other leg.
* `Cell.InCrossingZone`: a height in the zone of a crossing of a plan.

## Main results

* `Cell.windowGerm_hasApartCores`: the germ of a window is so.
* `Cell.IsBookPlan.crossing_even`, `Cell.IsBookPlan.up_zero`: the crossings are at even stages,
  and the directions at the coupon are those of the faces.
* `Cell.IsPlanned.inCrossingZone`: the double points of a band.
* `Cell.IsPlanned.exists_slabWindows`: windows for the double points of a slab.
* `Cell.plaque_mem_middle`: the coupon is between the innermost levels.
-/

open Set Function RibbonGraphB RibbonGraphB.Diagram CategoryTheory MonoidalCategory
open RibbonGraphB.ScreenShear (state stage staged kept moved slopes legHeight)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule bookFlips)

universe v u

noncomputable section

namespace DefectTQFT.DualModel

/-- **A leg keeps to its quarter**: its height has its direction and the sum of its horizontal
coordinates has its side. -/
theorem leg_signs (j : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    0 < side j * ((leg j t).1 + (leg j t).2.1) ∧ 0 < outward (isUpper j) * (leg j t).2.2 := by
  set z := height j t
  have hang : angle z ∈ Icc (-(Real.pi / 2)) 0 := by
    have h₁ := Real.smoothTransition.nonneg (10 * z + 2)
    have h₂ := Real.smoothTransition.le_one (10 * z + 2)
    have h₃ := Real.smoothTransition.nonneg (10 * z - 1)
    have h₄ := Real.smoothTransition.le_one (10 * z - 1)
    rw [angle, neg_mul]
    constructor <;> nlinarith [Real.pi_pos]
  have hs : Real.sin (angle z) ≤ 0 := by
    have h := hang
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h.2 (by linarith [h.1, Real.pi_pos])
  have hc : 0 ≤ Real.cos (angle z) := by
    have h := hang
    exact Real.cos_nonneg_of_mem_Icc ⟨h.1, h.2.trans (by linarith [Real.pi_pos])⟩
  have hd : 0 < Real.cos (angle z) - Real.sin (angle z) := by
    nlinarith [Real.sin_sq_add_cos_sq (angle z)]
  have hσ : side j * side j = 1 := by fin_cases j <;> simp [side]
  refine ⟨?_, ?_⟩
  · rw [show side j * ((leg j t).1 + (leg j t).2.1) =
      side j * side j * (radius z * (Real.cos (angle z) - Real.sin (angle z))) by
        simp only [leg, turn, z]; ring, hσ, one_mul]
    exact mul_pos (radius_pos z) hd
  · rw [leg_snd_snd, height, ← mul_assoc, Diagram.FollowsCurve.outward_mul_self, one_mul]
    linarith

/-- **Positive multiples of points of two legs are apart**, unless the legs are one. -/
theorem eq_of_smul_leg {j j' : Fin 4} {t t' a a' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (ha : 0 < a)
    (ha' : 0 < a') (hsum : a * ((leg j t).1 + (leg j t).2.1) =
      a' * ((leg j' t').1 + (leg j' t').2.1))
    (hz : a * (leg j t).2.2 = a' * (leg j' t').2.2) : j = j' := by
  obtain ⟨h₁, h₂⟩ := leg_signs j ht
  obtain ⟨h₁', h₂'⟩ := leg_signs j' ht'
  have k₁ := mul_pos ha h₁
  have k₂ := mul_pos ha h₂
  have k₁' := mul_pos ha' h₁'
  have k₂' := mul_pos ha' h₂'
  rw [mul_left_comm] at k₁ k₂ k₁' k₂'
  rw [hsum] at k₁
  rw [hz] at k₂
  fin_cases j <;> fin_cases j' <;>
    simp [side, isUpper, outward] at k₁ k₂ k₁' k₂' ⊢ <;> linarith

end DefectTQFT.DualModel

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (leg isUpper height)
open Coordinates (screen straightScale)
open MoveBall (solid squeezeTo)

/-! ### The plans of a book -/

section Plans

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Fin (bookFlips w).length} {P : WindowPlan}

private theorem even_crossings_windowPlan :
    ∀ (k : Fin 9) (back : Bool), ∀ c ∈ (windowPlan k back).crossings, c.1 % 2 = 0 := by
  decide +kernel

private theorem planValue_four : ∀ (kk : Fin 9) (back : Bool) (j : Fin 4),
    decide (0 < planValue kk back 4 j) = ((planFlip kk back).positive == isUpper j) := by
  decide +kernel

/-- **The crossings of a plan are at even stages**, those that move the place across. -/
theorem IsBookPlan.crossing_even (h : IsBookPlan w k P) : ∀ c ∈ P.crossings, c.1 % 2 = 0 := by
  cases h with
  | rest _ _ => exact fun c hc => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc; rfl
  | letter _ _ => exact even_crossings_windowPlan _ _

/-- The plan of a window has its rows. -/
theorem IsBookPlan.hasRows (h : IsBookPlan w k P) : P.HasRows := by
  cases h with
  | rest _ _ => exact hasRows_restPlan _ _
  | letter _ _ => exact hasRows_windowPlan _ _

/-- **At the coupon a leg points up exactly when its strand leaves by its face.** -/
theorem IsBookPlan.up_zero (h : IsBookPlan w k P) (j : Fin 4) :
    P.up j 0 = leaves (bookFlips w)[k.1] j := by
  rw [leaves, h.isTabled.positive_eq, ← planValue_four]
  rfl

end Plans

/-! ### The double points of a band -/

section Band

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- **The branches from the coupon meet no other leg**: a point of one of them is seen at no other
point of the legs. -/
def HasApartCores (G : StagedGerm D) : Prop :=
  ∀ j j', ∀ t ∈ Icc (G.core j).start (G.core j).stop, ∀ t',
    (t' ∈ Icc (G.core j').start (G.core j').stop ∨
      ∃ u ∈ Icc G.start (G.stop j'), (G.leg j').time u = t') →
    (D.strand (G.leg j).ribbon t).2 = (D.strand (G.leg j').ribbon t').2 → j = j' ∧ t = t'

/-- **A height in the zone of a crossing of the plan**, on the side of the crossing. -/
def InCrossingZone (G : StagedGerm D) (P : WindowPlan) (x : ℝ) : Prop :=
  ∃ c ∈ P.crossings,
    0 < outward (decide (0 < P.height c.1 c.2.1)) * ((x - G.centre.2) / G.scale.2) ∧
    G.level (c.1 + 1) < |(x - G.centre.2) / G.scale.2| ∧
      |(x - G.centre.2) / G.scale.2| < G.level c.1

variable {G : StagedGerm D} {P : WindowPlan} (hG : IsPlanned G P)
  (heven : ∀ c ∈ P.crossings, c.1 % 2 = 0)

include hG heven

/-- **Two legs meet only in the zones of the crossings of their plan.** -/
theorem IsPlanned.inCrossingZone_curve {j j' : Fin 4} (hj : j ≠ j') {u u' : ℝ}
    (hu : u ∈ Icc G.start (G.stop j)) (hu' : u' ∈ Icc G.start (G.stop j'))
    (e : G.curve j u = G.curve j' u') :
    InCrossingZone G P (G.centre.2 + G.scale.2 * (G.curve j u).2) := by
  obtain ⟨i, hi, hrev, hk, hlev⟩ := G.meet j j' hj u hu u' hu' e
  obtain ⟨c, hc, hci, hcj⟩ : ∃ c ∈ P.crossings, c.1 = i ∧ (c.2.1 = j ∨ c.2.1 = j') := by
    rcases hG.reversed j j' hj i hrev hi with h | h
    exacts [⟨_, h, rfl, Or.inl rfl⟩, ⟨_, h, rfl, Or.inr rfl⟩]
  have hev : i % 2 = 0 := hci ▸ heven c hc
  obtain ⟨hlow, hhigh⟩ := hlev hev
  change G.level (i + 1) < |(G.curve j u).2| at hlow
  change |(G.curve j u).2| < G.level i at hhigh
  have hi02 : i = 0 ∨ i = 2 := by omega
  obtain ⟨m, rfl⟩ : ∃ m : Fin 3, i = segState m := by
    rcases hi02 with rfl | rfl
    exacts [⟨2, rfl⟩, ⟨1, rfl⟩]
  have hH : ∀ p, kept (segState m) (state G.forms (G.line p) (segState m)) =
      (state G.forms (G.line p) (segState m)).2.2 := fun p => by
    simp [kept, hev]
  rw [hH, hH] at hk
  have hpos := G.start_pos.trans_le hu.1
  have hpos' := G.start_pos.trans_le hu'.1
  -- one of the two legs has its linear height in the zone
  have key : (G.curve j u).2 = u * (state G.forms (G.line j) (segState m)).2.2 := by
    have hz : ∀ p s, 0 < s → G.level (segState m + 1) < |(G.curve p s).2| →
        |(G.curve p s).2| < G.level (segState m) →
        (G.curve p s).2 = s * (state G.forms (G.line p) (segState m)).2.2 ∨
          segState m = 2 ∧
            (G.curve p s).1 = s * (state G.forms (G.line p) 2).2.1 := fun p s hs h₁ h₂ => by
      rcases (G.pass p).slab (segState m) (by omega) s hs
        (fun _ => (G.level_mem _).1.trans h₁.le)
        (fun h0 => by
          obtain ⟨q, hq⟩ : ∃ q, segState m = q + 1 := ⟨segState m - 1, by omega⟩
          rw [hq] at h₂ ⊢
          exact h₂.le.trans (G.level_mem q).2)
        with h | ⟨q, hq, hturn, hmem⟩
      · exact Or.inl (h.height_even G.ratio_pos (G.pass p).scale_pos (by omega) hev)
      · obtain rfl : q = 1 := by have := hturn.1; omega
        refine Or.inr ⟨by omega, ?_⟩
        have h2 : (state G.forms (G.line p) 2).2.1 = (state G.forms (G.line p) 1).2.1 := by
          simpa [kept] using (ScreenShear.moved_state_succ (g := G.forms) (v := G.line p) 1).2
        rw [h2]
        exact ((G.pass p).inZone_window 1 (by norm_num) rfl s
          ⟨((G.pass p).time_mem 1 (by norm_num) rfl).1.trans hmem.1.le, hmem.2⟩).across
            G.ratio_pos (G.pass p).scale_pos (by norm_num) rfl
    rcases hz j u hpos hlow hhigh with h | ⟨h2, h⟩
    · exact h
    rcases hz j' u' hpos' (e ▸ hlow) (e ▸ hhigh) with h' | ⟨-, h'⟩
    · rw [e, h', hk]
    -- behind the outer turn both would have the slopes of one line
    exfalso
    rw [h2] at hrev hk
    rw [e, h'] at h
    refine hrev.2.ne' (mul_eq_zero_of_left (sub_eq_zero.2 ?_) _).symm
    have hne : (state G.forms (G.line j) 2).2.2 ≠ 0 ∧ (state G.forms (G.line j') 2).2.2 ≠ 0 := by
      simpa [kept] using mul_ne_zero_iff.1 hrev.1.ne'
    simp only [slopes, moved, kept, show ((2 : ℕ) % 2 == 1) = false from rfl, cond_false]
    rw [div_eq_div_iff (abs_ne_zero.2 hne.1) (abs_ne_zero.2 hne.2)]
    refine mul_left_cancel₀ hpos.ne' ?_
    have hk' := congrArg abs hk
    rw [abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos hpos'] at hk'
    linear_combination -(|(state G.forms (G.line j') 2).2.2|) * h -
      (state G.forms (G.line j') 2).2.1 * hk'
  refine ⟨c, hc, ?_⟩
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ G.scale_pos.ne', hci]
  refine ⟨?_, hlow, hhigh⟩
  obtain ⟨u₀, hu₀, e₀⟩ : ∃ u₀, 0 < u₀ ∧
      (G.curve j u).2 = u₀ * (state G.forms (G.line c.2.1) (segState m)).2.2 := by
    rcases hcj with h | h <;> rw [h]
    exacts [⟨u, hpos, key⟩, ⟨u', hpos', key.trans hk⟩]
  rw [e₀, show decide (0 < P.height (segState m) c.2.1) = G.up c.2.1 m from (hG.up_eq _ _).symm,
    mul_left_comm]
  exact mul_pos hu₀ (G.up_spec _ _)

variable (hcores : HasApartCores G)

include hcores

/-- **The double points of the band are in the zones of the crossings.** -/
theorem IsPlanned.inCrossingZone {r r' : Fin D.graph.ribbons} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : (D.strand r s).2 = (D.strand r' s').2) (hne : (r, s) ≠ (r', s'))
    (hm : (D.strand r s).2.2 ∈ G.band) : InCrossingZone G P (D.strand r s).2.2 := by
  have hm' : (D.strand r' s').2.2 ∈ G.band := e ▸ hm
  have : Std.Symm fun β β' : D.Branch => β.LeftOn G.band β' ∨ β'.LeftOn G.band β :=
    ⟨fun _ _ h => h.symm⟩
  have hord : (G.left ++ G.right').Pairwise fun β β' =>
      β.LeftOn G.band β' ∨ β'.LeftOn G.band β := G.ordered.imp fun h => Or.inl h
  have hspec : ∀ {r r' : Fin D.graph.ribbons} {s s' : ℝ} {β : D.Branch},
      (D.strand r s).2 = (D.strand r' s').2 → (D.strand r s).2.2 ∈ G.band →
      β ∈ G.left ++ G.right' → β.ribbon = r → s ∈ Icc β.start β.stop →
      ∀ j, r' = (G.leg j).ribbon → (s' ∈ Icc (G.core j).start (G.core j).stop ∨
        ∃ u ∈ Icc G.start (G.stop j), (G.leg j).time u = s') → False := by
    intro r r' s s' β e hm hβ hr hs j hr' hj
    subst hr hr'
    rcases List.mem_append.1 hβ with hβ | hβ <;> rcases hj with hj | ⟨u, hu, rfl⟩
    · have := (G.left_lt β hβ j).1 s hs s' hj hm (by
        rw [Branch.height, G.core_ribbon]; exact (congrArg Prod.snd e).symm)
      rw [G.core_ribbon, congrArg Prod.fst e] at this
      exact lt_irrefl _ this
    · have := (G.left_lt β hβ j).2 s hs u hu hm (congrArg Prod.snd e).symm
      exact this.ne (congrArg Prod.fst e)
    · have := (G.lt_right β hβ j).1 s' hj s hs (by
        rw [Branch.height, G.core_ribbon, ← e]; exact hm) (by
        rw [Branch.height, Branch.height, G.core_ribbon]; exact congrArg Prod.snd e)
      rw [G.core_ribbon, congrArg Prod.fst e] at this
      exact lt_irrefl _ this
    · have := (G.lt_right β hβ j).2 s hs u hu hm (congrArg Prod.snd e).symm
      exact this.ne' (congrArg Prod.fst e)
  rcases G.covered r s hs hm with ⟨β, hβ, hr, hsβ⟩ | ⟨j, rfl, hj⟩ <;>
    rcases G.covered r' s' hs' hm' with ⟨β', hβ', hr', hsβ'⟩ | ⟨j', rfl, hj'⟩
  · exfalso
    subst hr hr'
    rcases eq_or_ne β β' with rfl | hββ
    · exact hne (Prod.ext rfl (β.injOn hsβ hsβ' (congrArg Prod.snd e)))
    rcases hord.forall hβ hβ' hββ with h | h
    · exact (h s hsβ s' hsβ' hm (congrArg Prod.snd e).symm).ne (congrArg Prod.fst e)
    · exact (h s' hsβ' s hsβ hm' (congrArg Prod.snd e)).ne (congrArg Prod.fst e).symm
  · exact (hspec e hm hβ hr hsβ j' rfl hj').elim
  · exact (hspec e.symm hm' hβ' hr' hsβ' j rfl hj).elim
  rcases hj with hc | ⟨u, hu, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hcores j j' s hc s' hj' e
    exact absurd rfl hne
  rcases hj' with hc' | ⟨u', hu', rfl⟩
  · obtain ⟨rfl, e'⟩ := hcores j' j s' hc' _ (Or.inr ⟨u, hu, rfl⟩) e.symm
    exact (hne (Prod.ext rfl e'.symm)).elim
  have h₁ := (G.leg j).strand_time u hu
  have h₂ := (G.leg j').strand_time u' hu'
  rw [G.scale_leg, G.centre_leg] at h₁ h₂
  rw [h₁, h₂, Prod.mk.injEq, add_right_inj, add_right_inj, mul_right_inj' G.scale_pos.ne',
    mul_right_inj' (G.scale_leg 0 ▸ (G.leg 0).scale_pos.1).ne'] at e
  have e' : G.curve j u = G.curve j' u' := Prod.ext e.1 e.2
  rw [h₁]
  refine hG.inCrossingZone_curve heven (fun hjj => ?_) hu hu' e'
  subst hjj
  exact hne (by rw [G.injective j hu hu' e'])

omit hcores

/-- **Windows for a slab of one stage**: they are inside it, only where the plan has a crossing
there, and hold all double points of the slab. -/
theorem IsPlanned.exists_slabWindows (hcores : HasApartCores G) (hP : P.HasRows) (σ : Bool)
    {m : ℕ} (hm : m < 4) : ∃ W : Finset (ℝ × ℝ),
      (∀ w ∈ W, ∀ x ∈ Icc w.1 w.2, InCrossingZone G P x ∧
        x ∈ uIoo (G.rowHeight σ (m + 1)) (G.rowHeight σ m)) ∧
      ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
          (D.strand r s).2.2 ∈ uIcc (G.rowHeight σ (m + 1)) (G.rowHeight σ m) →
            ∃ w ∈ W, (D.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  by_cases h : ∃ c ∈ P.crossings, c.1 = m ∧ decide (0 < P.height c.1 c.2.1) = σ
  · obtain ⟨c, hc, hcm, hcσ⟩ := h
    obtain ⟨w, -, hw, hd⟩ := hG.exists_crossingWindow hP σ hm
    refine ⟨{w}, fun w' hw' x hx => ?_, fun r r' s hs s' hs' e hne hx =>
      ⟨w, Finset.mem_singleton_self _, hd r r' s hs s' hs' e hne hx⟩⟩
    rw [Finset.mem_singleton.1 hw'] at hx
    obtain ⟨hσ, h₁, h₂⟩ := hw x hx
    refine ⟨⟨c, hc, by rw [hcσ]; exact hσ, by rw [hcm]; exact h₁, by rw [hcm]; exact h₂⟩, ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y, x = G.centre.2 + G.scale.2 * y :=
      ⟨(x - G.centre.2) / G.scale.2, by rw [mul_div_cancel₀ _ G.scale_pos.ne']; ring⟩
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ G.scale_pos.ne'] at hσ h₁ h₂
    obtain ⟨hlt, hgt⟩ := rowHeight_lt G (Nat.lt_succ_self m) hm.le
    cases σ
    · simp only [outward, Bool.false_eq_true, if_false, neg_one_mul, neg_pos] at hσ
      rw [abs_of_neg hσ] at h₁ h₂
      rw [uIoo_of_gt hlt]
      simp only [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, Bool.false_eq_true,
        if_false, neg_one_mul, mem_Ioo, add_lt_add_iff_left, mul_lt_mul_iff_right₀ G.scale_pos]
      constructor <;> linarith
    · simp only [outward, if_true, one_mul] at hσ
      rw [abs_of_pos hσ] at h₁ h₂
      rw [uIoo_of_lt hgt]
      simp only [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, if_true, one_mul,
        mem_Ioo, add_lt_add_iff_left, mul_lt_mul_iff_right₀ G.scale_pos]
      exact ⟨h₁, h₂⟩
  · refine ⟨∅, by simp, fun r r' s hs s' hs' e hne hx => (h ?_).elim⟩
    have hband := uIcc_subset_Icc (G.rowHeight_mem σ (m + 1)) (G.rowHeight_mem σ m) hx
    obtain ⟨c, hc, hside, h₁, h₂⟩ := hG.inCrossingZone heven hcores hs hs' e hne hband
    obtain ⟨hside', h₁', h₂'⟩ := IsPlanned.level_mem_of_mem (Nat.le_succ m) hx
    refine ⟨c, hc, ?_, StagedGerm.eq_of_outward hside hside'⟩
    rcases lt_trichotomy c.1 m with hlt | heq | hlt
    · exact absurd (h₂'.trans (G.level_anti (show c.1 + 1 ≤ m from hlt))) h₁.not_ge
    · exact heq
    · exact absurd ((G.level_anti (show m + 1 ≤ c.1 from hlt)).trans h₁') h₂.not_ge

/-- **The middle has no double points.** -/
theorem IsPlanned.not_double_middle (hcores : HasApartCores G) {r r' : Fin D.graph.ribbons}
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : (D.strand r s).2 = (D.strand r' s').2) (hne : (r, s) ≠ (r', s')) :
    (D.strand r s).2.2 ∉ Icc (G.rowHeight false 4) (G.rowHeight true 4) := fun hx => by
  obtain ⟨c, hc, -, h₁, -⟩ := hG.inCrossingZone heven hcores hs hs' e hne
    ⟨(G.rowHeight_mem false 4).1.trans hx.1, hx.2.trans (G.rowHeight_mem true 4).2⟩
  have hc₄ := hG.lt_four c hc
  obtain ⟨y, hy⟩ : ∃ y, (D.strand r s).2.2 = G.centre.2 + G.scale.2 * y :=
    ⟨((D.strand r s).2.2 - G.centre.2) / G.scale.2, by
      rw [mul_div_cancel₀ _ G.scale_pos.ne']; ring⟩
  rw [hy] at hx h₁
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ G.scale_pos.ne'] at h₁
  simp only [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, Bool.false_eq_true,
    if_false, if_true, neg_one_mul, one_mul, mem_Icc, add_le_add_iff_left,
    mul_le_mul_iff_right₀ G.scale_pos] at hx
  exact h₁.not_ge ((abs_le.2 hx).trans (G.level_anti (show c.1 + 1 ≤ 4 by omega)))

end Band

section Plaque

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- The end at the coupon is a time of the branch from there. -/
theorem couponEnd_mem_core (G : StagedGerm D) (j : Fin 4) :
    G.couponEnd j ∈ Icc (G.core j).start (G.core j).stop := by
  rw [StagedGerm.couponEnd]
  split_ifs
  exacts [left_mem_Icc.2 (G.core j).start_lt_stop.le, right_mem_Icc.2 (G.core j).start_lt_stop.le]

/-- **The point at the coupon is between the innermost levels.** -/
theorem couponEnd_height_mem (G : StagedGerm D) (j : Fin 4) :
    (D.strand (G.leg j).ribbon (G.couponEnd j)).2.2 ∈
      Ioo (G.rowHeight false 4) (G.rowHeight true 4) := by
  have h := abs_lt.1 (G.core_small j _ (couponEnd_mem_core G j))
  rw [Branch.height, G.core_ribbon] at h
  have e : G.level 4 = (stage G.forms G.ratio G.range 3).width / G.ratio := rfl
  simp only [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, Bool.false_eq_true,
    if_false, if_true, neg_one_mul, one_mul, mem_Ioo, e]
  constructor <;> linarith [h.1, h.2]

/-- **A coupon with legs at both bases is between the innermost levels** of their germ. -/
theorem plaque_mem_middle (hD : D.IsFrontPicture) (G : StagedGerm D) {c₀ : Fin D.graph.coupons}
    (hlegs : ∀ top, ∃ j, ((G.leg j).ribbon, !top) ∈ D.graph.legs c₀ top ∧
      G.couponEnd j = RibbonGraphB.level (!top)) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (D.plaque c₀ q).2.2 ∈ Ioo (G.rowHeight false 4) (G.rowHeight true 4) := by
  obtain ⟨l, r, b, t, -, -, hu⟩ := hD.upright c₀
  have hend : ∀ top : Bool, b + (t - b) * RibbonGraphB.level top ∈
      Ioo (G.rowHeight false 4) (G.rowHeight true 4) := by
    intro top
    obtain ⟨j, hj, hend⟩ := hlegs top
    obtain ⟨xs, -, hxs, h⟩ := D.legs_attached c₀ top
    obtain ⟨⟨i, hi⟩, hget⟩ := List.mem_iff_get.1 hj
    have hi' : i < xs.length := (List.forall₂_iff_get.1 h).1 ▸ hi
    obtain ⟨hp, -⟩ := (List.forall₂_iff_get.1 h).2 i hi hi'
    rw [hget] at hp
    have hm := couponEnd_height_mem G j
    rw [hend, hp, hu _ ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)),
      by cases top <;> simp [RibbonGraphB.level]⟩] at hm
    exact hm
  have h₀ := hend false
  have h₁ := hend true
  simp only [RibbonGraphB.level, Bool.false_eq_true, if_false, if_true, mul_zero, add_zero,
    mul_one, add_sub_cancel] at h₀ h₁
  rw [hu q hq]
  have := (convex_Ioo (G.rowHeight false 4) (G.rowHeight true 4)).segment_subset h₀ h₁
    ⟨1 - q.2, q.2, by linarith [hq.2.2], hq.2.1, by ring, rfl⟩
  rw [smul_eq_mul, smul_eq_mul] at this
  rwa [show b + (t - b) * q.2 = (1 - q.2) * b + q.2 * t by ring]

end Plaque

/-! ### The cores of a window -/

section Cores

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} {hr : Schedule W T l} {k : Fin l.length} {μ : Fin 4 → ℝ}
  {B : Coordinates.SpiderMove} {up : Fin 4 → Fin 3 → Bool} {right : Fin 4 → Fin 2 → Bool}
  {margin : ℝ} {low high : Fin 4 → ℝ} {small K : ℝ} {turnTime : Fin 4 → ℕ → ℝ} {b : ℝ}
  {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {η δ ε : ℝ} {φ : ℝ × ℝ → ℝ} {L : Fin 4 → ℝ}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A A' : Boundary C} {D : Diagram A A'} {P : Type*} [Finite P] {curve : P → ℝ → ℝ × ℝ × ℝ}
  (Q : D.ShowsPieces curve) {leg' : Fin 4 → P} {place : P → ℝ} (hB : IsWindowMove hr k μ B)
  (hW : IsShownWindow hr k B S η δ ε φ L fun j => curve (leg' j))
  (hT : IsWindowStaged l[k.1].order B up right margin low high small K turnTime b)
  (hP : IsBesideWindow n ε B K (windowReach l[k.1].order B K b) curve leg' place)

/-- **The branches from the coupon of the germ of a window meet no other leg**: they are seen as
linear images of the legs of the spider. -/
theorem windowGerm_hasApartCores
    (hacross : ∃ a : ℝ, a ≠ 0 ∧ ∀ v, (state B.forms (B.frame (slot l[k.1].order v)) 4).2.1 =
      a * (v.1 + v.2.1)) : HasApartCores (windowGerm Q hB hW hT hP) := by
  intro j j' t ht t' ht' e
  change (D.strand (Q.ribbon (leg' j)) t).2 = (D.strand (Q.ribbon (leg' j')) t').2 at e
  obtain ⟨a, ha, hacross⟩ := hacross
  obtain ⟨ν, hν₀, hν⟩ := hT.last
  obtain ⟨hsX, hsY⟩ := windowScale_pos (n := n) hW.eps_lt
  have hlam := hB.factor_mem.1
  -- a point of the core
  have hcore : ∀ i, ∀ x ∈ Icc (0 : ℝ) (12 / 17),
      (D.strand (Q.ribbon (leg' i)) (Q.time (leg' i) x)).2 =
      ((windowCentre n ε B).1 + (windowScale n ε).1 *
          (B.factor * (a * ((leg i x).1 + (leg i x).2.1))),
        (windowCentre n ε B).2 + (windowScale n ε).2 * (B.factor * (ν * (leg i x).2.2))) := by
    intro i x hx
    rw [Q.strand_time _ ⟨hx.1, hx.2.trans (by norm_num)⟩,
      hW.snd_eq (j := i) ⟨hx.1, by linarith [hx.2, hW.cut_mem.1]⟩,
      windowLeg_inner hB hW.id_inner hW.eta_le hT.inner (hT.inner_le_edge hB).1.le
        ⟨hx.1, hx.2.trans (by norm_num)⟩]
    simp only [hacross, hν]
  obtain ⟨x, hx, rfl⟩ := (mem_windowCore Q hB hW hT).1 ht
  rw [hcore j x hx] at e
  rcases ht' with ht' | ⟨s, hs, rfl⟩
  · obtain ⟨x', hx', rfl⟩ := (mem_windowCore Q hB hW hT).1 ht'
    rw [hcore j' x' hx', Prod.mk.injEq, add_right_inj, add_right_inj, mul_right_inj' hsX.ne',
      mul_right_inj' hsY.ne', mul_right_inj' hlam.ne', mul_right_inj' hlam.ne',
      mul_right_inj' ha, mul_right_inj' hν₀] at e
    obtain rfl := DualModel.eq_of_smul_leg hx.1 hx'.1 one_pos one_pos
      (by simpa using e.1) (by simpa using e.2)
    refine ⟨rfl, congrArg _ ?_⟩
    have h := e.2
    rw [DualModel.leg_snd_snd, DualModel.leg_snd_snd, height, height] at h
    have h' := mul_left_cancel₀ (by cases isUpper j <;> simp [outward]) h
    linarith
  change s ∈ Icc (B.factor * (3 / 4)) (windowStop B K) at hs
  change _ = (D.strand (Q.ribbon (leg' j')) (Q.time (leg' j') (shareTime hB s))).2 at e
  rw [strand_ray Q hB hW hT hs, Prod.mk.injEq, add_right_inj, add_right_inj,
    mul_right_inj' hsX.ne', mul_right_inj' hsY.ne'] at e
  set line := windowLine l[k.1].order B j'
  obtain ⟨hsum, hz⟩ := e
  have hx1 : x ≤ 1 := hx.2.trans (by norm_num)
  obtain ⟨-, -, hsmall⟩ := hT.inner _ (slot_mem_solid l[k.1].order
    (MoveBall.leg_mem_solid j ⟨hx.1, hx1⟩))
  obtain ⟨hb₁, hb₂⟩ := norm_prod_le_iff.1 ((norm_snd_le _).trans hsmall.le)
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, hacross, hν, Real.norm_eq_abs] at hb₁ hb₂
  have hb₁' : |B.factor * (a * ((leg j x).1 + (leg j x).2.1))| < b := by
    refine lt_of_le_of_lt ?_ hsmall
    refine ((Real.norm_eq_abs _).symm.le.trans ?_).trans ((norm_fst_le _).trans (norm_snd_le _))
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, hacross, le_refl]
  have hspos : 0 < s := (mul_pos hlam (by norm_num)).trans_le hs.1
  have hpass := hT.ratio.pass j'
  have hP₀ : 0 < B.ratio := zero_lt_one.trans hpass.one_lt_ratio
  have hlow : |legHeight B.forms B.ratio B.range line s| ≤
      margin * (stage B.forms B.ratio B.range 3).width / B.ratio := by
    rw [legHeight, ← hz]
    refine (hb₂.trans hT.inner_le).trans (div_le_div_of_nonneg_right ?_ hP₀.le)
    exact le_mul_of_one_le_left (ScreenShear.width_pos hP₀ hB.range_pos 3).le hT.one_le_margin
  rcases hpass.slab 4 le_rfl s hspos (fun h => absurd h (lt_irrefl 4)) (fun _ => hlow) with
    hzone | ⟨i, hi, hturn, hsi⟩
  · rw [ScreenShear.staged_core hP₀ hB.range_pos hzone.le_reach hzone.le_width,
      show windowLine l[k.1].order B j' = B.frame (slot l[k.1].order (leg j' 1)) from
        windowLine_eq _ _ _] at hsum hz
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at hsum hz
    rw [hacross] at hsum
    rw [hν] at hz
    have hsum' : B.factor * ((leg j x).1 + (leg j x).2.1) =
        s * ((leg j' 1).1 + (leg j' 1).2.1) :=
      mul_left_cancel₀ ha (by linear_combination hsum)
    have hz' : B.factor * (leg j x).2.2 = s * (leg j' 1).2.2 :=
      mul_left_cancel₀ hν₀ (by linear_combination hz)
    obtain rfl := DualModel.eq_of_smul_leg hx.1 zero_le_one hlam hspos hsum' hz'
    rw [DualModel.leg_snd_snd, DualModel.leg_snd_snd, height, height, mul_left_comm,
      mul_left_comm s] at hz'
    have h := mul_left_cancel₀ (by cases isUpper j <;> simp [outward]) hz'
    obtain rfl : x = 12 / 17 := by nlinarith [hs.1, hx.2]
    obtain rfl : s = B.factor * (3 / 4) := by linarith
    refine ⟨rfl, congrArg _ ?_⟩
    rw [← squeezedShare_middle, shareTime_squeezedShare hB ⟨le_rfl, by norm_num⟩]
  exfalso
  have hodd := hturn.1
  have hlo := (hpass.time_mem i hi hodd).1.trans_lt hsi.1
  rw [(hpass.inZone_window i hi hodd s ⟨hlo.le, hsi.2⟩).across hP₀ hB.range_pos hi hodd] at hsum
  have hy : 0 < |(state B.forms line i).2.1| := by
    obtain rfl | rfl : i = 1 ∨ i = 3 := by omega
    exacts [abs_pos.2 (right_ne_zero_of_mul (hT.right_spec j').2.ne'),
      abs_pos.2 (right_ne_zero_of_mul (hT.right_spec j').1.ne')]
  have := (hT.inner_lt j' i hi hodd).trans (mul_lt_mul_of_pos_right hlo hy)
  rw [← abs_of_pos hspos, ← abs_mul, ← hsum] at this
  exact this.not_ge hb₁'.le

end Cores

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
