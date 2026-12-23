/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookClear
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookGerm
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookLevels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LegStretch

/-!
# The branches of the bands beside a window of a book

Between the edge of the stages of a window and a twentieth of a flip from its middle, a diagram
that shows the screen of a book has one branch along each of the two legs of that side, one along
each triangle and slot that the flip leaves alone, and nothing else.  The legs are the moved legs
beyond their turns, the others stand still, and all are seen through the correction of the depth
alone.  No coupon is at these heights.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.windowShown`: how a point next to the middle
  of a flip is shown.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.Bystander`: the triangles that a flip leaves alone and
  the slots.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.exists_bandBranches`: the branches.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.plaque_notMem_band`: no coupon in a band.
-/

open Set Filter Function Topology RibbonGraphB CategoryTheory MonoidalCategory
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (isUpper leg square)
open MoveBall (squeezeTo solid)
open Coordinates (screen screenTime)

/-- The triangles that a flip leaves alone and the slots. -/
abbrev Bystander {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin (bookFlips w).length) : Type :=
  {x : Fin (4 * (n + 1)) ⊕ Fin n // IsBystander w k x}

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack}

namespace BookChoices

variable (C : BookChoices s slack) (k : Fin (bookFlips w).length)

theorem range_le_edge : C.range ≤ C.edge k * C.range := by
  obtain ⟨_, h⟩ := C.staged k
  exact h.range_le_edge

/-- The edge of the stages is before a twentieth of a flip. -/
theorem edge_lt_twentieth : C.edge k * C.range < 1 / (20 * (bookFlips w).length) := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have hH : MoveBall.rate / (12 * ((bookFlips w).length : ℝ)) ≤
      1 / (20 * (bookFlips w).length) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num [MoveBall.rate]
    linarith
  have hH₀ : 0 < MoveBall.rate / (12 * ((bookFlips w).length : ℝ)) :=
    div_pos (by norm_num [MoveBall.rate]) (by positivity)
  nlinarith [C.flat k, C.range_pos, C.range_le_edge k, C.corner_le]

/-- The squeezed middles are inside the edge of the stages. -/
theorem inner_le_edge : C.inner ≤ C.edge k * C.range := by
  have hP := zero_lt_one.trans C.one_lt_ratio
  refine (C.inner_le k).trans ((div_le_self ?_ C.one_lt_ratio.le).trans
    ((div_le_self C.range_pos.le (one_le_pow₀ C.one_lt_ratio.le)).trans (C.range_le_edge k)))
  exact (ScreenShear.width_pos hP C.range_pos 3).le

end BookChoices

namespace BookScene

variable (E : BookScene C)

/-- **How a point next to the middle of a flip is shown**: on the screen, changed in depth. -/
abbrev windowShown (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((screen n E.margin q).1 + E.depthShift (screen n E.margin q).2, (screen n E.margin q).2)

/-- The height of the middle of a window. -/
theorem centre_height (k : Fin (bookFlips w).length) :
    (windowCentre n E.margin (C.move k)).2 =
      timeHeight E.margin ((k.1 + 1 / 2) / (bookFlips w).length) :=
  windowCentre_height E.margin k.1
    (show (C.move k).origin.2.2 = _ by rw [(C.isWindowMove k).origin_eq]; rfl)

variable {k : Fin (bookFlips w).length} {side : Bool} {lo hi : ℝ}

/-- **The heights of a band beside a window**: their times are on the side of the band, beyond
the edge of the stages and within a twentieth of a flip. -/
theorem band_time
    (hinner : (bif side then hi else lo) = timeHeight E.margin
      ((k.1 + 1 / 2) / (bookFlips w).length + outward side * (C.edge k * C.range)))
    (houter : (bif side then lo else hi) = timeHeight E.margin
      ((k.1 + 1 / 2) / (bookFlips w).length +
        outward side * (1 / (20 * (bookFlips w).length)))) :
    lo < hi ∧ ∀ z ∈ Icc lo hi,
      let d := screenTime E.margin (axisPoint z) - (k.1 + 1 / 2) / (bookFlips w).length
      C.edge k * C.range ≤ outward side * d ∧
        outward side * d ≤ 1 / (20 * (bookFlips w).length) ∧
        z - (windowCentre n E.margin (C.move k)).2 = -(d / (1 - 2 * E.margin)) ∧
        |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint z) - (k.1 + 1 / 2)| ≤
          1 / 20 := by
  have hε := E.one_sub_pos
  have hd := C.edge_lt_twentieth k
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have hd₀ : 0 ≤ C.edge k * C.range := C.range_pos.le.trans (C.range_le_edge k)
  have hout : ((bookFlips w).length : ℝ) * (1 / (20 * (bookFlips w).length)) = 1 / 20 := by
    field_simp
  rw [E.centre_height k]
  generalize hm : ((k.1 : ℝ) + 1 / 2) / (bookFlips w).length = mid at hinner houter ⊢
  generalize C.edge k * C.range = d₀ at hd hd₀ hinner ⊢
  generalize 1 / (20 * ((bookFlips w).length : ℝ)) = e₀ at hd hout houter ⊢
  have hmid : ((bookFlips w).length : ℝ) * mid = k.1 + 1 / 2 := by
    rw [← hm, mul_div_cancel₀ _ hF.ne']
  rw [timeHeight_add] at hinner houter
  have hscale := div_lt_div_of_pos_right hd hε
  refine ⟨?_, fun z hz => ?_⟩
  · cases side <;>
      simp only [cond_true, cond_false, outward, Bool.false_eq_true, if_false, if_true, one_mul,
        neg_one_mul, neg_div, sub_neg_eq_add] at hinner houter <;>
      rw [hinner, houter] <;> linarith
  set d := screenTime E.margin (axisPoint z) - mid with hdef
  have hz' : z - timeHeight E.margin mid = -(d / (1 - 2 * E.margin)) := by
    rw [hdef, ← neg_div, eq_div_iff hε.ne']
    simp only [timeHeight, screenTime, axisPoint]
    rw [sub_mul, div_mul_cancel₀ _ hε.ne']
    ring
  have key : d₀ ≤ outward side * d ∧ outward side * d ≤ e₀ := by
    have h₀ := hz.1
    have h₁ := hz.2
    cases side <;>
      simp only [cond_true, cond_false, outward, Bool.false_eq_true, if_false, if_true, one_mul,
        neg_one_mul, neg_div, sub_neg_eq_add] at hinner houter ⊢
    · rw [hinner] at h₀
      rw [houter] at h₁
      constructor <;> refine (div_le_div_iff_of_pos_right hε).1 ?_ <;> rw [neg_div] <;> linarith
    · rw [houter] at h₀
      rw [hinner] at h₁
      constructor <;> refine (div_le_div_iff_of_pos_right hε).1 ?_ <;> linarith
  refine ⟨key.1, key.2, hz', ?_⟩
  have habs : |d| ≤ e₀ := by
    have := abs_le.2 (show -e₀ ≤ outward side * d ∧ outward side * d ≤ e₀ from
      ⟨by linarith, key.2⟩)
    rwa [abs_mul, DualModel.abs_outward, one_mul] at this
  rw [← hmid, ← mul_sub, abs_mul, abs_of_pos hF, ← hout]
  exact mul_le_mul_of_nonneg_left habs hF.le

/-- Next to the middle of a flip a point at rest on the page is shown changed in depth alone. -/
theorem correct_screen_eq {t : ℝ}
    (ht : |((bookFlips w).length : ℝ) * t - (k.1 + 1 / 2)| ≤ 1 / 20) (z : ℂ) :
    C.correct E.margin E.seamTime E.seamRoom E.saturation (screen n E.margin (toSpace z t)) =
      E.windowShown (toSpace z t) := by
  refine Coordinates.flatScreen_of_still n E.margin _ _ _ _ _ _ _ _ _ _ E.seamRoom_pos
    E.seamTime_pos E.seamTime_le_quarter (Or.inl ?_)
  rw [Coordinates.screenTime_screen n E.one_sub_pos.ne']
  show t ∈ _
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have hε := E.seamTime_le
  rw [le_div_iff₀ (by positivity)] at hε
  obtain ⟨h₀, h₁⟩ := abs_le.1 ht
  have hk : (k.1 : ℝ) + 1 ≤ (bookFlips w).length := by exact_mod_cast k.isLt
  refine ⟨le_of_mul_le_mul_left ?_ hF, le_of_mul_le_mul_left ?_ hF⟩ <;>
    linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]

/-- **A point of a leg of a window shown in its band**: the moved point, of the straight stretch
or of the strand of its triangle. -/
theorem exists_leg_shown (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (12 / 17 : ℝ) 1)
    (ht : |((bookFlips w).length : ℝ) * screenTime E.margin (E.curve (.inl (k, j)) u) -
      (k.1 + 1 / 2)| ≤ 1 / 20) :
    ∃ q, E.curve (.inl (k, j)) u = E.windowShown ((C.move k).apply 1 q) ∧
      ((∃ r ∈ Icc (12 / 17 : ℝ) 1, q = spider
          (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1))) (bookFlips w)[k.1]
          (C.straighten k) (bookFlips w).length k (leg j r)) ∨
        ∃ r, q = toSpace (legEnd (bookSchedule w) k j) r ∧
          MoveBall.rate / 12 ≤ outward (isUpper ((bookFlips w)[k.1].order.symm j)) *
            (((bookFlips w).length : ℝ) * r - (k.1 + 1 / 2))) := by
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hu.1, hu.2⟩
  have hcut := (legCut_mem (C.straightening k).pos).1
  rcases legCurve_cases (bookSchedule w) C.straightening E.margin_le (k, j) hu' with
    ⟨t', ht', e, he, hlt⟩ | ⟨-, r, hr', -, e⟩
  · have hpart := C.leg_mem_windowPart k j (Ico_subset_Icc_self ht')
    refine ⟨_, ?_, Or.inl ⟨t', ⟨?_, ht'.2.le⟩, rfl⟩⟩
    · show E.map (legCurve (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten
        C.depth
        E.margin (k, j) u) = _
      rw [e, E.map_eq_columnScreen k hpart.1 hpart.2.2,
        (E.isMoved.eventually_move k _ hpart).self_of_nhds, centres_time_middle (bookSchedule w) k]
      rfl
    · rcases le_or_gt u (legCut (C.depth k)) with h | h
      · exact (he h).symm ▸ hu.1
      · linarith [hlt h, hcut]
  · set p := toSpace (centroid ((centres (bookWord w) ∘ (bookSchedule w).time) r)
      ((bookFlips w)[k.1].vertex ∘ j.succAbove, true)) r with hp
    have hsupp := lane_mem_straightSupport (bookSchedule w) (S := C.straighten)
      E.margin_pos.le hr'
    dsimp only at hsupp
    rw [← hp] at hsupp
    have htime : screenTime E.margin (E.curve (.inl (k, j)) u) = r := by
      show screenTime E.margin (E.map (legCurve (centres (bookWord w) ∘ (bookSchedule w).time)
          (bookFlips w)
        C.straighten C.depth E.margin (k, j) u)) = r
      rw [e, screenTime, show (E.map p).2.2 = (screen n E.margin (E.moves p)).2.2 from rfl]
      refine (Coordinates.screenTime_screen n E.one_sub_pos.ne' (E.moves p)).trans ?_
      have hml := E.moved_lane_time hr'
      dsimp only at hml
      rw [hp]
      exact hml
    rw [htime] at ht
    have hside := rate_le_of_mem_laneTimes hr'
    have hpe : p = toSpace (legEnd (bookSchedule w) k j) r := by
      rw [hp, centres_time_of_window (bookSchedule w) k (ht.trans (by norm_num)),
          centroid_eq_legEnd]
    have hmoved : E.moves p = (C.move k).apply 1 p := by
      rcases em (∃ q, p ∈ windowPart (bookSchedule w) C.straighten q) with ⟨q, hq⟩ | hno
      · obtain rfl : q = k := by
          by_contra hne
          exact lane_notMem_window (bookSchedule w) E.margin_pos.le hr' hne hq.2.2 hq.2.1
        exact (E.isMoved.eventually_move q p hq).self_of_nhds
      · rw [(E.isMoved.eventually_rest p hsupp fun q hq => hno ⟨q, hq⟩).self_of_nhds, hpe,
          (apply_one_lane (C.isWindowMove k) j (C.far k j _ (by simp [C.tol_pos.le])) hside).2]
        rfl
    refine ⟨p, ?_, Or.inr ⟨r, hpe, hside⟩⟩
    show E.map (legCurve (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten
        C.depth
      E.margin (k, j) u) = _
    rw [e, E.map_eq_columnScreen k hsupp ht, hmoved]
    rfl

variable {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [RightRigidCategory C']
  {A A' : Boundary C'} {D : Diagram A A'}

/-- **The branches of a band beside a window**: those of the two legs of its side and those of
the triangles and slots that the flip leaves alone; they cover the band and pass it. -/
theorem exists_bandBranches {P : WindowPlan} (hP : HasPlannedLines (s.forms k) (s.line k) P)
    (Q : D.ShowsPieces E.curve) (hann : ∀ r, D.graph.annular r = false)
    (hinner : (bif side then hi else lo) = timeHeight E.margin
      ((k.1 + 1 / 2) / (bookFlips w).length + outward side * (C.edge k * C.range)))
    (houter : (bif side then lo else hi) = timeHeight E.margin
      ((k.1 + 1 / 2) / (bookFlips w).length +
        outward side * (1 / (20 * (bookFlips w).length)))) :
    ∃ β : Bool ⊕ Bystander w k → D.Branch,
      D.IsCoveredBy lo hi β ∧ (∀ x, (β x).bottom < lo ∧ hi < (β x).top) ∧
      (∀ c, let p := Sum.inl (k, flipFace (bookFlips w)[k.1].order (side, c))
        (β (.inl c)).ribbon = Q.ribbon p ∧
          ∀ u ∈ Icc (0 : ℝ) 1, (E.curve p u).2.2 ∈ Icc lo hi →
            Q.time p u ∈ Icc (β (.inl c)).start (β (.inl c)).stop) ∧
      (∀ x : Bystander w k, ∃ a b, (β (.inr x)).Follows (stagePath (bookSchedule w) E.margin
        (C.correct E.margin E.seamTime E.seamRoom E.saturation) k.1 x.1) a b) ∧
      (∀ c, ∀ t ∈ Icc (β (.inl c)).start (β (.inl c)).stop,
        (β (.inl c)).height t ∈ Icc lo hi → ∃ q,
          D.strand (β (.inl c)).ribbon t = E.windowShown ((C.move k).apply 1 q) ∧
          ((∃ r ∈ Icc (12 / 17 : ℝ) 1, q = spider
              (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1))) (bookFlips w)[k.1]
              (C.straighten k) (bookFlips w).length k
              (leg (flipFace (bookFlips w)[k.1].order (side, c)) r)) ∨
            ∃ r, q = toSpace
                (legEnd (bookSchedule w) k (flipFace (bookFlips w)[k.1].order (side, c))) r ∧
              MoveBall.rate / 12 ≤ outward side *
                (((bookFlips w).length : ℝ) * r - (k.1 + 1 / 2)))) ∧
      ∀ x : Bystander w k, ∀ t ∈ Icc (β (.inr x)).start (β (.inr x)).stop,
        (β (.inr x)).height t ∈ Icc lo hi → ∃ r,
          D.strand (β (.inr x)).ribbon t = E.windowShown (toSpace (windowPlace w k x.1) r) := by
  classical
  set σ := (bookFlips w)[k.1].order with hσ
  obtain ⟨hlt, hband⟩ := E.band_time hinner houter
  obtain ⟨turn, hT⟩ := C.isWindowStaged k hP.up_spec hP.right_spec
  have hB := C.isWindowMove k
  have hW := E.isShownWindow k
  have hs := windowScale_pos (n := n) hW.eps_lt
  have hface : ∀ a c, isUpper (σ.symm (flipFace σ (a, c))) = a := fun a c => by
    cases a <;> cases c <;> simp [flipFace, lowerFace, upperFace, isUpper]
  have hscale : ∀ x : ℝ, (windowScale n E.margin).2 * x = x / (1 - 2 * E.margin) := fun x =>
    one_div_mul_eq_div _ _
  set c₀ := (windowCentre n E.margin (C.move k)).2 with hc₀
  have hedge : (C.edge k * (C.move k).range) = C.edge k * C.range := rfl
  -- the signed distance from the middle
  have hfar : ∀ z ∈ Icc lo hi,
      (windowScale n E.margin).2 * (C.edge k * C.range) ≤ outward (!side) * (z - c₀) ∧
        outward (!side) * (z - c₀) ≤ (windowScale n E.margin).2 *
          (1 / (20 * (bookFlips w).length)) := fun z hz => by
    obtain ⟨h₁, h₂, h₃, -⟩ := hband z hz
    rw [h₃, hscale, hscale]
    cases side <;>
      simp only [outward, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true,
        one_mul, neg_one_mul, neg_neg] at h₁ h₂ ⊢ <;>
      constructor <;>
        first
          | exact div_le_div_of_nonneg_right (by assumption) E.one_sub_pos.le
          | (rw [← neg_div]; exact div_le_div_of_nonneg_right (by assumption) E.one_sub_pos.le)
  -- the stretches of the legs
  choose u₁ hu₁ hnear hderiv hend using fun j => hW.exists_stretch hB hT j
  set γ := fun j => E.curve (.inl (k, j))
  have hγ : ∀ j, ContDiff ℝ ∞ (γ j) := hW.contDiff
  have hsense : ∀ j, sense (bookFlips w)[k.1] j = outward (!isUpper (σ.symm j)) := fun _ => rfl
  have hmem : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, (γ j u).2.2 ∈ Icc lo hi →
      isUpper (σ.symm j) = side ∧ u₁ j < u := fun j u hu hz => by
    have hz' := hfar _ hz
    have hbig : (windowScale n E.margin).2 * (C.edge k * C.range) ≤ |(γ j u).2.2 - c₀| :=
      hz'.1.trans ((le_abs_self _).trans_eq (by rw [abs_mul, DualModel.abs_outward, one_mul]))
    have hgt : u₁ j < u := lt_of_not_ge fun hle =>
      (hnear j u ⟨hu.1, hle⟩).not_ge (hedge ▸ hbig)
    refine ⟨?_, hgt⟩
    set f := fun x => sense (bookFlips w)[k.1] j * ((γ j x).2.2 - c₀)
    have hd : Differentiable ℝ fun x => (γ j x).2.2 :=
      (contDiff_snd.comp (contDiff_snd.comp (hγ j))).differentiable (by simp)
    have hmono : StrictMonoOn f (Icc (u₁ j) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((hd.continuous.sub continuous_const).const_mul _).continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      simp only [f, deriv_const_mul _ ((hd x).sub_const c₀), deriv_sub_const]
      exact hderiv j x hx
    have hfu := hmono (left_mem_Icc.2 (hu₁ j).2.le) ⟨hgt.le, hu.2⟩ hgt
    have hf₁ : -((windowScale n E.margin).2 * (C.edge k * C.range)) < f (u₁ j) := by
      refine neg_lt.1 ((neg_le_abs _).trans_lt ?_)
      rw [abs_mul, abs_sense, one_mul]
      exact hnear j _ ⟨le_trans (by norm_num) (hu₁ j).1, le_rfl⟩
    by_contra hne
    have hs' := hsense j
    rw [Bool.eq_not_of_ne hne] at hs'
    simp only [f, hs', Bool.not_not] at hfu hf₁
    have e : outward (!side) = -outward side := by cases side <;> simp [outward]
    rw [e] at hz'
    linarith [hz'.1]
  -- the branches of the legs
  let leg' : Bool → Fin 4 := fun c => flipFace σ (side, c)
  have hlegUp : ∀ c, isUpper (σ.symm (leg' c)) = side := fun c => hface side c
  have hup : ∀ c, ∀ t ∈ Ioo (u₁ (leg' c)) 1,
      0 < outward (!side) * deriv (fun x => (γ (leg' c) x).2.2) t := fun c t ht => by
    have h := hderiv (leg' c) t ht
    rwa [hsense, hlegUp c] at h
  let βl : Bool → D.Branch := fun c => (Q.follows (hγ (leg' c))).branch (hu₁ (leg' c)).2
    (Icc_subset_Icc (le_trans (by norm_num) (hu₁ (leg' c)).1) le_rfl) (!side) (hup c)
  -- the branches of the others
  obtain ⟨β₀, a, b, hab, hfol, hcov⟩ := E.isShownBook.exists_windowBranches Q hann k
  let g : Bystander w k → {i // ∀ b, (bookFlips w)[k.1].pair b ≠ i} ⊕ Fin n := fun x =>
    match x with
    | ⟨.inl i, h⟩ => .inl ⟨i, fun b e => h b (congrArg Sum.inl e.symm)⟩
    | ⟨.inr i, _⟩ => .inr i
  have hg : ∀ x, Sum.map Subtype.val id (g x) = x.1 := fun ⟨x, _⟩ => by cases x <;> rfl
  have hg' : Surjective g := fun y => by
    rcases y with ⟨i, hi⟩ | i
    · exact ⟨⟨.inl i, fun b e => hi b (Sum.inl_injective e).symm⟩, rfl⟩
    · exact ⟨⟨.inr i, fun b => Sum.inr_ne_inl⟩, rfl⟩
  have hwin : ∀ z ∈ Icc lo hi, |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint z) -
      (k.1 + 1 / 2)| <
      1 / 10 := fun z hz => (hband z hz).2.2.2.trans_lt (by norm_num)
  refine ⟨Sum.elim βl (β₀ ∘ g), ?_, ?_, fun c => ⟨rfl, fun u hu hz =>
    show Q.time (.inl (k, leg' c)) u ∈ Icc (βl c).start (βl c).stop from
      (Q.follows (hγ (leg' c))).mem_branch_iff.2 ⟨u, ⟨(hmem _ u hu hz).2.le, hu.2⟩, rfl⟩⟩,
    fun x => ⟨a, b, ?_⟩, ?_, ?_⟩
  · -- they cover the band
    intro r t ht hz
    rcases hcov r t ht (hwin _ hz).le with ⟨x, hx⟩ | ⟨j, u, hu, rfl, rfl⟩
    · obtain ⟨x', rfl⟩ := hg' x
      exact ⟨.inr x', hx⟩
    rw [Q.strand_time _ hu] at hz
    obtain ⟨hj, hgt⟩ := hmem j u hu hz
    obtain ⟨⟨a', c⟩, rfl⟩ := (flipFace_bijective σ).surjective j
    obtain rfl : a' = side := (hface a' c).symm.trans hj
    refine ⟨.inl c, rfl, ?_⟩
    show Q.time _ u ∈ Icc (βl c).start (βl c).stop
    exact (Q.follows (hγ (leg' c))).mem_branch_iff.2 ⟨u, ⟨hgt.le, hu.2⟩, rfl⟩
  · -- they pass it
    rintro (c | x)
    · have h₁ := hnear (leg' c) _ ⟨le_trans (by norm_num) (hu₁ (leg' c)).1, le_rfl⟩
      have h₂ := hend (leg' c)
      rw [hsense, hlegUp c] at h₂
      have hl := hfar lo (left_mem_Icc.2 hlt.le)
      have hh := hfar hi (right_mem_Icc.2 hlt.le)
      obtain ⟨h₁', h₁''⟩ := abs_lt.1 h₁
      simp only [Sum.elim_inl, βl, Diagram.FollowsCurve.branch_bottom,
        Diagram.FollowsCurve.branch_top, Diagram.ShowsPieces.follows]
      cases side <;>
        simp only [outward, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true,
          one_mul, neg_one_mul] at h₂ hl hh ⊢ <;>
        rw [hedge] at h₁' h₁'' <;> constructor <;>
        linarith [hl.1, hl.2, hh.1, hh.2]
    · simp only [Sum.elim_inr, Function.comp_apply, (hfol _).bottom_eq, (hfol _).top_eq]
      exact ⟨(hab lo (hwin lo (left_mem_Icc.2 hlt.le))).1,
        (hab hi (hwin hi (right_mem_Icc.2 hlt.le))).2⟩
  · have h := hfol (g x)
    rwa [hg] at h
  · -- the legs
    intro c t ht hz
    have ht' : t ∈ Icc (βl c).start (βl c).stop := ht
    obtain ⟨u, hu, rfl⟩ := (Q.follows (hγ (leg' c))).mem_branch_iff.1 ht'
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans (le_trans (by norm_num) (hu₁ _).1) hu.1, hu.2⟩
    have e : D.strand (Q.ribbon (.inl (k, leg' c))) (Q.time (.inl (k, leg' c)) u) = γ (leg' c) u :=
      Q.strand_time _ hu'
    change (D.strand (Q.ribbon (.inl (k, leg' c))) (Q.time (.inl (k, leg' c)) u)).2.2 ∈ _ at hz
    show ∃ q, D.strand (Q.ribbon (.inl (k, leg' c))) (Q.time (.inl (k, leg' c)) u) = _ ∧ _
    rw [e] at hz ⊢
    obtain ⟨q, hq, hcase⟩ := E.exists_leg_shown (leg' c) ⟨(hu₁ _).1.trans hu.1, hu.2⟩
      ((hband _ hz).2.2.2)
    exact ⟨q, hq, hcase.imp_right fun ⟨r, h₁, h₂⟩ => ⟨r, h₁, by rwa [← hlegUp c]⟩⟩
  · -- the others
    intro x t ht hz
    change (β₀ (g x)).height t ∈ _ at hz
    have hk := (hband _ hz).2.2.2
    refine ⟨screenTime E.margin (axisPoint ((β₀ (g x)).height t)), ?_⟩
    show D.strand (β₀ (g x)).ribbon t = _
    rw [(hfol (g x)).strand_eq t ht, hg x, stagePath,
      stagePlace_of_window k x.1 (hk.trans (by norm_num))]
    exact E.correct_screen_eq hk _

/-- **A coupon is shown next to the middle of its flip**, inside the edge of the stages. -/
theorem plaque_time (m : Fin (bookFlips w).length) {y : ℝ × ℝ} (hy : y ∈ unitSquare) :
    let T := screenTime E.margin (axisPoint (shownPlaque
      (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten E.map m y).2.2)
    |T - (m.1 + 1 / 2) / (bookFlips w).length| < C.edge m * C.range ∧
      |((bookFlips w).length : ℝ) * T - (m.1 + 1 / 2)| < 1 / 20 := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 m.pos
  intro T
  have hcorner : ∀ q : ℝ × ℝ, q ∈ unitSquare →
      |(shownSquare (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten
          E.map m q).2.2 - timeHeight E.margin ((m.1 + 1 / 2) / (bookFlips w).length)| <
        C.edge m * C.range / (1 - 2 * E.margin) := by
    intro q hq
    set q' : ℝ × ℝ := (q.1, if (bookFlips w)[m.1].positive then q.2 else 1 - q.2)
    have hq' : q' ∈ unitSquare := by
      obtain ⟨h₁, h₂, h₃⟩ := hq
      refine ⟨h₁, ?_⟩
      show (if (bookFlips w)[m.1].positive then q.2 else 1 - q.2) ∈ Icc (0 : ℝ) 1
      split_ifs <;> constructor <;> linarith
    have hid : ∀ v, (∀ i, C.tol ≤ DualModel.bary v i) → C.straighten m v = v := C.fixed m
    have hpart := square_mem_windowPart (hr := bookSchedule w)
      (fun j v hv => C.fixed j v fun i => le_trans (C.tol_le.trans (by norm_num)) (hv i)) m hq'
    show |(E.map (spider ((centres (bookWord w) ∘ (bookSchedule w).time)
      ((m.1 + 1 / 2) / (bookFlips w).length)) (bookFlips w)[m.1] (C.straighten m)
      (bookFlips w).length m (square q'))).2.2 - _| < _
    rw [centres_time_middle (bookSchedule w) m, E.map_eq_columnScreen m hpart.1 hpart.2.2,
      (E.isMoved.eventually_move m _ hpart).self_of_nhds, ← centres_time_middle (bookSchedule w) m,
      spider_eq (bookSchedule w) m]
    show |timeHeight E.margin ((C.move m).apply 1 _).2.2 - _| < _
    rw [apply_one_height (C.isWindowMove m),
      squeezeTo_straighten_square _ hid (C.tol_le.trans (by norm_num)) (C.move m).factor hq',
      map_smul]
    obtain ⟨hx, hg, hb⟩ := C.isInner m _ (slot_mem_solid (bookFlips w)[m.1].order
      (w := square q') fun i => (DualModel.square_mem_openTetrahedron hq' i).le)
    erw [ScreenShear.staged_core (zero_lt_one.trans C.one_lt_ratio) C.range_pos hx hg]
    rw [sub_eq_add_neg (windowTime _ _ 0), timeHeight_add,
      show windowTime (bookFlips w).length m.1 0 = ((m.1 : ℝ) + 1 / 2) / (bookFlips w).length by
        simp [windowTime], sub_sub_cancel_left, neg_div, neg_neg, abs_div,
      abs_of_pos E.one_sub_pos]
    refine div_lt_div_of_pos_right ?_ E.one_sub_pos
    exact ((((norm_snd_le _).trans (norm_snd_le _)).trans_eq' (Real.norm_eq_abs _).symm).trans_lt
      hb).trans_le (C.inner_le_edge m)
  have h₀ := hcorner (0, 0) (by simp [unitSquare])
  have h₁ := hcorner (1, 1) (by simp [unitSquare])
  set ρ := C.edge m * C.range / (1 - 2 * E.margin) with hρ
  set cm := timeHeight E.margin ((m.1 + 1 / 2) / (bookFlips w).length) with hcm
  have hnear : |(shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
      C.straighten E.map m y).2.2 - cm| < ρ := by
    have hy₂ : y.2 ∈ Icc (0 : ℝ) 1 := hy.2
    have := convex_Ioo (𝕜 := ℝ) (-ρ) ρ (abs_lt.1 h₀) (abs_lt.1 h₁) (sub_nonneg.2 hy₂.2) hy₂.1
      (sub_add_cancel _ _)
    simp only [smul_eq_mul, mem_Ioo] at this
    simp only [shownPlaque]
    rw [abs_lt]
    constructor <;> linarith
  have hT : |T - (m.1 + 1 / 2) / (bookFlips w).length| < C.edge m * C.range := by
    change |screenTime E.margin (axisPoint _) - _| < _
    generalize (shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
      C.straighten E.map m y).2.2 = z at hnear ⊢
    have e : z - cm = -((screenTime E.margin (axisPoint z) -
        (m.1 + 1 / 2) / (bookFlips w).length) / (1 - 2 * E.margin)) := by
      rw [hcm, ← neg_div, eq_div_iff E.one_sub_pos.ne']
      simp only [timeHeight, screenTime, axisPoint]
      rw [sub_mul, div_mul_cancel₀ _ E.one_sub_pos.ne']
      ring
    rw [e, hρ, abs_neg, abs_div, abs_of_pos E.one_sub_pos] at hnear
    exact (div_lt_div_iff_of_pos_right E.one_sub_pos).1 hnear
  refine ⟨hT, ?_⟩
  have := mul_lt_mul_of_pos_left (hT.trans (C.edge_lt_twentieth m)) hF
  rw [← abs_of_pos hF, ← abs_mul, abs_of_pos hF, mul_sub, mul_div_cancel₀ _ hF.ne'] at this
  exact this.trans_eq (by field_simp)

/-- **No coupon is in a band beside a window.** -/
theorem plaque_notMem_band {K : Fin (bookFlips w).length → Fin D.graph.coupons}
    (hK : Surjective K)
    (hplaque : ∀ m, D.plaque (K m) = shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time)
      (bookFlips w) C.straighten E.map m)
    (hinner : (bif side then hi else lo) = timeHeight E.margin
      ((k.1 + 1 / 2) / (bookFlips w).length + outward side * (C.edge k * C.range)))
    (houter : (bif side then lo else hi) = timeHeight E.margin
      ((k.1 + 1 / 2) / (bookFlips w).length +
        outward side * (1 / (20 * (bookFlips w).length)))) :
    ∀ c, ∀ y ∈ unitSquare, (D.plaque c y).2.2 ∉ Icc lo hi := by
  intro c y hy hz
  obtain ⟨m, rfl⟩ := hK c
  rw [hplaque] at hz
  obtain ⟨hT, hTm⟩ := E.plaque_time m hy
  obtain ⟨hin, -, -, hk⟩ := (E.band_time hinner houter).2 _ hz
  by_cases hmk : m = k
  · subst hmk
    exact absurd (hin.trans ((le_abs_self _).trans_eq
      (by rw [abs_mul, DualModel.abs_outward, one_mul]))) hT.not_ge
  exact hmk (Fin.ext (window_unique (b := 1 / 20) (by norm_num) hk (b' := 1 / 20) hTm.le))

end BookScene

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
