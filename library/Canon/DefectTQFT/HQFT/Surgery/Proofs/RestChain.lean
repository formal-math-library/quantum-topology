/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookCuts
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestBook
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestBookBands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamSlabs

/-!
# The chain of the windows at rest of a book

For a small slack every window at rest has on each side the band of the transfer of its kind.
With the stretches between these windows and the seam above the first one they are the rows of a
chain at the levels of the germs.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_restSlack`: the bands, for one bound on the slack.
* `FieldTheoryResults.SurgeryHQFT.plaque_notMem_lane`: no coupon is in a stretch between two windows.
* `FieldTheoryResults.SurgeryHQFT.hasBraidValue_restGap`, `hasBraidValue_restTop`: nothing happens in a
  stretch.
-/

open CategoryTheory MonoidalCategory Autonomous Set Function RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell
open DefectTQFT.SurgeryHQFT.BendTransfer (blockPoints bendList)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookFlips bookWord bookSchedule staticFlips number PageStrand)
open Coordinates (screenTime)

universe v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {n : ℕ}

/-- The kind and the direction of every flip at rest. -/
theorem exists_kind {m : ℕ} (hm : m < (staticFlips n).length) :
    ∃ s back, (staticFlips n)[m]? = some (restFlip s back) := by
  obtain ⟨s, back, h, -⟩ := exists_restStage hm
  exact ⟨s, back, by rw [List.getElem?_eq_getElem hm, h]⟩

/-- **The bands beside a window at rest**, for a slack below one bound for the window. -/
theorem exists_pos_restSideBand (w : List (Fin (n - 1) × Bool))
    {k : Fin (bookFlips w).length} {s : RestKind n} {back : Bool}
    (hm : (staticFlips n)[k.1]? = some (restFlip s back)) (side : Bool) :
    ∃ δ > 0, ∀ {sh : BookShears w} {slack : ℝ} {M : BookChoices sh slack} (E : BookScene M),
      slack ≤ δ → ∀ {P : WindowPlan}, HasPlannedLines (sh.forms k) (sh.line k) P →
      ∀ {A B : Boundary C} {D : Diagram A B} (Q : D.ShowsPieces E.curve)
        {K : Fin (bookFlips w).length → Fin D.graph.coupons} {lo hi : ℝ},
      (∀ r, D.graph.annular r = false) → Surjective K →
      (∀ m, D.plaque (K m) = shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time)
        (bookFlips w) M.straighten E.map m) →
      (bif side then hi else lo) = timeHeight E.margin
        ((k.1 + 1 / 2) / (bookFlips w).length + outward side * (M.edge k * M.range)) →
      (bif side then lo else hi) = timeHeight E.margin
        ((k.1 + 1 / 2) / (bookFlips w).length +
          outward side * (1 / (20 * (bookFlips w).length))) →
      lo < hi ∧ ∃ β : Bool ⊕ RestSpectator s → Branch D,
        (∀ c, let p := Sum.inl (k, flipFace (bookFlips w)[k.1].order (side, c))
          (β (.inl c)).ribbon = Q.ribbon p ∧
            ∀ u ∈ Icc (0 : ℝ) 1, (E.curve p u).2.2 ∈ Icc lo hi →
              Q.time p u ∈ Icc (β (.inl c)).start (β (.inl c)).stop) ∧
        (∀ c : RestSpectator s, ∃ a b, (β (.inr c)).Follows (stagePath (bookSchedule w) E.margin
          (M.correct E.margin E.seamTime E.seamRoom E.saturation) k.1
            (restStrandIndex c.1)) a b) ∧
        (side = true → D.IsRowOf hi (β ∘ (flatMap' (blockPoints (spectatorRun s))
          (bendList (fun _ => levelBand s.home) (s.first (xor back true)))).get)) ∧
        ∃ P R : D.Row, P.height = lo ∧ R.height = hi ∧
          (∀ W L, HasRestBand hθ D W L s back side P R) ∧
          ∃ g : ℝ × ℝ, lo < g.1 ∧ g.1 < g.2 ∧ g.2 < hi ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
            ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
              (D.strand r t).2.2 ∈ Icc lo hi → (D.strand r t).2.2 ∈ Ioo g.1 g.2 := by
  by_cases hs : s.home = 0
  · cases s with
    | middle =>
      obtain ⟨δ, hδ, hband⟩ := exists_pos_middleBookBand (hθ := hθ) w hm side
      refine ⟨δ, hδ, fun {sh slack M} E hslack {P} hP {A B D} Q {K lo hi} hann hK hplaque hinner
        houter => ?_⟩
      obtain ⟨β, hleg, hside, hP', hQ', hv, hwin⟩ :=
        hband E hslack hP Q hann hK hplaque hinner houter
      refine ⟨(E.band_time hinner houter).1, β, hleg, hside, fun _ => ?_, hP'.row, hQ'.row, rfl,
        rfl, fun W L => (hv W L).hasRestBand_middle, hwin⟩
      have e : bendList (fun _ => levelBand (RestKind.middle).home)
          ((RestKind.middle).first (xor back true)) = middleBlocks := by
        cases back <;> decide +kernel
      rwa [e]
    | _ => simp [RestKind.home] at hs
  · obtain ⟨δ, hδ, hband⟩ := exists_pos_restBookBand (hθ := hθ) w hm hs side
    refine ⟨δ, hδ, fun {sh slack M} E hslack {P} hP {A B D} Q {K lo hi} hann hK hplaque hinner
      houter => ?_⟩
    obtain ⟨β, hleg, hside, hP', hQ', hv, hwin⟩ :=
      hband E hslack hP Q hann hK hplaque hinner houter
    refine ⟨(E.band_time hinner houter).1, β, hleg, hside, fun h => ?_, hP'.row, hQ'.row, rfl,
      rfl, fun W L => (hv W L).hasRestBand, hwin⟩
    subst h
    exact hQ'

/-- **The bands beside all windows at rest**, for one bound on the slack. -/
theorem exists_restSlack (w : List (Fin (n - 1) × Bool)) :
    ∃ δ > 0, ∀ {sh : BookShears w} {slack : ℝ} {M : BookChoices sh slack} (E : BookScene M),
      slack ≤ δ → ∀ {k : Fin (bookFlips w).length} {s : RestKind n} {back : Bool},
      (staticFlips n)[k.1]? = some (restFlip s back) → ∀ (side : Bool) {P : WindowPlan},
      HasPlannedLines (sh.forms k) (sh.line k) P →
      ∀ {A B : Boundary C} {D : Diagram A B} (Q : D.ShowsPieces E.curve)
        {K : Fin (bookFlips w).length → Fin D.graph.coupons} {lo hi : ℝ},
      (∀ r, D.graph.annular r = false) → Surjective K →
      (∀ m, D.plaque (K m) = shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time)
        (bookFlips w) M.straighten E.map m) →
      (bif side then hi else lo) = timeHeight E.margin
        ((k.1 + 1 / 2) / (bookFlips w).length + outward side * (M.edge k * M.range)) →
      (bif side then lo else hi) = timeHeight E.margin
        ((k.1 + 1 / 2) / (bookFlips w).length +
          outward side * (1 / (20 * (bookFlips w).length))) →
      lo < hi ∧ ∃ β : Bool ⊕ RestSpectator s → Branch D,
        (∀ c, let p := Sum.inl (k, flipFace (bookFlips w)[k.1].order (side, c))
          (β (.inl c)).ribbon = Q.ribbon p ∧
            ∀ u ∈ Icc (0 : ℝ) 1, (E.curve p u).2.2 ∈ Icc lo hi →
              Q.time p u ∈ Icc (β (.inl c)).start (β (.inl c)).stop) ∧
        (∀ c : RestSpectator s, ∃ a b, (β (.inr c)).Follows (stagePath (bookSchedule w) E.margin
          (M.correct E.margin E.seamTime E.seamRoom E.saturation) k.1
            (restStrandIndex c.1)) a b) ∧
        (side = true → D.IsRowOf hi (β ∘ (flatMap' (blockPoints (spectatorRun s))
          (bendList (fun _ => levelBand s.home) (s.first (xor back true)))).get)) ∧
        ∃ P R : D.Row, P.height = lo ∧ R.height = hi ∧
          (∀ W L, HasRestBand hθ D W L s back side P R) ∧
          ∃ g : ℝ × ℝ, lo < g.1 ∧ g.1 < g.2 ∧ g.2 < hi ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
            ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
              (D.strand r t).2.2 ∈ Icc lo hi → (D.strand r t).2.2 ∈ Ioo g.1 g.2 := by
  classical
  have : Nonempty (Fin (bookFlips w).length × Bool) := ⟨(⟨0, bookFlips_pos w⟩, false)⟩
  choose! s back hkind using fun (m : ℕ) (hm : m < (staticFlips n).length) =>
    exists_kind (n := n) hm
  have key : ∀ p : Fin (bookFlips w).length × Bool, ∃ δ > 0,
      ∀ hm : p.1.1 < (staticFlips n).length, δ ≤
        (exists_pos_restSideBand (hθ := hθ) w (hkind _ hm) p.2).choose := fun p => by
    by_cases hm : p.1.1 < (staticFlips n).length
    · exact ⟨_, (exists_pos_restSideBand (hθ := hθ) w (hkind _ hm) p.2).choose_spec.1,
        fun _ => le_rfl⟩
    · exact ⟨1, one_pos, fun h => absurd h hm⟩
  choose δ hδ hle using key
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun p _ => hδ p,
    fun {sh slack M} E hslack {k s' back'} hm side {P} hP {A B D} Q {K lo hi} hann hK hplaque
      hinner houter => ?_⟩
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 hm
  obtain ⟨rfl, rfl⟩ := DefectTQFT.BookPage.restFlip_injective
    (Option.some_injective _ (hm.symm.trans (hkind _ hk)))
  exact (exists_pos_restSideBand (hθ := hθ) w (hkind _ hk) side).choose_spec.2 E
    (hslack.trans ((Finset.inf'_le _ (Finset.mem_univ (k, side))).trans (hle (k, side) hk))) hP Q
    hann hK hplaque hinner houter

/-! ### The stretches -/

variable {w : List (Fin (n - 1) × Bool)} {sh : BookShears w} {slack : ℝ}
  {M : BookChoices sh slack} (E : BookScene M) {A B : Boundary C} {D : Diagram A B}
  (Q : D.ShowsPieces E.curve) (hann : ∀ r, D.graph.annular r = false)
  {K : Fin (bookFlips w).length → Fin D.graph.coupons} (hK : Surjective K)
  (hplaque : ∀ m, D.plaque (K m) = shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time)
    (bookFlips w) M.straighten E.map m)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
include hK hplaque in
/-- **No coupon is where the time is near the boundary of two flips.** -/
theorem plaque_notMem_lane {K' : ℕ} {lo hi : ℝ}
    (hband : ∀ z ∈ Icc lo hi,
      |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint z) - K'| ≤ 9 / 20) :
    ∀ c, ∀ y ∈ unitSquare, (D.plaque c y).2.2 ∉ Icc lo hi := by
  intro c y hy hz
  obtain ⟨m, rfl⟩ := hK c
  refine not_stretch_and_window (j := m.1) (hband _ hz) ?_
  rw [hplaque] at hz ⊢
  exact (E.plaque_time m hy).2

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The times of the stretch between the window levels `9 / 20` before and after a boundary. -/
theorem lane_time {K' : ℕ} {lo hi tl th : ℝ} (hlo : lo = timeHeight E.margin tl)
    (hhi : hi = timeHeight E.margin th) (hl : ((bookFlips w).length : ℝ) * tl ≤ K' + 9 / 20)
    (hh : (K' : ℝ) - 9 / 20 ≤ (bookFlips w).length * th) :
    ∀ z ∈ Icc lo hi,
      |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint z) - K'| ≤ 9 / 20 := by
  intro z hz
  have el : screenTime E.margin (axisPoint lo) = tl :=
    screenTime_of_height E.one_sub_pos.ne' (p := axisPoint lo) hlo
  have eh : screenTime E.margin (axisPoint hi) = th :=
    screenTime_of_height E.one_sub_pos.ne' (p := axisPoint hi) hhi
  have hF : (0 : ℝ) ≤ (bookFlips w).length := Nat.cast_nonneg _
  simp only [screenTime, axisPoint] at el eh ⊢
  have := mul_le_mul_of_nonneg_left hz.1 E.one_sub_pos.le
  have := mul_le_mul_of_nonneg_left hz.2 E.one_sub_pos.le
  rw [abs_le]
  constructor <;> nlinarith

include Q hann hK hplaque

/-- **Between two windows at rest nothing happens.** -/
theorem hasBraidValue_restGap {m : ℕ} (hm : m + 1 < (staticFlips n).length) {P R : D.Row}
    (hP : P.height = timeHeight E.margin
      ((((m + 1 : ℕ) : ℝ) + 1 / 2) / (bookFlips w).length +
        -(1 / (20 * (bookFlips w).length))))
    (hR : R.height = timeHeight E.margin
      (((m : ℝ) + 1 / 2) / (bookFlips w).length + 1 / (20 * (bookFlips w).length)))
    (h0 : 0 < P.height) (h1 : R.height < 1) :
    P.height < R.height ∧ ∀ W L, HasBraidValue hθ D W L [] P R := by
  have hkF : m < (bookFlips w).length := by
    simp only [bookFlips, List.length_append]
    omega
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (bookFlips_pos w)
  have hlt : P.height < R.height := by
    rw [hP, hR]
    refine timeHeight_lt E.margin_lt_half ?_
    rw [← sub_pos]
    field_simp
    push_cast
    linarith
  obtain ⟨s, back, hs⟩ := exists_kind (n := n) (m := m) (by omega)
  have hband := lane_time E (K' := m + 1) hP hR
    (by push_cast; field_simp; linarith) (by push_cast; field_simp; linarith)
  obtain ⟨P', R', eP, eR, -, hv, -⟩ := exists_restBookStretch (hθ := hθ) (k := ⟨m, hkF⟩) hs hm E Q
    hann hK hplaque h0 hlt h1 hband
  rw [Row.eq_of_height eP, Row.eq_of_height eR] at hv
  exact ⟨hlt, hv⟩

/-- **Above the first window nothing happens**, with a row at the top. -/
theorem hasBraidValue_restTop (col : ℕ → Fin (4 * (n + 1)) → C)
    (obj : Fin (bookFlips w).length → Fin 4 → C)
    (hloCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, k ≤ m.1 →
      (∀ p (hp : p < (bookFlips w).length) b', k ≤ p → p < m.1 →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (lowerFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
    (hhiCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, m.1 < k → k ≤ (bookFlips w).length →
      (∀ p (hp : p < (bookFlips w).length) b', m.1 < p → p < k →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (upperFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
    (slotCol : Fin n → C) (up : Fin n → Bool)
    (hlabel : ∀ p, D.graph.dir (Q.ribbon p) =
        (Sum.elim (fun a => leaves (bookFlips w)[a.1.1] a.2) up p == Q.forward p) ∧
      D.colouring.ribbon (Q.ribbon p) = Sum.elim (fun a => obj a.1 a.2) slotCol p) {P : D.Row}
    (hP : P.height = timeHeight E.margin
      (1 / 2 / (bookFlips w).length + -(1 / (20 * (bookFlips w).length)))) :
    P.height < 1 ∧ ∃ R : D.Row, R.height = 1 ∧ ∀ W L, HasBraidValue hθ D W L [] P R := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (bookFlips_pos w)
  obtain ⟨hlt, P', R, eP, eR, -, -, hv, -⟩ := E.exists_seamTop (hθ := hθ) Q hann col obj hloCol
    hhiCol slotCol up hlabel (lo := P.height) (by simpa [outward] using hP)
  rw [Row.eq_of_height eP] at hv
  refine ⟨hlt, R, eR, fun W L => hv (plaque_notMem_lane E hK hplaque (K' := 0) fun z hz => ?_) W L⟩
  have el : screenTime E.margin (axisPoint P.height) =
      1 / 2 / (bookFlips w).length + -(1 / (20 * (bookFlips w).length)) :=
    screenTime_of_height E.one_sub_pos.ne' (p := axisPoint P.height) hP
  have hF1 : (1 : ℝ) ≤ (bookFlips w).length := by exact_mod_cast bookFlips_pos w
  have hεF : E.margin * (4 * (bookFlips w).length) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 E.margin_le
  simp only [screenTime, axisPoint] at el ⊢
  have := mul_le_mul_of_nonneg_left hz.1 E.one_sub_pos.le
  have := mul_le_mul_of_nonneg_left hz.2 E.one_sub_pos.le
  have e : ((bookFlips w).length : ℝ) *
      (1 / 2 / (bookFlips w).length + -(1 / (20 * (bookFlips w).length))) = 9 / 20 := by
    field_simp
    ring
  rw [abs_le, Nat.cast_zero]
  constructor <;> nlinarith [E.margin_pos]

end FieldTheoryResults.SurgeryHQFT

end
