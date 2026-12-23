/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookCover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookGerm
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookLevels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterStretch
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LevelSlabs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BlockFactors

/-!
# The stretches between the flips of a letter in the picture of a book

Away from the seam the screen of a book shows each stage as a page.  So at the outer levels of
the windows of a letter the picture has the rows at the ends of their legs, with the colours and
directions of the stage, and the band between two flips is the turn or plain; the band from a
letter to the next is plain.

## Main results

* `RibbonGraphB.Diagram.eq_of_flatMap'_eq`: blocks read off their concatenation.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.exists_outerRow`: the rows.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.hasBlockValue_gap`: between two flips.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.hasBlockValue_next`: to the next letter.
-/

open CategoryTheory MonoidalCategory Autonomous Set
open TangleB.RibbonCat (signedObj)
open DefectTQFT.BookPicture (Strand flipDepth)

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {L L₁ : Type*}

/-- Blocks with the same lengths and the same concatenation are the same. -/
theorem eq_of_flatMap'_eq {E E' : L₁ → List L} : ∀ {l : List L₁},
    (∀ y ∈ l, (E y).length = (E' y).length) → flatMap' E l = flatMap' E' l →
      ∀ y ∈ l, E y = E' y
  | [], _, _, _, hy => absurd hy List.not_mem_nil
  | x :: l, hlen, h, y, hy => by
    obtain ⟨h₁, h₂⟩ := List.append_inj (show E x ++ flatMap' E l = E' x ++ flatMap' E' l from h)
      (hlen x List.mem_cons_self)
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h₁
    · exact eq_of_flatMap'_eq (fun z hz => hlen z (List.mem_cons_of_mem _ hz)) h₂ y hy

end RibbonGraphB.Diagram

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open RibbonGraphB RibbonGraphB.Diagram
open Coordinates (screen screenTime)
open Stages (bookFlips bookWord bookSchedule PageStrand rowTable staticFlips letterStrand
  flipStage windowStep outerRow turnWord pageRow pageScreen turnTime)

variable {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [RightRigidCategory C'] {n : ℕ}

/-- The colour and direction of a strand of the stage after `K` flips of a book. -/
abbrev stageLabel (w : List (Fin (n - 1) × Bool)) (col : ℕ → Fin (4 * (n + 1)) → C')
    (slotCol : Fin n → C') (up : Fin n → Bool) (K : ℕ) : PageStrand n → C' × Bool :=
  Sum.elim (fun i => (col K i, !(Stages.after (rowTable n) ((bookFlips w).take K) i).2))
    (fun y => (slotCol y, up y))

/-- The word of the band between two flips of a letter. -/
abbrev gapWord (b : Bool) (k : Fin 8) : List (ℕ × Bool) :=
  if b then if k.val = 4 then turnWord.reverse.map (fun s => (s.1, !s.2)) else []
  else if k.val = 3 then turnWord else []

theorem gapWord_data : ∀ (b : Bool) (k : Fin 8),
    braidList (gapWord b k) (outerRow b k.succ false) = outerRow b k.castSucc true ∧
      IsLayered flipDepth (gapWord b k) (outerRow b k.succ false) = true ∧
      flipStage k.succ false = k.succ.castSucc ∧ flipStage k.castSucc true = k.succ.castSucc := by
  decide +kernel

namespace BookScene

variable {w u v : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool} {s : BookShears w}
  {slack : ℝ} {M : BookChoices s slack} (E : BookScene M) {A B : Boundary C'} {D : Diagram A B}
  (Q : D.ShowsPieces E.curve) (hann : ∀ r, D.graph.annular r = false)
  (col : ℕ → Fin (4 * (n + 1)) → C') (obj : Fin (bookFlips w).length → Fin 4 → C')
  (hloCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, k ≤ m.1 →
    (∀ p (hp : p < (bookFlips w).length) b', k ≤ p → p < m.1 →
      (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
    obj m (lowerFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
  (hhiCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, m.1 < k → k ≤ (bookFlips w).length →
    (∀ p (hp : p < (bookFlips w).length) b', m.1 < p → p < k →
      (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
    obj m (upperFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
  (slotCol : Fin n → C') (up : Fin n → Bool)
  (hlabel : ∀ p, D.graph.dir (Q.ribbon p) =
      (Sum.elim (fun a => leaves (bookFlips w)[a.1.1] a.2) up p == Q.forward p) ∧
    D.colouring.ribbon (Q.ribbon p) = Sum.elim (fun a => obj a.1 a.2) slotCol p)
  (hW : bookWord w = u ++ a :: v) {Ew : Strand → List (C' × Bool)}
  (hE : ∀ (m : Fin 10), ∀ y ∈ Stages.pictureRow (windowStep a.2 m),
    (Stages.expandStrand a m y).map (fun x => stageLabel w col slotCol up
      ((staticFlips n).length + (9 * u.length + m.1)) ((letterStrand u).symm x)) = Ew y)

include hann hloCol hhiCol hlabel

/-- **The branches of a stage away from the seam**, along the page and with its labels. -/
theorem exists_pageBranches {K : ℕ} (hK : K ≤ (bookFlips w).length) {lo hi : ℝ} (hlo : 0 < lo)
    (hle : lo ≤ hi) (hhi : hi < 1)
    (hband : ∀ z ∈ Icc lo hi,
      |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint z) - K| ≤ 9 / 20)
    (hseam : ∀ z ∈ Icc lo hi,
      screenTime E.margin (axisPoint z) ∈ Icc (2 * E.seamTime) (1 - 2 * E.seamTime))
    (σ : PageStrand n ≃ PageStrand n) :
    ∃ β : PageStrand n → D.Branch, D.IsCoveredBy lo hi β ∧
      (∀ x, (β x).bottom < lo ∧ hi < (β x).top) ∧
      (∀ x, ∀ t ∈ Icc (β x).start (β x).stop, (β x).height t ∈ Icc lo hi →
        D.strand (β x).ribbon t = (pageScreen n E.depthShift).point
          (stagePlace (bookSchedule w) K (σ.symm x)
            (screenTime E.margin (axisPoint ((β x).height t)))) ((β x).height t)) ∧
      ∀ x, (D.colouring.ribbon (β x).ribbon, (β x).sign) =
        stageLabel w col slotCol up K (σ.symm x) := by
  have h := E.isShownBook
  obtain ⟨β, c, d, hc, hd, hc', hd', hfol, hcov⟩ :=
    h.exists_stageBranches Q hann hK hlo.le hle hhi.le hband
  refine ⟨fun x => β (σ.symm x), fun r t ht hz => ?_, fun x => ?_, fun x t ht hz => ?_,
    fun x => ?_⟩
  · obtain ⟨i, hi⟩ := hcov r t ht hz
    exact ⟨σ i, by simpa using hi⟩
  · exact ⟨(hfol _).bottom_eq.trans_lt (hc' hlo), (hd' hhi).trans_eq (hfol _).top_eq.symm⟩
  · rw [(hfol _).strand_eq t ht]
    set z := (β (σ.symm x)).height t
    set p := screen n E.margin (toSpace (stagePlace (bookSchedule w) K (σ.symm x)
      (screenTime E.margin (axisPoint z))) (screenTime E.margin (axisPoint z))) with hp
    have hz' : p.2.2 = z := by
      have := h.stagePath_height K (σ.symm x) z
      rwa [stagePath, h.height] at this
    show Coordinates.flatScreen n E.margin _ _ _ _ _ _ _ _ _ _ p = _
    rw [Coordinates.flatScreen_of_still n E.margin _ _ _ _ _ _ _ _ _ _ E.seamRoom_pos
      E.seamTime_pos E.seamTime_le_quarter (x := p) (Or.inl (by
        rw [hp, Coordinates.screenTime_screen n E.one_sub_pos.ne']
        exact hseam z hz))]
    exact (Stages.pageScreen_point n E.depthShift E.margin _ _).trans
      (congrArg ((pageScreen n E.depthShift).point _) hz')
  · have hmem : lo ∈ Icc lo hi := left_mem_Icc.2 hle
    have h01 : lo ∈ Icc (0 : ℝ) 1 := ⟨hlo.le, hle.trans hhi.le⟩
    exact h.label_of_follows Q hK col obj hloCol hhiCol slotCol up hlabel (hfol _)
      ⟨hc, hle.trans hd⟩ h01
      fun i _ => h.isClear_of_stretch hK (h.screenTime_mem h01) (hband lo hmem) i

omit hann hloCol hhiCol hlabel in
include E in
/-- A time in a stretch of a letter is away from the seam. -/
theorem seam_le {K : ℕ} (h₁ : 1 ≤ K) (h₂ : K < (bookFlips w).length) {t : ℝ}
    (ht : |((bookFlips w).length : ℝ) * t - K| ≤ 9 / 20) :
    t ∈ Icc (2 * E.seamTime) (1 - 2 * E.seamTime) := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (bookFlips_pos w)
  have hs := (le_div_iff₀ (by positivity)).1 E.seamTime_le
  have h₁' : (1 : ℝ) ≤ K := by exact_mod_cast h₁
  have h₂' : (K : ℝ) + 1 ≤ (bookFlips w).length := by exact_mod_cast h₂
  obtain ⟨a₁, a₂⟩ := abs_le.1 ht
  refine ⟨le_of_mul_le_mul_left ?_ hF, le_of_mul_le_mul_left ?_ hF⟩ <;> linarith

omit hann hloCol hhiCol hlabel in
include hE in
/-- The blocks of a page with the labels of a stage. -/
theorem entryFactors_eq {m : Fin 10} {β : PageStrand n → D.Branch}
    (hβ : ∀ x, (D.colouring.ribbon (β x).ribbon, (β x).sign) = stageLabel w col slotCol up
      ((staticFlips n).length + (9 * u.length + m.1)) ((letterStrand u).symm x))
    {W : List Strand} (hW : W.Perm (Stages.pictureRow (windowStep a.2 m))) :
    ∀ y ∈ W, entryFactors β a m y = Ew y := fun y hy => by
  rw [← hE m y (hW.mem_iff.1 hy)]
  exact List.map_congr_left fun x _ => hβ x

include hW hE

/-- **The row at the ends of the legs on a side of a flip of a letter**, at the level a twentieth
of a flip from its middle. -/
theorem exists_outerRow (k : Fin 9) (side : Bool) {z : ℝ} (hz : z = timeHeight E.margin
      ((((staticFlips n).length + (9 * u.length + k.1) : ℕ) + 1 / 2) / (bookFlips w).length +
        outward side * (1 / (20 * (bookFlips w).length)))) :
    ∃ P : D.Row, P.height = z ∧ P.word = flatMap' Ew (outerRow a.2 k side) := by
  set K₀ := (staticFlips n).length + (9 * u.length + k.1)
  set F := (bookFlips w).length
  set m := flipStage k side
  set K := (staticFlips n).length + (9 * u.length + m.1)
  set t := ((K₀ : ℝ) + 1 / 2) / F + outward side * (1 / (20 * F))
  have hF : (0 : ℝ) < F := Nat.cast_pos.2 (bookFlips_pos w)
  have hK : K = K₀ + (bif side then 1 else 0) := by
    cases side <;> simp [K, K₀, m]
    omega
  have e : (F : ℝ) * t = K₀ + 1 / 2 + outward side * (1 / 20) := by
    simp only [t]
    field_simp
  have hFt : |(F : ℝ) * t - K| ≤ 9 / 20 := by
    rw [e, hK]
    cases side <;> simp [outward, abs_le] <;> (constructor <;> linarith)
  have hwin : |(F : ℝ) * t - ((K₀ : ℕ) + 1 / 2)| ≤ 1 / 10 := by
    rw [e]
    cases side <;> norm_num [outward, abs_le]
  have hε := lt_half_of_le (bookFlips_pos w) E.margin_le
  have hlast : (K₀ : ℝ) + 1 ≤ (bookFlips w).length := by
    have := Stages.letterFlip_le hW k.succ
    simp only [Fin.val_succ] at this
    exact_mod_cast (by omega : K₀ + 1 ≤ (bookFlips w).length)
  have hseam : t ∈ Icc (2 * E.seamTime) (1 - 2 * E.seamTime) := by
    have hs := (le_div_iff₀ (by positivity)).1 E.seamTime_le
    have hout : |outward side * (1 / 20 : ℝ)| ≤ 1 / 20 := by
      cases side <;> norm_num [outward]
    obtain ⟨a₁, a₂⟩ := abs_le.1 hout
    have h₀ : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
    refine ⟨le_of_mul_le_mul_left ?_ hF, le_of_mul_le_mul_left ?_ hF⟩ <;> linarith
  have hz01 : z ∈ Ioo (0 : ℝ) 1 := by
    rw [hz]
    exact timeHeight_mem hε ⟨by linarith [hseam.1, E.margin_lt, E.seamTime_pos],
      by linarith [hseam.2, E.margin_lt, E.seamTime_pos]⟩
  have hT : screenTime E.margin (axisPoint z) = t :=
    screenTime_of_height E.one_sub_pos.ne' (p := axisPoint z) hz
  have hmem : ∀ z' ∈ Icc z z, z' = z := fun z' h => le_antisymm h.2 h.1
  obtain ⟨β, hcov, hspan, hS, hlab⟩ := E.exists_pageBranches Q hann col _ hloCol hhiCol slotCol
    up hlabel (K := K) (Stages.letterFlip_le hW m) hz01.1 le_rfl hz01.2
    (fun z' h => by rw [hmem z' h, hT]; exact hFt)
    (fun z' h => by rw [hmem z' h, hT]; exact hseam) (letterStrand u)
  have hτ := Stages.time_window hW k hwin
  have htime : (bookSchedule w).time t ∈ Icc (u.length : ℝ) (u.length + 1) := by
    rw [sub_eq_iff_eq_add'.1 hτ]
    exact ⟨le_add_of_nonneg_right (Stages.turnTime_nonneg _ _),
      add_le_add_right (Stages.turnTime_le_one _ _) _⟩
  obtain ⟨hP, hw⟩ := isRowOf_of_pairwise a m (fun _ => turnTime a.2 (k.1 + 1)) hcov
    (S := pageScreen n E.depthShift)
    (fun x t' ht' hz' => by
      have := hS x t' ht' hz'
      rw [hmem _ hz', hT, Stages.stagePlace_letter hW m htime, Equiv.apply_symm_apply, hτ] at this
      rw [hmem _ hz']
      exact this)
    hspan (left_mem_Icc.2 le_rfl) (Stages.perm_outerRow a.2 k side)
    (Stages.pairwise_pageRow_outer a k side)
  refine ⟨hP.row, rfl, hw.trans ?_⟩
  exact congrArg List.flatten (List.map_congr_left
    (entryFactors_eq col slotCol up hE hlab (Stages.perm_outerRow a.2 k side)))

variable [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] {θ : 𝟭 C' ≅ 𝟭 C'}
  {hθ : TensorCat.IsRibbon θ}

/-- **The band between two flips of a letter**, with a window of its double points. -/
theorem hasBlockValue_gap (k : Fin 8) (h₁ : 1 ≤ (staticFlips n).length + (9 * u.length + k.1 + 1))
    (h₂ : (staticFlips n).length + (9 * u.length + k.1 + 1) < (bookFlips w).length) {lo hi : ℝ}
    (hlo : lo = timeHeight E.margin
      ((((staticFlips n).length + (9 * u.length + k.succ.1) : ℕ) + 1 / 2) / (bookFlips w).length +
        outward false * (1 / (20 * (bookFlips w).length))))
    (hhi : hi = timeHeight E.margin
      ((((staticFlips n).length + (9 * u.length + k.castSucc.1) : ℕ) + 1 / 2) /
          (bookFlips w).length + outward true * (1 / (20 * (bookFlips w).length))))
    (hplaque : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc lo hi) :
    lo < hi ∧
    (∀ (W : Finset (ℝ × ℝ)) (L : Set ℝ) (P R : D.Row), P.height = lo → R.height = hi →
      HasBlockValue hθ D W L Ew P R (braidTo (blockObj Ew) (gapWord a.2 k)
        (gapWord_data a.2 k).1)) ∧
    ∃ x : ℝ × ℝ, lo < x.1 ∧ x.1 < x.2 ∧ x.2 < hi ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
        (D.strand r t).2.2 ∈ Icc lo hi → (D.strand r t).2.2 ∈ Ioo x.1 x.2 := by
  obtain ⟨-, hl, hs₀, hs₁⟩ := gapWord_data a.2 k
  set m := k.succ.castSucc
  set K := (staticFlips n).length + (9 * u.length + m.1) with hKdef
  set F := (bookFlips w).length
  have hK : K = (staticFlips n).length + (9 * u.length + k.1 + 1) := by
    simp [K, m]
    omega
  have hF : (0 : ℝ) < F := Nat.cast_pos.2 (bookFlips_pos w)
  have hε := lt_half_of_le (bookFlips_pos w) E.margin_le
  set tl := ((((staticFlips n).length + (9 * u.length + k.succ.1) : ℕ) : ℝ) + 1 / 2) / F +
    outward false * (1 / (20 * F))
  set th := ((((staticFlips n).length + (9 * u.length + k.castSucc.1) : ℕ) : ℝ) + 1 / 2) / F +
    outward true * (1 / (20 * F))
  have hl' : (F : ℝ) * tl - K = 9 / 20 := by
    simp [tl, K, m, outward]
    field_simp
    ring
  have hh' : (F : ℝ) * th - K = -(9 / 20) := by
    simp [th, K, m, outward]
    field_simp
    ring
  have hth : th < tl := lt_of_mul_lt_mul_left (by linarith) hF.le
  have hlt : lo < hi := by
    rw [hlo, hhi]
    exact timeHeight_lt hε hth
  have htime : ∀ z ∈ Icc lo hi, |(F : ℝ) * screenTime E.margin (axisPoint z) - K| ≤ 9 / 20 := by
    intro z hz
    have el : screenTime E.margin (axisPoint lo) = tl :=
      screenTime_of_height E.one_sub_pos.ne' (p := axisPoint lo) hlo
    have eh : screenTime E.margin (axisPoint hi) = th :=
      screenTime_of_height E.one_sub_pos.ne' (p := axisPoint hi) hhi
    simp only [screenTime, axisPoint] at el eh ⊢
    have := mul_le_mul_of_nonneg_left hz.1 E.one_sub_pos.le
    have := mul_le_mul_of_nonneg_left hz.2 E.one_sub_pos.le
    rw [abs_le]
    constructor <;> nlinarith
  have hseam := fun z hz => E.seam_le (K := K) (hK ▸ h₁) (hK ▸ h₂) (htime z hz)
  have h01 : 0 < lo ∧ hi < 1 := by
    have a₁ := E.seam_le (K := K) (hK ▸ h₁) (hK ▸ h₂) (t := tl) (by rw [hl']; norm_num)
    have a₂ := E.seam_le (K := K) (hK ▸ h₁) (hK ▸ h₂) (t := th) (by rw [hh']; norm_num)
    rw [hlo, hhi]
    exact ⟨(timeHeight_mem hε ⟨by linarith [a₁.1, E.margin_lt, E.seamTime_pos],
      by linarith [a₁.2, E.margin_lt, E.seamTime_pos]⟩).1,
      (timeHeight_mem hε ⟨by linarith [a₂.1, E.margin_lt, E.seamTime_pos],
      by linarith [a₂.2, E.margin_lt, E.seamTime_pos]⟩).2⟩
  obtain ⟨β, hcov, hspan, hS, hlab⟩ := E.exists_pageBranches Q hann col _ hloCol hhiCol slotCol
    up hlabel (K := K) (Stages.letterFlip_le hW m) h01.1 hlt.le h01.2 htime hseam (letterStrand u)
  set τ : ℝ → ℝ := fun z =>
    (bookSchedule w).time (screenTime E.margin (axisPoint z)) - u.length with hτdef
  have hτ : ∀ z ∈ Icc lo hi, τ z ∈ Icc (turnTime a.2 m) (turnTime a.2 (m + 1)) := fun z hz =>
    Stages.time_stretch hW (m := m) (by simp [m]) (by simp [m]; omega) (htime z hz)
  have hS' : ∀ x, ∀ t ∈ Icc (β x).start (β x).stop, (β x).height t ∈ Icc lo hi →
      D.strand (β x).ribbon t = (pageScreen n E.depthShift).point
        (Stages.pagePath a m (τ ((β x).height t)) x) ((β x).height t) := fun x t ht hz => by
    have hmem := hτ _ hz
    rw [hS x t ht hz, Stages.stagePlace_letter hW m, Equiv.apply_symm_apply]
    exact ⟨by linarith [hmem.1, Stages.turnTime_nonneg a.2 m],
      by linarith [hmem.2, Stages.turnTime_le_one a.2 (m.1 + 1)]⟩
  have hend : ∀ z, z = lo ∨ z = hi → ∀ (j : Fin 9) (side : Bool), flipStage j side = m →
      |(F : ℝ) * screenTime E.margin (axisPoint z) -
        (((staticFlips n).length + (9 * u.length + j.1) : ℕ) + 1 / 2)| ≤ 1 / 10 →
      ∃ hP : D.IsRowOf z (β ∘ (pageRow a m (outerRow a.2 j side)).get),
        hP.row.word = flatMap' (entryFactors β a m) (outerRow a.2 j side) := by
    intro z hz j side hm hwin
    have hz' : z ∈ Icc lo hi := by
      rcases hz with rfl | rfl
      exacts [left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le]
    refine isRowOf_of_pairwise a m τ hcov hS' hspan hz' (hm ▸ Stages.perm_outerRow a.2 j side) ?_
    rw [show τ z = turnTime a.2 (j.1 + 1) from Stages.time_window hW j hwin, ← hm]
    exact Stages.pairwise_pageRow_outer a j side
  obtain ⟨hP, -⟩ := hend lo (Or.inl rfl) k.succ false hs₀ (by
    rw [screenTime_of_height E.one_sub_pos.ne' (p := axisPoint lo) hlo]
    simp only [tl, outward]
    rw [abs_le]
    constructor <;> field_simp <;> norm_num)
  obtain ⟨hR, -⟩ := hend hi (Or.inr rfl) k.castSucc true hs₁ (by
    rw [screenTime_of_height E.one_sub_pos.ne' (p := axisPoint hi) hhi]
    simp only [th, outward]
    rw [abs_le]
    constructor <;> field_simp <;> norm_num)
  refine ⟨hlt, fun W L P R eP eR => ?_, exists_window_between_rows hlt hP.row hR.row rfl rfl
    (hcov.deriv_height_ne_zero_of_span hspan)⟩
  rw [show P = hP.row from Row.eq_of_height eP, show R = hR.row from Row.eq_of_height eR]
  refine HasBlockValue.congr_factors ?_ fun y hy => (entryFactors_eq col slotCol up hE hlab
    (hs₀ ▸ Stages.perm_outerRow a.2 k.succ false) y hy).symm
  refine hasBlockValue_band a m τ hcov hS' hspan hlt hplaque (gapWord_data a.2 k).1 hl hP hR
    fun z hz x y e him => ?_
  have hxy : x ≠ y := fun e' => lt_irrefl _ (e' ▸ him)
  exact (Stages.turn_of_pagePath_eq a m (hτ z hz) hxy e).2.2.2.1 him

/-- **From a letter to the next the band is plain**, with a window of its double points. -/
theorem hasBlockValue_next {a' : Fin (n - 1) × Bool} {v' : List (Fin (n - 1) × Bool)}
    (hv : v = a' :: v') {lo hi : ℝ}
    (hlo : lo = timeHeight E.margin
      ((((staticFlips n).length + (9 * u.length + 9) : ℕ) + 1 / 2) / (bookFlips w).length +
        outward false * (1 / (20 * (bookFlips w).length))))
    (hhi : hi = timeHeight E.margin
      ((((staticFlips n).length + (9 * u.length + 8) : ℕ) + 1 / 2) /
          (bookFlips w).length + outward true * (1 / (20 * (bookFlips w).length))))
    (hplaque : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc lo hi) :
    lo < hi ∧
    (∀ (W : Finset (ℝ × ℝ)) (L : Set ℝ) (P R : D.Row), P.height = lo → R.height = hi →
      HasBlockValue hθ D W L Ew P R (braidTo (blockObj Ew) [] (m := outerRow a.2 8 true) rfl)) ∧
    ∃ x : ℝ × ℝ, lo < x.1 ∧ x.1 < x.2 ∧ x.2 < hi ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
        (D.strand r t).2.2 ∈ Icc lo hi → (D.strand r t).2.2 ∈ Ioo x.1 x.2 := by
  set K := (staticFlips n).length + (9 * u.length + 9) with hKdef
  set F := (bookFlips w).length with hFdef
  have hFK : K + 1 ≤ F := by
    simp only [F, K, bookFlips, List.length_append, Stages.length_wordFlips, hW, hv,
      List.length_cons]
    omega
  have hF : (0 : ℝ) < F := Nat.cast_pos.2 (bookFlips_pos w)
  have hε := lt_half_of_le (bookFlips_pos w) E.margin_le
  set tl := (((K : ℕ) : ℝ) + 1 / 2) / F + outward false * (1 / (20 * F))
  set th := ((((staticFlips n).length + (9 * u.length + 8) : ℕ) : ℝ) + 1 / 2) / F +
    outward true * (1 / (20 * F))
  have hl' : (F : ℝ) * tl - K = 9 / 20 := by
    simp [tl, outward]
    field_simp
    ring
  have hh' : (F : ℝ) * th - K = -(9 / 20) := by
    simp [th, K, outward]
    field_simp
    ring
  have hth : th < tl := lt_of_mul_lt_mul_left (by linarith) hF.le
  have hlt : lo < hi := by
    rw [hlo, hhi]
    exact timeHeight_lt hε hth
  have htime : ∀ z ∈ Icc lo hi, |(F : ℝ) * screenTime E.margin (axisPoint z) - K| ≤ 9 / 20 := by
    intro z hz
    have el : screenTime E.margin (axisPoint lo) = tl :=
      screenTime_of_height E.one_sub_pos.ne' (p := axisPoint lo) hlo
    have eh : screenTime E.margin (axisPoint hi) = th :=
      screenTime_of_height E.one_sub_pos.ne' (p := axisPoint hi) hhi
    simp only [screenTime, axisPoint] at el eh ⊢
    have := mul_le_mul_of_nonneg_left hz.1 E.one_sub_pos.le
    have := mul_le_mul_of_nonneg_left hz.2 E.one_sub_pos.le
    rw [abs_le]
    constructor <;> nlinarith
  have h₁ : 1 ≤ K := by omega
  have hseam := fun z hz => E.seam_le (K := K) h₁ hFK (htime z hz)
  have h01 : 0 < lo ∧ hi < 1 := by
    have a₁ := E.seam_le (K := K) h₁ hFK (t := tl) (by rw [hl']; norm_num)
    have a₂ := E.seam_le (K := K) h₁ hFK (t := th) (by rw [hh']; norm_num)
    rw [hlo, hhi]
    exact ⟨(timeHeight_mem hε ⟨by linarith [a₁.1, E.margin_lt, E.seamTime_pos],
      by linarith [a₁.2, E.margin_lt, E.seamTime_pos]⟩).1,
      (timeHeight_mem hε ⟨by linarith [a₂.1, E.margin_lt, E.seamTime_pos],
      by linarith [a₂.2, E.margin_lt, E.seamTime_pos]⟩).2⟩
  obtain ⟨β, hcov, hspan, hS, hlab⟩ := E.exists_pageBranches Q hann col _ hloCol hhiCol slotCol
    up hlabel (K := K) (by omega) h01.1 hlt.le h01.2 htime hseam (letterStrand u)
  set path : PageStrand n → ℝ → ℂ := fun x z => stagePlace (bookSchedule w) K
    ((letterStrand u).symm x) (screenTime E.margin (axisPoint z))
  have hord := fun z (hz : z ∈ Icc lo hi) =>
    Stages.pairwise_between_letters hW (t := screenTime E.margin (axisPoint z)) (htime z hz)
  have heq : outerRow a.2 8 true = Stages.pictureRow (windowStep a.2 9) := by
    cases a.2 <;> decide +kernel
  have hall : ∀ x : PageStrand n, x ∈ pageRow a 9 (outerRow a.2 8 true) := fun x =>
    Stages.mem_pageRow a 9 (List.Perm.of_eq heq) x
  have hrow : ∀ z ∈ Icc lo hi, D.IsRowOf z (β ∘ (pageRow a 9 (outerRow a.2 8 true)).get) :=
    fun z hz => hcov.isRowOf_blocks (path := path) (Stages.expandStrand a 9) hS hspan hz hall
      (by
        rw [heq]
        exact (hord z hz).imp fun {x y} h => by
          simpa [path, BendTransfer.across, Coordinates.slant_re] using h)
  have hP := hrow lo (left_mem_Icc.2 hlt.le)
  have hR := hrow hi (right_mem_Icc.2 hlt.le)
  refine ⟨hlt, fun W L P R eP eR => ?_, exists_window_between_rows hlt hP.row hR.row rfl rfl
    (hcov.deriv_height_ne_zero_of_span hspan)⟩
  rw [show P = hP.row from Row.eq_of_height eP, show R = hR.row from Row.eq_of_height eR]
  refine HasBlockValue.congr_factors ?_ fun y hy =>
    (entryFactors_eq col slotCol up hE (m := 9) hlab (List.Perm.of_eq heq) y hy).symm
  refine hasBlockValue_braid_of_page (path := path) (d := fun _ => 0) (Stages.expandStrand a 9) hS
    hcov hspan hlt hplaque (w := []) (V := outerRow a.2 8 true) rfl rfl hP hR
    fun z hz x y e him => ?_
  by_cases hxy : x = y
  · exact absurd him (by rw [hxy]; exact lt_irrefl _)
  have hsymm : Std.Symm fun x x' : PageStrand n =>
      (Coordinates.slant (path x z)).re ≠ (Coordinates.slant (path x' z)).re :=
    ⟨fun _ _ h => h.symm⟩
  refine absurd ?_ ((((hord z hz).imp (S := fun x x' => (Coordinates.slant (path x z)).re ≠
    (Coordinates.slant (path x' z)).re) fun h => ne_of_lt h).forall (heq ▸ hall x) (heq ▸ hall y))
      hxy)
  simpa [BendTransfer.across, Coordinates.slant_re] using e

end BookScene

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
