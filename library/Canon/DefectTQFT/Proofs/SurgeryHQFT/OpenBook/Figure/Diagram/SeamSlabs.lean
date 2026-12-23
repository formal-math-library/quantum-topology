/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterGaps
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BraidSlabs

/-!
# The slabs at the seam in the picture of a book

Before the first flip and after the last the strands stand in the order of the row at rest, and
next to the seam the flattening moves them in depth only.  So the slab above the first window and
the one below the last have rows at both ends with one word, nothing crosses in them, and their
value is the braid of the empty word.

## Main results

* `RibbonGraphB.Diagram.exists_orderedBand`: a band of branches that keep one order across.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.stagePlace_start`, `stagePlace_end`: the places at the
  seam.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.exists_seamTop`: the slab at the top.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.exists_seamBottom`: the slab at the bottom.
-/

open CategoryTheory MonoidalCategory Autonomous Set
open TangleB.RibbonCat (signedObj)
open DefectTQFT.BookPicture (Strand)

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {X : Type*}
  {β : X → Branch D} {lo hi : ℝ}

/-- **Branches that keep one order across** have rows at both ends with one word and no crossing
between them, and nothing is seen twice near the ends. -/
theorem exists_orderedBand (hcov : D.IsCoveredBy lo hi β)
    (hcross : ∀ x, ∀ z ∈ Icc lo hi, (β x).Crosses z) (hlt : lo < hi) {l : List X}
    (hall : ∀ x, x ∈ l)
    (hord : ∀ z ∈ Icc lo hi, l.Pairwise fun x y =>
      ∀ s ∈ Icc (β x).start (β x).stop, ∀ t ∈ Icc (β y).start (β y).stop,
        (β x).height s = z → (β y).height t = z →
          (D.strand (β x).ribbon s).2.1 < (D.strand (β y).ribbon t).2.1) :
    ∃ P Q : D.Row, P.height = lo ∧ Q.height = hi ∧
      P.word = l.map (fun x => (D.colouring.ribbon (β x).ribbon, (β x).sign)) ∧
      Q.word = l.map (fun x => (D.colouring.ribbon (β x).ribbon, (β x).sign)) ∧
      ((∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc lo hi) →
        ∀ (W : Finset (ℝ × ℝ)) (L : Set ℝ), HasBraidValue hθ D W L [] P Q) ∧
      ∃ w : ℝ × ℝ, lo < w.1 ∧ w.1 < w.2 ∧ w.2 < hi ∧ ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t ∈ Icc (0 : ℝ) 1, (D.strand r s).2 = (D.strand r' t).2 → (r, s) ≠ (r', t) →
          (D.strand r s).2.2 ∈ Icc lo hi → (D.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  have hrow : ∀ z ∈ Icc lo hi, D.IsRowOf z (β ∘ l.get) := fun z hz =>
    hcov.isRowOf hz l.get (fun i => hcross _ z hz)
      (fun x hx => absurd (List.mem_iff_get.1 (hall x)) hx)
      fun i j hij => List.pairwise_iff_getElem.1 (hord z hz) i j i.2 j.2 hij
  have hP := hrow lo (left_mem_Icc.2 hlt.le)
  have hQ := hrow hi (right_mem_Icc.2 hlt.le)
  have hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc lo hi →
      (deriv (D.strand r) s).2.2 ≠ 0 := fun r s hs hz =>
    (hrow _ hz).deriv_height_ne_zero r s hs rfl
  have hword : ∀ {z} (h : D.IsRowOf z (β ∘ l.get)),
      h.row.word = l.map fun x => (D.colouring.ribbon (β x).ribbon, (β x).sign) := fun h => by
    rw [h.row_word]
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  refine ⟨hP.row, hQ.row, rfl, rfl, hword hP, hword hQ, fun hc W L => ?_,
    exists_window_between_rows hlt hP.row hQ.row rfl rfl hmono⟩
  have hy : braidList [] hP.row.word = hQ.row.word := (hword hP).trans (hword hQ).symm
  refine ⟨hy, hasSlabValue_braid_of_branches hP hQ hlt hc hmono (d := fun _ => 0) rfl hy
    (fun i j hij => ?_) fun i i' s hs s' hs' hz e hx => ?_⟩
  · simp only [braidList, List.getElem?_eq_getElem (show j.1 < (List.finRange l.length).length by
      simp), List.getElem_finRange, Option.some.injEq] at hij
    subst hij
    rfl
  -- two of them are nowhere seen at one point
  exfalso
  have e' : (β (l.get i')).height s' = (β (l.get i)).height s := congrArg Prod.snd e.symm
  rcases lt_trichotomy i i' with h | rfl | h
  · exact ((hrow _ hz).ordered i i' h s hs s' hs' rfl e').ne (congrArg Prod.fst e)
  · obtain rfl : s = s' := (β (l.get i)).injOn hs hs' e'.symm
    exact lt_irrefl _ hx
  · exact ((hrow _ hz).ordered i' i h s' hs' s hs e' rfl).ne (congrArg Prod.fst e).symm

end RibbonGraphB.Diagram

namespace DefectTQFT.SurgeryHQFT.OpenBook

open Model (centres)

namespace Stages

open Cell (stagePlace)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **Before the first flip the strands are at rest.** -/
theorem stagePlace_start {t : ℝ} (ht : |((bookFlips w).length : ℝ) * t| ≤ 9 / 20)
    (x : PageStrand n) : stagePlace (bookSchedule w) 0 x t = restPath n x := by
  obtain ⟨-, ht⟩ := abs_le.1 ht
  have hm := staircase_mem (s := (bookSchedule w).depth) (Nat.zero_le (bookFlips w).length)
    ((bookSchedule w).depth_le (Nat.zero_le _))
    (show InSpan (bookFlips w).length 0 t from
      ⟨Or.inl rfl, Or.inr (by push_cast; linarith)⟩)
  have hpos : 1 ≤ (staticFlips n).length := by
    rcases n with _ | _ | n <;> simp [staticFlips, staticWalks]
  have h₁ : (bookSchedule w).depth (0 + 1) = 0 := by
    show wordDepth (bookWord w) (0 + 1 - (staticFlips n).length) = 0
    rw [Nat.sub_eq_zero_of_le hpos, wordDepth_zero]
  rw [(bookSchedule w).depth_zero, h₁] at hm
  have hτ : (bookSchedule w).time t = 0 := le_antisymm hm.2 hm.1
  have hc : (centres (bookWord w) ∘ (bookSchedule w).time) t = slots n := by
    rw [Function.comp_apply, hτ]
    exact funext fun k => Braid.strand_zero _ k
  rcases x with i | m
  · show Cell.centroid _ _ = _
    rw [hc, List.take_zero, after_nil]
    rfl
  · exact congrFun hc m

/-- **After the last flip the strands are at rest, renumbered** by the word, next to the seam. -/
theorem stagePlace_end {t : ℝ}
    (ht : (centres (bookWord w) ∘ (bookSchedule w).time) t =
      slots n ∘ Braid.strandPerm (bookWord w)) (x : PageStrand n) :
    stagePlace (bookSchedule w) (bookFlips w).length x t =
      restPath n (letterStrand (bookWord w) x) := by
  rcases x with i | m
  · show Cell.centroid _ _ = Cell.centroid (slots n) (rowTable n (wordIndex (bookWord w) i))
    rw [ht, List.take_length, bookFlips_closing w i]
    simp [Cell.centroid, renameTri, Model.position_rename]
  · exact congrFun ht m

end Stages

namespace Cell

open RibbonGraphB RibbonGraphB.Diagram
open Coordinates (screen screenTime slant)
open Stages (bookFlips bookWord bookSchedule PageStrand staticFlips letterStrand windowStep
  outerRow pageRow pictureRow restPath seamRow)

variable {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [RightRigidCategory C'] {n : ℕ}

namespace BookScene

variable {w u : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool} {s : BookShears w}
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

variable [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] {θ : 𝟭 C' ≅ 𝟭 C'}
  {hθ : TensorCat.IsRibbon θ}

include hann hloCol hhiCol hlabel

/-- **A stage that stands at rest next to the seam** is a band without crossings. -/
theorem exists_seamBand {K : ℕ} (hK : K ≤ (bookFlips w).length) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hlt : lo < hi) (hhi : hi ≤ 1)
    (hband : ∀ z ∈ Icc lo hi,
      |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint z) - K| ≤ 9 / 20)
    (hsee : ∀ (x : PageStrand n), ∀ z ∈ Icc lo hi,
      screenTime E.margin (axisPoint z) ∈ Icc (2 * E.seamTime) (1 - 2 * E.seamTime) ∨
        ∃ y, stagePlace (bookSchedule w) K x (screenTime E.margin (axisPoint z)) = restPath n y)
    {l : List (PageStrand n)} (hall : ∀ x, x ∈ l)
    (hord : ∀ z ∈ Icc lo hi, l.Pairwise fun x y =>
      (slant (stagePlace (bookSchedule w) K x (screenTime E.margin (axisPoint z)))).re <
        (slant (stagePlace (bookSchedule w) K y (screenTime E.margin (axisPoint z)))).re) :
    ∃ P R : D.Row, P.height = lo ∧ R.height = hi ∧
      P.word = l.map (stageLabel w col slotCol up K) ∧
      R.word = l.map (stageLabel w col slotCol up K) ∧
      ((∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc lo hi) →
        ∀ (W : Finset (ℝ × ℝ)) (L : Set ℝ), HasBraidValue hθ D W L [] P R) ∧
      ∃ x : ℝ × ℝ, lo < x.1 ∧ x.1 < x.2 ∧ x.2 < hi ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
          (D.strand r t).2.2 ∈ Icc lo hi → (D.strand r t).2.2 ∈ Ioo x.1 x.2 := by
  have h := E.isShownBook
  obtain ⟨β, c, d, hc, hd, -, -, hfol, hcov⟩ :=
    h.exists_stageBranches Q hann hK hlo hlt.le hhi hband
  have hlab : ∀ x, (D.colouring.ribbon (β x).ribbon, (β x).sign) =
      stageLabel w col slotCol up K x := fun x =>
    have h01 : lo ∈ Icc (0 : ℝ) 1 := ⟨hlo, hlt.le.trans hhi⟩
    h.label_of_follows Q hK col obj hloCol hhiCol slotCol up hlabel (hfol x)
      ⟨hc, hlt.le.trans hd⟩ h01
      fun i _ => h.isClear_of_stretch hK (h.screenTime_mem h01)
        (hband lo (left_mem_Icc.2 hlt.le)) i
  obtain ⟨P, R, eP, eR, hPw, hRw, hv, hwin⟩ := exists_orderedBand (hθ := hθ) hcov
    (fun x z hz => (hfol x).crosses z ⟨hc.trans hz.1, hz.2.trans hd⟩) hlt hall
    fun z hz => (hord z hz).imp fun {x y} hxy s hs t ht ex ey => by
      rw [(hfol x).strand_eq s hs, (hfol y).strand_eq t ht, ex, ey,
        E.stagePath_snd K x (hsee x z hz),
        E.stagePath_snd K y (hsee y z hz)]
      simp only [screen, straightPoint, toSpace, Coordinates.slant_straightPos_re]
      have := mul_lt_mul_of_pos_left hxy (Coordinates.straightScale_pos n)
      linarith
  exact ⟨P, R, eP, eR, hPw.trans (List.map_congr_left fun x _ => hlab x),
    hRw.trans (List.map_congr_left fun x _ => hlab x), hv, hwin⟩

/-- **The slab above the first window**: the rows of the seam at both ends and no crossing, with a
window of its double points. -/
theorem exists_seamTop {lo : ℝ} (hlo : lo = timeHeight E.margin
      (1 / 2 / (bookFlips w).length + outward false * (1 / (20 * (bookFlips w).length)))) :
    lo < 1 ∧ ∃ P R : D.Row, P.height = lo ∧ R.height = 1 ∧
      P.word = (seamRow n).map (stageLabel w col slotCol up 0) ∧
      R.word = (seamRow n).map (stageLabel w col slotCol up 0) ∧
      ((∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc lo 1) →
        ∀ (W : Finset (ℝ × ℝ)) (L : Set ℝ), HasBraidValue hθ D W L [] P R) ∧
      ∃ x : ℝ × ℝ, lo < x.1 ∧ x.1 < x.2 ∧ x.2 < 1 ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
          (D.strand r t).2.2 ∈ Icc lo 1 → (D.strand r t).2.2 ∈ Ioo x.1 x.2 := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (bookFlips_pos w)
  have hε := E.margin_lt_half
  have hεF : E.margin * (4 * (bookFlips w).length) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 E.margin_le
  set t := 1 / 2 / ((bookFlips w).length : ℝ) + outward false * (1 / (20 * (bookFlips w).length))
  have ht : ((bookFlips w).length : ℝ) * t = 9 / 20 := by
    simp only [t, outward]
    field_simp
    norm_num
  have ht₀ : t ∈ Ioo E.margin (1 - E.margin) := by
    have hF1 : (1 : ℝ) ≤ (bookFlips w).length := by exact_mod_cast bookFlips_pos w
    refine ⟨lt_of_mul_lt_mul_left ?_ hF.le, lt_of_mul_lt_mul_left ?_ hF.le⟩ <;>
      linarith
  have h01 : lo ∈ Ioo (0 : ℝ) 1 := hlo ▸ timeHeight_mem hε ht₀
  have hT : screenTime E.margin (axisPoint lo) = t :=
    screenTime_of_height E.one_sub_pos.ne' (p := axisPoint lo) hlo
  have htime : ∀ z ∈ Icc lo 1,
      |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint z)| ≤ 9 / 20 := by
    intro z hz
    simp only [screenTime, axisPoint] at hT ⊢
    have := mul_le_mul_of_nonneg_left hz.1 E.one_sub_pos.le
    have := mul_le_mul_of_nonneg_left hz.2 E.one_sub_pos.le
    rw [abs_le]
    constructor <;> nlinarith [E.margin_pos]
  have hrest := fun z hz => Stages.stagePlace_start (w := w) (htime z hz)
  exact ⟨h01.2, E.exists_seamBand Q hann col obj hloCol hhiCol slotCol up hlabel
    (Nat.zero_le _) h01.1.le h01.2 le_rfl (fun z hz => by simpa using htime z hz)
    (fun x z hz => Or.inr ⟨x, hrest z hz x⟩) Stages.mem_seamRow
    fun z hz => (Stages.pairwise_seamRow n).imp fun {x y} h => by rwa [hrest z hz, hrest z hz]⟩

/-- **The slab below the last window**: the blocks of the page after the last letter at both
ends and no crossing, with a window of its double points. -/
theorem exists_seamBottom (hW : bookWord w = u ++ [a]) {Ew : Strand → List (C' × Bool)}
    (hE : ∀ (m : Fin 10), ∀ y ∈ pictureRow (windowStep a.2 m),
      (Stages.expandStrand a m y).map (fun x => stageLabel w col slotCol up
        ((staticFlips n).length + (9 * u.length + m.1)) ((letterStrand u).symm x)) = Ew y)
    {hi : ℝ} (hhi : hi = timeHeight E.margin
      ((((staticFlips n).length + (9 * u.length + 8) : ℕ) + 1 / 2) / (bookFlips w).length +
        outward true * (1 / (20 * (bookFlips w).length)))) :
    0 < hi ∧ ∃ P R : D.Row, P.height = 0 ∧ R.height = hi ∧
      P.word = flatMap' Ew (outerRow a.2 8 true) ∧
      R.word = flatMap' Ew (outerRow a.2 8 true) ∧
      ((∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc 0 hi) →
        ∀ (W : Finset (ℝ × ℝ)) (L : Set ℝ), HasBlockValue hθ D W L Ew P R
          (braidTo (blockObj Ew) [] (m := outerRow a.2 8 true) rfl)) ∧
      ∃ x : ℝ × ℝ, 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < hi ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
          (D.strand r t).2.2 ∈ Icc 0 hi → (D.strand r t).2.2 ∈ Ioo x.1 x.2 := by
  set K := (staticFlips n).length + (9 * u.length + 9) with hK
  have hFK : (bookFlips w).length = K := by
    simp only [K, bookFlips, List.length_append, Stages.length_wordFlips, hW,
      List.length_singleton]
    omega
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (bookFlips_pos w)
  have hF1 : (1 : ℝ) ≤ (bookFlips w).length := by exact_mod_cast bookFlips_pos w
  have hε := E.margin_lt_half
  have hεF : E.margin * (4 * (bookFlips w).length) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 E.margin_le
  have hs := (le_div_iff₀ (by positivity)).1 E.seamTime_le
  set t := ((((staticFlips n).length + (9 * u.length + 8) : ℕ) : ℝ) + 1 / 2) /
      (bookFlips w).length +
    outward true * (1 / (20 * (bookFlips w).length))
  have ht : ((bookFlips w).length : ℝ) * t = (bookFlips w).length - 9 / 20 := by
    have e : (((staticFlips n).length + (9 * u.length + 8) : ℕ) : ℝ) + 1 =
        (bookFlips w).length := by
      exact_mod_cast (show (staticFlips n).length + (9 * u.length + 8) + 1 =
        (bookFlips w).length by omega)
    simp only [t, outward, if_true]
    field_simp
    linarith
  have ht₀ : t ∈ Ioo E.margin (1 - E.margin) := by
    refine ⟨lt_of_mul_lt_mul_left ?_ hF.le, lt_of_mul_lt_mul_left ?_ hF.le⟩ <;> linarith
  have h01 : hi ∈ Ioo (0 : ℝ) 1 := hhi ▸ timeHeight_mem hε ht₀
  have hT : screenTime E.margin (axisPoint hi) = t :=
    screenTime_of_height E.one_sub_pos.ne' (p := axisPoint hi) hhi
  have htime : ∀ z ∈ Icc 0 hi,
      |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint z) - (K : ℕ)| ≤ 9 / 20 := by
    intro z hz
    simp only [screenTime, axisPoint] at hT ⊢
    have := mul_le_mul_of_nonneg_left hz.1 E.one_sub_pos.le
    have := mul_le_mul_of_nonneg_left hz.2 E.one_sub_pos.le
    rw [← hFK, abs_le]
    constructor <;> nlinarith [E.margin_pos]
  have hsee : ∀ (x : PageStrand n), ∀ z ∈ Icc 0 hi,
      screenTime E.margin (axisPoint z) ∈ Icc (2 * E.seamTime) (1 - 2 * E.seamTime) ∨
        ∃ y, stagePlace (bookSchedule w) K x (screenTime E.margin (axisPoint z)) =
          restPath n y := fun x z hz => by
    rcases le_total (screenTime E.margin (axisPoint z)) (1 - 2 * E.seamTime) with h | h
    · refine Or.inl ⟨le_of_mul_le_mul_left ?_ hF, h⟩
      have := (abs_le.1 (htime z hz)).1
      rw [← hFK] at this
      linarith
    · refine Or.inr ⟨letterStrand (bookWord w) x, ?_⟩
      rw [← hFK]
      exact Stages.stagePlace_end ((E.seam_still _).2 h) x
  have heq : outerRow a.2 8 true = pictureRow (windowStep a.2 9) := by
    cases a.2 <;> decide +kernel
  set σ := letterStrand (n := n) u
  obtain ⟨P, R, eP, eR, hPw, hRw, hv, hwin⟩ := E.exists_seamBand (hθ := hθ) Q hann col obj hloCol
    hhiCol slotCol up hlabel hFK.ge le_rfl h01.1 h01.2.le htime hsee
    (l := (pageRow a 9 (outerRow a.2 8 true)).map σ.symm)
    (fun x => List.mem_map.2 ⟨σ x, Stages.mem_pageRow a 9 (List.Perm.of_eq heq) _,
      σ.symm_apply_apply x⟩)
    fun z hz => by
      rw [heq, List.pairwise_map]
      exact Stages.pairwise_between_letters (v := []) hW (htime z hz)
  have hw : P.word = flatMap' Ew (outerRow a.2 8 true) := by
    rw [hPw, List.map_map, pageRow, flatMap', flatMap', List.map_flatMap]
    exact congrArg List.flatten (List.map_congr_left fun y hy => hE 9 y (heq ▸ hy))
  refine ⟨h01.1, P, R, eP, eR, hw, hRw.trans (hPw.symm.trans hw), fun hc W L => ?_, hwin⟩
  obtain ⟨hy, hsl⟩ := hv hc W L
  exact HasBlockValue.of_braid hw rfl hy hsl

end BookScene

end Cell

end DefectTQFT.SurgeryHQFT.OpenBook

end
