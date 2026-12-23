/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterBands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterWords
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterBook

/-!
# The levels and germs of a letter of an open book

The windows of a letter have germs with levels: the outer levels of a window are the outer levels
of its flip in the letter, its edges are the edges of the stages, and the rows beside the middle
of a germ read the entries of the window of the letter.

## Main results

* `FieldTheoryResults.SurgeryHQFT.germWords_of_band`: the words beside a germ from the band after it.
* `FieldTheoryResults.SurgeryHQFT.hasBlockValue_letterFirst`: the plain band under a letter.
-/

open Set CategoryTheory MonoidalCategory Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.BookPicture (Strand letterRow)
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Cell
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule staticFlips
  letterStrand windowStep outerRow bandTop legName pageExpansion flipStage windowFlip rowTable
  PageStrand letterStart expandStrand)

universe v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n : ℕ} {w u v : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool}

/-- A leg of a flip of a letter is the entry of the window with its name. -/
theorem pageExpansion_legName (a : Fin (n - 1) × Bool) (m : Fin 9) (c : Bool) :
    pageExpansion a m true (legName a.2 m (true, c)) = [Sum.inl c] := by
  unfold Stages.pageExpansion Stages.legName
  simp only [Stages.flipStage, cond_true]
  rw [Stages.expandStrand_laneName]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  rw [Equiv.symm_apply_eq, Stages.legSplit_inl, Stages.legStrand]

/-- The inner row on the upper side of a flip lists the entries of the outer row. -/
theorem perm_bandTop (b : Bool) (m : Fin 9) : (bandTop b m true).Perm (outerRow b m true) :=
  Stages.perm_innerRow b m true

variable {s : BookShears w} {slack : ℝ} {M : BookChoices s slack} {E : BookScene M}
  {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [RightRigidCategory C']
  [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] {θ : 𝟭 C' ≅ 𝟭 C'}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C'} {D : Diagram A B}
  {Q : D.ShowsPieces E.curve} {P : Fin (bookFlips w).length → WindowPlan}
  {G : Fin (bookFlips w).length → D.StagedGerm} (h : ∀ k, E.IsGermOf Q k (P k) (G k))

omit [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] in
include h in
/-- The edge of the stages beside a flip of a letter is an end of the band of its germ. -/
theorem edgeLevel_eq (hW : bookWord w = u ++ a :: v) (j : Fin 9) (side : Bool) :
    E.edgeLevel hW j side = (G (letterWindow hW j)).rowHeight (!side) 0 :=
  E.edgeLevel_eq_rowHeight hW j side (h _).centre_snd (h _).scale_snd (h _).edge

omit [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] in
/-- The outer level after a flip of a letter is the lowest level of its window. -/
theorem outerLevel_true (hW : bookWord w = u ++ a :: v) (j : Fin 9) :
    E.outerLevel hW j true = (BookScene.germLevels h).level (letterWindow hW j) 0 := by
  simp [BookScene.outerLevel, BookScene.germLevels, BookLevels.ofGerms, BookLevels.windowLevel,
    outward]

omit [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] in
/-- The outer level before a flip of a letter is the highest level of its window. -/
theorem outerLevel_false (hW : bookWord w = u ++ a :: v) (j : Fin 9) :
    E.outerLevel hW j false = (BookScene.germLevels h).level (letterWindow hW j) 11 := by
  simp [BookScene.outerLevel, BookScene.germLevels, BookLevels.ofGerms, BookLevels.windowLevel,
    outward]

include h in
/-- **The words beside the germ of a flip of a letter** are the entries of the window of the
letter beside the pair of the flip. -/
theorem germWords_of_band (hW : bookWord w = u ++ a :: v) (m : Fin 9)
    {Ew : Strand → List (C' × Bool)} {β : Bool ⊕ LetterOther a m → D.Branch}
    (hβ : E.IsLetterBand hθ Q Ew hW m true β) :
    (G (letterWindow hW m)).toGerm.leftWord = flatMap' Ew ((letterRow (letterPlace a.2 m)).take
        (DefectTQFT.BookPage.flipPlace (letterPlace a.2 m))) ∧
      (G (letterWindow hW m)).toGerm.rightWord = flatMap' Ew
        ((letterRow (letterPlace a.2 m)).drop
          (DefectTQFT.BookPage.flipPlace (letterPlace a.2 m) + 2)) := by
  set k := letterWindow hW m
  have hplan : P k = windowPlan (letterPlace a.2 m) a.2 := (h k).plan.eq_letter hW rfl
  have horder : (bookFlips w)[k.1].order = (windowFlip a.2 m).order := by
    rw [(letterWindow_eq (k := k) (j := m) hW rfl).1]
    simp [Stages.Flip.map, Stages.letterFlips, Stages.windowFlip]
  have hedge : E.edgeLevel hW m true = (G k).rowHeight false 0 := edgeLevel_eq h hW m true
  have hQ : D.IsRowOf ((G k).rowHeight false 0)
      (β ∘ (flatMap' (pageExpansion a m true) (bandTop a.2 m true)).get) := by
    have e := hβ.top
    simp only [cond_true] at e
    rw [hedge] at e
    exact e
  refine letter_germ_words a.2 m (G := G k) (hplan ▸ (h k).planned)
    (pageExpansion_legName a m) hQ Q (fun j => Sum.inl (k, j)) (h k).ribbon (h k).time_mem
    (fun c => ?_) fun y hy _ => hβ.factors y ((perm_bandTop a.2 m).mem_iff.1 hy)
  have hleg := hβ.leg c
  simp only [cond_true] at hleg
  rw [horder] at hleg
  refine ⟨hleg.1, fun t ht e => hleg.2 t ht ?_⟩
  rw [e, ← hedge]
  exact right_mem_Icc.2 (by simpa using hβ.lt.le)

omit [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] in
include h in
/-- The germ of an earlier window is above that of a later one. -/
theorem rowHeight_true_lt_false {k k' : Fin (bookFlips w).length} (hk : k < k') :
    (G k').rowHeight true 0 < (G k).rowHeight false 0 :=
  (BookScene.germLevels h).level_lt_level hk 1 10

omit [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] in
include h in
/-- The bottom of the band of a germ is below its top. -/
theorem rowHeight_false_lt_true (k : Fin (bookFlips w).length) :
    (G k).rowHeight false 0 < (G k).rowHeight true 0 :=
  (BookScene.germLevels h).level_strictMono k (show (1 : Fin 12) < 10 by decide)

/-- **The plain band under a letter**: the band after its last flip and what lies between that
and a lower row, if that part has no crossing. -/
theorem hasBlockValue_letterFirst (hW : bookWord w = u ++ a :: v)
    {Ew : Strand → List (C' × Bool)} {β : Bool ⊕ LetterOther a 8 → D.Branch}
    (hβ : E.IsLetterBand hθ Q Ew hW 8 true β) {W : Finset (ℝ × ℝ)} {L : Set ℝ}
    (hL : L ⊆ Ioo 0 1) (hout : E.outerLevel hW 8 true ∈ L) {R₀ R₁ : D.Row}
    (h₀ : R₀.height < E.outerLevel hW 8 true) (h₁ : R₁.height = E.edgeLevel hW 8 true)
    (h₀' : R₀.height ∈ insert 0 L) (h₁' : R₁.height ∈ insert 1 L)
    (hgap : ∀ R : D.Row, R.height = E.outerLevel hW 8 true →
      HasBlockValue hθ D W L Ew R₀ R
        (braidTo (blockObj Ew) [] (m := outerRow a.2 8 true) rfl)) :
    HasBlockValue hθ D W L Ew R₀ R₁
      (braidTo (blockObj Ew) [] (m := outerRow a.2 8 true) rfl) := by
  have hmid : hβ.bottom.row.height = E.outerLevel hW 8 true := rfl
  refine (hgap _ hmid).trans_braid (w := []) (w' := [])
    (BookScene.IsLetterBand.value_end E hβ (Or.inr ⟨rfl, rfl⟩) W L hβ.bottom.row R₁ hmid h₁)
    (by rw [hmid]; exact hout) h₀' h₁' hL (by rw [hmid]; exact h₀) ?_ rfl
  rw [hmid, h₁]
  exact hβ.lt

section Under

variable (E) (hann : ∀ r, D.graph.annular r = false)
  {K : Fin (bookFlips w).length → Fin D.graph.coupons} (hK : Function.Surjective K)
  (hplaque : ∀ m, D.plaque (K m) = shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time)
    (bookFlips w) M.straighten E.map m)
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

include hann hK hplaque hloCol hhiCol hlabel

/-- **Under a letter with a next one** the picture has no crossing down to the highest level of
the first window of the next letter. -/
theorem hasBlockValue_underLetter_next {a' : Fin (n - 1) × Bool}
    {v' : List (Fin (n - 1) × Bool)} (hW : bookWord w = u ++ a :: a' :: v')
    {Ew : Strand → List (C' × Bool)}
    (hE : ∀ (m : Fin 10), ∀ y ∈ Stages.pictureRow (windowStep a.2 m),
      (expandStrand a m y).map (fun x => stageLabel w col slotCol up
        ((staticFlips n).length + (9 * u.length + m.1)) ((letterStrand u).symm x)) = Ew y)
    {k : Fin (bookFlips w).length} (hk : k.1 = (staticFlips n).length + (9 * u.length + 9))
    {R : D.Row} (hR : R.height = (BookScene.germLevels h).level k 11) :
    R.height < E.outerLevel hW 8 true ∧ ∀ (W : Finset (ℝ × ℝ)) (L : Set ℝ) (R' : D.Row),
      R'.height = E.outerLevel hW 8 true →
        HasBlockValue hθ D W L Ew R R'
          (braidTo (blockObj Ew) [] (m := outerRow a.2 8 true) rfl) := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (Cell.bookFlips_pos w)
  have hlo : R.height = timeHeight E.margin
      ((((staticFlips n).length + (9 * u.length + 9) : ℕ) + 1 / 2) / (bookFlips w).length +
        outward false * (1 / (20 * (bookFlips w).length))) := by
    rw [hR, ← hk]
    simp [BookScene.germLevels, BookLevels.ofGerms, BookLevels.windowLevel, outward]
  obtain ⟨hlt, hval, -⟩ := E.hasBlockValue_next (hθ := hθ) Q hann col obj hloCol hhiCol slotCol up
    hlabel hW hE rfl hlo (hi := E.outerLevel hW 8 true) rfl
    (E.plaque_notMem_stretch hK hplaque (K' := (staticFlips n).length + (9 * u.length + 9)) hlo rfl
      (by simp [outward]; field_simp; linarith) (by simp [outward]; field_simp; linarith))
  exact ⟨hlt, fun W L R' hR' => hval W L R R' rfl hR'⟩

/-- **Under the last letter** the picture has no crossing down to the bottom of the cube. -/
theorem hasBlockValue_underLetter_last (hW : bookWord w = u ++ [a])
    {Ew : Strand → List (C' × Bool)}
    (hE : ∀ (m : Fin 10), ∀ y ∈ Stages.pictureRow (windowStep a.2 m),
      (expandStrand a m y).map (fun x => stageLabel w col slotCol up
        ((staticFlips n).length + (9 * u.length + m.1)) ((letterStrand u).symm x)) = Ew y)
    {R : D.Row} (hR : R.height = 0) :
    R.height < E.outerLevel hW 8 true ∧ ∀ (W : Finset (ℝ × ℝ)) (L : Set ℝ) (R' : D.Row),
      R'.height = E.outerLevel hW 8 true →
        HasBlockValue hθ D W L Ew R R'
          (braidTo (blockObj Ew) [] (m := outerRow a.2 8 true) rfl) := by
  obtain ⟨hpos, P₀, R₀, hP₀, hR₀, -, -, hval, -⟩ := E.exists_seamBottom (hθ := hθ) Q hann col obj
    hloCol hhiCol slotCol up hlabel hW hE (hi := E.outerLevel hW 8 true) rfl
  refine ⟨hR.symm ▸ hpos, fun W L R' hR' => ?_⟩
  rw [show R = P₀ from Row.eq_of_height (hR.trans hP₀.symm),
    show R' = R₀ from Row.eq_of_height (hR'.trans hR₀.symm)]
  have hF : (bookFlips w).length = (staticFlips n).length + (9 * u.length + 9) := by
    simp only [bookFlips, List.length_append, Stages.length_wordFlips, hW, List.length_singleton]
    omega
  have hF₀ : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (Cell.bookFlips_pos w)
  refine hval ?_ W L
  refine E.plaque_notMem_stretch hK hplaque (K' := (bookFlips w).length) (lo := 0)
    (hi := E.outerLevel hW 8 true) (tl := 1 - E.margin) (by simp [timeHeight]) rfl ?_ ?_
  · nlinarith [E.margin_pos, (Nat.cast_nonneg (bookFlips w).length : (0 : ℝ) ≤ _)]
  · have hF' : ((bookFlips w).length : ℝ) =
        (staticFlips n).length + (9 * (u.length : ℝ) + 9) := by exact_mod_cast hF
    simp [outward]
    field_simp
    linarith

end Under

end FieldTheoryResults.SurgeryHQFT

end
