/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Letter
import Canon.DefectTQFT.HQFT.Surgery.Proofs.LetterValues
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookDrawing

/-!
# The values of the letters in a drawing of one colour

For a small slack of the moves every letter of a drawing on the screen of an open book whose
faces all have one object has, between the rows at the highest level of its first window and of
that of the next letter, or the bottom of the cube, the operator of the letter on its coupons.

## Main definitions

* `FieldTheoryResults.Orbifold.letterCoupons`: the coupons of a letter by their places in the crossing.

## Main results

* `FieldTheoryResults.Orbifold.exists_pos_letterValue`: the values.
-/

open Set CategoryTheory MonoidalCategory Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene IsWindowCut
  letterWindow letterPlace windowPlan exists_letterBandSlack)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord staticFlips letterStart
  letterStrand windowStep pictureRow expandStrand outerRow between_braidList
  betweenBack_braidList)
open DefectTQFT.BookPicture (Strand letterRow)
open DefectTQFT.BookPage (flipPlace flipPositive)
open TangleB.RibbonCat (signedObj)
open FieldTheoryResults.SurgeryHQFT (BookDrawing bookWord_split letterStart_eq letterStart_lt edgeLevel_eq
  outerLevel_false outerLevel_true germWords_of_band hasBlockValue_letterFirst
  hasBlockValue_underLetter_next hasBlockValue_underLetter_last rowHeight_true_lt_false
  rowHeight_false_lt_true)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **The coupons of a letter of a book** by their places in the crossing. -/
def letterCoupons {α : Sort*} (f : Fin (bookFlips w).length → α) {j : ℕ}
    (hj : j < (bookWord w).length) (q : Fin 9) : α :=
  f ⟨letterStart n j + letterPlace (bookWord w)[j].2 q, Presentation.letterFlip_lt hj _⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (X : C)

variable {X} in
/-- **The operator of a letter from the value of its picture.** -/
theorem hasSignedValue_letterOp {hθ : TensorCat.IsRibbon θ} {A A' : Boundary C}
    {D : Diagram A A'} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {P Q : D.Row}
    {a : Fin (n - 1) × Bool} {sl : Fin n → C} {F : Fin 9 → (X ⊗ X ⟶ X ⊗ X)}
    (hforth : a.2 = false → HasBlockValue hθ D W L (letterFactors X a sl) P Q
      (letterPictureOf θ X a sl F))
    (hback : a.2 = true → HasBlockValue hθ D W L (letterFactors X a sl) P Q
      (letterPictureBackOf θ X a sl F))
    {u : List (C × Bool)} (hu : u = rowWord X (sl ∘ Braid.BraidGroup.adjSwap n a.1)) :
    HasSignedValue hθ D W L signedObj P Q
      ((castIso signedObj hu).hom ≫ letterOp θ X a sl F) := by
  subst hu
  rw [castIso_refl, Iso.refl_hom, Category.id_comp]
  obtain ⟨i, b⟩ := a
  cases b with
  | false => exact hasSignedValue_of_hasBlockValue (hforth rfl) _ _
  | true => exact hasSignedValue_of_hasBlockValue (hback rfl) _ _

-- Many arguments of a large type are unified with those of the bands and germs.
set_option maxHeartbeats 400000 in
/-- **The values of the letters of a drawing of one colour**, for one bound on the slack: between
rows at the highest levels of the first windows of a letter and of the next one, or at the bottom
of the cube under the last letter, the slab has the operator of the letter. -/
theorem exists_pos_letterValue (hθ : TensorCat.IsRibbon θ) (w : List (Fin (n - 1) × Bool)) :
    ∃ δ > 0, ∀ {s : BookShears w} {slack : ℝ} {M : BookChoices s slack}, slack ≤ δ →
      ∀ {E : BookScene M} {f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X)} {slotCol : Fin n → C}
        {A : Boundary C}
        (B : BookDrawing E (fun _ _ => X) (fun m => Arrow.mk (f m)) slotCol A)
        {W : Finset (ℝ × ℝ)},
      (∀ k, IsWindowCut (B.germ k) (B.plan k) W B.levels.levels) →
      ∀ R : ℕ → B.diagram.Row, (R (bookWord w).length).height = 0 →
      (∀ j (hj : j < (bookWord w).length),
        (R j).height = B.levels.level ⟨letterStart n j, letterStart_lt hj⟩ 11) →
      ∀ j (hj : j < (bookWord w).length),
        HasSignedValue hθ B.diagram W B.levels.levels signedObj (R (j + 1)) (R j)
          ((castIso signedObj (congrArg (rowWord X) (stageSlots_succ slotCol hj))).hom ≫
            letterOp θ X (bookWord w)[j] (stageSlots w slotCol j) (letterCoupons f hj)) := by
  classical
  choose δ hδ hbands using fun j : Fin (bookWord w).length =>
    exists_letterBandSlack (C' := C) (hθ := hθ) (bookWord_split j.isLt)
  rcases isEmpty_or_nonempty (Fin (bookWord w).length) with h0 | h0
  · exact ⟨1, one_pos, fun {s slack M} _ {E f slotCol A} B {W} _ R _ _ j hj =>
      (h0.false ⟨j, hj⟩).elim⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun j _ => hδ j, ?_⟩
  intro s slack M hslack E f slotCol A B W hcut R hbot hR j hj
  have hW := bookWord_split (w := w) hj
  set u' := (bookWord w).take j with hu'
  set v' := (bookWord w).drop (j + 1) with hv'
  let Ew := letterFactors X (bookWord w)[j] (stageSlots w slotCol j)
  let col : ℕ → Fin (4 * (n + 1)) → C := fun _ _ => X
  have hlo : ∀ (K' : ℕ) (m : Fin (bookFlips w).length) b, K' ≤ m.1 →
      (∀ p (hp : p < (bookFlips w).length) b', K' ≤ p → p < m.1 →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      X = col K' ((bookFlips w)[m.1].pair b) := fun _ _ _ _ _ => rfl
  have hhi : ∀ (K' : ℕ) (m : Fin (bookFlips w).length) b, m.1 < K' →
      K' ≤ (bookFlips w).length →
      (∀ p (hp : p < (bookFlips w).length) b', m.1 < p → p < K' →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      X = col K' ((bookFlips w)[m.1].pair b) := fun _ _ _ _ _ _ => rfl
  have hE : ∀ (m : Fin 10), ∀ y ∈ pictureRow (windowStep (bookWord w)[j].2 m),
      (expandStrand (bookWord w)[j] m y).map (fun z => Cell.stageLabel w col slotCol
        (fun _ => false) ((staticFlips n).length + (9 * u'.length + m.1))
          ((letterStrand u').symm z)) = Ew y :=
    fun m y hy => by
      rw [letterStart_eq hj]
      exact map_stageLabel slotCol hj m hy
  obtain ⟨β, hβ⟩ : ∃ β : ∀ (q : Fin 9) (side : Bool),
      Bool ⊕ Cell.LetterOther (bookWord w)[j] q → B.diagram.Branch,
      ∀ q side, E.IsLetterBand hθ B.shows Ew hW q side (β q side) := by
    have := hbands ⟨j, hj⟩ M (hslack.trans (Finset.inf'_le _ (Finset.mem_univ _))) E B.shows
      B.front.annular (fun m => ⟨_, B.plannedLines m⟩) (K := B.couponEquiv)
      B.couponEquiv.surjective B.plaque col (fun _ _ => X) hlo hhi slotCol (fun _ => false) B.label
      hE
    choose β hβ using this
    exact ⟨β, hβ⟩
  set L := B.levels.levels with hLdef
  have hL : L ⊆ Ioo 0 1 := B.levels.levels_subset
  let germ : Fin 9 → B.diagram.StagedGerm := fun m => B.germ (letterWindow hW m)
  -- the rows at the ends of the bands of the germs
  choose Rf hRf using fun (q : Fin 9) (σ : Bool) =>
    (B.isGerm (letterWindow hW q)).planned.exists_row
    (B.isGerm _).plan.crossing_even (B.isGerm _).cores (B.isGerm _).plan.hasRows σ (Nat.zero_le 4)
  let Pw : ℕ → B.diagram.Row := fun i => Rf ⟨8 - i / 2, by omega⟩ (decide (i % 2 = 1))
  have hlow : ∀ m : Fin 9, (Pw (16 - 2 * m.val)).height = (germ m).rowHeight false 0 := fun m => by
    have h₁ : (⟨8 - (16 - 2 * m.val) / 2, by omega⟩ : Fin 9) = m := Fin.ext (by dsimp; omega)
    have h₂ : decide ((16 - 2 * m.val) % 2 = 1) = false := by simp; omega
    simp only [Pw, h₁, h₂, hRf, germ]
  have hhigh : ∀ m : Fin 9, (Pw (17 - 2 * m.val)).height = (germ m).rowHeight true 0 := fun m => by
    have h₁ : (⟨8 - (17 - 2 * m.val) / 2, by omega⟩ : Fin 9) = m := Fin.ext (by dsimp; omega)
    have h₂ : decide ((17 - 2 * m.val) % 2 = 1) = true := by simp; omega
    simp only [Pw, h₁, h₂, hRf, germ]
  have hmem : ∀ q σ, (germ q).rowHeight σ 0 ∈ L := fun q σ =>
    (hcut _).level_mem σ 0 (Nat.zero_le 4)
  have hwinlt : ∀ q q' : Fin 9, q < q' → letterWindow hW q < letterWindow hW q' :=
    fun q q' hq => by
      simp only [letterWindow, Fin.lt_def] at hq ⊢
      omega
  have hfirstLevel : B.levels.level ⟨letterStart n j, letterStart_lt hj⟩ 11 =
      E.outerLevel hW 0 false := by
    rw [outerLevel_false B.isGerm hW 0, BookDrawing.levels]
    congr 1
    ext
    exact ((letterStart_eq hj 0).trans (Nat.add_zero _)).symm
  -- what lies under the last band of the letter
  have hgap : (R (j + 1)).height < E.outerLevel hW 8 true ∧
      (R (j + 1)).height ∈ insert 0 L ∧
      ∀ R' : B.diagram.Row, R'.height = E.outerLevel hW 8 true →
        HasBlockValue hθ B.diagram W L Ew (R (j + 1)) R'
          (braidTo (blockObj Ew) [] (m := outerRow (bookWord w)[j].2 8 true) rfl) := by
    by_cases hnext : j + 1 < (bookWord w).length
    · have hv : v' = (bookWord w)[j + 1] :: (bookWord w).drop (j + 1 + 1) :=
        List.drop_eq_getElem_cons hnext
      have hk : letterStart n (j + 1) = (staticFlips n).length + (9 * u'.length + 9) := by
        rw [letterStart_eq hj, Stages.letterStart, Stages.letterStart]
        omega
      obtain ⟨hlt, hval⟩ := hasBlockValue_underLetter_next E B.isGerm B.front.annular
        B.couponEquiv.surjective B.plaque col (fun _ _ => X) hlo hhi slotCol
        (fun _ => false) B.label (hW.trans (by rw [hv])) hE
        (k := ⟨letterStart n (j + 1), letterStart_lt hnext⟩) hk (hR (j + 1) hnext)
      refine ⟨hlt, Or.inr ?_, fun R' hR' => hval W L R' hR'⟩
      rw [hR (j + 1) hnext]
      exact BookLevels.level_mem_levels _ _ _
    · have hlast : j + 1 = (bookWord w).length := by omega
      have hW' : bookWord w = u' ++ [(bookWord w)[j]] := by
        refine hW.trans ?_
        rw [hv', List.drop_eq_nil_of_le (by omega)]
      obtain ⟨hlt, hval⟩ := hasBlockValue_underLetter_last E B.front.annular
        B.couponEquiv.surjective B.plaque col (fun _ _ => X) hlo hhi slotCol
        (fun _ => false) B.label hW' hE hbot
      rw [hlast]
      exact ⟨hlt, Or.inl hbot, fun R' hR' => hval W L R' hR'⟩
  obtain ⟨hgaplt, hgapmem, hgapval⟩ := hgap
  have hout : E.outerLevel hW 8 true ∈ L := by
    rw [outerLevel_true B.isGerm hW 8]
    exact BookLevels.level_mem_levels _ _ _
  have htopmem : (R j).height ∈ insert 1 L :=
    Or.inr (by rw [hR j hj]; exact BookLevels.level_mem_levels _ _ _)
  have e8 : (Pw 0).height = E.edgeLevel hW 8 true :=
    (hlow 8).trans (edgeLevel_eq B.isGerm hW 8 true).symm
  have e0 : (Pw 17).height = E.edgeLevel hW 0 false :=
    (hhigh 0).trans (edgeLevel_eq B.isGerm hW 0 false).symm
  have hfirst := hasBlockValue_letterFirst hW (hβ 8 true) hL hout hgaplt e8 hgapmem
    (Or.inr (by rw [e8, edgeLevel_eq B.isGerm hW 8 true]; exact hmem 8 _)) hgapval
  have hlast := BookScene.IsLetterBand.value_end E (hβ 0 false) (Or.inl ⟨rfl, rfl⟩) W L (Pw 17)
    (R j) e0 ((hR j hj).trans hfirstLevel)
  have hlt₁ : (Pw 17).height < (R j).height := by
    rw [e0, hR j hj, hfirstLevel]
    exact (hβ 0 false).lt
  have hlt₀ : (R (j + 1)).height < (Pw 0).height := by
    rw [e8]
    exact hgaplt.trans (hβ 8 true).lt
  have hlt : ∀ i < 17, (Pw i).height < (Pw (i + 1)).height := fun i hi => by
    rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩
    · have h₁ := hlow ⟨8 - p, by omega⟩
      have h₂ := hhigh ⟨8 - p, by omega⟩
      rw [show 16 - 2 * (8 - p) = 2 * p by omega] at h₁
      rw [show 17 - 2 * (8 - p) = 2 * p + 1 by omega] at h₂
      rw [h₁, h₂]
      exact rowHeight_false_lt_true B.isGerm _
    · have h₁ := hhigh ⟨8 - p, by omega⟩
      have h₂ := hlow ⟨7 - p, by omega⟩
      rw [show 17 - 2 * (8 - p) = 2 * p + 1 by omega] at h₁
      rw [show 16 - 2 * (7 - p) = 2 * p + 1 + 1 by omega] at h₂
      rw [h₁, h₂]
      exact rowHeight_true_lt_false B.isGerm (hwinlt _ _ (Fin.lt_def.2 (by dsimp; omega)))
  have hbetween : ∀ q : Fin 8,
      ((bookWord w)[j].2 = false → HasBlockValue hθ B.diagram W L Ew (Pw (15 - 2 * q))
        (Pw (16 - 2 * q)) (braidTo (blockObj Ew) _ (between_braidList q))) ∧
      ((bookWord w)[j].2 = true → HasBlockValue hθ B.diagram W L Ew (Pw (15 - 2 * q))
        (Pw (16 - 2 * q)) (braidTo (blockObj Ew) _ (betweenBack_braidList q))) := fun q => by
    have h₁ : (Pw (15 - 2 * q)).height = E.edgeLevel hW q.succ false := by
      have := hhigh q.succ
      rw [Fin.val_succ, show 17 - 2 * (q.val + 1) = 15 - 2 * q.val by omega] at this
      rw [this, edgeLevel_eq B.isGerm hW q.succ false]
      rfl
    have h₂ : (Pw (16 - 2 * q)).height = E.edgeLevel hW q.castSucc true :=
      (hlow q.castSucc).trans (edgeLevel_eq B.isGerm hW q.castSucc true).symm
    refine E.hasBlockValue_letterBetween B.shows B.front.annular (K := B.couponEquiv)
      B.couponEquiv.surjective B.plaque col (fun _ _ => X) hlo hhi slotCol (fun _ => false)
      B.label hW hE q (hβ q.succ false) (hβ q.castSucc true) hL ?_ ?_ h₁ h₂ ?_ ?_
    · rw [outerLevel_false B.isGerm hW]; exact BookLevels.level_mem_levels _ _ _
    · rw [outerLevel_true B.isGerm hW]; exact BookLevels.level_mem_levels _ _ _
    · rw [h₁, edgeLevel_eq B.isGerm hW]; exact Or.inr (hmem _ _)
    · rw [h₂, edgeLevel_eq B.isGerm hW]; exact Or.inr (hmem _ _)
  have hwin : ∀ m : Fin 9, letterWindow hW m =
      ⟨letterStart n j + m, Presentation.letterFlip_lt hj m⟩ :=
    fun m => Fin.ext (letterStart_eq hj m)
  have hwords := fun m => germWords_of_band B.isGerm hW m (hβ m true)
  have hcut' : ∀ m, IsWindowCut (germ m)
      (windowPlan (letterPlace (bookWord w)[j].2 m) (bookWord w)[j].2) W L := fun m => by
    have := hcut (letterWindow hW m)
    rwa [(B.isGerm _).plan.eq_letter hW rfl] at this
  have hK' : ∀ m : Fin 9,
      if flipPositive (letterPlace (bookWord w)[j].2 m) (bookWord w)[j].2 then
        Cell.IsCouponOf (germ m) (B.couponEquiv (letterWindow hW m)) (fun _ => X) 2 0 1 3
      else Cell.IsCouponOf (germ m) (B.couponEquiv (letterWindow hW m)) (fun _ => X) 1 3 2 0 :=
    fun m => by
    have hpos : (bookFlips w)[(letterWindow hW m).1].positive =
        flipPositive (letterPlace (bookWord w)[j].2 m) (bookWord w)[j].2 :=
      (congrArg (fun k : Fin (bookFlips w).length => (bookFlips w)[k.1].positive) (hwin m)).trans
        (Presentation.positive_letterFlip hj m)
    rw [← hpos]
    split_ifs with hp <;>
      exact B.isCouponOf _ (by simp [Cell.facePorts, hp]) (by simp [Cell.facePorts, hp])
  have harrow : ∀ m : Fin 9,
      Arrow.mk (B.diagram.colouring.coupon (B.couponEquiv (letterWindow hW m))) =
        Arrow.mk (letterCoupons f hj (letterPlace (bookWord w)[j].2 m)) := fun m => by
    have hplace : ∀ b, letterPlace b (letterPlace b m) = m := fun b => by
      cases b <;> simp [letterPlace]
    rw [B.coupon_eq, hwin m, letterCoupons]
    exact congrArg (fun x => Arrow.mk (f x))
      (Fin.ext (congrArg (fun q : Fin 9 => letterStart n j + q.val) (hplace _).symm))
  have hmid : ∀ i, 0 < i → i < 17 → (Pw i).height ∈ L := fun i _ _ => by
    simp only [Pw, hRf]
    exact hmem _ _
  have h0 : (Pw 0).height ∈ L := (hlow 8).symm ▸ hmem 8 false
  have h17 : (Pw 17).height ∈ L := (hhigh 0).symm ▸ hmem 0 true
  have hup : ∀ i, i < 17 → (Pw i).height < (Pw 17).height := fun i hi => by
    have key : ∀ m, i < m → m ≤ 17 → (Pw i).height < (Pw m).height := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => hlt i hi
      | succ m _ ih => exact fun h => (ih (by omega)).trans (hlt m (by omega))
    exact key 17 hi le_rfl
  suffices hval : HasSignedValue hθ B.diagram W L signedObj (Pw 0) (Pw 17)
      ((castIso signedObj (congrArg (rowWord X) (stageSlots_succ slotCol hj))).hom ≫
        letterOp θ X (bookWord w)[j] (stageSlots w slotCol j) (letterCoupons f hj)) from
    hfirst.trans_signed (hval.trans_block hlast h17 (Or.inr h0) htopmem hL (hup 0 (by norm_num))
      hlt₁) h0 hgapmem htopmem hL hlt₀ ((hup 0 (by norm_num)).trans hlt₁)
  refine hasSignedValue_letterOp (fun hb => ?_) (fun hb => ?_) _
  · have hp : ∀ m, letterPlace (bookWord w)[j].2 m = m := fun m => by rw [hb]; rfl
    refine hasBlockValue_letterPictureOf germ (fun m => B.couponEquiv (letterWindow hW m)) Pw hL
      (Or.inr h0) (Or.inr h17) hmid hlt (fun m => ?_) (fun m => ?_) (fun m => ?_) hlow hhigh
      (fun m => ?_) (fun m => ?_) (fun q => (hbetween q).1 hb)
    · have := hcut' m
      rwa [hp, hb] at this
    · have := hK' m
      rwa [hp, hb] at this
    · simpa [hp] using harrow m
    · simpa [hp, germ, hb, letterPlace] using (hwords m).1
    · simpa [hp, germ, hb, letterPlace] using (hwords m).2
  · have hp : ∀ m : Fin 9, letterPlace (bookWord w)[j].2 m.rev = m := fun m => by
      rw [hb]; exact Fin.rev_rev m
    have hrev : ∀ m : Fin 9, 16 - 2 * m.rev.val = 2 * m.val ∧
        17 - 2 * m.rev.val = 2 * m.val + 1 := fun m => by rw [Fin.val_rev]; omega
    refine hasBlockValue_letterPictureBackOf (fun m => germ m.rev)
      (fun m => B.couponEquiv (letterWindow hW m.rev)) Pw hL
      (Or.inr h0) (Or.inr h17) hmid hlt (fun m => ?_) (fun m => ?_) (fun m => ?_) (fun m => ?_)
      (fun m => ?_) (fun m => ?_) (fun m => ?_) (fun q => (hbetween q).2 hb)
    · have := hcut' m.rev
      rwa [hp, hb] at this
    · have := hK' m.rev
      rwa [hp, hb] at this
    · simpa [hp] using harrow m.rev
    · have := hlow m.rev
      rwa [(hrev m).1] at this
    · have := hhigh m.rev
      rwa [(hrev m).2] at this
    · simpa [hp, germ, hb, letterPlace] using (hwords m.rev).1
    · simpa [hp, germ, hb, letterPlace] using (hwords m.rev).2

end FieldTheoryResults.Orbifold

end
