/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.LetterLevels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterBook

/-!
# The values of the letters of an open book on its screen

For one bound on the slack of the moves every letter of a labelled open book has, between the rows
at the highest level of its first window and of that of the next letter, or the bottom of the
cube, the picture of the letter between the stages before and after it.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_letterSlack`: the values, for a small slack.
-/

open Set CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB RibbonGraphB.Diagram
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.BookPicture (Strand letterRow)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene IsWindowCut
  WindowPlan shownPlaque leaves facePorts HasPlannedLines letterWindow letterPlace windowPlan
  exists_letterBandSlack)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering bookFlips bookWord bookSchedule rowTable
  staticFlips letterStart letterStrand windowStep pictureRow expandStrand PageStrand
  outerRow between_braidList betweenBack_braidList)
open DefectTQFT.BookPage (letterCode IsCrossing labelObj letterPictureMap rimOf)
open TangleB.RibbonCat (signedObj)
open ReshetikhinTuraev (Component)
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

attribute [local instance] DefectTQFT.GModular.neutralBraided TensorCat.Grading.componentRigid

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)}
  {k : Type w''} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C)

local instance letterPivotal : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

/-- The word of a book splits at each of its letters. -/
theorem bookWord_split {j : ℕ} (hj : j < (bookWord w).length) :
    bookWord w = (bookWord w).take j ++ (bookWord w)[j] :: (bookWord w).drop (j + 1) := by
  rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]

/-- The flips of a letter are numbered after those at rest and of the letters before it. -/
theorem letterStart_eq {j : ℕ} (hj : j < (bookWord w).length) (m : ℕ) :
    (staticFlips n).length + (9 * ((bookWord w).take j).length + m) = letterStart n j + m := by
  rw [Stages.letterStart, List.length_take, min_eq_left hj.le, add_assoc]

/-- The first flip of a letter is a flip of the book. -/
theorem letterStart_lt {j : ℕ} (hj : j < (bookWord w).length) :
    letterStart n j < (bookFlips w).length := by
  have := Stages.letterStart_le (n := n) (w := w) (Nat.succ_le_of_lt hj)
  simp only [Stages.letterStart] at this ⊢
  omega

variable (c : ∀ g, (S.grading.component g).FullSubcategory)
  (hθ : TensorCat.IsRibbon
    (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality))

-- Many arguments of a large type are unified with those of the bands and germs.
set_option maxHeartbeats 400000 in
/-- **The values of the letters of a book**, for one bound on the slack of its moves: between rows
at the highest levels of the first windows of a letter and of the next one, or at the bottom of
the cube under the last letter, the slab has the picture of the letter. -/
theorem exists_letterSlack (w : List (Fin (n - 1) × Bool)) :
    ∃ δ > 0, ∀ {t : Fin n → G} {d : Component w → G} (P : Presentation φ w t d o g)
      {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
      (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h)
      {ρ : PathDegree M G} {B B' : Set M} (hB : B = ∅) {e : M ≃ₜ M} (he : e '' B = B'),
      (∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
        e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) =
          ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) →
      ∀ (hρ : P.IsRowLabelled ρ t d) (Y : Component w → (S.grading.component 1).FullSubcategory)
        (obj : Component w → C) (hobj : ∀ a, S.grading.component 1 (obj a)),
      (∀ a, signedObj (Y a, false) = ⟨obj a, hobj a⟩) →
      ∀ {s : BookShears w} {slack : ℝ} (M' : BookChoices s slack), slack ≤ δ →
      ∀ (E : BookScene M') {A A' : Boundary (S.grading.component 1).FullSubcategory}
        {Dg : Diagram A A'} (Q : Dg.ShowsPieces E.curve), Dg.IsFrontPicture →
        (∀ r, Dg.graph.dir r = true) →
      ∀ {K : Fin (bookFlips w).length ≃ Fin Dg.graph.coupons},
      let Dd := (ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
        fun h => h
      (∀ p, Q.forward p =
          Sum.elim (fun a => leaves (bookFlips w)[a.1.1] a.2) (fun _ => false) p ∧
        Dg.colouring.ribbon (Q.ribbon p) =
          Sum.elim (fun a => Dd.obj (a.1, a.2)) (fun i => Y (Component.mk w i)) p) →
      (∀ m, Dg.plaque (K m) = shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time)
          (bookFlips w) M'.straighten E.map m ∧
        Arrow.mk (Dg.colouring.coupon (K m)) = Arrow.mk (Dd.coupon m) ∧
        ∀ top, Dg.graph.legs (K m) top = (facePorts (bookFlips w)[m.1].positive top).map
          fun i => (Q.ribbon (Sum.inl (m, i)), !top)) →
      ∀ {Pl : Fin (bookFlips w).length → WindowPlan}
        {Gm : Fin (bookFlips w).length → Dg.StagedGerm}
        (hG : ∀ m, E.IsGermOf Q m (Pl m) (Gm m)),
      (∀ m, HasPlannedLines (s.forms m) (s.line m) (Pl m)) →
      ∀ {W : Finset (ℝ × ℝ)},
      (∀ m, IsWindowCut (Gm m) (Pl m) W (BookScene.germLevels hG).levels) →
      ∀ (R : ℕ → Dg.Row), (R (bookWord w).length).height = 0 →
      (∀ j (hj : j < (bookWord w).length),
        (R j).height = (BookScene.germLevels hG).level ⟨letterStart n j, letterStart_lt hj⟩ 11) →
      ∀ j (hj : j < (bookWord w).length)
        (hc : IsCrossing d (rimOf (P.rowEdge hh ρ)) (letterCode (bookWord w)[j])
          (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1))),
        HasSignedValue hθ Dg W (BookScene.germLevels hG).levels (labelObj S) (R (j + 1)) (R j)
          (letterPictureMap S c d obj hobj (rimOf (P.rowEdge hh ρ))
            (letterCode (bookWord w)[j]) (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1))
            (P.isRow_stageRow hh hρ j) (P.isRow_stageRow hh hρ (j + 1)) hc) := by
  classical
  choose δ hδ hbands using fun j : Fin (bookWord w).length =>
    exists_letterBandSlack (C' := (S.grading.component 1).FullSubcategory) (hθ := hθ)
      (bookWord_split j.isLt)
  rcases isEmpty_or_nonempty (Fin (bookWord w).length) with h0 | h0
  · exact ⟨1, one_pos, fun {t d} P {Cs h} hh {ρ B B'} hB {e} he _ hρ Y obj hobj _ {s slack} M' _
      E {A A' Dg} Q _ _ {K} Dd _ _ {Pl Gm} hG _ {W} _ R _ j hj => (h0.false ⟨j, hj⟩).elim⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun j _ => hδ j, ?_⟩
  intro t d P Cs h hh ρ B B' hB e he hfix hρ Y obj hobj hY s slack M' hslack E A A' Dg Q hD hdir
    K Dd hpiece hcoupon Pl Gm hG hplans W hcut R hbot hR j hj hc
  have hW := bookWord_split (w := w) hj
  set u' := (bookWord w).take j with hu'
  set v' := (bookWord w).drop (j + 1) with hv'
  set a' := (bookWord w)[j] with ha'
  let colour := ((bookLayering w).withHeights hh).colour fun p => Dd.obj p
  let slotCol : Fin n → (S.grading.component 1).FullSubcategory := fun i => Y (Component.mk w i)
  let Ew := P.windowFactors hh ρ hB he S c hj (Presentation.slotFactor S Y j)
  have hlabel : ∀ p, Dg.graph.dir (Q.ribbon p) =
      (Sum.elim (fun a => leaves (bookFlips w)[a.1.1] a.2) (fun _ => false) p == Q.forward p) ∧
    Dg.colouring.ribbon (Q.ribbon p) =
      Sum.elim (fun a => Dd.obj (a.1, a.2)) slotCol p := fun p =>
    ⟨by rw [hdir, (hpiece p).1]; simp, (hpiece p).2⟩
  have hlo : ∀ (K' : ℕ) (m : Fin (bookFlips w).length) b, K' ≤ m.1 →
      (∀ p (hp : p < (bookFlips w).length) b', K' ≤ p → p < m.1 →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      Dd.obj (m, lowerFace (bookFlips w)[m.1].order b) =
        colour K' ((bookFlips w)[m.1].pair b) := fun K' m b hK h' =>
    ((bookLayering w).withHeights hh).colour_lowerFace _ K' m b hK h'
  have hhi : ∀ (K' : ℕ) (m : Fin (bookFlips w).length) b, m.1 < K' →
      K' ≤ (bookFlips w).length →
      (∀ p (hp : p < (bookFlips w).length) b', m.1 < p → p < K' →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      Dd.obj (m, upperFace (bookFlips w)[m.1].order b) =
        colour K' ((bookFlips w)[m.1].pair b) := fun K' m b hK _ h' =>
    ((bookLayering w).withHeights hh).colour_upperFace _
      (fun a => (Dd.obj_mate a _ rfl).symm) K' m b hK h'
  have hE : ∀ (m : Fin 10), ∀ y ∈ pictureRow (windowStep a'.2 m),
      (expandStrand a' m y).map (fun z => Cell.stageLabel w colour slotCol (fun _ => false)
        ((staticFlips n).length + (9 * u'.length + m.1)) ((letterStrand u').symm z)) = Ew y :=
    fun m y hy => by
      rw [letterStart_eq hj]
      exact P.map_stageFactor hh hB he S c hj Y hfix hρ m hy
  obtain ⟨β, hβ⟩ : ∃ β : ∀ (q : Fin 9) (side : Bool), Bool ⊕ Cell.LetterOther a' q → Dg.Branch,
      ∀ q side, E.IsLetterBand hθ Q Ew hW q side (β q side) := by
    have := hbands ⟨j, hj⟩ M' (hslack.trans (Finset.inf'_le _ (Finset.mem_univ _))) E Q
      hD.annular (fun m => ⟨_, hplans m⟩) (K := K) K.surjective (fun m => (hcoupon m).1) colour
      (fun m i => Dd.obj (m, i)) hlo hhi slotCol (fun _ => false) hlabel hE
    choose β hβ using this
    exact ⟨β, hβ⟩
  set L := (BookScene.germLevels hG).levels with hLdef
  have hL : L ⊆ Ioo 0 1 := (BookScene.germLevels hG).levels_subset
  let germ : Fin 9 → Dg.StagedGerm := fun m => Gm (letterWindow hW m)
  -- the rows at the ends of the bands of the germs
  choose Rf hRf using fun (q : Fin 9) (σ : Bool) => (hG (letterWindow hW q)).planned.exists_row
    (hG _).plan.crossing_even (hG _).cores (hG _).plan.hasRows σ (Nat.zero_le 4)
  let Pw : ℕ → Dg.Row := fun i => Rf ⟨8 - i / 2, by omega⟩ (decide (i % 2 = 1))
  have hlow : ∀ m : Fin 9, (Pw (16 - 2 * m.val)).height = (germ m).rowHeight false 0 := fun m => by
    have h₁ : (⟨8 - (16 - 2 * m.val) / 2, by omega⟩ : Fin 9) = m := Fin.ext (by dsimp; omega)
    have h₂ : decide ((16 - 2 * m.val) % 2 = 1) = false := by simp; omega
    simp only [Pw, h₁, h₂, hRf, germ]
  have hhigh : ∀ m : Fin 9, (Pw (17 - 2 * m.val)).height = (germ m).rowHeight true 0 := fun m => by
    have h₁ : (⟨8 - (17 - 2 * m.val) / 2, by omega⟩ : Fin 9) = m := Fin.ext (by dsimp; omega)
    have h₂ : decide ((17 - 2 * m.val) % 2 = 1) = true := by simp; omega
    simp only [Pw, h₁, h₂, hRf, germ]
  have hmem : ∀ q σ, (germ q).rowHeight σ 0 ∈ L := fun q σ => (hcut _).level_mem σ 0 (Nat.zero_le 4)
  have hwinlt : ∀ q q' : Fin 9, q < q' → letterWindow hW q < letterWindow hW q' := fun q q' hq => by
    simp only [letterWindow, Fin.lt_def] at hq ⊢
    omega
  have hfirstLevel : (BookScene.germLevels hG).level ⟨letterStart n j, letterStart_lt hj⟩ 11 =
      E.outerLevel hW 0 false := by
    rw [outerLevel_false hG hW 0]
    congr 1
    ext
    exact ((letterStart_eq hj 0).trans (Nat.add_zero _)).symm
  -- what lies under the last band of the letter
  have hgap : (R (j + 1)).height < E.outerLevel hW 8 true ∧
      (R (j + 1)).height ∈ insert 0 L ∧
      ∀ R' : Dg.Row, R'.height = E.outerLevel hW 8 true →
        HasBlockValue hθ Dg W L Ew (R (j + 1)) R'
          (braidTo (blockObj Ew) [] (m := outerRow a'.2 8 true) rfl) := by
    by_cases hnext : j + 1 < (bookWord w).length
    · have hv : v' = (bookWord w)[j + 1] :: (bookWord w).drop (j + 1 + 1) :=
        List.drop_eq_getElem_cons hnext
      have hk : letterStart n (j + 1) = (staticFlips n).length + (9 * u'.length + 9) := by
        rw [letterStart_eq hj, Stages.letterStart, Stages.letterStart]
        omega
      obtain ⟨hlt, hval⟩ := hasBlockValue_underLetter_next E hG hD.annular K.surjective
        (fun m => (hcoupon m).1) colour (fun m i => Dd.obj (m, i)) hlo hhi slotCol
        (fun _ => false) hlabel (hW.trans (by rw [hv])) hE
        (k := ⟨letterStart n (j + 1), letterStart_lt hnext⟩) hk (hR (j + 1) hnext)
      refine ⟨hlt, Or.inr ?_, fun R' hR' => hval W L R' hR'⟩
      rw [hR (j + 1) hnext]
      exact BookLevels.level_mem_levels _ _ _
    · have hlast : j + 1 = (bookWord w).length := by omega
      have hW' : bookWord w = u' ++ [a'] := by
        refine hW.trans ?_
        rw [hv', List.drop_eq_nil_of_le (by omega)]
      obtain ⟨hlt, hval⟩ := hasBlockValue_underLetter_last E hD.annular K.surjective
        (fun m => (hcoupon m).1) colour (fun m i => Dd.obj (m, i)) hlo hhi slotCol
        (fun _ => false) hlabel hW' hE hbot
      rw [hlast]
      exact ⟨hlt, Or.inl hbot, fun R' hR' => hval W L R' hR'⟩
  obtain ⟨hgaplt, hgapmem, hgapval⟩ := hgap
  have hout : E.outerLevel hW 8 true ∈ L := by
    rw [outerLevel_true hG hW 8]
    exact BookLevels.level_mem_levels _ _ _
  have htopmem : (R j).height ∈ insert 1 L :=
    Or.inr (by rw [hR j hj]; exact BookLevels.level_mem_levels _ _ _)
  have e8 : (Pw 0).height = E.edgeLevel hW 8 true := (hlow 8).trans (edgeLevel_eq hG hW 8 true).symm
  have e0 : (Pw 17).height = E.edgeLevel hW 0 false :=
    (hhigh 0).trans (edgeLevel_eq hG hW 0 false).symm
  have hfirst := hasBlockValue_letterFirst hW (hβ 8 true) hL hout hgaplt e8 hgapmem
    (Or.inr (by rw [e8, edgeLevel_eq hG hW 8 true]; exact hmem 8 _)) hgapval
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
      exact rowHeight_false_lt_true hG _
    · have h₁ := hhigh ⟨8 - p, by omega⟩
      have h₂ := hlow ⟨7 - p, by omega⟩
      rw [show 17 - 2 * (8 - p) = 2 * p + 1 by omega] at h₁
      rw [show 16 - 2 * (7 - p) = 2 * p + 1 + 1 by omega] at h₂
      rw [h₁, h₂]
      exact rowHeight_true_lt_false hG (hwinlt _ _ (Fin.lt_def.2 (by dsimp; omega)))
  have hbetween : ∀ q : Fin 8,
      (a'.2 = false → HasBlockValue hθ Dg W L Ew (Pw (15 - 2 * q)) (Pw (16 - 2 * q))
        (braidTo (blockObj Ew) _ (between_braidList q))) ∧
      (a'.2 = true → HasBlockValue hθ Dg W L Ew (Pw (15 - 2 * q)) (Pw (16 - 2 * q))
        (braidTo (blockObj Ew) _ (betweenBack_braidList q))) := fun q => by
    have h₁ : (Pw (15 - 2 * q)).height = E.edgeLevel hW q.succ false := by
      have := hhigh q.succ
      rw [Fin.val_succ, show 17 - 2 * (q.val + 1) = 15 - 2 * q.val by omega] at this
      rw [this, edgeLevel_eq hG hW q.succ false]
      rfl
    have h₂ : (Pw (16 - 2 * q)).height = E.edgeLevel hW q.castSucc true :=
      (hlow q.castSucc).trans (edgeLevel_eq hG hW q.castSucc true).symm
    refine E.hasBlockValue_letterBetween Q hD.annular (K := K) K.surjective
      (fun m => (hcoupon m).1) colour (fun m i => Dd.obj (m, i)) hlo hhi slotCol (fun _ => false)
      hlabel hW hE q (hβ q.succ false) (hβ q.castSucc true) hL ?_ ?_ h₁ h₂ ?_ ?_
    · rw [outerLevel_false hG hW]; exact BookLevels.level_mem_levels _ _ _
    · rw [outerLevel_true hG hW]; exact BookLevels.level_mem_levels _ _ _
    · rw [h₁, edgeLevel_eq hG hW]; exact Or.inr (hmem _ _)
    · rw [h₂, edgeLevel_eq hG hW]; exact Or.inr (hmem _ _)
  have hwin : ∀ m : Fin 9, letterWindow hW m =
      ⟨letterStart n j + m, Presentation.letterFlip_lt hj m⟩ := fun m => Fin.ext (letterStart_eq hj m)
  have hwords := fun m => germWords_of_band hG hW m (hβ m true)
  refine P.hasSignedValue_bookLetter hh hB he S c hj Y hfix hρ hY germ
    (fun m => K (letterWindow hW m)) Pw hL hlow hhigh hlt hgapmem htopmem hlt₀ hlt₁
    (fun m => ?_) (fun m => ?_) (fun m => ?_) (fun m => (hwords m).1) (fun m => (hwords m).2)
    (fun hb q => (hbetween q).1 hb) (fun hb q => (hbetween q).2 hb) hfirst hlast hc
  · have := hcut (letterWindow hW m)
    rwa [(hG _).plan.eq_letter hW rfl] at this
  · intro flip col
    have hco := fun {a b c d : Fin 4} => BookScene.isCouponOf hG
      (fun p => (hpiece (Sum.inl p)).1) (fun m => (hcoupon m).1) (fun m => (hcoupon m).2.2) hD hdir
      (letterWindow hW m) (col := col) (a := a) (b := b) (c := c) (d := d)
      (fun i => by rw [(hpiece _).2]; simp [col, flip, hwin m, Dd])
    have hflip : letterWindow hW m = flip := hwin m
    show if (bookFlips w)[flip.val].positive then _ else _
    split_ifs with hp <;> rw [← hflip] at hp <;>
      exact hco (by simp [facePorts, hp]) (by simp [facePorts, hp])
  · rw [(hcoupon _).2.1, hwin m]
    rfl

end FieldTheoryResults.SurgeryHQFT

end
