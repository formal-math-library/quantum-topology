/-
The value of a line drawn round a row and crossing it twice.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleLoop
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.Staircase

/-!
# A loop round a row

A line that is born on the right of a row, crosses it to the left below a morphism of the row,
crosses it back above the morphism and dies on the right, is the loop round that morphism.

## Main definitions

* `FieldTheoryResults.Orbifold.cupOp`, `capOp`: a birth and a death of two letters on their word.

## Main results

* `FieldTheoryResults.Orbifold.closedBlocks_eq`: a word closed on its right.
* `FieldTheoryResults.Orbifold.loopBlocks_eq`: the two staircases closed to a loop.
* `FieldTheoryResults.Orbifold.planarValue_loop`: the value of such a drawing.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue)

universe z w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Words

variable {ι : Type z} {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)
  {a : ι → L} {t t' : L}

/-- **A birth of two letters** on their word. -/
def cupOp (η : 𝟙_ D ⟶ o t ⊗ o t') : listObj o [] ⟶ listObj o [t, t'] :=
  η ≫ o t ◁ (ρ_ (o t')).inv

/-- **A death of two letters** on their word. -/
def capOp (ev : o t ⊗ o t' ⟶ 𝟙_ D) : listObj o [t, t'] ⟶ listObj o [] :=
  o t ◁ (ρ_ (o t')).hom ≫ ev

/-- A block without letters on its right. -/
theorem blockOp_nil_right (pre : List L) {a b : List L} (f : listObj o a ⟶ listObj o b) :
    blockOp o pre f [] = (castIso o (congrArg (pre ++ ·) (List.append_nil a))).hom ≫
      (appIso o pre a).hom ≫ listObj o pre ◁ f ≫ (appIso o pre b).inv ≫
        (castIso o (congrArg (pre ++ ·) (List.append_nil b).symm)).hom := by
  have h : (appIso o a []).hom ≫ f ▷ listObj o [] ≫ (appIso o b []).inv =
      (castIso o (List.append_nil a)).hom ≫ f ≫ (castIso o (List.append_nil b).symm).hom := by
    have e : (appIso o b []).inv = (ρ_ _).hom ≫ (castIso o (List.append_nil b).symm).hom := by
      rw [← appIso_nil_right_inv o b]
      simp
    rw [appIso_nil_right, e]
    simp
  rw [blockOp, h, listWhiskerLeft_comp, listWhiskerLeft_comp, listWhiskerLeft_castIso,
    listWhiskerLeft_castIso, listWhiskerLeft_eq]
  simp only [Category.assoc]

/-- **A word closed on its right**: a birth, a morphism beside the second letter, a death. -/
theorem closedBlocks_eq (u v : List L) (η : 𝟙_ D ⟶ o t ⊗ o t') (ev : o t ⊗ o t' ⟶ 𝟙_ D)
    (G : listObj o (u ++ [t]) ⟶ listObj o (v ++ [t]))
    (e₀ : u = u ++ ([] ++ [])) (e₁ : u ++ ([t, t'] ++ []) = [] ++ ((u ++ [t]) ++ [t']))
    (e₂ : [] ++ ((v ++ [t]) ++ [t']) = v ++ ([t, t'] ++ [])) (e₃ : v ++ ([] ++ []) = v) :
    (castIso o e₀).hom ≫ blockOp o u (cupOp o η) [] ≫ (castIso o e₁).hom ≫
        blockOp o [] G [t'] ≫ (castIso o e₂).hom ≫ blockOp o v (capOp o ev) [] ≫
          (castIso o e₃).hom =
      (ρ_ (listObj o u)).inv ≫ listObj o u ◁ η ≫ (α_ _ _ _).inv ≫
        (listObj o u ◁ (ρ_ (o t)).inv ≫ (appIso o u [t]).inv ≫ G ≫ (appIso o v [t]).hom ≫
          listObj o v ◁ (ρ_ (o t)).hom) ▷ o t' ≫
        (α_ _ _ _).hom ≫ listObj o v ◁ ev ≫ (ρ_ (listObj o v)).hom := by
  have hu : (appIso o u []).hom =
      (castIso o (List.append_nil u)).hom ≫ (ρ_ _).inv := appIso_nil_right o u
  have hv : (appIso o v []).inv = (ρ_ _).hom ≫ (castIso o (List.append_nil v).symm).hom := by
    rw [← appIso_nil_right_inv o v]
    simp
  simp only [blockOp_nil_right, Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
  rw [show (appIso o u ([] : List L)).hom = _ from hu, hv]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc, castIso_refl,
    Iso.refl_hom, Category.id_comp, Category.comp_id]
  have eu := appIso_eq o u [t] [t']
  have ev' := appIso_eq o v [t] [t']
  change appIso o u [t, t'] = _ at eu
  change appIso o v [t, t'] = _ at ev'
  rw [eu, ev', blockOp_nil]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, castIso_inv,
    Category.assoc, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom, Category.id_comp,
    Iso.inv_hom_id_assoc, cupOp, capOp]
  simp only [appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv]
  monoidal

variable (a) (t)

/-- **The two staircases closed to a loop.** -/
theorem loopBlocks_eq (c : ∀ i, o (a i) ⊗ o t ⟶ o t ⊗ o (a i))
    (c' : ∀ i, o t ⊗ o (a i) ⟶ o (a i) ⊗ o t) (l : List ι) (w : o t ⟶ o t)
    (E : listObj o (l.map a) ⟶ listObj o (l.map a)) :
    listObj o (l.map a) ◁ (ρ_ (o t)).inv ≫ (appIso o (l.map a) [t]).inv ≫
        (listWhiskerLeft o (l.map a) (a := [t]) (b := [t])
            ((ρ_ (o t)).hom ≫ w ≫ (ρ_ (o t)).inv) ≫
          wordCrossing o a t c l ≫ o t ◁ E ≫ wordCrossingBar o a t c' l) ≫
        (appIso o (l.map a) [t]).hom ≫ listObj o (l.map a) ◁ (ρ_ (o t)).hom =
      listObj o (l.map a) ◁ w ≫ lineCrossing o a t c l ≫ o t ◁ E ≫
        lineCrossingBar o a t c' l := by
  rw [listWhiskerLeft_eq, wordCrossing_eq, wordCrossingBar_eq]
  simp

end Words

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) {ι : Type z} {a : ι → V × Bool} {T : V} {A B : Boundary V}

/-- **A loop round a row.**  When the pieces of a diagram between seven levels are, from the
bottom, a birth of the line on the right, a morphism `w` on it, the staircase to the left, the
morphism `f` of the row, the staircase back and the death on the right, the piece over all of them
is the loop round `f`. -/
theorem planarValue_loop (c : ∀ i, signedObj (a i) ⊗ T ⟶ T ⊗ signedObj (a i))
    (c' : ∀ i, T ⊗ signedObj (a i) ⟶ signedObj (a i) ⊗ T) (l : List ι) (w : T ⟶ T)
    (f : listObj signedObj (l.map a) ⟶ listObj signedObj (l.map a)) (E : Diagram A B)
    {z : Fin 7 → ℝ} (hz : StrictMono z) (h0 : 0 ≤ z 0) (h1 : z 6 ≤ 1)
    {X : Fin 7 → Boundary V} (hX : ∀ k, (X k).IsCentred)
    (hcut : ∀ k, E.toSurface.IsCut (z k) ∧
      (X k).toSurface.IsSection E.toSurface.figure (z k))
    (hend : (X 0).colWord = l.map a ∧ (X 6).colWord = l.map a)
    (hcup : (X 1).colWord = l.map a ++ [(T, true), (T, false)] ∧
      (X 5).colWord = l.map a ++ [(T, true), (T, false)])
    (hmid : (X 2).colWord = (l.map a ++ [(T, true)]) ++ [(T, false)] ∧
      (X 3).colWord = ((T, true) :: l.map a) ++ [(T, false)] ∧
      (X 4).colWord = ((T, true) :: l.map a) ++ [(T, false)])
    (h₀ : ∀ P : Diagram (X 0) (X 1), IsPiece P E (z 0) (z 1) →
      planarValue hθ P (hX 0) (hX 1) = (castIso signedObj (by simp [hend.1])).hom ≫
        blockOp signedObj (l.map a) (cupOp signedObj (t := (T, true)) (t' := (T, false))
          (η_ T (Tᘁ : V))) [] ≫ (castIso signedObj (by simp [hcup.1])).hom)
    (h₁ : ∀ P : Diagram (X 1) (X 2), IsPiece P E (z 1) (z 2) →
      planarValue hθ P (hX 1) (hX 2) = (castIso signedObj (by simp [hcup.1])).hom ≫
        blockOp signedObj (l.map a) (a := [(T, true)]) (b := [(T, true)])
          ((ρ_ T).hom ≫ w ≫ (ρ_ T).inv) [(T, false)] ≫
            (castIso signedObj (by simp [hmid.1])).hom)
    (h₂ : ∀ P : Diagram (X 2) (X 3), IsPiece P E (z 2) (z 3) →
      planarValue hθ P (hX 2) (hX 3) = (castIso signedObj (by simp [hmid.1])).hom ≫
        blockOp signedObj [] (wordCrossing signedObj a (T, true) c l) [(T, false)] ≫
          (castIso signedObj (by simp [hmid.2.1])).hom)
    (h₃ : ∀ P : Diagram (X 3) (X 4), IsPiece P E (z 3) (z 4) →
      planarValue hθ P (hX 3) (hX 4) = (castIso signedObj (by simp [hmid.2.1])).hom ≫
        blockOp signedObj [(T, true)] f [(T, false)] ≫
          (castIso signedObj (by simp [hmid.2.2])).hom)
    (h₄ : ∀ P : Diagram (X 4) (X 5), IsPiece P E (z 4) (z 5) →
      planarValue hθ P (hX 4) (hX 5) = (castIso signedObj (by simp [hmid.2.2])).hom ≫
        blockOp signedObj [] (wordCrossingBar signedObj a (T, true) c' l) [(T, false)] ≫
          (castIso signedObj (by simp [hcup.2])).hom)
    (h₅ : ∀ P : Diagram (X 5) (X 6), IsPiece P E (z 5) (z 6) →
      planarValue hθ P (hX 5) (hX 6) = (castIso signedObj (by simp [hcup.2])).hom ≫
        blockOp signedObj (l.map a) (capOp signedObj (t := (T, true)) (t' := (T, false))
          (DefectTQFT.evaluationTwisted θ T)) [] ≫ (castIso signedObj (by simp [hend.2])).hom)
    (P : Diagram (X 0) (X 6)) (hP : IsPiece P E (z 0) (z 6)) :
    planarValue hθ P (hX 0) (hX 6) = (castIso signedObj hend.1).hom ≫
      DefectTQFT.loop θ (listObj signedObj (l.map a) ◁ w ≫ lineCrossing signedObj a (T, true) c l ≫
        T ◁ f ≫ lineCrossingBar signedObj a (T, true) c' l) ≫
      (castIso signedObj hend.2.symm).hom := by
  have hlt : ∀ {i j : Fin 7}, i < j → z i < z j := fun h => hz h
  have lo : ∀ k : Fin 7, 0 ≤ z k := fun k => h0.trans (hz.monotone (Fin.zero_le k))
  have hi : ∀ k : Fin 7, z k ≤ 1 := fun k => (hz.monotone (Fin.le_last k)).trans h1
  have glue : ∀ {i j k : Fin 7}, i < j → j < k →
      ∀ {φ : listObj signedObj (X i).colWord ⟶ listObj signedObj (X j).colWord}
        {ψ : listObj signedObj (X j).colWord ⟶ listObj signedObj (X k).colWord},
      (∀ Q : Diagram (X i) (X j), IsPiece Q E (z i) (z j) → planarValue hθ Q (hX i) (hX j) = φ) →
      (∀ Q : Diagram (X j) (X k), IsPiece Q E (z j) (z k) → planarValue hθ Q (hX j) (hX k) = ψ) →
      ∀ Q : Diagram (X i) (X k), IsPiece Q E (z i) (z k) →
        planarValue hθ Q (hX i) (hX k) = φ ≫ ψ :=
    fun hij hjk _ _ hφ hψ Q hQ => planarValue_of_cuts hθ (lo _) (hlt hij) (hlt hjk) (hi _)
      (hcut _).1 (hcut _).1 (hcut _).1 (hX _) (hX _) (hX _) (hcut _).2 (hcut _).2 (hcut _).2
      hφ hψ hQ
  rw [glue (show (0 : Fin 7) < 5 by decide) (show (5 : Fin 7) < 6 by decide)
    (glue (show (0 : Fin 7) < 4 by decide) (show (4 : Fin 7) < 5 by decide)
      (glue (show (0 : Fin 7) < 3 by decide) (show (3 : Fin 7) < 4 by decide)
        (glue (show (0 : Fin 7) < 2 by decide) (show (2 : Fin 7) < 3 by decide)
          (glue (show (0 : Fin 7) < 1 by decide) (show (1 : Fin 7) < 2 by decide) h₀ h₁) h₂) h₃)
      h₄) h₅ P hP]
  have hG := loopBlocks_eq signedObj a (T, true) c c' l w f
  have hclosed := closedBlocks_eq signedObj (t := (T, true)) (t' := (T, false)) (l.map a)
    (l.map a) (η_ T (Tᘁ : V)) (DefectTQFT.evaluationTwisted θ T)
    (listWhiskerLeft signedObj (l.map a) (a := [(T, true)]) (b := [(T, true)])
        ((ρ_ T).hom ≫ w ≫ (ρ_ T).inv) ≫
      wordCrossing signedObj a (T, true) c l ≫ T ◁ f ≫
        wordCrossingBar signedObj a (T, true) c' l)
    (by simp) (by simp) (by simp) (by simp)
  rw [DefectTQFT.loop]
  erw [← hG]
  refine Eq.trans ?_ (congrArg (fun F => (castIso signedObj hend.1).hom ≫ F ≫
    (castIso signedObj hend.2.symm).hom) hclosed)
  rw [blockOp_comp, blockOp_comp]
  erw [blockOp_comp signedObj [] (a := (T, true) :: l.map a) (b := (T, true) :: l.map a)
    (c := l.map a ++ [(T, true)]) (T ◁ f) (wordCrossingBar signedObj a (T, true) c' l)]
  erw [blockOp_listWhiskerLeft]
  erw [show blockOp signedObj [] (a := (T, true) :: l.map a) (b := (T, true) :: l.map a) (T ◁ f)
      [(T, false)] = _ from blockOp_listWhiskerLeft signedObj [(T, true)] f [(T, false)]]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

end FieldTheoryResults.Orbifold

end
