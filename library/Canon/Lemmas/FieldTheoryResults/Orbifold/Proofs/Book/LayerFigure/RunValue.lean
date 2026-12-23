/-
The value of a loop of two runs round a block of a row.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LoopValue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.SlabStairs

/-!
# Two runs round a block

Below a block a line is born on the right and runs to the left across the row, above it the line
runs back and dies on the right.  In a front picture such a run is a turn and a staircase, and
when the pieces below, at and above the block have these values the whole is the loop round the
morphism of the block.

## Main results

* `FieldTheoryResults.Orbifold.hasSlabValue_cupStairs`, `FieldTheoryResults.Orbifold.hasSlabValue_stairsCap`: the runs.
* `FieldTheoryResults.Orbifold.planarValue_eq_of_hasSlabValue`: the value of a piece that is a front picture.
* `FieldTheoryResults.Orbifold.planarValue_loopRuns`: the loop.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB RibbonGraphB.Diagram
open TangleB.RibbonCat (signedObj valuation)
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue)
open DefectTQFT.SurgeryHQFT (cupSlab capSlab cupPair capPair)

universe z v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- The birth of a line and of its dual is the coevaluation. -/
theorem cupPair_true (θ : 𝟭 V ≅ 𝟭 V) (X : V) :
    (cupPair θ X true : 𝟙_ V ⟶ X ⊗ (Xᘁ : V)) = η_ X (Xᘁ : V) :=
  rfl

/-- The death of a line and of its dual is the twisted evaluation. -/
theorem capPair_false (θ : 𝟭 V ≅ 𝟭 V) (X : V) :
    (capPair θ X false : X ⊗ (Xᘁ : V) ⟶ 𝟙_ V) = DefectTQFT.evaluationTwisted θ X :=
  rfl


/-- A turn below is a birth of two letters on its block. -/
theorem cupSlab_eq_blockOp (l : List (V × Bool)) (X : V) (d : Bool) (r : List (V × Bool)) :
    cupSlab θ l X d r =
      blockOp signedObj l (cupOp signedObj (t := (X, d)) (t' := (X, !d)) (cupPair θ X d)) r :=
  rfl

/-- A turn above is a death of two letters on its block. -/
theorem capSlab_eq_blockOp (l : List (V × Bool)) (X : V) (d : Bool) (r : List (V × Bool)) :
    capSlab θ l X d r =
      blockOp signedObj l (capOp signedObj (t := (X, !d)) (t' := (X, d)) (capPair θ X d)) r :=
  rfl

variable [Preadditive V] [MonoidalPreadditive V] {hθ : TensorCat.IsRibbon θ} {ι : Type z}
  {a : ι → V × Bool} {T : V} {A B : Boundary V} {D : Diagram A B} {W : Finset (ℝ × ℝ)} {L : Set ℝ}

/-- **The lower run**: a birth on the right and the staircase to the left. -/
theorem hasSlabValue_cupStairs
    (c : ∀ i, signedObj (a i) ⊗ T ⟶ T ⊗ signedObj (a i)) (hL : L ⊆ Ioo 0 1) {l : List ι}
    (hl : l ≠ []) {P : D.Row} {R : ℕ → D.Row} (hP : P.height ∈ insert 0 L)
    (hn : (R l.length).height ∈ L) (h0 : (R 0).height ∈ insert 1 L)
    (hmid : ∀ k, 0 < k → k < l.length → (R k).height ∈ L)
    (hPn : P.height < (R l.length).height)
    (hlt : ∀ k < l.length, (R (k + 1)).height < (R k).height)
    (hcup : ∃ (e : P.word = l.map a ++ ([] ++ []))
      (e' : l.map a ++ ([(T, true), (T, false)] ++ []) = (R l.length).word),
      HasSlabValue hθ D W L P (R l.length) ((castIso signedObj e).hom ≫
        blockOp signedObj (l.map a) (cupOp signedObj (t := (T, true)) (t' := (T, false))
          (η_ T (Tᘁ : V))) [] ≫ (castIso signedObj e').hom))
    (hv : ∀ k (hk : k < l.length),
      ∃ (e : (R (k + 1)).word = (l.take k).map a ++
          ([a l[k], (T, true)] ++ ((l.drop (k + 1)).map a ++ [(T, false)])))
        (e' : (l.take k).map a ++ ([(T, true), a l[k]] ++
          ((l.drop (k + 1)).map a ++ [(T, false)])) = (R k).word),
        HasSlabValue hθ D W L (R (k + 1)) (R k) ((castIso signedObj e).hom ≫
          blockOp signedObj ((l.take k).map a) (pairOp signedObj (c l[k]))
            ((l.drop (k + 1)).map a ++ [(T, false)]) ≫ (castIso signedObj e').hom))
    (e : P.word = l.map a ++ ([] ++ []))
    (e' : [] ++ (((T, true) :: l.map a) ++ [(T, false)]) = (R 0).word) :
    HasSlabValue hθ D W L P (R 0) ((castIso signedObj e).hom ≫
      blockOp signedObj (l.map a) (cupOp signedObj (t := (T, true)) (t' := (T, false))
        (η_ T (Tᘁ : V))) [] ≫ (castIso signedObj (by simp)).hom ≫
      blockOp signedObj [] (wordCrossing signedObj a (T, true) c l) [(T, false)] ≫
        (castIso signedObj e').hom) := by
  obtain ⟨f, f', hf⟩ := hcup
  have hs := hasSlabValue_stairs (t := (T, true)) c [(T, false)] hL l hl [] (R := R)
    (mem_insert_of_mem _ hn) h0 hmid hlt (fun k hk => by
      obtain ⟨g, g', hg⟩ := hv k hk
      exact ⟨g, g', hg⟩) (f'.symm.trans (by simp)) e'
  have hdown : ∀ k, 1 ≤ k → k ≤ l.length → (R k).height < (R 0).height := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun hk => hlt 0 hk
    | succ k _ ih => exact fun hk => (hlt k hk).trans (ih (by omega))
  have h := hf.trans hs hn hP h0 hL hPn
    (hdown l.length (List.length_pos_iff.2 hl) le_rfl)
  simpa only [Category.assoc, castIso_hom_trans_assoc] using h

/-- **The upper run**: the staircase to the right and a death there. -/
theorem hasSlabValue_stairsCap
    (c : ∀ i, T ⊗ signedObj (a i) ⟶ signedObj (a i) ⊗ T) (hL : L ⊆ Ioo 0 1) {l : List ι}
    (hl : l ≠ []) {Q : D.Row} {R : ℕ → D.Row} (h0 : (R 0).height ∈ insert 0 L)
    (hn : (R l.length).height ∈ L) (hQ : Q.height ∈ insert 1 L)
    (hmid : ∀ k, 0 < k → k < l.length → (R k).height ∈ L)
    (hnQ : (R l.length).height < Q.height)
    (hlt : ∀ k < l.length, (R k).height < (R (k + 1)).height)
    (hv : ∀ k (hk : k < l.length),
      ∃ (e : (R k).word = (l.take k).map a ++
          ([(T, true), a l[k]] ++ ((l.drop (k + 1)).map a ++ [(T, false)])))
        (e' : (l.take k).map a ++ ([a l[k], (T, true)] ++
          ((l.drop (k + 1)).map a ++ [(T, false)])) = (R (k + 1)).word),
        HasSlabValue hθ D W L (R k) (R (k + 1)) ((castIso signedObj e).hom ≫
          blockOp signedObj ((l.take k).map a) (pairOp signedObj (x := (T, true)) (y := a l[k])
            (x' := a l[k]) (y' := (T, true)) (c l[k]))
            ((l.drop (k + 1)).map a ++ [(T, false)]) ≫ (castIso signedObj e').hom))
    (hcap : ∃ (e : (R l.length).word = l.map a ++ ([(T, true), (T, false)] ++ []))
      (e' : l.map a ++ ([] ++ []) = Q.word),
      HasSlabValue hθ D W L (R l.length) Q ((castIso signedObj e).hom ≫
        blockOp signedObj (l.map a) (capOp signedObj (t := (T, true)) (t' := (T, false))
          (DefectTQFT.evaluationTwisted θ T)) [] ≫ (castIso signedObj e').hom))
    (e : (R 0).word = [] ++ (((T, true) :: l.map a) ++ [(T, false)]))
    (e' : l.map a ++ ([] ++ []) = Q.word) :
    HasSlabValue hθ D W L (R 0) Q ((castIso signedObj e).hom ≫
      blockOp signedObj [] (wordCrossingBar signedObj a (T, true) c l) [(T, false)] ≫
      (castIso signedObj (by simp)).hom ≫
      blockOp signedObj (l.map a) (capOp signedObj (t := (T, true)) (t' := (T, false))
        (DefectTQFT.evaluationTwisted θ T)) [] ≫ (castIso signedObj e').hom) := by
  obtain ⟨f, f', hf⟩ := hcap
  have hs := hasSlabValue_stairsBar (t := (T, true)) c [(T, false)] hL l hl [] (R := R)
    h0 (mem_insert_of_mem _ hn) hmid hlt (fun k hk => by
      obtain ⟨g, g', hg⟩ := hv k hk
      exact ⟨g, g', hg⟩) e (Eq.trans (by simp) f.symm)
  have hup : ∀ k, 1 ≤ k → k ≤ l.length → (R 0).height < (R k).height := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun hk => hlt 0 hk
    | succ k _ ih => exact fun hk => (ih (by omega)).trans (hlt k hk)
  have h := hs.trans hf hn h0 hQ hL (hup l.length (List.length_pos_iff.2 hl) le_rfl) hnQ
  simpa only [Category.assoc, castIso_hom_trans_assoc] using h

/-- **A piece that is a front picture** has as value the slab value between its ends. -/
theorem planarValue_eq_of_hasSlabValue (hD : D.IsFrontPicture) (hA : A.IsCentred)
    (hB : B.IsCentred) (hfront : D.IsFramedToViewer)
    (hdouble : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        ∃ w ∈ W, (D.strand r s).2.2 ∈ Ioo w.1 w.2)
    (hL : L.Finite) (hL01 : L ⊆ Ioo 0 1) (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L → (deriv (D.strand r) s).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ L) {P Q : D.Row}
    (hP : P.height = 0) (hQ : Q.height = 1)
    {f : listObj signedObj P.word ⟶ listObj signedObj Q.word}
    (hf : HasSlabValue hθ D W L P Q f) (e : A.colWord = P.word) (e' : Q.word = B.colWord) :
    planarValue hθ D hA hB =
      (castIso signedObj e).hom ≫ f ≫ (castIso signedObj e').hom := by
  obtain ⟨eA, eB, h⟩ := presentedVal_eq_of_hasSlabValue hD hA hB hfront hdouble hL hL01 hLW hreg
    hcoupon hP hQ hf
  rw [planarValue, h]
  simp

/-- **The loop of two runs round a block.** -/
theorem planarValue_loopRuns (c : ∀ i, signedObj (a i) ⊗ T ⟶ T ⊗ signedObj (a i))
    (c' : ∀ i, T ⊗ signedObj (a i) ⟶ signedObj (a i) ⊗ T) (l : List ι)
    (f : listObj signedObj (l.map a) ⟶ listObj signedObj (l.map a)) (E : Diagram A B)
    {z₀ z₁ z₂ z₃ : ℝ} (h₀ : 0 ≤ z₀) (h₀₁ : z₀ < z₁) (h₁₂ : z₁ < z₂) (h₂₃ : z₂ < z₃) (h₃ : z₃ ≤ 1)
    {X₀ X₁ X₂ X₃ : Boundary V} (hX₀ : X₀.IsCentred) (hX₁ : X₁.IsCentred) (hX₂ : X₂.IsCentred)
    (hX₃ : X₃.IsCentred)
    (hc₀ : E.toSurface.IsCut z₀) (hc₁ : E.toSurface.IsCut z₁) (hc₂ : E.toSurface.IsCut z₂)
    (hc₃ : E.toSurface.IsCut z₃) (hs₀ : X₀.toSurface.IsSection E.toSurface.figure z₀)
    (hs₁ : X₁.toSurface.IsSection E.toSurface.figure z₁)
    (hs₂ : X₂.toSurface.IsSection E.toSurface.figure z₂)
    (hs₃ : X₃.toSurface.IsSection E.toSurface.figure z₃)
    (hw₀ : X₀.colWord = l.map a) (hw₁ : X₁.colWord = ((T, true) :: l.map a) ++ [(T, false)])
    (hw₂ : X₂.colWord = ((T, true) :: l.map a) ++ [(T, false)]) (hw₃ : X₃.colWord = l.map a)
    (hlo : ∀ P : Diagram X₀ X₁, IsPiece P E z₀ z₁ → planarValue hθ P hX₀ hX₁ =
      (castIso signedObj (by simp [hw₀])).hom ≫
        blockOp signedObj (l.map a) (cupOp signedObj (t := (T, true)) (t' := (T, false))
          (η_ T (Tᘁ : V))) [] ≫ (castIso signedObj (by simp)).hom ≫
        blockOp signedObj [] (wordCrossing signedObj a (T, true) c l) [(T, false)] ≫
          (castIso signedObj (by simp [hw₁])).hom)
    (hmd : ∀ P : Diagram X₁ X₂, IsPiece P E z₁ z₂ → planarValue hθ P hX₁ hX₂ =
      (castIso signedObj (by simp [hw₁])).hom ≫
        blockOp signedObj [(T, true)] f [(T, false)] ≫ (castIso signedObj (by simp [hw₂])).hom)
    (hhi : ∀ P : Diagram X₂ X₃, IsPiece P E z₂ z₃ → planarValue hθ P hX₂ hX₃ =
      (castIso signedObj (by simp [hw₂])).hom ≫
        blockOp signedObj [] (wordCrossingBar signedObj a (T, true) c' l) [(T, false)] ≫
          (castIso signedObj (by simp)).hom ≫
        blockOp signedObj (l.map a) (capOp signedObj (t := (T, true)) (t' := (T, false))
          (DefectTQFT.evaluationTwisted θ T)) [] ≫ (castIso signedObj (by simp [hw₃])).hom)
    (P : Diagram X₀ X₃) (hP : IsPiece P E z₀ z₃) :
    planarValue hθ P hX₀ hX₃ = (castIso signedObj hw₀).hom ≫
      DefectTQFT.loop θ (lineCrossing signedObj a (T, true) c l ≫ T ◁ f ≫
        lineCrossingBar signedObj a (T, true) c' l) ≫ (castIso signedObj hw₃.symm).hom := by
  rw [planarValue_of_cuts hθ h₀ (h₀₁.trans h₁₂) h₂₃ h₃ hc₀ hc₂ hc₃ hX₀ hX₂ hX₃ hs₀ hs₂ hs₃
    (fun Q hQ => planarValue_of_cuts hθ h₀ h₀₁ h₁₂ (h₂₃.le.trans h₃) hc₀ hc₁ hc₂ hX₀ hX₁ hX₂
      hs₀ hs₁ hs₂ hlo hmd hQ) hhi hP]
  have hG := loopBlocks_eq signedObj a (T, true) c c' l (𝟙 T) f
  have hid : listWhiskerLeft signedObj (l.map a) (a := [(T, true)]) (b := [(T, true)])
      ((ρ_ (signedObj (T, true))).hom ≫ 𝟙 (signedObj (T, true)) ≫
        (ρ_ (signedObj (T, true))).inv) = 𝟙 _ :=
    (congrArg (listWhiskerLeft signedObj (l.map a)) (show _ = 𝟙 (listObj signedObj [(T, true)]) by
      exact (congrArg _ (Category.id_comp _)).trans (Iso.hom_inv_id _))).trans (listWhiskerLeft_id _ _ _)
  erw [hid, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp] at hG
  have hclosed := closedBlocks_eq signedObj (t := (T, true)) (t' := (T, false)) (l.map a)
    (l.map a) (η_ T (Tᘁ : V)) (DefectTQFT.evaluationTwisted θ T)
    (wordCrossing signedObj a (T, true) c l ≫ T ◁ f ≫
      wordCrossingBar signedObj a (T, true) c' l)
    (by simp) (by simp) (by simp) (by simp)
  rw [DefectTQFT.loop]
  erw [← hG]
  refine Eq.trans ?_ (congrArg (fun F => (castIso signedObj hw₀).hom ≫ F ≫
    (castIso signedObj hw₃.symm).hom) hclosed)
  rw [blockOp_comp]
  erw [blockOp_comp signedObj [] (a := (T, true) :: l.map a) (b := (T, true) :: l.map a)
    (c := l.map a ++ [(T, true)]) (T ◁ f) (wordCrossingBar signedObj a (T, true) c' l)]
  erw [show blockOp signedObj [] (a := (T, true) :: l.map a) (b := (T, true) :: l.map a) (T ◁ f)
      [(T, false)] = _ from blockOp_listWhiskerLeft signedObj [(T, true)] f [(T, false)]]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

end FieldTheoryResults.Orbifold

end
