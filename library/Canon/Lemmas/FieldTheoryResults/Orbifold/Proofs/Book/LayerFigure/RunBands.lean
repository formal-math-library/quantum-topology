/-
The runs of a layer inside other lines of a front picture.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerValue

/-!
# Runs between other letters

A run below a block, with any letters on its two sides, is a birth on the right and a staircase;
a run above it is a staircase back and a death.  In a front picture these have as values the runs
on their block.

## Main results

* `FieldTheoryResults.Orbifold.hasSlabValue_runOpen`, `hasSlabValue_runShut`: the two runs.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB RibbonGraphB.Diagram
open TangleB.RibbonCat (signedObj)

universe z v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V} {ι : Type z} {a : ι → V × Bool} {T : V}

omit [BraidedCategory V] in
/-- A run below, between other letters, in two steps. -/
theorem blockOp_runOpen (c : ∀ i, signedObj (a i) ⊗ T ⟶ T ⊗ signedObj (a i)) (l : List ι)
    (pre post : List (V × Bool)) :
    blockOp signedObj pre (runOpen c l) post =
      (castIso signedObj (by simp [List.append_assoc])).hom ≫
        blockOp signedObj (pre ++ l.map a) (cupOp signedObj (t := (T, true)) (t' := (T, false))
          (η_ T (Tᘁ : V))) post ≫ (castIso signedObj (by simp [List.append_assoc])).hom ≫
        blockOp signedObj pre (wordCrossing signedObj a (T, true) c l) ([(T, false)] ++ post) ≫
          (castIso signedObj (by simp [List.append_assoc])).hom := by
  simp only [runOpen, blockOp_comp, blockOp_castIso, blockOp_blockOp, Category.assoc,
    castIso_hom_trans, castIso_hom_trans_assoc]
  rw [blockOp_congr signedObj (cupOp signedObj (t := (T, true)) (t' := (T, false))
      (η_ T (Tᘁ : V))) (rfl : pre ++ l.map a = _) (List.nil_append post),
    blockOp_congr signedObj (wordCrossing signedObj a (T, true) c l) (List.append_nil pre)
      (rfl : [(T, false)] ++ post = _)]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

/-- A run above, between other letters, in two steps. -/
theorem blockOp_runShut (c : ∀ i, T ⊗ signedObj (a i) ⟶ signedObj (a i) ⊗ T) (l : List ι)
    (pre post : List (V × Bool)) :
    blockOp signedObj pre (runShut θ c l) post =
      (castIso signedObj (by simp [List.append_assoc])).hom ≫
        blockOp signedObj pre (wordCrossingBar signedObj a (T, true) c l) ([(T, false)] ++ post) ≫
          (castIso signedObj (by simp [List.append_assoc])).hom ≫
        blockOp signedObj (pre ++ l.map a) (capOp signedObj (t := (T, true)) (t' := (T, false))
          (DefectTQFT.evaluationTwisted θ T)) post ≫
          (castIso signedObj (by simp [List.append_assoc])).hom := by
  simp only [runShut, blockOp_comp, blockOp_castIso, blockOp_blockOp, Category.assoc,
    castIso_hom_trans, castIso_hom_trans_assoc]
  rw [blockOp_congr signedObj (capOp signedObj (t := (T, true)) (t' := (T, false))
      (DefectTQFT.evaluationTwisted θ T)) (rfl : pre ++ l.map a = _) (List.nil_append post),
    blockOp_congr signedObj (wordCrossingBar signedObj a (T, true) c l) (List.append_nil pre)
      (rfl : [(T, false)] ++ post = _)]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

variable [Preadditive V] [MonoidalPreadditive V] {hθ : TensorCat.IsRibbon θ} {A B : Boundary V}
  {D : Diagram A B} {W : Finset (ℝ × ℝ)} {L : Set ℝ}

/-- **A run below a block between other letters**: a birth on the right of the block and a
staircase to its left. -/
theorem hasSlabValue_runOpen (c : ∀ i, signedObj (a i) ⊗ T ⟶ T ⊗ signedObj (a i))
    (hL : L ⊆ Ioo 0 1) {l : List ι} (hl : l ≠ []) (pre post : List (V × Bool)) {P : D.Row}
    {R : ℕ → D.Row} (hP : P.height ∈ insert 0 L) (hn : (R l.length).height ∈ L)
    (h0 : (R 0).height ∈ insert 1 L)
    (hmid : ∀ k, 0 < k → k < l.length → (R k).height ∈ L)
    (hPn : P.height < (R l.length).height)
    (hlt : ∀ k < l.length, (R (k + 1)).height < (R k).height)
    (hcup : ∃ (e : P.word = (pre ++ l.map a) ++ ([] ++ post))
      (e' : (pre ++ l.map a) ++ ([(T, true), (T, false)] ++ post) = (R l.length).word),
      HasSlabValue hθ D W L P (R l.length) ((castIso signedObj e).hom ≫
        blockOp signedObj (pre ++ l.map a) (cupOp signedObj (t := (T, true)) (t' := (T, false))
          (η_ T (Tᘁ : V))) post ≫ (castIso signedObj e').hom))
    (hv : ∀ k (hk : k < l.length),
      ∃ (e : (R (k + 1)).word = (pre ++ (l.take k).map a) ++
          ([a l[k], (T, true)] ++ ((l.drop (k + 1)).map a ++ ([(T, false)] ++ post))))
        (e' : (pre ++ (l.take k).map a) ++ ([(T, true), a l[k]] ++
          ((l.drop (k + 1)).map a ++ ([(T, false)] ++ post))) = (R k).word),
        HasSlabValue hθ D W L (R (k + 1)) (R k) ((castIso signedObj e).hom ≫
          blockOp signedObj (pre ++ (l.take k).map a) (pairOp signedObj (c l[k]))
            ((l.drop (k + 1)).map a ++ ([(T, false)] ++ post)) ≫ (castIso signedObj e').hom))
    (e : P.word = pre ++ (l.map a ++ post))
    (e' : pre ++ (([(T, true)] ++ (l.map a ++ [(T, false)])) ++ post) = (R 0).word) :
    HasSlabValue hθ D W L P (R 0) ((castIso signedObj e).hom ≫
      blockOp signedObj pre (runOpen c l) post ≫ (castIso signedObj e').hom) := by
  obtain ⟨f, f', hf⟩ := hcup
  have hs := hasSlabValue_stairs (t := (T, true)) c ([(T, false)] ++ post) hL l hl pre (R := R)
    (mem_insert_of_mem _ hn) h0 hmid hlt hv (f'.symm.trans (by simp [List.append_assoc]))
    (Eq.trans (by simp [List.append_assoc]) e')
  have hdown : ∀ k, 1 ≤ k → k ≤ l.length → (R k).height < (R 0).height := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun hk => hlt 0 hk
    | succ k _ ih => exact fun hk => (hlt k hk).trans (ih (by omega))
  have h := hf.trans hs hn hP h0 hL hPn
    (hdown l.length (List.length_pos_iff.2 hl) le_rfl)
  rw [blockOp_runOpen]
  simpa only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc] using h

/-- **A run above a block between other letters**: a staircase to the right of the block and a
death there. -/
theorem hasSlabValue_runShut (c : ∀ i, T ⊗ signedObj (a i) ⟶ signedObj (a i) ⊗ T)
    (hL : L ⊆ Ioo 0 1) {l : List ι} (hl : l ≠ []) (pre post : List (V × Bool)) {Q : D.Row}
    {R : ℕ → D.Row} (h0 : (R 0).height ∈ insert 0 L) (hn : (R l.length).height ∈ L)
    (hQ : Q.height ∈ insert 1 L)
    (hmid : ∀ k, 0 < k → k < l.length → (R k).height ∈ L)
    (hnQ : (R l.length).height < Q.height)
    (hlt : ∀ k < l.length, (R k).height < (R (k + 1)).height)
    (hv : ∀ k (hk : k < l.length),
      ∃ (e : (R k).word = (pre ++ (l.take k).map a) ++
          ([(T, true), a l[k]] ++ ((l.drop (k + 1)).map a ++ ([(T, false)] ++ post))))
        (e' : (pre ++ (l.take k).map a) ++ ([a l[k], (T, true)] ++
          ((l.drop (k + 1)).map a ++ ([(T, false)] ++ post))) = (R (k + 1)).word),
        HasSlabValue hθ D W L (R k) (R (k + 1)) ((castIso signedObj e).hom ≫
          blockOp signedObj (pre ++ (l.take k).map a) (pairOp signedObj (x := (T, true))
            (y := a l[k]) (x' := a l[k]) (y' := (T, true)) (c l[k]))
            ((l.drop (k + 1)).map a ++ ([(T, false)] ++ post)) ≫ (castIso signedObj e').hom))
    (hcap : ∃ (e : (R l.length).word = (pre ++ l.map a) ++ ([(T, true), (T, false)] ++ post))
      (e' : (pre ++ l.map a) ++ ([] ++ post) = Q.word),
      HasSlabValue hθ D W L (R l.length) Q ((castIso signedObj e).hom ≫
        blockOp signedObj (pre ++ l.map a) (capOp signedObj (t := (T, true)) (t' := (T, false))
          (DefectTQFT.evaluationTwisted θ T)) post ≫ (castIso signedObj e').hom))
    (e : (R 0).word = pre ++ (([(T, true)] ++ (l.map a ++ [(T, false)])) ++ post))
    (e' : pre ++ (l.map a ++ post) = Q.word) :
    HasSlabValue hθ D W L (R 0) Q ((castIso signedObj e).hom ≫
      blockOp signedObj pre (runShut θ c l) post ≫ (castIso signedObj e').hom) := by
  obtain ⟨f, f', hf⟩ := hcap
  have hs := hasSlabValue_stairsBar (t := (T, true)) c ([(T, false)] ++ post) hL l hl pre (R := R)
    h0 (mem_insert_of_mem _ hn) hmid hlt hv (e.trans (by simp [List.append_assoc]))
    (Eq.trans (by simp [List.append_assoc]) f.symm)
  have hup : ∀ k, 1 ≤ k → k ≤ l.length → (R 0).height < (R k).height := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun hk => hlt 0 hk
    | succ k _ ih => exact fun hk => (ih (by omega)).trans (hlt k hk)
  have h := hs.trans hf hn h0 hQ hL (hup l.length (List.length_pos_iff.2 hl) le_rfl) hnQ
  rw [blockOp_runShut]
  simpa only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc] using h

end FieldTheoryResults.Orbifold

end
