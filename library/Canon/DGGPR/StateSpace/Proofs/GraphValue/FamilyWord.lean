import Canon.DGGPR.StateSpace.Proofs.RedToBlue.ClosedWords
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.CommonWord
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.CycleWord
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.FamilyFigures
import Canon.Lemmas.DGGPR.Bichrome.DeformedFamilies

/-!
# The word of a closed bichrome graph

A closed bichrome graph with a blue edge is read with a label for each red cycle. It is presented by
the closure of a cut word with a colour for every cycle.

## Main results

* `Supplements.exists_familyWord`: the word.
* `DGGPR.exists_cycleWord`: with labels filled in it presents the labelled graphs.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR
open Canon Canon.SlicedTangle Lyubashenko.Bichrome
open LatticeConjectures.Skein (mapPt figure_mapColours)

universe v u

noncomputable section

namespace Supplements

variable {C : Type u} [Category.{v} C] [Nontrivial C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty} {n : ℕ}
  {Z : Fin n → Set (ℝ × ℝ × ℝ)} {l : ℝ × ℝ × ℝ → (Fin n → C) → C}

/-- **The word of a closed bichrome graph** with labels on the red cycles, cut at a blue edge. -/
theorem exists_familyWord (hG : IsBichrome i G) (hZ : AreCycles G.figure Z) (hl : IsCycleLabel G l)
    (hlZ : ∀ j, ∀ p ∈ Z j, l p = fun x => x j) {hA hB} {r : Fin G.graph.ribbons} {V : C}
    (hr : G.colouring.ribbon r = BichromeColour.blue V) :
    ∃ W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)],
      IsCycleWord V W ∧ (hG.lift (A' := Boundary.empty) (B' := Boundary.empty) hl hA
        hB).IsPresentedBy (platTrace (cutExpression (familyWord i W))) := by
  set D := hG.lift (A' := Boundary.empty) (B' := Boundary.empty) hl hA hB with hD
  obtain ⟨R⟩ := D.exists_realisation
  obtain ⟨S, d, hiso, hdraw, -, -⟩ := Skein.RibbonTangle.exists_isIsotopic_isDrawing (R.embedded
    ((idTransfer (LabelColour (Fin n) C)).labelling D.colouring) isEmbeddingOn_ofCoords3
      (subset_univ _) D.not_isFree_empty)
  have hocc : ∀ r, Occurs (D.colouring.ribbon r) d.slices := fun r => by
    obtain ⟨a, ha⟩ := (R.strandEquiv ((idTransfer (LabelColour (Fin n) C)).labelling D.colouring)
      isEmbeddingOn_ofCoords3 (subset_univ _) D.not_isFree_empty).surjective r
    obtain ⟨a', ha'⟩ := (hiso.exists_strandColour_eq_iff (D.colouring.ribbon r)).1 ⟨a, by
      rw [R.strandColour_embedded, ← R.strandEquiv_apply, ha]; rfl⟩
    obtain ⟨x, hx, b, hb, hbc⟩ := Skein.RibbonLevel.exists_end_of_isDrawing hdraw a'
    exact hbc.trans ha' ▸ occurs_of_mem d.isPath hx hb
  obtain ⟨W₀, hW₀, e⟩ := exists_cutWord d (c₀ := LabelColour.blue V)
    (List.ofFn (LabelColour.red C)) (List.nodup_ofFn.2 fun j j' h =>
      Sum.inr.inj (cycleFamily_injective (a₁ := .inr j) (a₂ := .inr j') h))
    (fun h => by
      obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
      cases cycleFamily_injective (a₁ := .inr j) (a₂ := .inl V) hj)
    (by
      refine (?_ : D.colouring.ribbon r = LabelColour.blue V) ▸ hocc r
      exact congrArg (relabel (l (G.strand r 0))).obj hr)
    (fun c hc => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
      obtain ⟨r, hr⟩ := hZ.exists_redPiece_subset j
      refine (?_ : D.colouring.ribbon r.1 = LabelColour.red C j) ▸ hocc r.1
      exact congrArg₂ (fun (s : (Fin n → C) → C) (c : BichromeColour C) => (relabel s).obj c)
        (hlZ _ _ (hr (strand_mem_redPiece r ⟨le_rfl, zero_le_one⟩))) r.2)
  obtain ⟨S', hS', hd⟩ := exists_isDrawing_of_equivalent (Relation.EqvGen.symm _ _ e) hdraw
  obtain ⟨W, hW, rfl⟩ := exists_cycleWord_of_isDrawing hG hZ hl hlZ hD hW₀ R
    (.trans _ _ _ hiso hS') hd
  exact ⟨W, hW, isPresentedBy_of_sliced R (.trans _ _ _ hiso hS') hd
    (sliced_platTrace (familyWord i W) (map_forgetSlice_familyWord i W) hW₀)⟩

end Supplements

/-- **The word of a closed bichrome graph** with a blue edge: with labels filled in it presents the
labelled graphs. -/
theorem DGGPR.exists_cycleWord {C : Type u} [Category.{v} C] [Nontrivial C] [MonoidalCategory C]
    [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C] {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hG : IsBichrome i G) {n : ℕ} {Z : Fin n → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles G.figure Z)
    {r : Fin G.graph.ribbons} {V : C} (hr : G.colouring.ribbon r = BichromeColour.blue V) :
    ∃ W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)],
      IsCycleWord V W ∧
      ∀ X : Fin n → C, ∃ G' : Diagram (Boundary.empty : Boundary C) Boundary.empty,
        IsLabelled G.figure Z X G'.figure ∧
          G'.IsPresentedBy (Supplements.platTrace (cutExpression (filledWord i X V W))) := by
  obtain ⟨l, hl, hlZ⟩ := hZ.exists_label
  have hA : ∃ x : (Fin n → C) → C, (Boundary.empty : Boundary (LabelColour (Fin n) C)).pts =
      mapPt (relabel x) '' (Boundary.empty : Boundary (BichromeColour C)).pts :=
    ⟨fun _ => 𝟙_ C, (image_empty _).symm⟩
  obtain ⟨W, hW, D, hD, hdef⟩ :=
    Supplements.exists_familyWord hG hZ hl hlZ (hA := hA) (hB := hA) hr
  refine ⟨W, hW, fun X => ⟨Supplements.Bichrome.mapClosed
    (AreCycles.isStrictOnObjects_evaluation X) _, hG.isLabelled_of_lift hl hA hA hZ
      (fun j p hp => congrFun (hlZ j p hp) X) (figure_mapColours _ _ _ _),
    Supplements.Bichrome.mapClosed (AreCycles.isStrictOnObjects_evaluation X) D, ?_,
    FurtherNotions.KirbyPlug.isDeformableTo_mapColours _ _ _ hdef⟩⟩
  refine (figure_mapColours _ _ _ _).trans ((congrArg _ hD).trans ?_)
  exact (Supplements.figure_platTrace
    (φ := ((evaluation (Discrete (Fin n → C)) C).obj ⟨X⟩).obj)
    (ψ := ((evaluation (Discrete (Fin n → C)) C).obj ⟨X⟩).mapArrow.obj) (X' := LabelColour.red C)
    (V' := LabelColour.blue V) (fun _ => rfl) rfl (Supplements.figure_filledWord i W X)).symm

end
