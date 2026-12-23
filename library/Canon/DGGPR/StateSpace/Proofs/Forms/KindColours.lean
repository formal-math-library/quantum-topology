import Canon.DGGPR.StateSpace.Proofs.Forms.KindWord
import Canon.Lemmas.RibbonDiagram.ZeroColour

/-!
# The colours of words

## Main results

* `DGGPR.colour_linkedWord`: the colours of a word.
* `DGGPR.colour_kindFigure`: the same with a colour for each red cycle.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR DGGPR.StateSpace
open RibbonDiagramB (endColours endColours_of endColours_tensor endColours_unit obj strandColours)

universe v u

noncomputable section

namespace DGGPR

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {L R : FreeMonoidalCategory (C × Bool)} {Q : Set C}

theorem strandColours_levelWord_subset (hF : F ∈ Q) (hR : endColours R ⊆ Q)
    {P B : FreeMonoidalCategory (C × Bool)} (hP : endColours P ⊆ Q) (hB : endColours B ⊆ Q) {X : C}
    {b : RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair X).tensor L)}
    (hb : strandColours b ⊆ Q) : strandColours (levelWord i L R P B X b) ⊆ Q := by
  have h := (RibbonDiagramB.endColours_subset_strandColours b).2.trans hb
  simp only [levelWord, turnWord, strandColours, endColours_tensor, endColours_unit, endColours_of,
    union_subset_iff, singleton_subset_iff, empty_subset] at h ⊢
  have hu : endColours (𝟙_ (FreeMonoidalCategory (C × Bool))) ⊆ Q :=
    endColours_unit.subset.trans (empty_subset Q)
  tauto

variable {cap : RibbonDiagramB C (guideRow L R) .unit} {c : ℕ → C}
  {b : ∀ j, RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair (c j)).tensor L)}

/-- **The colours of a word** are those of its strands, its cap and the graphs in its boxes. -/
theorem colour_linkedWord (hF : F ∈ Q) (hR : endColours R ⊆ Q)
    (hcap : ∀ z ∈ cap.figure.1, z.2.2.2 ∈ Q) (hb : ∀ j, strandColours (b j) ⊆ Q) {n : ℕ}
    (x : obj (blueRow F n .unit) ⟶ 𝟙_ C) :
    ∀ z ∈ (linkedWord i cap b n x).figure.1, z.2.2.2 ∈ Q := by
  have hcomp : ∀ {X Y Z : FreeMonoidalCategory (C × Bool)} {E : RibbonDiagramB C X Y}
      {E' : RibbonDiagramB C Y Z}, (∀ z ∈ E.figure.1, z.2.2.2 ∈ Q) →
      (∀ z ∈ E'.figure.1, z.2.2.2 ∈ Q) → ∀ z ∈ (E.comp E').figure.1, z.2.2.2 ∈ Q := by
    rintro X Y Z E E' h h' _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    exacts [h z hz, h' z hz]
  have hof : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y),
      strandColours E ⊆ Q → ∀ z ∈ E.figure.1, z.2.2.2 ∈ Q := fun E h z hz =>
    h (RibbonDiagramB.colours_figure_subset_strandColours E ⟨z, hz, rfl⟩)
  have ht : ∀ X Y : FreeMonoidalCategory (C × Bool),
      endColours (X ⊗ Y) = endColours X ∪ endColours Y := endColours_tensor
  have hu : endColours (𝟙_ (FreeMonoidalCategory (C × Bool))) = ∅ := endColours_unit
  have hc : ∀ j, c j ∈ Q := fun j => by
    have h := (RibbonDiagramB.endColours_subset_strandColours (b j)).2.trans (hb j)
    simp only [endColours_tensor, endColours_of, union_subset_iff, singleton_subset_iff] at h
    exact h.1.1
  have key : ∀ (n : ℕ) (P B : FreeMonoidalCategory (C × Bool)) (x : obj (blueRow F n B) ⟶ 𝟙_ C),
      endColours P ⊆ Q → endColours B ⊆ Q →
        ∀ z ∈ (cycleWord i cap b n P B x).figure.1, z.2.2.2 ∈ Q := fun n => by
    induction n with
    | zero =>
      intro P B x hP hB
      refine hcomp ?_ (hof _ (by simp [strandColours, ht, hu, hP]))
      rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact hof _ (by simp [strandColours, hu, hP, hB]) z hz
      · exact hcap z hz
    | succ n ih =>
      intro P B x hP hB
      refine hcomp (hof _ (strandColours_levelWord_subset i hF hR hP hB (hb n)))
        (ih _ _ x ?_ ?_) <;> simp [endColours_of, insert_subset_iff, *]
  have hrow : ∀ (n : ℕ) (P : FreeMonoidalCategory (C × Bool)), endColours P ⊆ Q →
      endColours (wordRow c n P) ⊆ Q := fun n => by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => exact fun P h => ih _ (by simp [endColours_of, insert_subset_iff, *])
  have h0 := endColours_unit.subset.trans (empty_subset Q)
  exact hcomp (key n _ _ x h0 h0) (hof _ (hrow n _ h0))

end

open LabelColour

/-- **The colours of a word** with a colour for each red cycle. -/
theorem colour_kindFigure {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) [Preadditive C] {A G : C} {g : ℕ}
    {cap : RibbonDiagramB (LabelColour (Fin (g + 1)) C)
      (guideRow (.of (blue A, true)) (.of (blue A, false))) .unit}
    (hcap : ∀ z ∈ cap.figure.1, z.2.2.2 = blue A) (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A)
    (x : obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C) (m : ℕ) (s : Shrink) (δ : ℝ) :
    ∀ z ∈ (kindFigure i cap f x m s δ).1,
      (∃ j, z.2.2.2 = red C j) ∨ ∃ V, z.2.2.2 = blue V := by
  let Q : Set (LabelColour (Fin (g + 1)) C) := {c | (∃ j, c = red C j) ∨ ∃ V, c = blue V}
  have hred : ∀ j, red C j ∈ Q := fun j => .inl ⟨j, rfl⟩
  have hblue : ∀ V, blue V ∈ Q := fun V => .inr ⟨V, rfl⟩
  have ht : ∀ X Y : FreeMonoidalCategory (LabelColour (Fin (g + 1)) C × Bool),
      endColours (X ⊗ Y) = endColours X ∪ endColours Y := endColours_tensor
  have hu : endColours (𝟙_ (FreeMonoidalCategory (LabelColour (Fin (g + 1)) C × Bool))) = ∅ :=
    endColours_unit
  have hb : ∀ j, strandColours (turnedPieces (g := g) f m j) ⊆ Q := fun j => by
    unfold turnedPieces
    split_ifs <;> simp [strandColours, littleArc, RibbonDiagramB.nestedCup,
      RibbonDiagramB.dualRow, ht, hu, endColours_of, insert_subset_iff, hred, hblue]
  rintro _ ⟨z, ⟨z, ⟨hz | hz, -⟩, rfl⟩ | ⟨j, -, -, hz⟩, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := hz
    have h := RibbonDiagramB.colours_cylinder_subset _ ⟨w, hw, rfl⟩
    simp only [endColours_tensor, endColours_unit, endColours_of, empty_union, union_self,
      mem_singleton_iff] at h
    exact .inr ⟨A, h⟩
  · exact colour_linkedWord (Q := Q) (leg i) (hblue F) (R := .of (blue A, false))
      (by simp [endColours_of, hblue]) (fun z hz => hcap z hz ▸ hblue A) hb (blueCoupon x) z hz
  · exact .inl ⟨_, hz⟩

end DGGPR

end
