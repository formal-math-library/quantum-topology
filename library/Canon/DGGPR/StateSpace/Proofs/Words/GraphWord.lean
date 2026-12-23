import Canon.DGGPR.StateSpace.Proofs.GraphValue.FamilyWord
import Canon.DGGPR.StateSpace.Proofs.Words.CycleLifts
import Canon.DGGPR.StateSpace.Proofs.Words.Unique
import Canon.Lemmas.DGGPR.Bichrome.GraphValue
import Canon.Lyubashenko.Proofs.Bichrome.CutValueAt
import Canon.Lyubashenko.Proofs.Bichrome.FreshColours

/-!
# The cut word of a value of a bichrome graph

A value of a closed bichrome graph in space is given by one cut graph for each labelling of the red
cycles. For pairwise different new labels the word of this graph is a cut word with a colour for
each cycle, and with other labels filled in it presents the other labelled graphs.

## Main results

* `DGGPR.exists_cutWord_of_isGraphValueAt`
-/

open CategoryTheory MonoidalCategory Limits Set RibbonGraphB
open Canon Canon.SlicedTangle TensorCat Lyubashenko Lyubashenko.Bichrome Lyubashenko.Contraction
open RibbonDiagramB.OtherBridge (BracketedColour forgetWord forgetSlice rowsReading)

noncomputable section

universe w v u

namespace DGGPR

open BichromeColour

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Right

variable [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]

/-- The colours of the word of a presentation are those of ribbons. -/
theorem exists_ribbon_of_occurs {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {d : SlicedTangle C (BracketedColour C) [] []} (hE : G.IsPresentedBy E)
    (hd : rowsReading.value E = DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d) {c : C}
    (hc : Occurs c (forgetWord d).slices) : ∃ r, G.colouring.ribbon r = c := by
  obtain ⟨R⟩ := G.exists_realisation
  obtain ⟨G₀, hiso, hdraw⟩ := exists_isDrawing_of_isPresentedBy hE hd R
  obtain ⟨x, hx, a, ha, rfl⟩ := hc
  rw [← slices_mapDiagram_idTransfer] at hx
  obtain ⟨e, he⟩ := hdraw.exists_strandColour_eq hx (List.mem_append_right _ ha)
  obtain ⟨e', he'⟩ := (hiso.exists_strandColour_eq_iff _).2 ⟨e, he⟩
  exact ⟨_, (R.strandColour_embedded _ _ _ _ _).symm.trans he'⟩

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The class of the closure of a cut graph is that of the closed up word of the cut graph. -/
theorem rowsValue_closure {n : ℕ} {X : Fin n → C} {V : C}
    {T : RibbonDiagramB C (bottomRow n X V) (.of (V, true))}
    {W : SlicedTangle C (BracketedColour C) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)]}
    (h : rowsReading.value T = rowsReading.value (cutExpression W)) :
    rowsReading.value (RibbonDiagramB.closure ((bottomArcs n X V).comp T)) =
      DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) (SlicedTangle.closeUp
        ⟨pairCups (List.ofFn X) [(V, true)] ++ W.slices,
          (isPath_pairCups _ _).append W.isPath⟩) := by
  refine Eq.trans ?_ (rowsValue_closure_bottomArcs W)
  unfold RibbonDiagramB.closure
  simp only [RibbonDiagramB.OtherBridge.Interpretation.value]
  erw [h]

end Right

variable [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

/-- Forgetting the rows at the coupons of a closed up cut word. -/
theorem slices_forgetWord_closeUp {c : C} {cs : List C} {w : List (Slice C (BracketedColour C))}
    (hw : IsPath (redPairs cs ++ [(c, true)]) w [(c, true)])
    (hw' : IsPath (redPairs cs ++ [(c, true)]) (w.map forgetSlice) [(c, true)]) :
    (forgetWord (SlicedTangle.closeUp ⟨pairCups cs [(c, true)] ++ w,
        (isPath_pairCups _ _).append hw⟩)).slices = (SlicedTangle.closeUp
      ⟨pairCups cs [(c, true)] ++ w.map forgetSlice, (isPath_pairCups _ _).append hw'⟩).slices := by
  rw [slices_closeUp_pairCups hw']
  show (SlicedTangle.closeUp _).slices.map forgetSlice = _
  rw [slices_closeUp_pairCups hw]
  simp only [List.map_cons, List.map_append, map_forgetSlice_pairCups, List.map_map]
  rfl

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- A bichrome graph has finitely many blue colours. -/
theorem finite_blue (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty) :
    {c | ∃ r, G.colouring.ribbon r = blue c}.Finite :=
  (finite_range fun r => (G.colouring.ribbon r).obj ⟨𝟙_ C⟩).subset fun _ ⟨r, hr⟩ =>
    ⟨r, congrArg (fun c : BichromeColour C => c.obj ⟨𝟙_ C⟩) hr⟩

/-- The colours of the word of a labelled graph are labels and colours of blue edges. -/
theorem exists_blue_of_isLabelled (hG : IsBichrome i G) {n : ℕ} {Z : Fin n → Set (ℝ × ℝ × ℝ)}
    (hZ : AreCycles G.figure Z) {X : Fin n → C}
    {G' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hG' : IsLabelled G.figure Z X G'.figure)
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {d : SlicedTangle C (BracketedColour C) [] []} (hE : G'.IsPresentedBy E)
    (hd : rowsReading.value E = DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d) {c : C}
    (hc : Occurs c (forgetWord d).slices) (hX : ∀ a, X a ≠ c) :
    ∃ r, G.colouring.ribbon r = blue c := by
  have h := hZ.isLabelled_labelled X hG
  have hE' : (hZ.labelled X hG).IsPresentedBy E := hE.imp fun _ hD => ⟨hD.1,
    Relation.EqvGen.trans _ _ _ hD.2
      (.rel _ _ (.inl (Prod.ext (hG'.1.trans h.1.symm) (hG'.2.trans h.2.symm))))⟩
  obtain ⟨r, hr⟩ := exists_ribbon_of_occurs hE' hd hc
  have hr' := (hZ.ribbon_labelColouring X hG r).symm.trans hr
  refine ⟨r, ?_⟩
  unfold AreCycles.colour at hr'
  split_ifs at hr' with h
  · exact absurd hr' (hX _)
  · obtain ⟨V, hV⟩ := (hG.ribbon r).resolve_left h
    rw [hV] at hr' ⊢
    exact congrArg blue hr'

end Colours

section Value

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

/-- A cut word that is closed up, with its pairs joined by minima. -/
abbrev closeCycles {n : ℕ} {V : C}
    (W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)]) :
    SlicedTangle (C ⊕ Fin n) (CycleBox F n) [] [] :=
  SlicedTangle.closeUp ⟨pairCups (List.ofFn Sum.inr) [(.inl V, true)] ++ W.slices,
    (isPath_pairCups _ _).append W.isPath⟩

omit [Preadditive C] in
/-- The word of the closed up cut word with labels. -/
theorem slices_forgetWord_filledWord {n : ℕ} {V : C} (X : Fin n → C)
    (W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)]) :
    (forgetWord (SlicedTangle.closeUp ⟨pairCups (List.ofFn X) [(V, true)] ++
        (filledWord i X V W).slices, (isPath_pairCups _ _).append
          (filledWord i X V W).isPath⟩)).slices =
      ((closeCycles W).mapColours (Sum.elim _root_.id X) (fillBox i X)).slices := by
  have hW : (filledWord i X V W).slices.map forgetSlice =
      W.slices.map (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X)) :=
    RibbonDiagramB.OtherBridge.slices_forget_bracketWord
      (W.mapColours (Sum.elim _root_.id X) (fillBox i X))
  refine (slices_forgetWord_closeUp (filledWord i X V W).isPath
    (forgetWord (filledWord i X V W)).isPath).trans
    ((slices_closeUp_pairCups (w := (filledWord i X V W).slices.map forgetSlice)
      (forgetWord (filledWord i X V W)).isPath).trans ?_)
  rw [hW]
  show _ = (closeCycles W).slices.map _
  rw [slices_closeUp_pairCups W.isPath]
  simp only [List.map_cons, List.map_append, map_pairCups, map_mapColours_whisker, List.map_ofFn]
  rfl

/-- **The cut word of a value of a bichrome graph.** -/
theorem exists_cutWord_of_isGraphValueAt (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom)
    {hF : IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {V : C} {x : k}
    (h : IsGraphValueAt k θ hF Λ t G V x) (ρ : C) :
    ∃ (n : ℕ) (Y : Fin n → C) (hV : isProjective C V) (f : BraidRep.tensorPow F n ⊗ V ⟶ V)
      (W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)])
      (hW : IsPath (redPairs (List.ofFn Y) ++ [(V, true)])
        (W.slices.map (Slice.mapColours (Sum.elim _root_.id Y) (fillBox i Y))) [(V, true)])
      (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (d : SlicedTangle C (BracketedColour C) [] []),
      IsCycleWord V W ∧
      (∀ c, Occurs (.inl c) (closeCycles W).slices → ∃ r, G.colouring.ribbon r = blue c) ∧
      Function.Injective Y ∧ (∀ a r, G.colouring.ribbon r ≠ blue (Y a)) ∧
      (∀ a Z, Epi (toRightCoendLeg i (Y a) ▷ Z)) ∧
      evalPath _root_.id boxMap _ hW = legsLine (toRightCoendLeg i) (List.ofFn Y) [(V, true)] ≫
        (eqToHom (congrArg (BraidRep.tensorPow F) List.length_ofFn) ⊗ₘ (ρ_ V).hom) ≫ f ≫
          (ρ_ V).inv ∧
      t ⟨V, hV⟩ ((λ_ V).inv ≫ (powPoint Λ n ▷ V) ≫ f) = x ∧
      (allLabelled G ρ).IsPresentedBy E ∧
      rowsReading.value E = DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d ∧
      ((closeCycles W).mapColours (Sum.elim _root_.id fun _ => ρ)
        (fillBox i fun _ => ρ)).Equivalent (forgetWord d) := by
  have hG := h.2.2.1
  obtain ⟨n, Z, hV, T, f, hZ, hT, hf, hx⟩ :=
    Supplements.Bichrome.exists_isPresentedBy_of_isGraphValueAt h
  obtain ⟨ρ₀, hρ₀⟩ := exists_freshColour hC h1 (finite_singleton (𝟙_ C))
  have : Nontrivial C := ⟨⟨ρ₀, 𝟙_ C, hρ₀⟩⟩
  -- the cut edge is a blue edge of the graph
  obtain ⟨ρ₁, hρ₁⟩ := exists_freshColour hC h1 (finite_singleton V)
  obtain ⟨r, hr⟩ : ∃ r, G.colouring.ribbon r = blue V := by
    obtain ⟨G', hG', hE⟩ := hT fun _ => ρ₁
    obtain ⟨W, hW⟩ := exists_rowsValue_cutExpression (T fun _ => ρ₁)
    refine exists_blue_of_isLabelled hG hZ hG' hE (rowsValue_closure hW) ?_ fun _ => hρ₁
    rw [slices_forgetWord_closeUp W.isPath (forgetWord W).isPath]
    exact (occurs_closeUp_pairCups (forgetWord W).isPath V).2 (.inl rfl)
  -- one word for all labels
  obtain ⟨W₀, hW₀, hlab⟩ := exists_cycleWord hG hZ hr
  have hblue : ∀ c, Occurs (.inl c) (closeCycles W₀).slices →
      ∃ r, G.colouring.ribbon r = blue c := by
    intro c hc
    obtain ⟨ρ₂, hρ₂⟩ := exists_freshColour hC h1 (finite_singleton c)
    obtain ⟨G', hG', hE⟩ := hlab fun _ => ρ₂
    refine exists_blue_of_isLabelled hG hZ hG' hE (rowsValue_closure rfl) ?_ fun _ => hρ₂
    rw [slices_forgetWord_filledWord]
    obtain ⟨y, hy, a, ha, e⟩ := hc
    exact ⟨_, List.mem_map_of_mem hy, _, by
      rw [Slice.tgt_mapColours]; exact List.mem_map_of_mem ha, by simp [e]⟩
  -- the word of the cut graph for new labels
  obtain ⟨Y, hY, hYS, hYe⟩ := exists_freshColours hC h1 hF n _ (finite_blue G)
  obtain ⟨G₁, hG₁, hE₁⟩ := hT Y
  obtain ⟨G₂, hG₂, hE₂⟩ := hlab Y
  obtain ⟨W₁, hW₁, heval⟩ := exists_word_of_cutExpression i hθ (hf Y)
  obtain ⟨d', hd', e⟩ := exists_lift_of_equivalent (f := Sum.elim _root_.id Y) (g := fillBox i Y)
    (equivalent_of_isPresentedBy (.rel _ _ (.inl (Prod.ext (hG₂.1.trans hG₁.1.symm)
      (hG₂.2.trans hG₁.2.symm)))) hE₂ hE₁ (rowsValue_closure rfl) (rowsValue_closure hW₁)) rfl
    (v := closeCycles W₀) (by
      rw [slices_mapDiagram_idTransfer, slices_forgetWord_filledWord]
      rfl)
  rw [slices_mapDiagram_idTransfer, slices_forgetWord_closeUp W₁.isPath (forgetWord W₁).isPath]
    at hd'
  obtain ⟨c', cs', w', hw', hc', hcs', hw₁, rfl⟩ := exists_closeUp_of_map (forgetWord W₁).isPath hd'
  have hocc := occurs_closeUp_pairCups hw'
  obtain rfl : c' = .inl V := by
    rcases c' with c | a
    · exact congrArg Sum.inl hc'
    · exact absurd ⟨r, hr.trans (congrArg blue hc'.symm)⟩ (hYS a)
  obtain rfl : cs' = List.ofFn Sum.inr := by
    refine List.ext_getElem (by simpa using congrArg List.length hcs') fun a ha ha' => ?_
    obtain ⟨ha'', h⟩ : ∃ h : a < n, Sum.elim _root_.id Y cs'[a] = Y ⟨a, h⟩ := by
      simpa [ha] using congrArg (fun l => l[a]?) hcs'
    rcases hc : cs'[a] with c | b
    · rw [hc] at h
      obtain ⟨r, hr⟩ := hblue c ((occurs_iff_of_equivalent e _).2 ((hocc _).2 (.inr (.inl
        (hc ▸ List.getElem_mem ha)))))
      exact absurd ⟨r, hr.trans (congrArg blue h)⟩ (hYS _)
    · rw [hc] at h
      simpa using hY h
  obtain ⟨G₃, hG₃, hE₃⟩ := hlab fun _ => ρ
  refine ⟨n, Y, hV, f, ⟨w', hw'⟩, hw₁ ▸ (forgetWord W₁).isPath, _, _, hW₀.of_equivalent e,
    fun c hc => hblue c ((occurs_iff_of_equivalent e _).2 hc), hY, fun a r h => hYS a ⟨r, h⟩, hYe,
    ?_, hx, hG.isPresentedBy_allLabelled hZ hG₃ hE₃, rowsValue_closure rfl, ?_⟩
  · simpa only [hw₁] using heval
  · exact cast (congrArg _ (SlicedTangle.ext (slices_forgetWord_filledWord _ W₀).symm))
      (Equivalent.mapColours (Sum.elim _root_.id fun _ => ρ) (fillBox i fun _ => ρ) (.symm _ _ e))

end Value

end DGGPR
