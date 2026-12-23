import Canon.DGGPR.StateSpace.Proofs.Words.CutWordValue
import Canon.DGGPR.StateSpace.Proofs.Words.CycleArcs
import Canon.DGGPR.StateSpace.Proofs.Words.GraphWord

/-!
# Bichrome graphs in space have one value

The word of a closed bichrome graph with one new label on all red cycles is represented by a closed
plain word. Every value of the graph is the value of this word, so it depends on the graph up to
deformation only.

## Main results

* `DGGPR.IsGraphValueAt.exists_isOpened`: a value is the value of a plain word.
* `DGGPR.IsGraphValueAt.eq_of_isDeformableTo`: **deformable bichrome graphs have one value**.
-/

open CategoryTheory MonoidalCategory Limits RibbonGraphB
open Canon Canon.SlicedTangle TensorCat Lyubashenko.Bichrome Lyubashenko.Contraction
open RibbonDiagramB.OtherBridge (BracketedColour forgetWord rowsReading)

noncomputable section

universe w v u

namespace DGGPR

open BichromeColour

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

/-- **A value of a bichrome graph is the value of a plain word** that represents the word of the
graph with one red label on all red cycles. -/
theorem IsGraphValueAt.exists_isOpened (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom)
    {hF : IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {V : C} {x : k}
    (h : IsGraphValueAt k θ hF Λ t G V x) {red : C → Prop} {H : C}
    (hH : HasFingers (toRightCoendLeg i) H fun X => ¬ red X ∧ isProjective C X) (hH' : ¬ red H)
    (hF₁ : ¬ red F) (hF₂ : ¬ red (Fᘁ : C))
    (hG : ∀ r c, G.colouring.ribbon r = blue c → ¬ red c) {ρ : C} (hρ : red ρ) :
    ∃ (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (d : SlicedTangle C (BracketedColour C) [] []) (Z : List (Sl C)),
      (allLabelled G ρ).IsPresentedBy E ∧
      rowsReading.value E = DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d ∧
      IsReadable (legReading i H red fun X => ¬ red X ∧ isProjective C X)
        (valueExchange (isRightDualCoend_toRightCoendLeg hF) Λ red ht.2.1 (t := fun P f => t P f)
          ht.2.2.1) (forgetWord d).slices ∧
      IsOpened (legReading i H red fun X => ¬ red X ∧ isProjective C X)
        (valueExchange (isRightDualCoend_toRightCoendLeg hF) Λ red ht.2.1 (t := fun P f => t P f)
          ht.2.2.1) (forgetWord d).slices Z ∧
      IsAdmissible red (isProjective C) Z ∧
      value (toRightCoendLeg i) Λ red (fun P f => t P f) Z = x := by
  obtain ⟨n, Y, hV, f, W, hW, E, d, hcyc, hcol, -, -, hepi, heval, rfl, hE, hd, he⟩ :=
    exists_cutWord_of_isGraphValueAt hC h1 hθ h ρ
  have hold : ∀ c, Occurs (.inl c) (closeCycles W).slices → ¬ red c := fun c hc => by
    obtain ⟨r, hr⟩ := hcol c hc
    exact hG r c hr
  have hV' := (occurs_closeUp_pairCups W.isPath (.inl V)).2 (.inl rfl)
  have hVr : ¬ red V := hold V hV'
  have hcl : ∀ x ∈ (closeCycles W).slices, ∀ a ∈ x.src ++ x.tgt, ∀ P : C, a.1 = .inl P →
      ¬ red P := fun x hx a ha P hP => hold P (hP ▸ occurs_of_mem (closeCycles W).isPath hx ha)
  have hcl' : ∀ x ∈ W.slices, ∀ a ∈ x.src ++ x.tgt, ∀ P : C, a.1 = .inl P → ¬ red P := by
    intro x hx a ha
    refine hcl (x.whisker [] [(.inl V, false)]) ?_ a ?_
    · rw [slices_closeUp_pairCups W.isPath]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem hx)))
    · rw [Slice.src_whisker, Slice.tgt_whisker]
      simp only [List.mem_append] at ha ⊢
      tauto
  obtain ⟨Z₀, hZ₀, hA, hval⟩ := exists_isOpened_fill (α := Λ) hF (hI := ht.2.1)
    (t := fun P f => t P f) (ht := ht.2.2.1) hH hH' hF₁ hF₂ hV (fun h f => by
      rw [← rightPartialTrace_eq_twisted hθ (Vᘁ : C) f]
      exact ht.2.2.2 ⟨V, hV⟩ _ h f) hVr hcl' (noClose_cycleReading ⟨hVr, hV⟩ hcyc) hepi
        (fun _ => heval) (Y := fun _ => ρ) fun _ => hρ
  rw [← slices_closeUp_filledWord, slices_forgetWord_filledWord] at hZ₀
  have hr := isReadable_map_mapColours (hj := isRightDualCoend_toRightCoendLeg hF) (α := Λ)
    (hI := ht.2.1) (t := fun P f => t P f) (ht := ht.2.2.1) hH hH' hF₁ hF₂ (X := fun _ : Fin n => ρ)
    (fun _ => hρ) hcl
  have hr' := (isReadable_iff_of_equivalent he).1 hr
  obtain ⟨y, hy, a, ha, e⟩ := hV'
  obtain ⟨Z, hZ⟩ := _root_.DGGPR.exists_isOpened (forgetWord d).isPath hr' (c := V) ⟨hVr, hV⟩
    ((occurs_iff_of_equivalent he V).1 ⟨_, List.mem_map_of_mem hy, _, by
      rw [Slice.tgt_mapColours]; exact List.mem_map_of_mem ha, by simp [e]⟩)
  obtain ⟨hA', hval'⟩ := value_eq_of_rel (hZ₀.unique_of_equivalent he hr hZ) hA
  exact ⟨E, d, Z, hE, hd, hr', hZ, hA', hval'.symm.trans (hval.trans
    (congrArg (t ⟨V, hV⟩) (strandEnd_cut List.length_ofFn f)))⟩

/-- There are fingers from the projective strands when the pairing of the coend is
non-degenerate. -/
theorem exists_hasFingers (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hI : ModifiedTrace.IsIdeal (isProjective C)) {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : IsLeftCoendPairing F i w) (hn : IsNondegeneratePairing w) :
    ∃ H : C, ∀ red : C → Prop,
      HasFingers (toRightCoendLeg i) H fun X => ¬ red X ∧ isProjective C X := by
  obtain ⟨Y, -, -, hY⟩ := exists_freshColours hC h1 hw.1 1 ∅ Set.finite_empty
  have : Epi (toRightCoendLeg i (Y 0)) := by
    have := hY 0 (𝟙_ C)
    rw [show toRightCoendLeg i (Y 0) =
      (ρ_ _).inv ≫ toRightCoendLeg i (Y 0) ▷ 𝟙_ C ≫ (ρ_ F).hom by simp]
    infer_instance
  have : IsIso (pairingTranspose w) := hn
  refine ⟨Y 0, hasFingers_of_copairing hw.isRightCoendPairing_toRightCoendLeg.2
    (c := η_ F (Fᘁ : C) ≫ F ◁ inv (pairingTranspose w)) ?_ (Y 0) hI⟩
  refine Eq.trans ?_ (IsIso.hom_inv_id (pairingTranspose w))
  change _ = ((ρ_ F).inv ≫ F ◁ η_ F (Fᘁ : C) ≫ (α_ F F (Fᘁ : C)).inv ≫ w ▷ (Fᘁ : C) ≫
    (λ_ (Fᘁ : C)).hom) ≫ inv (pairingTranspose w)
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc,
    associator_inv_naturality_right_assoc, leftUnitor_naturality]

/-- **Deformable bichrome graphs in space have one value**, at whichever blue edges they are
cut. -/
theorem IsGraphValueAt.eq_of_isDeformableTo (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom)
    {hF : IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : IsLeftCoendPairing F i w) (hn : IsNondegeneratePairing w)
    {G' : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hG : G.IsDeformableTo G') {V V' : C} {x x' : k} (h : IsGraphValueAt k θ hF Λ t G V x)
    (h' : IsGraphValueAt k θ hF Λ t G' V' x') : x = x' := by
  obtain ⟨H, hH⟩ := exists_hasFingers hC h1 ht.2.1 hw hn
  obtain ⟨ρ, hρ⟩ := exists_freshColour hC h1
    (((finite_blue G).union (finite_blue G')).union (Set.toFinite {F, (Fᘁ : C), H}))
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    at hρ
  obtain ⟨⟨hG₁, hG₂⟩, hF₁, hF₂, hH'⟩ := hρ
  obtain ⟨E, d, Z, hE, hd, hr, hZ, hA, rfl⟩ := h.exists_isOpened (red := (· = ρ)) hC h1 hθ ht
    (hH _) (Ne.symm hH') (Ne.symm hF₁) (Ne.symm hF₂) (fun r c hr hc => hG₁ ⟨r, hc ▸ hr⟩) rfl
  obtain ⟨E', d', Z', hE', hd', -, hZ', -, rfl⟩ := h'.exists_isOpened (red := (· = ρ)) hC h1 hθ ht
    (hH _) (Ne.symm hH') (Ne.symm hF₁) (Ne.symm hF₂) (fun r c hr hc => hG₂ ⟨r, hc ▸ hr⟩) rfl
  exact value_eq_of_isDeformableTo hG hE hE' hd hd' hr hZ hZ' hA

end DGGPR

end
