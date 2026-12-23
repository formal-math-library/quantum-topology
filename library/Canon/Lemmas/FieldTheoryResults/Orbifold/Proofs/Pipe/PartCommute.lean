/-
The idempotents of two parts commute.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Part
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Object
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleBimodule

/-!
# Parts that slide past each other

A bimodule with part crossings onto both sheets that slide past the vertex between the sheets
has commuting idempotents, and each commutes with the crossings of the other.  For a slide
carries the absorption of one idempotent over to the crossing of the other, and a contraction
with the line label is cancelled by closing the line.

## Main results

* `FieldTheoryResults.Orbifold.PartSlide.commute_crossing`, `PartSlide.idem_comm`,
  `PartSlide.commute_crossingBar`.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X : C} {P : BimoduleStructure D.A D.A X} {i j : Fin 2} {e f : X ⟶ X}
  {t s : X ⊗ D.T ⟶ D.T ⊗ X} {t' s' : D.T ⊗ X ⟶ X ⊗ D.T}

/-- A line contracted beside two maps is cancelled by closing it. -/
theorem eq_of_contraction_below {M N : C} {r : N ⊗ D.A ⟶ N}
    (one_r : N ◁ η[D.A] ≫ r = (ρ_ N).hom) {F G : M ⟶ N}
    (h : F ▷ D.T ≫ contraction r D.bimodule.actLeft =
      G ▷ D.T ≫ contraction r D.bimodule.actLeft) : F = G := by
  have e := congrArg D.average h
  rwa [average_whiskerRight_comp, average_whiskerRight_comp, D.average_contraction one_r,
    Category.comp_id, Category.comp_id] at e

/-- A sheet contracted before two maps is cancelled by closing the line. -/
theorem eq_of_contraction_above {M N : C} {l : D.A ⊗ M ⟶ M}
    (one_l : η[D.A] ▷ M ≫ l = (λ_ M).hom)
    (mul_l : μ[D.A] ▷ M ≫ l = (α_ D.A D.A M).hom ≫ D.A ◁ l ≫ l) {F G : M ⟶ N}
    (h : contraction (D.actAt i) l ≫ D.T ◁ F = contraction (D.actAt i) l ≫ D.T ◁ G) : F = G := by
  refine eq_of_sheet_contraction D i one_l mul_l ?_
  rw [← reassoc_of% cornerWeight_contraction i i.rev l,
    ← reassoc_of% cornerWeight_contraction i i.rev l, h]

/-- A crossing between two parts commutes with the idempotent that the slides carry to it. -/
theorem commute_of_absorbed (h' : IsPartCrossing D P j f s s')
    (bottom : f ▷ (D.T ⊗ D.T) ≫ dblCross t s = dblCross t s)
    (top : dblCross s t ≫ (D.T ⊗ D.T) ◁ f = dblCross s t) :
    f ▷ D.T ≫ t = t ≫ D.T ◁ f := by
  have b : f ▷ D.T ≫ t ≫ D.T ◁ f = t ≫ D.T ◁ f := by
    refine eq_of_contraction_below (D := D) (r := actSecondRight P.actRight D.T) ?_ ?_
    · exact (pairBimodule (D.sheetBimodule 0) P).actRight_one
    have q := congrArg (fun z => z ≫ (α_ D.T D.T X).hom ≫ D.T ◁ s') bottom
    simp only [dblCross, Category.assoc, Iso.inv_hom_id_assoc] at q
    rw [← MonoidalCategory.whiskerLeft_comp, h'.comp_bar, MonoidalCategory.whiskerLeft_comp,
      associator_inv_naturality_left_assoc] at q
    rw [← cancel_epi (α_ X D.T D.T).inv, ← cancel_mono (α_ D.T X D.T).hom]
    simpa [contraction_actSecondRight] using q
  have a : f ▷ D.T ≫ t ≫ D.T ◁ f = f ▷ D.T ≫ t := by
    refine eq_of_contraction_above (D := D) (i := j)
      (l := actFirstLeft P.actLeft D.T) (pairBimodule P (D.sheetBimodule 0)).one_actLeft
      (pairBimodule P (D.sheetBimodule 0)).mul_actLeft ?_
    have q := congrArg (fun z => s' ▷ D.T ≫ (α_ X D.T D.T).hom ≫ z) top
    simp only [dblCross, Category.assoc, Iso.hom_inv_id_assoc] at q
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, h'.bar_comp,
      ← associator_inv_naturality_right] at q
    simp only [comp_whiskerRight, Category.assoc] at q
    rw [contraction_actFirstLeft]
    rw [← cancel_mono (α_ D.T D.T X).inv]
    have hf : contraction (D.actAt j) P.actLeft ≫ D.T ◁ f =
        D.T ◁ f ≫ contraction (D.actAt j) P.actLeft :=
      (whiskerLeft_contraction_comm j h'.left).symm
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp] at q ⊢
    rw [← associator_naturality_middle_assoc, ← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hf]
    simpa using q
  exact a.symm.trans b

variable (D P) in
/-- Parts onto both sheets of one bimodule that slide past the vertex between the sheets. -/
structure PartSlide (e₀ : X ⟶ X) (t₀ : X ⊗ D.T ⟶ D.T ⊗ X) (t₀' : D.T ⊗ X ⟶ X ⊗ D.T)
    (e₁ : X ⟶ X) (t₁ : X ⊗ D.T ⟶ D.T ⊗ X) (t₁' : D.T ⊗ X ⟶ X ⊗ D.T) : Prop where
  /-- The part onto the first sheet. -/
  fst : IsPartCrossing D P 0 e₀ t₀ t₀'
  /-- The part onto the second sheet. -/
  snd : IsPartCrossing D P 1 e₁ t₁ t₁'
  /-- The slide between the sheets. -/
  slide : dblCross t₁ t₀ ≫ D.vertex ▷ X = X ◁ D.vertex ≫ dblCross t₀ t₁

namespace PartSlide

variable {e₀ e₁ : X ⟶ X} {t₀ t₁ : X ⊗ D.T ⟶ D.T ⊗ X} {t₀' t₁' : D.T ⊗ X ⟶ X ⊗ D.T}
  (h : PartSlide D P e₀ t₀ t₀' e₁ t₁ t₁')

include h

/-- The double crossing between the sheets, moved across the vertex. -/
theorem dblCross_snd_fst : dblCross t₁ t₀ = X ◁ D.vertex ≫ dblCross t₀ t₁ ≫ D.vertexBar ▷ X := by
  rw [← reassoc_of% h.slide, ← comp_whiskerRight, D.vertex_vertexBar]
  have q := above_crossing_pass D h.snd.crossing
  have p : dblCross t₁ t₀ ≫ contraction (D.actAt 1) D.bimodule.actLeft ▷ X = dblCross t₁ t₀ := by
    have e := contraction_natural (f := 𝟙 D.T) (r := D.actAt 1) (r' := D.actAt 1) (by simp)
      h.fst.crossing.left.symm
    simp only [id_tensorHom, contraction_actFirstLeft, Category.assoc] at e
    rw [← cancel_mono (α_ D.T D.T X).inv] at e
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at e
    simp only [dblCross, Category.assoc]
    rw [e, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h.snd.crossing.comp_above]
  exact p.symm

/-- The other double crossing between the sheets, moved across the vertex. -/
theorem dblCross_fst_snd : dblCross t₀ t₁ = X ◁ D.vertexBar ≫ dblCross t₁ t₀ ≫ D.vertex ▷ X := by
  rw [h.slide, ← MonoidalCategory.whiskerLeft_comp_assoc, D.vertexBar_vertex]
  simp only [dblCross]
  rw [reassoc_of% below_crossing_pass D h.fst.crossing, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h.snd.crossing.below_comp]

/-- The idempotent of one part commutes with the crossing of the other. -/
theorem commute_crossing :
    e₀ ▷ D.T ≫ t₁ = t₁ ≫ D.T ◁ e₀ ∧ e₁ ▷ D.T ≫ t₀ = t₀ ≫ D.T ◁ e₁ := by
  have b₀ : e₀ ▷ (D.T ⊗ D.T) ≫ dblCross t₁ t₀ = dblCross t₁ t₀ := by
    rw [h.dblCross_snd_fst, ← whisker_exchange_assoc, ← Category.assoc (e₀ ▷ _),
      whiskerRight_dblCross, h.fst.below]
  have b₁ : e₁ ▷ (D.T ⊗ D.T) ≫ dblCross t₀ t₁ = dblCross t₀ t₁ := by
    rw [h.dblCross_fst_snd, ← whisker_exchange_assoc, ← Category.assoc (e₁ ▷ _),
      whiskerRight_dblCross, h.snd.below]
  have a₀ : dblCross t₀ t₁ ≫ (D.T ⊗ D.T) ◁ e₀ = dblCross t₀ t₁ := by
    conv_lhs => rw [h.dblCross_fst_snd]
    simp only [Category.assoc]
    rw [← whisker_exchange, reassoc_of% dblCross_whiskerLeft, h.fst.above,
      ← h.dblCross_fst_snd]
  have a₁ : dblCross t₁ t₀ ≫ (D.T ⊗ D.T) ◁ e₁ = dblCross t₁ t₀ := by
    conv_lhs => rw [h.dblCross_snd_fst]
    simp only [Category.assoc]
    rw [← whisker_exchange, reassoc_of% dblCross_whiskerLeft, h.snd.above,
      ← h.dblCross_snd_fst]
  exact ⟨commute_of_absorbed h.fst b₀ a₀, commute_of_absorbed h.snd b₁ a₁⟩

/-- The idempotents commute. -/
theorem idem_comm : e₀ ≫ e₁ = e₁ ≫ e₀ := by
  have c := h.commute_crossing.1
  have hC : e₀ ▷ D.T ≫ contraction P.actRight D.bimodule.actLeft =
      contraction P.actRight D.bimodule.actLeft ≫ e₀ ▷ D.T :=
    whiskerRight_comp_contraction D h.fst.right
  have hC₁ : e₁ ▷ D.T ≫ contraction P.actRight D.bimodule.actLeft =
      contraction P.actRight D.bimodule.actLeft ≫ e₁ ▷ D.T :=
    whiskerRight_comp_contraction D h.snd.right
  have cc : contraction P.actRight D.bimodule.actLeft ≫
      contraction P.actRight D.bimodule.actLeft = contraction P.actRight D.bimodule.actLeft :=
    contraction_comp D.comul_mul P.actRight_one P.actRight_mul
      (contraction_isBalanced P.actRight_mul D.bimodule.mul_actLeft)
  have bb : contraction (D.actAt 1) P.actLeft ≫ contraction (D.actAt 1) P.actLeft =
      contraction (D.actAt 1) P.actLeft :=
    contraction_comp D.comul_mul (D.actAt_one 1) (D.actAt_mul 1)
      (contraction_isBalanced (D.actAt_mul 1) P.mul_actLeft)
  have below : e₁ ≫ e₀ ≫ e₁ = e₀ ≫ e₁ := by
    refine eq_of_contraction_below (D := D) P.actRight_one ?_
    have q : (t₁ ≫ t₁') ≫ e₀ ▷ D.T ≫ t₁ ≫ t₁' = e₀ ▷ D.T ≫ t₁ ≫ t₁' := by
      simp only [Category.assoc]
      rw [reassoc_of% c, reassoc_of% h.snd.bar_comp, ← reassoc_of% whiskerLeft_contraction_comm 1
        h.fst.left, h.snd.crossingBar.above_comp, reassoc_of% h.snd.above]
    rw [h.snd.comp_bar] at q
    simp only [Category.assoc] at q
    rw [← reassoc_of% hC, ← reassoc_of% hC₁, cc] at q
    simpa using q
  have above : e₁ ≫ e₀ ≫ e₁ = e₁ ≫ e₀ := by
    refine eq_of_contraction_above (D := D) (i := 1) P.one_actLeft P.mul_actLeft ?_
    have q : (t₁' ≫ t₁) ≫ D.T ◁ e₀ ≫ t₁' ≫ t₁ = (t₁' ≫ t₁) ≫ D.T ◁ e₀ := by
      simp only [Category.assoc]
      rw [← reassoc_of% c, reassoc_of% h.snd.comp_bar, h.snd.crossing.below_comp, h.snd.below, c]
    rw [h.snd.bar_comp] at q
    simp only [Category.assoc] at q
    rw [← reassoc_of% whiskerLeft_contraction_comm 1 h.fst.left,
      ← reassoc_of% whiskerLeft_contraction_comm 1 h.snd.left, bb,
      ← whiskerLeft_contraction_comm 1 h.fst.left] at q
    simp only [MonoidalCategory.whiskerLeft_comp]
    rw [← reassoc_of% whiskerLeft_contraction_comm 1 h.snd.left,
      ← reassoc_of% whiskerLeft_contraction_comm 1 h.fst.left,
      ← whiskerLeft_contraction_comm 1 h.snd.left,
      ← reassoc_of% whiskerLeft_contraction_comm 1 h.snd.left,
      ← whiskerLeft_contraction_comm 1 h.fst.left]
    simpa using q
  exact below.symm.trans above

/-- The idempotent of one part commutes with the crossing back of the other. -/
theorem commute_crossingBar :
    D.T ◁ e₀ ≫ t₁' = t₁' ≫ e₀ ▷ D.T ∧ D.T ◁ e₁ ≫ t₀' = t₀' ≫ e₁ ▷ D.T := by
  have key : ∀ {i : Fin 2} {e f : X ⟶ X} {t : X ⊗ D.T ⟶ D.T ⊗ X} {t' : D.T ⊗ X ⟶ X ⊗ D.T},
      IsPartCrossing D P i e t t' → D.A ◁ f ≫ P.actLeft = P.actLeft ≫ f →
      f ▷ D.A ≫ P.actRight = P.actRight ≫ f → e ≫ f = f ≫ e →
      f ▷ D.T ≫ t = t ≫ D.T ◁ f → D.T ◁ f ≫ t' = t' ≫ f ▷ D.T := by
    intro i e f t t' hp hl hr hef hc
    have q : t' ≫ (f ▷ D.T ≫ t) ≫ t' = t' ≫ (t ≫ D.T ◁ f) ≫ t' := by rw [hc]
    simp only [Category.assoc] at q
    rw [hp.comp_bar, reassoc_of% hp.bar_comp, ← comp_whiskerRight_assoc, ← hef,
      comp_whiskerRight_assoc, reassoc_of% hp.belowBar,
      whiskerRight_comp_contraction D hr, reassoc_of% hp.crossingBar.comp_below,
      ← reassoc_of% whiskerLeft_contraction_comm i hl, hp.crossingBar.above_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hef, MonoidalCategory.whiskerLeft_comp_assoc,
      hp.aboveBar] at q
    exact q.symm
  exact ⟨key h.snd h.fst.left h.fst.right h.idem_comm.symm h.commute_crossing.1,
    key h.fst h.snd.left h.snd.right h.idem_comm h.commute_crossing.2⟩

end PartSlide

end FieldTheoryResults.Orbifold

end
