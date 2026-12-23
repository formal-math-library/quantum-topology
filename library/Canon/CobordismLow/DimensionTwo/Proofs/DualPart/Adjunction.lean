import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions of a marked space and adjunctions in its bicategory

The two zigzags of a unit and a counit on a 4-simplex of a marked space are, read between the
chosen composites, the two zigzags in the homotopy bicategory. So the 4-simplices with the two
triangle identities are the adjunctions of that bicategory, and these compose.

## Main results

* `CobordismLow.DimensionTwo.DualPart.leftZigzag_eq`, `rightZigzag_eq`: the zigzags compared.
* `CobordismLow.DimensionTwo.DualPart.exists_adjunction`: an adjunction cell gives an adjunction.
* `CobordismLow.DimensionTwo.DualPart.exists_isAdjunctionCell`: an adjunction gives an adjunction
  cell.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLow.DimensionTwo.DualPart

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}
  {f : MarkedArr h a b} {g : MarkedArr h b a}

/-- The zigzag on the left adjoint, between chosen composites. -/
noncomputable def zigLeft (η : (idArr a).point ⟶ (compArr f g).point)
    (ε : (compArr g f).point ⟶ (idArr b).point) : f.point ⟶ f.point :=
  (leftUnitorIso f).inv ≫ horCell η (𝟙 f.point) ≫ (assocIso f g f).hom ≫
    horCell (𝟙 f.point) ε ≫ (rightUnitorIso f).hom

/-- The zigzag on the right adjoint, between chosen composites. -/
noncomputable def zigRight (η : (idArr a).point ⟶ (compArr f g).point)
    (ε : (compArr g f).point ⟶ (idArr b).point) : g.point ⟶ g.point :=
  (rightUnitorIso g).inv ≫ horCell (𝟙 g.point) η ≫ (assocIso g f g).inv ≫
    horCell ε (𝟙 g.point) ≫ (leftUnitorIso g).hom

section Simplex

variable {ω : levelPoint W 4}
  (B₀ : (⟨edgeOf W ω 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point)
  (A₁ : (⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
  (B₂ : (⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point)
  (A₃ : (⟨edgeOf W ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)

/-- The bracket of the middle sides. -/
noncomputable def middleBracket : h.isPinned.Cell (edgeOf W ω 1 3) (compArr f g).edge :=
  bracket (i := 1) (j := 2) (k := 3) (by decide) (by decide) A₁.hom B₂.hom

/-- The bracket of the first two sides. -/
noncomputable def firstBracket : h.isPinned.Cell (edgeOf W ω 0 2) (compArr g f).edge :=
  bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) B₀.hom A₁.hom

instance : IsIso (middleBracket A₁ B₂) := isIso_bracket _ _
instance : IsIso (firstBracket B₀ A₁) := isIso_bracket _ _

/-- A unit between chosen composites, read on the simplex. -/
noncomputable def unitOn (η : (idArr a).point ⟶ (compArr f g).point) :
    h.isPinned.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3) :=
  unitCell ω 1 (markAt_eq_of_cell (by decide) A₁.hom).1 ≫ η ≫ inv (middleBracket A₁ B₂)

/-- A counit between chosen composites, read on the simplex. -/
noncomputable def counitOn (ε : (compArr g f).point ⟶ (idArr b).point) :
    h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2) :=
  firstBracket B₀ A₁ ≫ ε ≫ inv (unitCell ω 2 (markAt_eq_of_cell (by decide) A₁.hom).2)

/-- Cells between degenerate edges of a simplex commute with the cells to identity edges. -/
theorem degenerateCell_comp_unitCell {N : ℕ} {ω : levelPoint W N} {i i' : Fin (N + 1)}
    (κ : h.isPinned.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω))
    (hi : markAt σ ω i = a.mark) (hi' : markAt σ ω i' = a.mark) :
    h.isPinned.degenerateCell i i' κ ≫ unitCell ω i' hi' = unitCell ω i hi := by
  refine (h.isPinned.face_comp _ _ _ _ _ _).symm.trans (congrArg (h.isPinned.face _ _ _) ?_)
  exact h.isPinned.cell_zero_eq _ _

variable (η : (idArr a).point ⟶ (compArr f g).point) (ε : (compArr g f).point ⟶ (idArr b).point)

/-- The copy of a counit on the last two sides. -/
theorem copyCounit_counitOn :
    h.isPinned.copyCounit (A₁.hom ≫ A₃.inv) (B₀.hom ≫ B₂.inv) (counitOn B₀ A₁ ε) =
      bracket (i := 2) (j := 3) (k := 4) (by decide) (by decide) B₂.hom A₃.hom ≫ ε ≫
        inv (unitCell ω 2 (markAt_eq_of_cell (by decide) A₁.hom).2) := by
  rw [IsPinned.copyCounit, counitOn, firstBracket, ← paste_self, ← Category.assoc, paste_bracket]
  simp

/-- The first half of the zigzag on the left adjoint. -/
theorem leftZigzag_first :
    h.isPinned.hcomp (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 1) (j' := 3) (k' := 4)
        (by decide) (by decide) (by decide) (by decide)
        (h.isPinned.sourceCell (i := 3) (j := 4) (i' := 1) (j' := 2) (by decide) (by decide)
          (inv (A₁.hom ≫ A₃.inv)) ≫ unitOn A₁ B₂ η) (𝟙 _) ≫
      bracket (i := 1) (j := 3) (k := 4) (by decide) (by decide) (middleBracket A₁ B₂) A₃.hom =
    A₃.hom ≫ (leftUnitorIso f).inv ≫ horCell η (𝟙 f.point) := by
  have h₁ := (markAt_eq_of_cell (f := f) (by decide) A₁.hom).1
  have h₃ := (markAt_eq_of_cell (f := f) (by decide) A₃.hom).1
  rw [← paste_self, paste_bracket, unitOn, IsPinned.sourceCell, ← Category.assoc,
    degenerateCell_comp_unitCell _ h₃ h₁, Category.assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, Category.id_comp]
  have := bracket_leftUnitor (i := (3 : Fin 5)) (l := 4) (f := f) (by decide) h₃ A₃.hom
  conv_rhs => rw [← this, Category.assoc, Iso.hom_inv_id_assoc, bracket_horCell, Category.comp_id]

/-- The zigzag on the left adjoint of a simplex is the zigzag between chosen composites. -/
theorem leftZigzag_eq :
    h.isPinned.leftZigzag (A₁.hom ≫ A₃.inv) (B₀.hom ≫ B₂.inv) (unitOn A₁ B₂ η)
        (counitOn B₀ A₁ ε) = A₃.hom ≫ zigLeft η ε ≫ A₁.inv := by
  have h₂ := (markAt_eq_of_cell (f := f) (by decide) A₁.hom).2
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (1 : Fin 5) ≤ 3))
    (hjk := (of_decide_eq_true rfl : (3 : Fin 5) ≤ 4)) (middleBracket A₁ B₂) A₃.hom
  have second : h.isPinned.hcomp (ω := ω) (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2) (k' := 2)
        (by decide) (by decide) (by decide) (by decide) (𝟙 _)
        (h.isPinned.copyCounit (A₁.hom ≫ A₃.inv) (B₀.hom ≫ B₂.inv) (counitOn B₀ A₁ ε)) ≫
      bracket (i := 1) (j := 2) (k := 2) (by decide) (by decide) A₁.hom (unitCell ω 2 h₂) =
      bracket (i := 1) (j := 3) (k := 4) (by decide) (by decide) (middleBracket A₁ B₂) A₃.hom ≫
        (assocIso f g f).hom ≫ horCell (𝟙 f.point) ε := by
    rw [← paste_self, paste_bracket, copyCounit_counitOn, Category.id_comp, Category.assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← Category.assoc, middleBracket,
      bracket_bracket_associator, bracket_horCell, Category.comp_id]
  have hρ := bracket_rightUnitor (i := (1 : Fin 5)) (l := 2) (f := f) (by decide) h₂ A₁.hom
  rw [IsPinned.leftZigzag, ← cancel_mono A₁.hom]
  simp only [zigLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (congrArg (fun u => _ ≫ _ ≫ u) hρ.symm).trans ?_
  rw [← Category.assoc (h.isPinned.hcomp _ _ _ _ (𝟙 _) _), second]
  simp only [← Category.assoc]
  rw [leftZigzag_first]
  simp only [Category.assoc]

/-- The zigzag on the right adjoint of a simplex is the zigzag between chosen composites. -/
theorem rightZigzag_eq :
    h.isPinned.rightZigzag (unitOn A₁ B₂ η) (counitOn B₀ A₁ ε) =
      B₀.hom ≫ zigRight η ε ≫ B₂.inv := by
  have h₁ := (markAt_eq_of_cell (f := f) (by decide) A₁.hom).1
  have h₂ := (markAt_eq_of_cell (f := f) (by decide) A₁.hom).2
  have first : h.isPinned.hcomp (ω := ω) (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) (𝟙 _) (unitOn A₁ B₂ η) ≫
      bracket (i := 0) (j := 1) (k := 3) (by decide) (by decide) B₀.hom (middleBracket A₁ B₂) =
      B₀.hom ≫ (rightUnitorIso g).inv ≫ horCell (𝟙 g.point) η := by
    rw [← paste_self, paste_bracket, unitOn, Category.id_comp, Category.assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
    have := bracket_rightUnitor (i := (0 : Fin 5)) (l := 1) (f := g) (by decide) h₁ B₀.hom
    conv_rhs => rw [← this, Category.assoc, Iso.hom_inv_id_assoc, bracket_horCell,
      Category.comp_id]
  have second : h.isPinned.hcomp (ω := ω) (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) (counitOn B₀ A₁ ε) (𝟙 _) ≫
      bracket (i := 2) (j := 2) (k := 3) (by decide) (by decide) (unitCell ω 2 h₂) B₂.hom =
      bracket (i := 0) (j := 1) (k := 3) (by decide) (by decide) B₀.hom (middleBracket A₁ B₂) ≫
        (assocIso g f g).inv ≫ horCell ε (𝟙 g.point) := by
    rw [← paste_self, paste_bracket, middleBracket,
      ← bracket_bracket_associator (by decide : (0 : Fin 5) ≤ 1) (by decide : (1 : Fin 5) ≤ 2)
        (by decide : (2 : Fin 5) ≤ 3), Category.assoc, Iso.hom_inv_id_assoc, bracket_horCell,
      Category.id_comp, Category.comp_id, counitOn, firstBracket, Category.assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  have hl := bracket_leftUnitor (i := (2 : Fin 5)) (l := 3) (f := g) (by decide) h₂ B₂.hom
  rw [IsPinned.rightZigzag, ← cancel_mono B₂.hom]
  simp only [zigRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  conv_lhs => rw [← hl]
  rw [← Category.assoc (h.isPinned.hcomp _ _ _ _ (counitOn B₀ A₁ ε) _), second]
  simp only [← Category.assoc]
  rw [first]
  simp only [Category.assoc]

/-- The triangle identities on the simplex are those between chosen composites. -/
theorem isTriangleData_on_iff :
    h.isPinned.IsTriangleData (A₁.hom ≫ A₃.inv) (B₀.hom ≫ B₂.inv) (unitOn A₁ B₂ η)
        (counitOn B₀ A₁ ε) ↔ zigLeft η ε = 𝟙 f.point ∧ zigRight η ε = 𝟙 g.point := by
  constructor
  · rintro ⟨hl, hr⟩
    rw [leftZigzag_eq, Category.assoc, Iso.inv_hom_id_assoc] at hl
    rw [rightZigzag_eq, cancel_epi] at hr
    refine ⟨(cancel_epi A₁.hom).1 ((cancel_mono A₁.inv).1 ?_), (cancel_mono B₂.inv).1 ?_⟩
    · rw [Category.assoc, hl, Category.comp_id, Iso.hom_inv_id]
    · rw [hr, Category.id_comp]
  · rintro ⟨hl, hr⟩
    constructor
    · rw [leftZigzag_eq, hl, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.hom_inv_id]
    · rw [rightZigzag_eq, hr, Category.id_comp]

end Simplex

/-- The zigzags between chosen composites are trivial exactly for adjunctions. -/
theorem triangles_iff {a b : MarkedBicat h} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g)
    (ε : g ≫ f ⟶ 𝟙 b) :
    (Bicategory.leftZigzag η ε = (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv ∧
      Bicategory.rightZigzag η ε =
        (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv) ↔
      zigLeft η ε = 𝟙 f.point ∧ zigRight η ε = 𝟙 g.point := by
  have hl : zigLeft η ε = (Bicategory.leftUnitor f).inv ≫ Bicategory.leftZigzag η ε ≫
      (Bicategory.rightUnitor f).hom := by
    simp only [Bicategory.leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso]
    simp
    rfl
  have hr : zigRight η ε = (Bicategory.rightUnitor g).inv ≫ Bicategory.rightZigzag η ε ≫
      (Bicategory.leftUnitor g).hom := by
    simp only [Bicategory.rightZigzag, bicategoricalComp, BicategoricalCoherence.assoc'_iso]
    simp
    rfl
  rw [hl, hr]
  refine and_congr ⟨fun e => ?_, fun e => ?_⟩ ⟨fun e => ?_, fun e => ?_⟩
  · rw [e]; simp; rfl
  · have e' : (Bicategory.leftUnitor f).inv ≫ Bicategory.leftZigzag η ε ≫
        (Bicategory.rightUnitor f).hom = 𝟙 f := e
    rw [← cancel_epi (Bicategory.leftUnitor f).inv, ← cancel_mono (Bicategory.rightUnitor f).hom]
    simpa using e'
  · rw [e]; simp; rfl
  · have e' : (Bicategory.rightUnitor g).inv ≫ Bicategory.rightZigzag η ε ≫
        (Bicategory.leftUnitor g).hom = 𝟙 g := e
    rw [← cancel_epi (Bicategory.rightUnitor g).inv, ← cancel_mono (Bicategory.leftUnitor g).hom]
    simpa using e'

/-- An edge between two vertices of a simplex as an arrow of the bicategory. -/
def simplexArr {N : ℕ} (ω : levelPoint W N) {i j : Fin (N + 1)} (hij : i ≤ j) :
    (⟨markAt σ ω i⟩ : MarkedBicat h) ⟶ ⟨markAt σ ω j⟩ :=
  ⟨edgeOf W ω i j, congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω hij).1,
    congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω hij).2⟩

/-- A simplex with the two triangle identities gives an adjunction between its two middle
sides. -/
theorem exists_adjunction {ω : levelPoint W 4}
    {α : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)}
    {β : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)} [IsIso α] [IsIso β]
    {η : h.isPinned.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)}
    {ε : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}
    (hd : h.isPinned.IsTriangleData α β η ε) :
    ∃ (a b : MarkedBicat h) (f : a ⟶ b) (g : b ⟶ a), f.edge = edgeOf W ω 1 2 ∧
      g.edge = edgeOf W ω 2 3 ∧ Nonempty (Bicategory.Adjunction f g) := by
  have hba : markAt σ ω 1 = markAt σ ω 3 := by
    obtain ⟨h₁, h₂⟩ := markOf_eq_of_cell (h := h) α
    have := (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω
      (by decide : (1 : Fin 5) ≤ 2)).1).symm.trans (h₁.trans
        (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω (by decide : (3 : Fin 5) ≤ 4)).1))
    exact this
  let f : MarkedArr h ⟨markAt σ ω 1⟩ ⟨markAt σ ω 2⟩ := simplexArr ω (by decide)
  let g : MarkedArr h ⟨markAt σ ω 2⟩ ⟨markAt σ ω 1⟩ :=
    ⟨edgeOf W ω 2 3, congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω (by decide)).1,
      (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω (by decide)).2).trans hba.symm⟩
  let B₀ : (⟨edgeOf W ω 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point := asIso β
  let A₁ : (⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point := Iso.refl _
  let B₂ : (⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point := Iso.refl _
  let A₃ : (⟨edgeOf W ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point := (asIso α).symm
  let η' := inv (unitCell ω 1 (markAt_eq_of_cell (by decide) A₁.hom).1) ≫ η ≫ middleBracket A₁ B₂
  let ε' := inv (firstBracket B₀ A₁) ≫ ε ≫ unitCell ω 2 (markAt_eq_of_cell (by decide) A₁.hom).2
  have congr : ∀ (α' : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
      (β' : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso α'] [IsIso β'] η₁ ε₁,
      α = α' → β = β' → η = η₁ → ε = ε₁ → h.isPinned.IsTriangleData α' β' η₁ ε₁ := by
    intro α' β' _ _ η₁ ε₁ e₁ e₂ e₃ e₄
    subst e₁ e₂ e₃ e₄
    exact hd
  have hd' : h.isPinned.IsTriangleData (A₁.hom ≫ A₃.inv) (B₀.hom ≫ B₂.inv) (unitOn A₁ B₂ η')
      (counitOn B₀ A₁ ε') :=
    congr _ _ _ _ (Category.id_comp _).symm (Category.comp_id _).symm
      (by simp [unitOn, η']) (by simp [counitOn, ε'])
  obtain ⟨hl, hr⟩ := (triangles_iff (f := f) (g := g) η' ε').2
    ((isTriangleData_on_iff B₀ A₁ B₂ A₃ η' ε').1 hd')
  exact ⟨_, _, f, g, rfl, rfl, ⟨⟨η', ε', hl, hr⟩⟩⟩

/-- An adjunction of the bicategory is presented by a 4-simplex. -/
theorem exists_isAdjunctionCell {a b : MarkedBicat h} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    ∃ ω : levelPoint W 4, AdmitsAdjoints.IsAdjunctionCell W ω ∧
      SSet.π₀.mk (edgeOf W ω 1 2) = SSet.π₀.mk f.edge ∧
      SSet.π₀.mk (edgeOf W ω 2 3) = SSet.π₀.mk g.edge := by
  obtain ⟨ω, h₀, h₁, h₂, h₃⟩ := h.exists_four g.edge f.edge g.edge f.edge
    (g.end_eq.trans f.start_eq.symm) (f.end_eq.trans g.start_eq.symm)
    (g.end_eq.trans f.start_eq.symm)
  obtain ⟨B₀⟩ : Nonempty ((⟨edgeOf W ω 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point g) := HoPoint.nonempty_iso_of_π₀_eq h₀
  obtain ⟨A₁⟩ : Nonempty ((⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point f) := HoPoint.nonempty_iso_of_π₀_eq h₁
  obtain ⟨B₂⟩ : Nonempty ((⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point g) := HoPoint.nonempty_iso_of_π₀_eq h₂
  obtain ⟨A₃⟩ : Nonempty ((⟨edgeOf W ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point f) := HoPoint.nonempty_iso_of_π₀_eq h₃
  exact ⟨ω, h.isPinned.isAdjunctionCell_of_isTriangleData _ _ _ _
    ((isTriangleData_on_iff B₀ A₁ B₂ A₃ adj.unit adj.counit).2
      ((triangles_iff adj.unit adj.counit).1 ⟨adj.left_triangle, adj.right_triangle⟩)), h₁, h₂⟩

end CobordismLow.DimensionTwo.DualPart
