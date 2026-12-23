import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ProductArrows
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjunction
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop

/-!
# Transformations are invertible at left adjoints

Let a 2-morphism between two left adjoints and one between their right adjoints be compatible with
the units and the counits. Then the first one is invertible: its inverse is the mate of the second.
The same holds for the cell between two 4-simplices which present adjunctions in a bisimplicial
space with marked objects.

## Main results

* `FurtherTheorems.TangleHypothesis.isIso_of_unit_of_counit`: in a bicategory.
* `FurtherTheorems.TangleHypothesis.isIso_edgeCell`: between 4-simplices.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace FurtherTheorems.TangleHypothesis

universe w v u

section Mates

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- A 2-morphism on a right adjoint which the unit absorbs is the identity. -/
theorem eq_id_of_unit_comp {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) {k : g ⟶ g}
    (h : adj.unit ≫ f ◁ k = adj.unit) : k = 𝟙 g := by
  have e : ∀ k : g ⟶ g, adj.homEquiv₁.symm ((ρ_ g).hom ≫ k) = adj.unit ≫ f ◁ k := fun k => by
    rw [Adjunction.homEquiv₁_symm_apply]
    bicategory
  have e' : (ρ_ g).hom ≫ k = (ρ_ g).hom ≫ 𝟙 g := adj.homEquiv₁.symm.injective <| by
    rw [e, e, h]
    simp
  exact (cancel_epi _).1 e'

/-- A 2-morphism on a right adjoint which the counit absorbs is the identity. -/
theorem eq_id_of_comp_counit {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) {k : g ⟶ g}
    (h : k ▷ f ≫ adj.counit = adj.counit) : k = 𝟙 g := by
  have e : ∀ k : g ⟶ g, adj.homEquiv₂ (k ▷ f ≫ adj.counit) = k ≫ (λ_ g).inv := fun k => by
    refine (congrArg adj.homEquiv₂ ?_).trans (adj.homEquiv₂.apply_symm_apply (k ≫ (λ_ g).inv))
    rw [Adjunction.homEquiv₂_symm_apply]
    bicategory
  have e' : k ≫ (λ_ g).inv = 𝟙 g ≫ (λ_ g).inv := by
    rw [← e, ← e, h]
    simp
  exact (cancel_mono _).1 e'

/-- A 2-morphism between left adjoints is invertible when another between the right adjoints is
compatible with it, the units and the counits. -/
theorem isIso_of_unit_of_counit {f f' : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (adj' : f' ⊣ g')
    (φ : f ⟶ f') (γ : g ⟶ g') (hη : adj.unit ≫ φ ▷ g ≫ f' ◁ γ = adj'.unit)
    (hε : γ ▷ f ≫ g' ◁ φ ≫ adj'.counit = adj.counit) : IsIso φ := by
  have h₁ : conjugateEquiv adj' adj φ ≫ γ = 𝟙 _ := eq_id_of_unit_comp adj' <| by
    rw [whiskerLeft_comp, reassoc_of% Adjunction.unit_conjugateEquiv adj' adj φ, hη]
  have h₂ : γ ≫ conjugateEquiv adj' adj φ = 𝟙 _ := eq_id_of_comp_counit adj <| by
    rw [comp_whiskerRight, Category.assoc, Adjunction.conjugateEquiv_counit adj' adj φ, hε]
  have : IsIso (conjugateEquiv adj' adj φ) := ⟨γ, h₁, h₂⟩
  exact conjugateEquiv_of_iso adj' adj φ

end Mates

variable {W : SimplicialObject (SimplicialObject SSet.{u})}

section Edge

variable (hW : IsPinned W) {N : ℕ} {ω ω' : levelPoint W N}

/-- The cell between two edges on a cell between two simplices. -/
noncomputable def edgeCell (Φ : hW.Cell ω ω') (i j : Fin (N + 1)) :
    hW.Cell (edgeOf W ω i j) (edgeOf W ω' i j) :=
  hW.face _ rfl rfl Φ

variable {hW} in
/-- Faces of faces of a cell between two simplices. -/
theorem face_face_simplex (Φ : hW.Cell ω ω') {m n : ℕ} {θ : ⦋m⦌ ⟶ ⦋n⦌} {t : ⦋n⦌ ⟶ ⦋N⦌}
    {ψ : ⦋m⦌ ⟶ ⦋N⦌} (e : θ ≫ t = ψ) (h₁ : levelMap θ (levelMap t ω) = levelMap ψ ω)
    (h₂ : levelMap θ (levelMap t ω') = levelMap ψ ω') :
    hW.face θ h₁ h₂ (hW.face t rfl rfl Φ) = hW.face ψ rfl rfl Φ := by
  apply HoPoint.arrow_injective
  rw [hW.arrow_face, hW.arrow_face, hW.arrow_face, HoArrow.map_map, ← Functor.map_comp,
    ← op_comp, e]

/-- The cells on the short sides of a triangle paste to the cell on the long side. -/
theorem paste_edgeCell (Φ : hW.Cell ω ω') {i j k : Fin (N + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) : paste hW hij hjk hij hjk (edgeCell hW Φ i j) (edgeCell hW Φ j k) =
      edgeCell hW Φ i k := by
  refine (paste_eq_face hW (hW.face (SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k) le_sup_left
    le_sup_left) rfl rfl Φ) (face_face_simplex Φ ?_ _ _) (face_face_simplex Φ ?_ _ _)).trans
    (face_face_simplex Φ ?_ _ _)
  all_goals
    ext q
    fin_cases q <;> simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
      sup_of_le_right hij, sup_of_le_right hjk, sup_of_le_right (hij.trans hjk)] <;> rfl

end Edge

section RightZigzag

variable {hW : IsPinned W} {ω ω' : levelPoint W 4} (Φ : hW.Cell ω ω')
  {η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)} {ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}
  {η' : hW.Cell (edgeOf W ω' 1 1) (edgeOf W ω' 1 3)}
  {ε' : hW.Cell (edgeOf W ω' 0 2) (edgeOf W ω' 2 2)}

/-- The zigzag on the right adjoint is natural. -/
theorem rightZigzag_comp_edgeCell (hη : η ≫ edgeCell hW Φ 1 3 = edgeCell hW Φ 1 1 ≫ η')
    (hε : ε ≫ edgeCell hW Φ 2 2 = edgeCell hW Φ 0 2 ≫ ε') :
    hW.rightZigzag η ε ≫ edgeCell hW Φ 2 3 = edgeCell hW Φ 0 1 ≫ hW.rightZigzag η' ε' := by
  have h₁ : paste hW (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 3) (by decide)
      (by decide) (by decide) (by decide) (𝟙 _) η ≫ edgeCell hW Φ 0 3 =
      edgeCell hW Φ 0 1 ≫ paste hW (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) (𝟙 _) η' := by
    rw [← paste_edgeCell hW Φ (i := 0) (j := 1) (k := 3) (by decide) (by decide), paste_comp, hη,
      ← paste_edgeCell hW Φ (i := 0) (j := 1) (k := 1) (by decide) (by decide), paste_comp,
      Category.id_comp, Category.comp_id, paste_edgeCell]
  have h₂ : paste hW (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3) (by decide)
      (by decide) (by decide) (by decide) ε (𝟙 _) ≫ edgeCell hW Φ 2 3 =
      edgeCell hW Φ 0 3 ≫ paste hW (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) ε' (𝟙 _) := by
    rw [← paste_edgeCell hW Φ (i := 2) (j := 2) (k := 3) (by decide) (by decide), paste_comp, hε,
      ← paste_edgeCell hW Φ (i := 0) (j := 2) (k := 3) (by decide) (by decide), paste_comp,
      Category.id_comp, Category.comp_id]
  rw [IsPinned.rightZigzag, IsPinned.rightZigzag, ← paste_self, ← paste_self, ← paste_self,
    ← paste_self, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

end RightZigzag

variable {S : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

/-- The cell on a degenerate edge is compatible with the cells to the identity edge. -/
theorem edgeCell_comp_unitCell {N : ℕ} {ω ω' : levelPoint W N} (Φ : h.isPinned.Cell ω ω')
    {a : MarkedBicat h} {i : Fin (N + 1)}
    (hi : markAt σ ω i = a.mark) (hi' : markAt σ ω' i = a.mark) :
    edgeCell h.isPinned Φ i i ≫ unitCell ω' i hi' = unitCell ω i hi := by
  obtain ⟨κ, hκ⟩ := exists_vertexCell_comp_unitCell (ω := ω) (ω' := ω') hi hi'
  refine Eq.trans (congrArg (· ≫ _) ?_) hκ
  rw [h.isPinned.cell_zero_eq κ (h.isPinned.face _ rfl rfl Φ)]
  refine (face_face_simplex Φ ?_ _ _).symm
  ext q
  fin_cases q <;> simp [SimplexCategory.mkOfLe, SimplexCategory.σ]

/-- Brackets absorb a cell between two simplices. -/
theorem edgeCell_comp_bracket {N : ℕ} {ω ω' : levelPoint W N} (Φ : h.isPinned.Cell ω ω')
    {a b c : MarkedBicat h} {f : MarkedArr h a b} {g : MarkedArr h b c} {i j k : Fin (N + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) (u : h.isPinned.Cell (edgeOf W ω' i j) f.edge)
    (v : h.isPinned.Cell (edgeOf W ω' j k) g.edge) :
    edgeCell h.isPinned Φ i k ≫ bracket hij hjk u v =
      bracket hij hjk (edgeCell h.isPinned Φ i j ≫ u) (edgeCell h.isPinned Φ j k ≫ v) := by
  rw [← paste_edgeCell h.isPinned Φ hij hjk, paste_bracket]

section Adjunction

variable {ω : levelPoint W 4}
  {α : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)}
  {β : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)}
  {η : h.isPinned.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)}
  {ε : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}
  {a b : MarkedBicat h} {f : a ⟶ b} {g : b ⟶ a}

/-- The adjunction of a 4-simplex with the two triangle identities has its unit and counit. -/
theorem exists_adjunction_unit_counit [IsIso α] [IsIso β] (hd : h.isPinned.IsTriangleData α β η ε)
    (A : (⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B : (⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point) :
    ∃ adj : Bicategory.Adjunction f g,
      unitCell ω 1 (markAt_eq_of_cell (by decide) A.hom).1 ≫ adj.unit = η ≫ middleBracket A B ∧
      firstBracket (asIso β ≪≫ B) A ≫ adj.counit =
        ε ≫ unitCell ω 2 (markAt_eq_of_cell (by decide) A.hom).2 := by
  let η' := inv (unitCell ω 1 (markAt_eq_of_cell (by decide : (1 : Fin 5) ≤ 2) A.hom).1) ≫ η ≫
    middleBracket A B
  let ε' := inv (firstBracket (asIso β ≪≫ B) A) ≫ ε ≫
    unitCell ω 2 (markAt_eq_of_cell (by decide : (1 : Fin 5) ≤ 2) A.hom).2
  have hd' : h.isPinned.IsTriangleData (A.hom ≫ ((asIso α).symm ≪≫ A).inv)
      ((asIso β ≪≫ B).hom ≫ B.inv) (unitOn A B η') (counitOn (asIso β ≪≫ B) A ε') := by
    convert hd using 1 <;> simp [unitOn, counitOn, η', ε']
  obtain ⟨hl, hr⟩ := (triangles_iff (f := f) (g := g) η' ε').2
    ((isTriangleData_on_iff _ A B _ η' ε').1 hd')
  exact ⟨⟨η', ε', hl, hr⟩, IsIso.hom_inv_id_assoc _ _, IsIso.hom_inv_id_assoc _ _⟩

end Adjunction

/-- Compatible cells between the left and between the right adjoints are invertible. -/
theorem isIso_of_horCell {a b : MarkedBicat h} {f f' : MarkedArr h a b} {g g' : MarkedArr h b a}
    (adj : Bicategory.Adjunction (a := a) (b := b) f g)
    (adj' : Bicategory.Adjunction (a := a) (b := b) f' g') (φ : f.point ⟶ f'.point)
    (γ : g.point ⟶ g'.point) (hη : adj.unit ≫ horCell φ γ = adj'.unit)
    (hε : horCell γ φ ≫ adj'.counit = adj.counit) : IsIso φ := by
  have e₁ : horCell φ (𝟙 g.point) ≫ horCell (𝟙 f'.point) γ = horCell φ γ := by
    rw [horCell_comp, Category.comp_id, Category.id_comp]
  have e₂ : horCell γ (𝟙 f.point) ≫ horCell (𝟙 g'.point) φ = horCell γ φ := by
    rw [horCell_comp, Category.comp_id, Category.id_comp]
  rw [← e₁] at hη
  rw [← e₂, Category.assoc] at hε
  obtain ⟨ψ, h₁, h₂⟩ := isIso_of_unit_of_counit adj adj' (show (show a ⟶ b from f) ⟶ f' from φ)
    (show (show b ⟶ a from g) ⟶ g' from γ) hη hε
  exact ⟨ψ, h₁, h₂⟩

/-- **Transformations are invertible at left adjoints.** A cell between two 4-simplices which
present adjunctions, compatible with the units and the counits, is invertible on the left
adjoints. -/
theorem isIso_edgeCell {ω ω' : levelPoint W 4}
    {α : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)}
    {β : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)}
    {η : h.isPinned.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)}
    {ε : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}
    {α' : h.isPinned.Cell (edgeOf W ω' 1 2) (edgeOf W ω' 3 4)}
    {β' : h.isPinned.Cell (edgeOf W ω' 0 1) (edgeOf W ω' 2 3)}
    {η' : h.isPinned.Cell (edgeOf W ω' 1 1) (edgeOf W ω' 1 3)}
    {ε' : h.isPinned.Cell (edgeOf W ω' 0 2) (edgeOf W ω' 2 2)}
    [IsIso α] [IsIso β] [IsIso α'] [IsIso β']
    (hd : h.isPinned.IsTriangleData α β η ε) (hd' : h.isPinned.IsTriangleData α' β' η' ε')
    (Φ : h.isPinned.Cell ω ω')
    (hη : η ≫ edgeCell h.isPinned Φ 1 3 = edgeCell h.isPinned Φ 1 1 ≫ η')
    (hε : ε ≫ edgeCell h.isPinned Φ 2 2 = edgeCell h.isPinned Φ 0 2 ≫ ε') :
    IsIso (edgeCell h.isPinned Φ 1 2) := by
  have hβ : β ≫ edgeCell h.isPinned Φ 2 3 = edgeCell h.isPinned Φ 0 1 ≫ β' := by
    rw [← hd.right, ← hd'.right]
    exact rightZigzag_comp_edgeCell Φ hη hε
  let a : MarkedBicat h := ⟨markAt σ ω 1⟩
  let b : MarkedBicat h := ⟨markAt σ ω 2⟩
  have ends : ∀ (ω : levelPoint W 4) {i j : Fin 5} (hij : i ≤ j),
      markOf σ (startOf (edgeOf W ω i j)) = markAt σ ω i ∧
        markOf σ (endOf (edgeOf W ω i j)) = markAt σ ω j := fun ω i j hij =>
    ⟨congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω hij).1,
      congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω hij).2⟩
  let f : MarkedArr h a b := ⟨edgeOf W ω 1 2, (ends ω (by decide)).1, (ends ω (by decide)).2⟩
  have h₃ : markAt σ ω 3 = markAt σ ω 1 :=
    (ends ω (by decide : (3 : Fin 5) ≤ 4)).1.symm.trans
      ((markOf_eq_of_cell (h := h) α).1.symm.trans (ends ω (by decide)).1)
  let g : MarkedArr h b a := ⟨edgeOf W ω 2 3, (ends ω (by decide)).1,
    (ends ω (by decide)).2.trans h₃⟩
  let φ := edgeCell h.isPinned Φ 1 2
  let γ := edgeCell h.isPinned Φ 2 3
  let f' : MarkedArr h a b := ⟨edgeOf W ω' 1 2,
    (markOf_eq_of_cell (h := h) φ).1.symm.trans f.start_eq,
    (markOf_eq_of_cell (h := h) φ).2.symm.trans f.end_eq⟩
  let g' : MarkedArr h b a := ⟨edgeOf W ω' 2 3,
    (markOf_eq_of_cell (h := h) γ).1.symm.trans g.start_eq,
    (markOf_eq_of_cell (h := h) γ).2.symm.trans g.end_eq⟩
  obtain ⟨adj, hu, hc⟩ := exists_adjunction_unit_counit (f := f) (g := g) hd (Iso.refl _)
    (Iso.refl _)
  obtain ⟨adj', hu', hc'⟩ := exists_adjunction_unit_counit (f := f') (g := g') hd' (Iso.refl _)
    (Iso.refl _)
  have h₁ : adj.unit ≫ horCell (f := f) (f' := f') (g := g) (g' := g') φ γ = adj'.unit := by
    refine (cancel_epi (unitCell ω 1 (markAt_eq_of_cell (f := f) (by decide) (𝟙 _)).1)).1 ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hu)).trans ?_
    rw [← edgeCell_comp_unitCell Φ _ (markAt_eq_of_cell (f := f') (by decide) (𝟙 _)).1]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hu')).symm
    rw [← Category.assoc, ← hη, Category.assoc, Category.assoc, middleBracket, middleBracket,
      edgeCell_comp_bracket, bracket_horCell]
    refine congrArg (η ≫ ·) (congrArg₂ (bracket _ _) ?_ ?_)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  have h₂ : horCell (f := g) (f' := g') (g := f) (g' := f') γ φ ≫ adj'.counit = adj.counit := by
    refine (cancel_epi (firstBracket (f := f) (g := g) (asIso β ≪≫ Iso.refl _) (Iso.refl _))).1 ?_
    have e : ε ≫ unitCell ω 2 (markAt_eq_of_cell (f := f) (by decide) (𝟙 _)).2 =
        edgeCell h.isPinned Φ 0 2 ≫ ε' ≫
          unitCell ω' 2 (markAt_eq_of_cell (f := f') (by decide) (𝟙 _)).2 := by
      rw [← edgeCell_comp_unitCell Φ _ (markAt_eq_of_cell (f := f') (by decide) (𝟙 _)).2,
        ← Category.assoc, hε, Category.assoc]
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) hc').trans (e.symm.trans hc.symm))
    rw [← Category.assoc, ← Category.assoc, firstBracket, firstBracket, edgeCell_comp_bracket,
      bracket_horCell]
    refine congrArg (· ≫ _) (congrArg₂ (bracket _ _) ?_ ?_)
    · change (β ≫ 𝟙 _) ≫ γ = edgeCell h.isPinned Φ 0 1 ≫ β' ≫ 𝟙 _
      rw [Category.comp_id, Category.comp_id]
      exact hβ
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact isIso_of_horCell adj adj' φ γ h₁ h₂

end FurtherTheorems.TangleHypothesis
