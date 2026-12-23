import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.TriangleData
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitArrow
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CutCounit

/-!
# Counits with fixed ends

The relation `HigherCat.IsTwoDualizableObject.IsAdjunctionCellOf` lets the ends of a unit and a counit
move along paths of objects. Where the space of objects has no loops nothing can move, and the
relation says exactly that the unit and the counit satisfy the two triangle identities. The counits
in the noncompact cobordism hypothesis are read in such a space, so they are the counits of
adjunctions in the homotopy 2-category.

## Main results

* `HigherCat.Bridge.IsPinned.isAdjunctionCellOf_iff`: the relation where nothing can move.
* `HigherCat.Bridge.IsMarked.isAdjointPair_iff`: there the adjoint pairs are the adjunctions of the homotopy
  2-category.
* `HigherCat.Bridge.IsMarked.isAdjunctionCellOf_iff_exists_adjunction`: there the units and counits are
  those of the adjunctions of the homotopy 2-category.
* `CobordismProgram.Noncompact.exists_isCounitArrow_iff_isCounitClass`: the counits of Calabi–Yau
  objects.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

/-- **Adjunctions with fixed ends.** In a bisimplicial space whose space of objects has no loops, a
4-simplex presents an adjunction with unit `η₀` and counit `ε₀` exactly when these are 2-morphisms which
satisfy the two triangle identities, up to isomorphisms `a` and `b` between the two copies of each of the
two 1-morphisms. -/
theorem HigherCat.Bridge.IsPinned.isAdjunctionCellOf_iff
    {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W) {ω : levelPoint W 4}
    {η₀ ε₀ : HoArrow (W _⦋1⦌)} :
    IsTwoDualizableObject.IsAdjunctionCellOf W ω η₀ ε₀ ↔
      ∃ (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
        (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) (_ : IsIso a) (_ : IsIso b)
        (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3))
        (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)),
        hW.IsTriangleData a b η ε ∧ HoPoint.arrow η = η₀ ∧ HoPoint.arrow ε = ε₀ := by
  refine ⟨fun h => CobordismProgram.Noncompact.exists_isTriangleData_of_unitCounitCellOf hW h, ?_⟩
  rintro ⟨a, b, _, _, η, ε, h, rfl, rfl⟩
  exact hW.unitCounitCellOf_of_isTriangleData a b η ε h

open CobordismLow.DimensionTwo.DualPart in
/-- **Adjoint pairs with fixed ends.** In a bisimplicial space whose objects are labels without loops,
two 1-morphisms form an adjoint pair exactly when they are adjoint in the homotopy 2-category. -/
theorem HigherCat.Bridge.IsMarked.isAdjointPair_iff
    {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S}
    (h : IsMarked σ) {a b : MarkedBicat h} (f : a ⟶ b) (g : b ⟶ a) :
    AdmitsAdjoints.IsAdjointPair W f.edge g.edge ↔ Nonempty (Bicategory.Adjunction f g) := by
  constructor
  · rintro ⟨ω, hω, ⟨e₁, he₁, hs₁, ht₁⟩, e₂, he₂, hs₂, ht₂⟩
    obtain ⟨α, β, _, _, η, ε, hd⟩ :=
      CobordismProgram.Noncompact.exists_isTriangleData_of_isAdjunctionCell h.isPinned hω
    obtain ⟨c₁, hc₁⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 1) e₁
      (p := MarkedArr.point f) (q := ⟨edgeOf W ω 1 2⟩) hs₁ ht₁
    obtain ⟨c₂, hc₂⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 1) e₂
      (p := MarkedArr.point g) (q := ⟨edgeOf W ω 2 3⟩) hs₂ ht₂
    have : IsIso c₁ := (HoPoint.isIso_iff c₁).2 (hc₁.symm ▸ he₁)
    have : IsIso c₂ := (HoPoint.isIso_iff c₂).2 (hc₂.symm ▸ he₂)
    obtain ⟨adj, -⟩ := CobordismProgram.Noncompact.exists_adjunction_counit hd (asIso c₁).symm
      (asIso c₂).symm
    exact ⟨adj⟩
  · rintro ⟨adj⟩
    have : SSet.KanComplex ((W _⦋1⦌) _⦋0⦌) := (h.row (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
    obtain ⟨ω, hω, h₁, h₂⟩ := exists_isAdjunctionCell adj
    exact ⟨ω, hω, exists_isIso_of_π₀_eq h₁.symm, exists_isIso_of_π₀_eq h₂.symm⟩

open CobordismLow.DimensionTwo.DualPart in
/-- **Units and counits with fixed ends.** In a bisimplicial space whose objects are labels without
loops, a 4-simplex `ω` presents an adjunction with unit `η₀` and counit `ε₀` exactly when these are the
unit and the counit of an adjunction `f ⊣ g` of the homotopy 2-category, in the sense of Mathlib, read on
the edges of `ω` through invertible 2-morphisms from these edges to `f` and `g`. -/
theorem HigherCat.Bridge.IsMarked.isAdjunctionCellOf_iff_exists_adjunction
    {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S}
    (h : IsMarked σ) {ω : levelPoint W 4} {η₀ ε₀ : HoArrow (W _⦋1⦌)} :
    IsTwoDualizableObject.IsAdjunctionCellOf W ω η₀ ε₀ ↔
      ∃ (a b : MarkedBicat h) (f : a ⟶ b) (g : b ⟶ a) (adj : Bicategory.Adjunction f g)
        (B₀ : (⟨edgeOf W ω 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ MarkedArr.point g)
        (A₁ : (⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ MarkedArr.point f)
        (B₂ : (⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ MarkedArr.point g)
        (_ : (⟨edgeOf W ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅ MarkedArr.point f),
        HoPoint.arrow (unitOn A₁ B₂ adj.unit) = η₀ ∧
          HoPoint.arrow (counitOn B₀ A₁ adj.counit) = ε₀ := by
  constructor
  · intro H
    obtain ⟨α, β, _, _, η, ε, hd, rfl, rfl⟩ :=
      CobordismProgram.Noncompact.exists_isTriangleData_of_unitCounitCellOf h.isPinned H
    have hba : markAt σ ω 1 = markAt σ ω 3 :=
      (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω
        (by decide : (1 : Fin 5) ≤ 2)).1).symm.trans ((markOf_eq_of_cell (h := h) α).1.trans
        (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω (by decide : (3 : Fin 5) ≤ 4)).1))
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
    have eη : η = unitOn A₁ B₂ η' := by simp [unitOn, η']
    have eε : ε = counitOn B₀ A₁ ε' := by simp [counitOn, ε']
    have congr : ∀ (α' : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
        (β' : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso α'] [IsIso β'] η₁ ε₁,
        α = α' → β = β' → η = η₁ → ε = ε₁ → h.isPinned.IsTriangleData α' β' η₁ ε₁ := by
      intro α' β' _ _ η₁ ε₁ e₁ e₂ e₃ e₄
      subst e₁ e₂ e₃ e₄
      exact hd
    have hd' : h.isPinned.IsTriangleData (A₁.hom ≫ A₃.inv) (B₀.hom ≫ B₂.inv) (unitOn A₁ B₂ η')
        (counitOn B₀ A₁ ε') :=
      congr _ _ _ _ (Category.id_comp _).symm (Category.comp_id _).symm eη eε
    obtain ⟨hl, hr⟩ := (triangles_iff (f := f) (g := g) η' ε').2
      ((isTriangleData_on_iff B₀ A₁ B₂ A₃ η' ε').1 hd')
    exact ⟨_, _, f, g, ⟨η', ε', hl, hr⟩, B₀, A₁, B₂, A₃, congrArg HoPoint.arrow eη.symm,
      congrArg HoPoint.arrow eε.symm⟩
  · rintro ⟨a, b, f, g, adj, B₀, A₁, B₂, A₃, rfl, rfl⟩
    exact h.isPinned.unitCounitCellOf_of_isTriangleData _ _ _ _
      ((isTriangleData_on_iff B₀ A₁ B₂ A₃ adj.unit adj.counit).2
        ((triangles_iff adj.unit adj.counit).1 ⟨adj.left_triangle, adj.right_triangle⟩))

namespace CobordismProgram.Noncompact

variable {X : NUpleSimplicialSpace.{0} 2}

/-- **The counits of Calabi–Yau objects are counits in the homotopy 2-category.** A 2-morphism `v` out
of the composite of two 1-morphisms becomes a counit, in the sense of `IsCounitArrow`, after some
invertible 2-morphism at its target exactly when it is, up to such 2-morphisms, the counit of an
adjunction of the two in the homotopy 2-category, where ends are fixed (`IsCounitClass`). -/
theorem exists_isCounitArrow_iff_isCounitClass (hX : IsCompleteNFoldSegal X)
    (H : HasCompleteCells X) {t : ((pairLevels X _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {v : HoArrow (pairLevels X _⦋1⦌)} :
    (∃ q e : HoArrow (pairLevels X _⦋1⦌), q.IsIso ∧ HoArrow.IsComposite v q e ∧
      IsCounitArrow X hX t e) ↔
      IsCounitClass H.segalRow H.column (mapPoint (pairLevelsCells X).hom t)
        (v.map ((pairLevelsCells X).hom.app (op ⦋1⦌))) :=
  (Oriented.exists_isCounitArrow_iff hX (Oriented.isSegalSpace_pairLevels H _)).trans
    (isCounitUpTo_iff H)

end CobordismProgram.Noncompact
