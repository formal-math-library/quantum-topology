import Canon.CobordismLurie.HomotopyBicategory.Proofs.CellsHypotheses
import Canon.CobordismLurie.HomotopyBicategory.Proofs.MarkedAdjoints

/-!
# Adjoint morphisms with fixed ends

`HigherCat.AdmitsAdjoints` reads adjunctions in the homotopy categories of the levels, whose
arrows may move the ends of a 1-morphism along invertible 1-morphisms. Here the ends are fixed:
in the pinned space of a bisimplicial space `Y` every vertex carries a mark, an object of `Y`,
with a path to it, and arrows keep the marks. There a horizontal composite is unique, and in a
complete n-fold Segal space the morphisms that have adjoints are the same with and without fixed
ends.

## Main results

* `HigherCat.AdmitsAdjoints.IsHorizontalComposite.unique`: horizontal composites are unique when
  the objects are pinned.
* `HigherCat.admitsAdjoints_iff_pinned`: `AdmitsAdjoints` says that adjoints with fixed ends
  exist.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace HigherCat

namespace AdmitsAdjoints

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- When the objects are pinned, two 2-morphisms have at most one horizontal composite. -/
theorem IsHorizontalComposite.unique (hY : IsPinned Y) {s t : levelPoint Y 2}
    {α β γ γ' : HoArrow (Y _⦋1⦌)} (h : IsHorizontalComposite Y s t α β γ)
    (h' : IsHorizontalComposite Y s t α β γ') : γ = γ' := by
  obtain ⟨⟨s₁, t₁, c⟩, rfl, rfl, h₂, h₀, rfl⟩ := h
  obtain ⟨⟨s₂, t₂, c'⟩, hs, ht, h₂', h₀', rfl⟩ := h'
  obtain rfl : s₂ = s₁ := hs
  obtain rfl : t₂ = t₁ := ht
  have e₂ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (h₂.trans h₂'.symm)).2)).2
  have e₀ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (h₀.trans h₀'.symm)).2)).2
  obtain rfl : c = c' := (hY.bijective_two _ _).1 (Prod.ext e₂ e₀)
  rfl

/-- An adjunction between two edges of the pinned space makes them an adjoint pair there. -/
theorem isAdjointPair_pinned (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b}
    {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    IsAdjointPair (HigherCat.Bridge.pinned Y) (MarkedArr.edge f) (MarkedArr.edge g) := by
  have : SSet.KanComplex (((HigherCat.Bridge.pinned Y) _⦋1⦌) _⦋0⦌) :=
    (isSegalSpace_pinned_row hrows (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  obtain ⟨ω, hω, h₁, h₂⟩ := exists_isAdjunctionCell adj
  exact ⟨ω, hω, exists_isIso_of_π₀_eq h₁.symm, exists_isIso_of_π₀_eq h₂.symm⟩

end AdmitsAdjoints

open AdmitsAdjoints in
/-- **Fixed ends change nothing.** In a complete n-fold Segal space `X` every `j`-morphism has a
left and a right adjoint in the sense of `AdmitsAdjoints`, for `0 < j < N`, exactly when it has
them with fixed ends, in the pinned space of the `j`-morphisms and `(j + 1)`-morphisms. -/
theorem admitsAdjoints_iff_pinned {N j : ℕ} {X : NUpleSimplicialSpace.{u} N}
    (hX : IsCompleteNFoldSegal X) (h₀ : 0 < j) (hj : j < N) :
    AdmitsAdjoints j X ↔ ∀ f : levelPoint (HigherCat.Bridge.pinned (X.cells j)) 1,
      (∃ l, IsAdjointPair (HigherCat.Bridge.pinned (X.cells j)) l f) ∧
        ∃ r, IsAdjointPair (HigherCat.Bridge.pinned (X.cells j)) f r := by
  have hr : ∀ a, IsSegalSpace ((X.cells j).obj a) := hX.1.1.isSegalSpace_cells_row hj
  have hc : ∀ b, IsSegalSpace (X.cells j ⋙ (evaluation _ _).obj b) :=
    hX.1.1.isSegalSpace_cells_column h₀ hj
  have hk : ∀ a, IsCompleteSegalSpace ((X.cells j).obj a) :=
    CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj (hX.2.2 _)
  refine ⟨fun h f => ?_, fun h f => ?_⟩
  · let c : (⟨markOf _ (startOf f)⟩ : MarkedBicat (isMarked_pinned hr hc)) ⟶
        ⟨markOf _ (endOf f)⟩ := ⟨f, rfl, rfl⟩
    obtain ⟨hl, hr'⟩ := h (mapPoint (pinnedι (X.cells j)) f)
    obtain ⟨g, ⟨adj⟩⟩ := (CobordismLurie.HomotopyBicategory.exists_isAdjointPair_left_iff
      (hrows := hr) (hcols := hc) (hk _) (hk _) c).1 hl
    obtain ⟨g', ⟨adj'⟩⟩ := (CobordismLurie.HomotopyBicategory.exists_isAdjointPair_right_iff
      (hrows := hr) (hcols := hc) (hk _) (hk _) c).1 hr'
    exact ⟨⟨_, isAdjointPair_pinned hr hc adj⟩, _, isAdjointPair_pinned hr hc adj'⟩
  · obtain ⟨a, b, c, rfl⟩ := CobordismGeneral.Algebras.exists_markedArr_over hr hc f
    obtain ⟨⟨l, hl⟩, r, hr'⟩ := h (MarkedArr.edge c)
    exact ⟨⟨_, CobordismLow.DualLink.isAdjointPair_map (pinnedι (X.cells j)) hl⟩,
      _, CobordismLow.DualLink.isAdjointPair_map (pinnedι (X.cells j)) hr'⟩

end HigherCat
