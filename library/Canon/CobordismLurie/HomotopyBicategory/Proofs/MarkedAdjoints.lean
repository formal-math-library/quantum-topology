import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Adjoints

/-!
# Adjoint pairs and adjunctions in the bicategory of the pinned space

In a bisimplicial Segal space with complete rows of edges and of triangles, the image of an edge
between marks has a left adjoint exactly when the edge has one in the homotopy bicategory of the
pinned space, and likewise for right adjoints.

## Main results

* `CobordismLurie.HomotopyBicategory.exists_isAdjointPair_left_iff`
* `CobordismLurie.HomotopyBicategory.exists_isAdjointPair_right_iff`
* `CobordismLurie.HomotopyBicategory.exists_isAdjointPair_cells_left_iff`,
  `exists_isAdjointPair_cells_right_iff`: the same for a complete n-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.AdmitsAdjoints CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace CobordismLurie.HomotopyBicategory

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))

/-- An adjunction between two edges of the pinned space makes their images an adjoint pair. -/
theorem isAdjointPair_of_adjunction {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b}
    {g : b ⟶ a} (adj : f ⊣ g) :
    IsAdjointPair Y (mapPoint (pinnedι Y) (MarkedArr.edge f))
      (mapPoint (pinnedι Y) (MarkedArr.edge g)) := by
  have : SSet.KanComplex ((Y _⦋1⦌) _⦋0⦌) := (hrows (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  obtain ⟨ω, hω, h₁, h₂⟩ := exists_isAdjunctionCell adj
  exact ⟨mapPoint (pinnedι Y) ω, UnitCounitCell.map (pinnedι Y) hω,
    exists_isIso_of_π₀_eq ((π₀_mk_edgeOf_map (pinnedι Y) ω 1 2).trans
      ((congrArg (SSet.mapπ₀ _) h₁).trans (SSet.mapπ₀_mk _ _))).symm,
    exists_isIso_of_π₀_eq ((π₀_mk_edgeOf_map (pinnedι Y) ω 2 3).trans
      ((congrArg (SSet.mapπ₀ _) h₂).trans (SSet.mapπ₀_mk _ _))).symm⟩

include hc₁ hc₂ in
/-- The image of an edge between marks has a left adjoint exactly when the edge has one in the
homotopy bicategory of the pinned space. -/
theorem exists_isAdjointPair_left_iff {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    (c : a ⟶ b) :
    (∃ l, IsAdjointPair Y l (mapPoint (pinnedι Y) (MarkedArr.edge c))) ↔
      ∃ g : b ⟶ a, Nonempty (g ⊣ c) := by
  refine ⟨?_, fun ⟨g, ⟨adj⟩⟩ =>
    ⟨_, isAdjointPair_of_adjunction (hrows := hrows) (hcols := hcols) adj⟩⟩
  rintro ⟨l, z, hz, -, ⟨e₂, he₂, hs₂, ht₂⟩⟩
  have he := (congrArg SSet.π₀.mk ht₂).symm.trans ((π₀_eq_of_isIso_arrow hc₁ e₂ he₂).symm.trans
    (congrArg SSet.π₀.mk hs₂))
  obtain ⟨f, g, hg, -, ⟨adj⟩⟩ := exists_adjunction_of_edge hrows hcols hc₂ c hz he
  obtain ⟨-, -, hi⟩ := CobordismGeneral.Algebras.exists_iso_of_π₀_eq g c hg
  obtain ⟨i⟩ := hi c rfl
  exact ⟨f, ⟨adj.ofIsoRight i⟩⟩

include hc₁ hc₂ in
/-- The image of an edge between marks has a right adjoint exactly when the edge has one in the
homotopy bicategory of the pinned space. -/
theorem exists_isAdjointPair_right_iff {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    (c : a ⟶ b) :
    (∃ r, IsAdjointPair Y (mapPoint (pinnedι Y) (MarkedArr.edge c)) r) ↔
      ∃ g : b ⟶ a, Nonempty (c ⊣ g) := by
  refine ⟨?_, fun ⟨g, ⟨adj⟩⟩ =>
    ⟨_, isAdjointPair_of_adjunction (hrows := hrows) (hcols := hcols) adj⟩⟩
  rintro ⟨r, z, hz, ⟨e₁, he₁, hs₁, ht₁⟩, -⟩
  have he := (congrArg SSet.π₀.mk hs₁).symm.trans ((π₀_eq_of_isIso_arrow hc₁ e₁ he₁).trans
    (congrArg SSet.π₀.mk ht₁))
  obtain ⟨ω, α, β, _, _, η, ε, hω, -, hd⟩ :=
    CobordismGeneral.Algebras.exists_pinned_adjunction_left hrows hcols hc₂ hz
      (MarkedArr.edge c) he
  obtain ⟨g, -, adj⟩ := CobordismGeneral.Algebras.exists_adjunction_left c hω hd
  exact ⟨g, adj⟩

section Cells

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {hr : ∀ a, IsSegalSpace ((X.cells 1).obj a)}
  {hc : ∀ b, IsSegalSpace (X.cells 1 ⋙ (evaluation _ _).obj b)}

include hX

/-- In a complete n-fold Segal space the image of an edge between marks has a left adjoint
exactly when the edge has one in the homotopy bicategory of the pinned cells. -/
theorem exists_isAdjointPair_cells_left_iff {a b : MarkedBicat (isMarked_pinned hr hc)}
    (c : a ⟶ b) :
    (∃ l, IsAdjointPair (X.cells 1) l (mapPoint (pinnedι (X.cells 1)) (MarkedArr.edge c))) ↔
      ∃ g : b ⟶ a, Nonempty (g ⊣ c) :=
  exists_isAdjointPair_left_iff (hrows := hr) (hcols := hc)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _) c

/-- In a complete n-fold Segal space the image of an edge between marks has a right adjoint
exactly when the edge has one in the homotopy bicategory of the pinned cells. -/
theorem exists_isAdjointPair_cells_right_iff {a b : MarkedBicat (isMarked_pinned hr hc)}
    (c : a ⟶ b) :
    (∃ r, IsAdjointPair (X.cells 1) (mapPoint (pinnedι (X.cells 1)) (MarkedArr.edge c)) r) ↔
      ∃ g : b ⟶ a, Nonempty (c ⊣ g) :=
  exists_isAdjointPair_right_iff (hrows := hr) (hcols := hc)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _) c

end Cells

end CobordismLurie.HomotopyBicategory
