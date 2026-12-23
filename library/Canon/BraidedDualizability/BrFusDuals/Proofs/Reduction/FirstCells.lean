/-
Adjoints of 1-cells read on chosen arrows between chosen objects.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.HigherCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellMap
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Pinned
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjunction

/-!
# Adjoints of 1-cells from chosen arrows

A 1-morphism of the homotopy bicategory of a marked space with a left and a right adjoint gives a
1-morphism with adjoints up to paths in every bisimplicial space the marked one maps to. In a
complete (n+2)-fold Segal space it is enough to know this for chosen arrows between chosen
objects, meeting every class of equivalent objects and of equivalent arrows between them.

## Main results

* `BraidedDualizability.hasAdjointCells_mapPoint_of_adjunctions`
* `BraidedDualizability.hasAdjointCells_pinnedι_of_adjunctions`
* `BraidedDualizability.admitsAdjointCells_one_of_arrows`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

section Marked

variable {W Y : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}

/-- An edge with a left and a right adjoint in the homotopy bicategory has, in every space the
marked one maps to, adjoints up to paths. -/
theorem hasAdjointCells_mapPoint_of_adjunctions (φ : W ⟶ Y) {f : a ⟶ b}
    (hr : ∃ g : b ⟶ a, Nonempty (f ⊣ g)) (hl : ∃ g : b ⟶ a, Nonempty (g ⊣ f)) :
    HasAdjointCells Y (mapPoint φ f.edge) := by
  obtain ⟨g, ⟨adj⟩⟩ := hr
  obtain ⟨g', ⟨adj'⟩⟩ := hl
  obtain ⟨ω, hω, e, -⟩ := exists_isAdjunctionCell adj
  obtain ⟨ω', hω', -, e'⟩ := exists_isAdjunctionCell adj'
  refine HasAdjointCells.map φ (f := f.edge) ⟨⟨ω, hω, e⟩, ⟨ω', hω', e'⟩⟩

end Marked

/-- An edge of a pinned space with a left and a right adjoint gives adjoints up to paths of the
edge under it. -/
theorem hasAdjointCells_pinnedι_of_adjunctions {Y : SimplicialObject (SimplicialObject SSet.{u})}
    {hrows : ∀ a, IsSegalSpace (Y.obj a)}
    {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {c : levelPoint Y 1}
    (e : SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) = SSet.π₀.mk c)
    (hr : ∃ g : b ⟶ a, Nonempty (f ⊣ g)) (hl : ∃ g : b ⟶ a, Nonempty (g ⊣ f)) :
    HasAdjointCells Y c :=
  (hasAdjointCells_mapPoint_of_adjunctions (pinnedι Y) hr hl).congr e

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- The index of 1-simplices of a given size of 1-cells is that size followed by zeros. -/
def simplexIndexIso (n : ℕ) (a : SimplexCategory) :
    (cellIndexFunctor 1 (n + 2)).obj (a, ⦋0⦌) ≅
      (consFunctor (n + 1)).obj (a, zeroIndex (n + 1)) :=
  Pi.isoMk fun i => eqToIso (by
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i <;> rfl)

/-- The 1-cell of an arrow between two objects. -/
noncomputable def cellOfArrow {x y : X.Obj} (g : (X.homSpace x y).Obj) :
    levelPoint (X.cells 1) 1 :=
  (X.map (simplexIndexIso n ⦋1⦌).hom.op).app (op ⦋0⦌) (objMap (homSpaceArrow X x y) g)

/-- Equivalent arrows of a complete space have 1-cells in one component. -/
theorem π₀_mk_cellOfArrow_congr (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {g g' : (X.homSpace x y).Obj} (e : IsEquivalentObj (X.homSpace x y) g g') :
    SSet.π₀.mk (cellOfArrow g) = SSet.π₀.mk (cellOfArrow g') := by
  have e' := congrArg
    (SSet.mapπ₀ ((homSpaceArrow X x y).app (op (zeroIndex (n + 1))) ≫
      X.map (simplexIndexIso n ⦋1⦌).hom.op))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hX x y) g g').1 e)
  exact ((SSet.mapπ₀_mk _ _).symm.trans e').trans (SSet.mapπ₀_mk _ _)

/-- **Adjoints of 1-cells from chosen arrows.** -/
theorem admitsAdjointCells_one_of_arrows (hX : IsCompleteNFoldSegal X) (R : Set X.Obj)
    (hR : ∀ x, ∃ r ∈ R, IsEquivalentObj X r x)
    (h : ∀ x ∈ R, ∀ y ∈ R, ∀ f : (X.homSpace x y).Obj, ∃ g : (X.homSpace x y).Obj,
      IsEquivalentObj (X.homSpace x y) g f ∧ HasAdjointCells (X.cells 1) (cellOfArrow g)) :
    AdmitsAdjointCells (X.cells 1) := by
  intro c
  obtain ⟨x, hx, y, hy, z, hz⟩ := exists_homSpace_lift hX R hR (zeroIndex (n + 1))
    ((X.map (simplexIndexIso n ⦋1⦌).inv.op).app (op ⦋0⦌) c)
  obtain ⟨g, e, hg⟩ := h x hx y hy z
  refine hg.congr ((π₀_mk_cellOfArrow_congr hX e).trans ?_)
  refine congrArg SSet.π₀.mk
    ((congrArg ((X.map (simplexIndexIso n ⦋1⦌).hom.op).app (op ⦋0⦌)) hz).trans ?_)
  refine (map_app_map_app X (simplexIndexIso n ⦋1⦌).inv (simplexIndexIso n ⦋1⦌).hom c).trans ?_
  rw [(simplexIndexIso n ⦋1⦌).hom_inv_id, op_id, CategoryTheory.Functor.map_id]
  rfl

end BraidedDualizability
