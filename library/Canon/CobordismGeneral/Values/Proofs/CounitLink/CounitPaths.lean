import Canon.CobordismGeneral.Values.Proofs.CapGood.CounitPath
import Canon.CobordismGeneral.Values.Proofs.Forced.ShiftedForced

/-!
# Counits depend only on components

Counits move along paths of squares over paths of triangles.  So whether a map out of a part of the
configuration of a pair puts a counit on a square depends on its component alone, and a map joined
to the mirrored configuration in the shifted placement puts one on the upper right box in every
theory with adjoints.

## Main results

* `CobordismGeneral.Values.isCounitSquare_cellValue_of_π₀_eq`
* `CobordismGeneral.Values.isCounitSquare_of_π₀_eq_shiftedMirror`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Matrix
open Canon (mapSpace)
open CobordismGeneral.Generation (FramingSpace filtration flipLast flipLast_orthonormal)

noncomputable section

namespace CobordismGeneral.Values

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {s : LowerSet (Local.Face 1 Local.pairIndex)}

/-- **Counits at a square of a part depend only on the component.**  The source of the square is
the long side of the triangle. -/
theorem isCounitSquare_cellValue_of_π₀_eq (hF : Canon.IsInjectivelyFibrant Z)
    {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {α' : ⦋2⦌ ⟶ ⦋3⦌} {β' : ⦋0⦌ ⟶ ⦋2⦌}
    (eα : SimplexCategory.δ (1 : Fin 3) ≫ α' = α)
    (eβ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ β = β')
    (hbox : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 1))
        (pairFace α β) ∈ s)
    (htop : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 2 0))
        (pairFace α' β') ∈ s)
    {y y' : (mapSpace (Local.part s).toDiagram Z) _⦋0⦌} (e : SSet.π₀.mk y = SSet.π₀.mk y')
    (hy : IsCounitSquare (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)) (cellValue y α β hbox) (cellValue y α' β' htop)) :
    IsCounitSquare (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
      (cellValue y' α β hbox) (cellValue y' α' β' htop) := by
  have := Canon.mapSpace.kanComplex hF (X := (Local.part s).toDiagram)
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq e
  have hmem : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))
      (pairFace α (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ β)) ∈ s :=
    s.lower (le_of_eq_of_le (congrArg Local.face
      ((congrArg (pairFace · _) (Category.id_comp α)).symm.trans
          (pairFace_comp α β (𝟙 ⦋1⦌) _).symm))
      (Local.face_comp_le _ _)) hbox
  have hsource : valueMap (Z := Z) α β hbox ≫
      ((diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      valueMap α' β' htop ≫
        ((diagramCells Z).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) :=
    (valueMap_snd α β _ hbox hmem).trans (Eq.trans (valueMap_congr eα.symm eβ)
      (valueMap_fst α' β' _ htop (by rw [eα, ← eβ]; exact hmem)).symm)
  refine hy.of_path (SSet.yonedaEquiv.symm γ.edge ≫ valueMap _ _ _)
    (SSet.yonedaEquiv.symm γ.edge ≫ valueMap _ _ _)
    (by rw [Category.assoc, Category.assoc, hsource]) ?_ ?_ ?_ ?_
  all_goals rw [← Category.assoc]
  all_goals first
    | rw [intervalVertex_zero_comp_edge γ, SSet.const_comp]
    | rw [intervalVertex_one_comp_edge γ, SSet.const_comp]
  all_goals exact congrArg SSet.const (valueMap_app _ _ _ _)

section Shifted

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  (V : C(P, FramingSpace (c + 2) (j + 3))) (hc : c ≤ j + 1)
  (hV : ∀ p i l, (V p).1 i ⬝ᵥ (V p).1 l = if i = l then 1 else 0)
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P) (t : S _⦋0⦌)
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1 + 2)}
  (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
  (f : (filtration (j + 2) (c + 2)).toDiagram ⟶ Local.model C)

include hA in
/-- **A map joined to the mirrored configuration in the shifted placement has a counit on the
upper right box**, in every theory with adjoints. -/
theorem isCounitSquare_of_π₀_eq_shiftedMirror (hle : s ≤ mirrorRegion)
    (u : (Local.part s).toDiagram ⟶ lastTwo (j + 1) ⋙ (filtration (j + 2) (c + 2)).toDiagram)
    (e : SSet.π₀.mk (mapSpace.ofHom u) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono hle) ≫ mirroredReading
        (shiftedReversed (flipLast V) hc (flipLast_orthonormal V hV) Rd t))))
    (hbox : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 1)) (pairFace
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (0 : Fin 3))) ∈ s)
    (htop : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 2 0)) (pairFace
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ s) :
    IsCounitSquare (isSegalSpace_cells_row (isSymmetricMonoidalComplete_lastTwo_model hC) (1 : ℕ))
      (isSegalSpace_cells_column (isSymmetricMonoidalComplete_lastTwo_model hC) (1 : ℕ))
      (cellValue ((mapSpace.precomp u (lastTwo (j + 1) ⋙ Local.model C)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (lastTwo (j + 1)) f))) _ _ hbox)
      (cellValue ((mapSpace.precomp u (lastTwo (j + 1) ⋙ Local.model C)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (lastTwo (j + 1)) f))) _ _ htop) := by
  refine isCounitSquare_cellValue_of_π₀_eq
    (hZ := isSymmetricMonoidalComplete_lastTwo_model hC) (isInjectivelyFibrant_lastTwo_model hC)
    (by decide) (by decide) hbox htop ?_ (y := (mapSpace.precomp
      (Local.Sub.homOfLE (Local.part_mono hle) ≫ mirroredReading
        (shiftedReversed (flipLast V) hc (flipLast_orthonormal V hV) Rd t))
        (lastTwo (j + 1) ⋙ Local.model C)).app (op ⦋0⦌)
      (mapSpace.ofHom (Functor.whiskerLeft (lastTwo (j + 1)) f)))
    (isCounit_shiftedMap V hc hV Rd t hC hA f).2
  rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom]
  exact mapSpace.π₀_mk_ofHom_comp_right e.symm _

end Shifted

end CobordismGeneral.Values
