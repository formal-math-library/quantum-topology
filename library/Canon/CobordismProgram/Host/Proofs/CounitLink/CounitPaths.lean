import Canon.CobordismGeneral.Values.Proofs.CounitLink.CounitPaths
import Canon.CobordismProgram.Host.Proofs.Forced.ShiftedForced

/-!
# Counits depend only on components, in a host

Counits move along paths of squares over paths of triangles. So whether a map out of a part of the
configuration of a pair puts a counit on a square depends on its component alone, and a map joined
to the mirrored configuration in the shifted placement puts one on the upper right box in every
theory with adjoints. This is shown here in the classes of a host, for models level in the last
coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow

open CobordismLow.DimensionTwo.DualPart

open Matrix

open Canon (mapSpace)

open CobordismGeneral.Generation (FramingSpace flipLast flipLast_orthonormal)

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {s : LowerSet (Local.Face 1 Local.pairIndex)}

section Shifted

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  (V : C(P, FramingSpace (c + 2) (j + 3))) (hc : c ≤ j + 1)
  (hV : ∀ p i l, (V p).1 i ⬝ᵥ (V p).1 l = if i = l then 1 else 0) (hVl : IsLevelFraming V)
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P) (t : S _⦋0⦌)
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1 + 2)}
  (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
  (f : (filtration (j + 2) (c + 2)).toDiagram ⟶ Local.model C)

include hA in
/-- **A map joined to the mirrored configuration in the shifted placement has a counit on the
upper right box**, in every theory with adjoints. -/
theorem isCounitSquare_of_π₀_eq_shiftedMirror [IsConstantHost] (hle : s ≤ mirrorRegion)
    (u : (Local.part s).toDiagram ⟶ lastTwo (j + 1) ⋙ (filtration (j + 2) (c + 2)).toDiagram)
    (e : SSet.π₀.mk (mapSpace.ofHom u) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono hle) ≫ mirroredReading
        (shiftedReversed (flipLast V) hc (flipLast_orthonormal V hV) (isLevelFraming_flipLast hVl)
            Rd t))))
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
        (shiftedReversed (flipLast V) hc (flipLast_orthonormal V hV) (isLevelFraming_flipLast hVl)
            Rd t))
        (lastTwo (j + 1) ⋙ Local.model C)).app (op ⦋0⦌)
      (mapSpace.ofHom (Functor.whiskerLeft (lastTwo (j + 1)) f)))
    (isCounit_shiftedMap V hc hV hVl Rd t hC hA f).2
  rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom]
  exact mapSpace.π₀_mk_ofHom_comp_right e.symm _

end Shifted

end CobordismProgram.Host
