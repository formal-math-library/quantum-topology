/-
Staircases given by grids.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.EdgeHom
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.StaircaseLift
import Canon.FusionFieldTheory.Proofs.Extension.RowComposite

/-!
# The values of a staircase given by grids

A tetrahedron, a slab on its face on the vertices `0, 2, 3` and a chain of two squares beginning
at the long side of the slab give three lax triangles: on the long row, on the first short row and
on the second. The value on the long row is the comparison of the row with the composite, beside
the boundary, followed by the pasting of the two short values.

## Main results

* `FusionFieldTheory.Extension.triangleValue_grids`: the value on the long row of a staircase.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.CircleValue (gridFace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

attribute [local instance] IsPinned.isIso_face

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b c d : MarkedBicat h}
  {f : a ⟶ b} {g : b ⟶ c} {l : a ⟶ c} {P : levelPoint W 2} {F : d ⟶ a} {F₁ : d ⟶ b}
  {F₂ : d ⟶ c} {ω : levelPoint W 3} {θ : levelPoint W 2}

/-- **The values of a staircase given by grids.** The three lax triangles are read at the cell `w`
of the last face of the tetrahedron to the triangle of the rows, the two faces of the slab and the
squares of the chain. -/
theorem triangleValue_grids (hf : edgeOf W P 0 1 = f.edge) (hg : edgeOf W P 1 2 = g.edge)
    (hl : edgeOf W P 0 2 = l.edge) (K : ((W _⦋2⦌) _⦋1⦌) _⦋0⦌)
    (hK₀ : edgeSource (W _⦋2⦌) K = triangleOf W ω 0 2 3)
    (hK₁ : edgeTarget (W _⦋2⦌) K = triangleOf W θ 0 1 2) (V : ((W _⦋1⦌) _⦋2⦌) _⦋0⦌)
    (hV : squareImage (SimplexCategory.δ (1 : Fin 3)) K =
      gridFace (SimplexCategory.δ (2 : Fin 3)) V)
    (hℓ : edgeSource (W _⦋1⦌) (gridFace (SimplexCategory.δ (1 : Fin 3)) V) = edgeOf W ω 0 3)
    (hv : edgeSource (W _⦋1⦌) (gridFace (SimplexCategory.δ (0 : Fin 3)) V) = edgeOf W θ 0 2)
    {r : levelPoint W 1}
    (hℓ' : edgeTarget (W _⦋1⦌) (gridFace (SimplexCategory.δ (1 : Fin 3)) V) = r)
    (hv' : edgeTarget (W _⦋1⦌) (gridFace (SimplexCategory.δ (0 : Fin 3)) V) = r)
    (w : h.isPinned.Cell (triangleOf W ω 1 2 3) (triangleOf W P 0 1 2)) [IsIso w]
    (c₀ : h.isPinned.Cell (edgeOf W ω 0 1) F.edge) [IsIso c₀]
    (d₁ : h.isPinned.Cell (edgeOf W θ 0 1) F₁.edge) [IsIso d₁]
    (dg : h.isPinned.Cell (edgeOf W θ 1 2) g.edge) [IsIso dg]
    (hdg : h.isPinned.face _
        (IsPinned.levelMap_δ_zero ω (by decide : (0 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3))
        (IsPinned.levelMap_δ_zero θ (by decide : (0 : Fin 3) ≤ 1) (by decide))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K hK₀ hK₁) ≫ dg =
      h.isPinned.face _
        (IsPinned.levelMap_δ_zero ω (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3))
        (IsPinned.levelMap_δ_zero P (by decide : (0 : Fin 3) ≤ 1) (by decide)) w ≫
          eqToHom (congrArg HoPoint.mk hg))
    (cG : h.isPinned.Cell r F₂.edge) :
    triangleValue (i := 0) (j := 1) (k := 3) (by decide) (by decide) c₀
        (h.isPinned.face _
          (IsPinned.levelMap_δ_one ω (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3))
          (IsPinned.levelMap_δ_one P (by decide : (0 : Fin 3) ≤ 1) (by decide)) w ≫
            eqToHom (congrArg HoPoint.mk hl))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (gridFace (SimplexCategory.δ (1 : Fin 3)) V)
          hℓ hℓ' ≫ cG) =
      F ◁ (isoOfCell (rowComp hf hg hl)).hom ≫ (α_ F f g).inv ≫
        triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀
          (h.isPinned.face _ (IsPinned.levelMap_δ_two ω 1 2 3) (IsPinned.levelMap_δ_two P 0 1 2)
            w ≫ eqToHom (congrArg HoPoint.mk hf))
          (h.isPinned.face _ (IsPinned.levelMap_δ_two ω 0 2 3) (IsPinned.levelMap_δ_two θ 0 1 2)
            (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K hK₀ hK₁) ≫ d₁) ▷ g ≫
          triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) d₁ dg
            (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (gridFace (SimplexCategory.δ (0 : Fin 3)) V)
              hv hv' ≫ cG) := by
  have hw := paste_eq_face h.isPinned (hij := (by decide : (0 : Fin 4) ≤ 2))
    (hjk := (by decide : (2 : Fin 4) ≤ 3)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
    (hjk' := (by decide : (1 : Fin 3) ≤ 2))
    (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K hK₀ hK₁) rfl rfl
  refine Eq.trans ?_ (triangleValue_eq_rowComp hf hg hl w c₀ d₁ dg _ _ hdg _)
  congr 1
  rw [hw, face_edgeHom (h := h), ← Category.assoc]
  exact congrArg (· ≫ cG) (HoPoint.edgeHom_comp V hV.symm rfl rfl _ _ _ _ _ _).symm

end FusionFieldTheory.Extension
