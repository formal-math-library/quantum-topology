/-
The values on the rows of a path of outer squares agree along the cells of the path.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowValuationPath
import Canon.FusionFieldTheory.Proofs.Extension.SignRows

/-!
# Values along the path of outer squares

Let the rows of a path of pinned squares, as that of the outer squares along the sign of a saddle,
lie over paths of curves. At either end read the value on the lower row at the boundaries of the
upper row, by cells natural along the paths of boundaries. Then the cells of the paths of the rows
carry the first square to the last, and the cells of the paths of the upper boundaries make the
values agree along them.

## Main results

* `FusionFieldTheory.Extension.exists_outerValues`: the cells of the rows and of the boundaries.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {F : Local.Diagram 1} {φ : forgetLast ⋙ F ⟶ Z}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0} {e T o : LabelBicat hZ oneLabel}

/-- **Values along a path of outer squares.** There are cells `a`, `b` of the rows carrying the
first square to the last, and cells `wa`, `wb` between the boundaries at the two ends, along which
the values agree. -/
theorem exists_outerValues (hW : IsStrictBoundary φ W 1 h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0)
    (κ : Fin 2 → (F.obj (lineIndex 1 ⦋1⦌)) _⦋1⦌)
    {Γ : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋1⦌}
    (hΓ : ∀ j, imageAt (pinnedι _) (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) Γ) =
      (curveCells φ 1 1 0).app (op ⦋1⦌) (κ j))
    {k k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌).δ 1 Γ = k)
    (hk' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌).δ 0 Γ = k') {l l' m m' : T ⟶ o}
    (hl : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = l.edge)
    (hl' : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = l'.edge)
    (hm : edgeSource (pinned (diagramCells Z) _⦋1⦌) k' = m.edge)
    (hm' : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k' = m'.edge)
    {P P₁ FT FT₁ : e ⟶ T} {Q Q₁ fo fo₁ : e ⟶ o}
    {V : P ≫ l ⟶ Q} {V' : FT ≫ l' ⟶ fo} {U : P₁ ≫ m ⟶ Q₁} {U' : FT₁ ≫ m' ⟶ fo₁}
    (hV : IsRowValue W u ((F.obj (lineIndex 1 ⦋1⦌)).δ 1 (κ 0)) V)
    (hV' : IsRowValue W u ((F.obj (lineIndex 1 ⦋1⦌)).δ 1 (κ 1)) V')
    (hU : IsRowValue W u ((F.obj (lineIndex 1 ⦋1⦌)).δ 0 (κ 0)) U)
    (hU' : IsRowValue W u ((F.obj (lineIndex 1 ⦋1⦌)).δ 0 (κ 1)) U')
    (ω : P ≅ FT) (ω₁ : P₁ ≅ FT₁) (η : Q ≅ fo) (η₁ : Q₁ ≅ fo₁)
    (hω : ∀ (w : P ≅ P₁) (w' : FT ≅ FT₁),
      IsBoundaryIso W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (κ 0))
        (columnAt 0 (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) Γ)) w →
      IsBoundaryIso W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (κ 1))
        (columnAt 0 (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) Γ)) w' →
      w.hom ≫ ω₁.hom = ω.hom ≫ w'.hom)
    (hη : ∀ (w : Q ≅ Q₁) (w' : fo ≅ fo₁),
      IsBoundaryIso W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (κ 0))
        (columnAt 1 (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) Γ)) w →
      IsBoundaryIso W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (κ 1))
        (columnAt 1 (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) Γ)) w' →
      w.hom ≫ η₁.hom = η.hom ≫ w'.hom) :
    ∃ (wa : FT ≅ FT₁) (wb : fo ≅ fo₁) (a : m ≅ l) (b : m' ≅ l'),
      (HoPoint.edgeHom (p := m.point) (q := m'.point) k' hm hm' : m ⟶ m') ≫ b.hom =
          a.hom ≫ (HoPoint.edgeHom (p := l.point) (q := l'.point) k hl hl' : l ⟶ l') ∧
        wa.hom ▷ m ≫ (ω₁.inv ▷ m ≫ U ≫ η₁.hom) =
          (FT ◁ a.hom ≫ ω.inv ▷ l ≫ V ≫ η.hom) ≫ wb.hom ∧
        wa.hom ▷ m' ≫ U' = (FT ◁ b.hom ≫ V') ≫ wb.hom := by
  let r := fun j ↦ rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) Γ
  have hd : ∀ (j d : Fin 2), ((pinned (diagramCells Z) _⦋1⦌) _⦋0⦌).δ d (r j) =
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
        (((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌).δ d Γ) :=
    fun _ d ↦ (SSet.δ_naturality_apply _ d Γ).symm
  obtain ⟨p, q, hp, hq, hsq⟩ := exists_rowCells_of_squarePath
    (hrows := isSegalSpace_cells_row hZ oneLabel) (hcols := isSegalSpace_cells_column hZ oneLabel)
    hk hk' (p := l.point) (q := l'.point) (p' := m.point) (q' := m'.point) hl hl' hm hm'
  obtain ⟨wa₀, ζ₀, wb₀, hwa₀, hwb₀, hζ₀, e₀⟩ := IsRowValue.path hW hu (κ₁ := κ 0) rfl rfl (r 0)
    (hΓ 0) ((hd 0 1).trans ((congrArg _ hk).trans hl))
    ((hd 0 0).trans ((congrArg _ hk').trans hm)) hV hU
  obtain ⟨wa, ζ₁, wb, hwa, hwb, hζ₁, e₁⟩ := IsRowValue.path hW hu (κ₁ := κ 1) rfl rfl (r 1)
    (hΓ 1) ((hd 1 1).trans ((congrArg _ hk).trans hl'))
    ((hd 1 0).trans ((congrArg _ hk').trans hm')) hV' hU'
  have hr : ∀ j : Fin 2, SSet.yonedaEquiv.symm (r j) = SSet.yonedaEquiv.symm Γ ≫
      (pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op :=
    fun j ↦ (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [← hr] at hp hq
  obtain rfl : isoOfCell p = ζ₀ := Iso.ext (HoPoint.arrow_injective (hp.trans hζ₀.symm))
  obtain rfl : isoOfCell q = ζ₁ := Iso.ext (HoPoint.arrow_injective (hq.trans hζ₁.symm))
  have hsq' : (HoPoint.edgeHom (p := l.point) (q := l'.point) k hl hl' : l ⟶ l') ≫
      (isoOfCell q).hom = (isoOfCell p).hom ≫
        (HoPoint.edgeHom (p := m.point) (q := m'.point) k' hm hm' : m ⟶ m') := hsq
  have hη' : η.hom ≫ wb.hom = wb₀.hom ≫ η₁.hom := (hη wb₀ wb hwb₀ hwb).symm
  have hω' : ω.inv ≫ wa₀.hom = wa.hom ≫ ω₁.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hω wa₀ wa hwa₀ hwa
  refine ⟨wa, wb, (isoOfCell p).symm, (isoOfCell q).symm,
    (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 hsq'.symm).trans (Category.assoc _ _ _).symm),
    ?_, ?_⟩
  · simp only [Category.assoc, hη', Iso.symm_hom]
    rw [← Category.assoc V, e₀, Category.assoc,
      ← Bicategory.comp_whiskerRight_assoc ω.inv wa₀.hom, hω', Bicategory.whisker_exchange_assoc]
    simp
  · simp only [Category.assoc, e₁, Iso.symm_hom]
    rw [Bicategory.whisker_exchange_assoc]
    simp

end FusionFieldTheory.Extension
