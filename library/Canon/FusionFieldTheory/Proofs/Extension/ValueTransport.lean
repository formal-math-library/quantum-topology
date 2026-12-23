/-
Values on the rows of a path of pinned squares over curves.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowTransport
import Canon.FusionFieldTheory.Proofs.Extension.RowValuationPath

/-!
# Values along paths of squares over curves

Let the rows of a path of pinned squares lie over paths of curves. Read the values of the lower
row at the boundaries of the upper one by cells which are natural along the paths of boundaries.
Then two different arrows across the first square are the same as two across the last.

* `FusionFieldTheory.Extension.hasTwoCells_iff_of_valuedPath`: values on rows move with squares.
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
  {u : levelPoint (pinned (diagramCells Z)) 0}
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _) {e x x' : LabelBicat hZ oneLabel}

/-- **Values move with squares.** Let `Γ` be a path of pinned squares whose rows lie over the
paths of curves `κ j`. When the cells `ω`, `ω'` between the boundaries of the two rows commute
with the paths of boundaries at either column, two different arrows between the values across the
first square are the same as two across the last. -/
theorem hasTwoCells_iff_of_valuedPath (hW : IsStrictBoundary φ W 1 h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0)
    (κ : Fin 2 → (F.obj (lineIndex 1 ⦋1⦌)) _⦋1⦌)
    {Γ : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋1⦌}
    (hΓ : ∀ j, imageAt (pinnedι _) (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) Γ) =
      (curveCells φ 1 1 0).app (op ⦋1⦌) (κ j))
    {k k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌).δ 1 Γ = k)
    (hk' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌).δ 0 Γ = k') {f g f' g' : x ⟶ x'}
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = g.edge)
    (hf' : edgeSource (pinned (diagramCells Z) _⦋1⦌) k' = f'.edge)
    (hg' : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k' = g'.edge)
    {P P' F₁ F₁' : e ⟶ x} {Q Q' G₁ G₁' : e ⟶ x'}
    {V : P ≫ f ⟶ Q} {B : F₁ ≫ g ⟶ G₁} {V' : P' ≫ f' ⟶ Q'} {B' : F₁' ≫ g' ⟶ G₁'}
    (hV : IsRowValue W u ((F.obj (lineIndex 1 ⦋1⦌)).δ 1 (κ 0)) V)
    (hB : IsRowValue W u ((F.obj (lineIndex 1 ⦋1⦌)).δ 1 (κ 1)) B)
    (hV' : IsRowValue W u ((F.obj (lineIndex 1 ⦋1⦌)).δ 0 (κ 0)) V')
    (hB' : IsRowValue W u ((F.obj (lineIndex 1 ⦋1⦌)).δ 0 (κ 1)) B')
    (ω : P ≅ F₁) (ω' : P' ≅ F₁') (η : Q ≅ G₁) (η' : Q' ≅ G₁')
    (hω : ∀ (w : P ≅ P') (w' : F₁ ≅ F₁'),
      IsBoundaryIso W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (κ 0))
        (columnAt 0 (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) Γ)) w →
      IsBoundaryIso W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (κ 1))
        (columnAt 0 (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) Γ)) w' →
      w.hom ≫ ω'.hom = ω.hom ≫ w'.hom)
    (hη : ∀ (w : Q ≅ Q') (w' : G₁ ≅ G₁'),
      IsBoundaryIso W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (κ 0))
        (columnAt 1 (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) Γ)) w →
      IsBoundaryIso W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (κ 1))
        (columnAt 1 (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) Γ)) w' →
      w.hom ≫ η'.hom = η.hom ≫ w'.hom) :
    HasTwoCells hA hs ht (ω.inv ▷ f ≫ V ≫ η.hom)
        (F₁ ◁ (HoPoint.edgeHom (p := f.point) (q := g.point) k hf hg : f ⟶ g) ≫ B) ↔
      HasTwoCells hA hs ht (ω'.inv ▷ f' ≫ V' ≫ η'.hom)
        (F₁' ◁ (HoPoint.edgeHom (p := f'.point) (q := g'.point) k' hf' hg' : f' ⟶ g') ≫ B') := by
  let r := fun j ↦ rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) Γ
  have hd : ∀ (j : Fin 2) (d : Fin 2),
      ((pinned (diagramCells Z) _⦋1⦌) _⦋0⦌).δ d (r j) =
        rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
          (((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌).δ d Γ) :=
    fun _ d ↦ (SSet.δ_naturality_apply _ d Γ).symm
  obtain ⟨wa₀, ζ₀, wb₀, hwa₀, hwb₀, hζ₀, e₀⟩ := IsRowValue.path hW hu (κ₁ := κ 0) rfl rfl (r 0)
    (hΓ 0) ((hd 0 1).trans ((congrArg _ hk).trans hf))
    ((hd 0 0).trans ((congrArg _ hk').trans hf')) hV hV'
  obtain ⟨wa₁, ζ₁, wb₁, hwa₁, hwb₁, hζ₁, e₁⟩ := IsRowValue.path hW hu (κ₁ := κ 1) rfl rfl (r 1)
    (hΓ 1) ((hd 1 1).trans ((congrArg _ hk).trans hg))
    ((hd 1 0).trans ((congrArg _ hk').trans hg')) hB hB'
  have hr : ∀ j : Fin 2, SSet.yonedaEquiv.symm (r j) = SSet.yonedaEquiv.symm Γ ≫
      (pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op :=
    fun j ↦ (SSet.yonedaEquiv_symm_comp _ _).symm
  refine hasTwoCells_iff_of_squarePath hs ht wa₁ wb₁ hk hk' hf hg hf' hg' _ _ _ _
    (fun a ha ↦ ?_) fun b hb ↦ ?_
  · have hζ : (isoOfCell a).hom = ζ₀.hom :=
      HoPoint.arrow_injective (ha.trans ((congrArg
        (fun γ ↦ (pathArrow γ).map (constMap (pinned (diagramCells Z) _⦋1⦌))) (hr 0).symm).trans
          hζ₀.symm))
    have hη' : η.hom ≫ wb₁.hom = wb₀.hom ≫ η'.hom := (hη wb₀ wb₁ hwb₀ hwb₁).symm
    have hω' : ω.inv ≫ wa₀.hom = wa₁.hom ≫ ω'.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact hω wa₀ wa₁ hwa₀ hwa₁
    rw [hζ, Category.assoc, Category.assoc, hη', ← Category.assoc V, e₀]
    simp only [Category.assoc]
    rw [Bicategory.whisker_exchange_assoc, ← Bicategory.comp_whiskerRight_assoc,
      ← Bicategory.comp_whiskerRight_assoc, hω']
  · have hζ : (isoOfCell b).hom = ζ₁.hom :=
      HoPoint.arrow_injective (hb.trans ((congrArg
        (fun γ ↦ (pathArrow γ).map (constMap (pinned (diagramCells Z) _⦋1⦌))) (hr 1).symm).trans
          hζ₁.symm))
    rw [hζ]
    exact e₁

end FusionFieldTheory.Extension
