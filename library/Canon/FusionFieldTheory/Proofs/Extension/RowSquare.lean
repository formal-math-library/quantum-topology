/-
A square of triangles as a bent square with the values on its rows.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowComposite
import Canon.FusionFieldTheory.Proofs.Extension.RowValue

/-!
# A square of triangles as a bent square

Let the left short square of a square of triangles over one label be the fold of a square over a
pair whose second component is idle, and let the right one be invertible. Then the long square is
the first component of the square of the pair bent, and by the same isomorphisms the values on its
two rows, pastings of the values on the short rows, are the bent values.

## Main results

* `FusionFieldTheory.Extension.exists_isos_bendValue_of_triangles`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

/-- A horizontal composite of cells is a whiskering followed by the other. -/
theorem horCell_eq_comp {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h} {f f' : a ⟶ b}
    {g g' : b ⟶ c} (φ : f ⟶ f') (ψ : g ⟶ g') :
    (horCell φ ψ : f ≫ g ⟶ f' ≫ g') = φ ▷ g ≫ f' ◁ ψ :=
  show horCell φ ψ = horCell φ (𝟙 g.point) ≫ horCell (𝟙 f'.point) ψ by
    rw [horCell_comp, Category.comp_id, Category.id_comp]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e P z T o : LabelBicat hC oneLabel} (ue : TensorObj hC e e e) (wP : TensorObj hC P z T)
  (R : T ⟶ o) (F : ue.pair ⟶ wP.pair) {FT : e ⟶ T}
  (ρ : (labelHom hC gammaFold ue.fold_eq wP.fold_eq).obj F ≅ FT) {fo : e ⟶ o}

/-- The triangles `P₀` and `P₁` at the ends of the square `K` compare its long rows with the
composites of their short rows, along which the values on the long rows are pastings. -/
theorem exists_isos_bendValue_of_triangles
    (K : ((pinned ((C.obj oneLabel).cells 1) _⦋2⦌) _⦋1⦌) _⦋0⦌)
    (KL : ((pinned ((C.obj twoLabel).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hL : squareImage (SimplexCategory.δ (2 : Fin 3)) K =
      (((pinnedMap (cellsMap 1 (C.map gammaFold))).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) KL)
    {P₀ P₁ : levelPoint (pinned ((C.obj oneLabel).cells 1)) 2}
    (hP₀ : edgeSource _ K = P₀) (hP₁ : edgeTarget _ K = P₁)
    {θ θ' : wP.pair ⟶ wP.pair} {g g' l l' : T ⟶ o}
    (hθ : edgeSource _ KL = θ.edge) (hθ' : edgeTarget _ KL = θ'.edge)
    (hg : edgeSource _ (squareImage (SimplexCategory.δ (0 : Fin 3)) K) = g.edge)
    (hg' : edgeTarget _ (squareImage (SimplexCategory.δ (0 : Fin 3)) K) = g'.edge)
    (hl : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l.edge)
    (hl' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l'.edge)
    (hf₀ : edgeOf _ P₀ 0 1 = ((labelHom hC gammaFold wP.fold_eq wP.fold_eq).obj θ).edge)
    (hg₀ : edgeOf _ P₀ 1 2 = g.edge) (hl₀ : edgeOf _ P₀ 0 2 = l.edge)
    (hf₁ : edgeOf _ P₁ 0 1 = ((labelHom hC gammaFold wP.fold_eq wP.fold_eq).obj θ').edge)
    (hg₁ : edgeOf _ P₁ 1 2 = g'.edge) (hl₁ : edgeOf _ P₁ 0 2 = l'.edge)
    (ψ : g ≅ g') (hψ : ψ.hom = (HoPoint.edgeHom (p := g.point) (q := g'.point) _ hg hg' :
      g ⟶ g'))
    [IsIso ((labelHom hC sndLabel wP.snd_eq wP.snd_eq).map
      (HoPoint.edgeHom (p := θ.point) (q := θ'.point) KL hθ hθ' : θ ⟶ θ'))]
    (πg : R ≅ g) (αp : F ≫ θ ⟶ F) (αp' : F ≫ θ' ⟶ F)
    (hsnd : sndValue ue wP F αp = _ ◁ (labelHom hC sndLabel wP.snd_eq wP.snd_eq).map
      (HoPoint.edgeHom (p := θ.point) (q := θ'.point) KL hθ hθ' : θ ⟶ θ') ≫ sndValue ue wP F αp')
    (q : (labelHom hC sndLabel wP.snd_eq wP.snd_eq).obj θ ≅ 𝟙 z)
    (hq : sndValue ue wP F αp = _ ◁ q.hom ≫ (ρ_ _).hom)
    (A : FT ≫ g ⟶ fo) (A' : FT ≫ g' ⟶ fo)
    (hA : A = FT ◁ ψ.hom ≫ A')
    {V : FT ≫ l ⟶ fo} (hV : V = FT ◁ (isoOfCell (rowComp hf₀ hg₀ hl₀)).hom ≫ (α_ _ _ _).inv ≫
      foldValue ue wP F ρ αp ▷ g ≫ A)
    {V' : FT ≫ l' ⟶ fo} (hV' : V' = FT ◁ (isoOfCell (rowComp hf₁ hg₁ hl₁)).hom ≫
      (α_ _ _ _).inv ≫ foldValue ue wP F ρ αp' ▷ g' ≫ A') :
    ∃ (i : l ≅ (TensorObj.bendBefore wP wP R).obj
        ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).obj θ))
      (j : l' ≅ (TensorObj.bendBefore wP wP R).obj
        ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).obj θ')),
      (HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' : l ⟶ l') =
        i.hom ≫ (TensorObj.bendBefore wP wP R).map ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).map
          (HoPoint.edgeHom (p := θ.point) (q := θ'.point) KL hθ hθ' : θ ⟶ θ')) ≫ j.inv ∧
      (boundaryIso ue wP F ρ).hom ▷ l ≫ V =
        _ ◁ i.hom ≫ bendValue ue wP R _ (elbowValue ue wP R F ρ πg A) (fstValue ue wP F αp) ∧
      (boundaryIso ue wP F ρ).hom ▷ l' ≫ V' =
        _ ◁ j.hom ≫ bendValue ue wP R _ (elbowValue ue wP R F ρ πg A) (fstValue ue wP F αp') := by
  obtain ⟨hsL, htL, eL⟩ := labelHom_map_edgeHom gammaFold wP.fold_eq wP.fold_eq KL hθ hθ'
  have hK := edgeHom_comp_rowComp hf₀ hg₀ hl₀ K hP₀ hP₁ hf₁ hg₁ hl₁ rfl hL rfl hl hl' hsL htL
    hg hg'
  have hφψ := hK.trans (congrArg ((rowComp hf₀ hg₀ hl₀).hom ≫ ·)
    ((horCell_eq_comp (h := isMarked_label hC oneLabel) _ _).trans
      (congrArg₂ (fun x y ↦ x ▷ g ≫ _ ◁ y) eL.symm hψ.symm)))
  rw [hV, hV']
  exact exists_isos_bendValue ue wP R F ρ πg A (isoOfCell (rowComp hf₀ hg₀ hl₀)) _ ψ
    (isoOfCell (rowComp hf₁ hg₁ hl₁)) hφψ αp αp' hsnd q hq A' hA

end FusionFieldTheory.Extension
