import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorAssociator

/-!
# Triangles folding squares over two labels

A square of triangles over one label whose two short squares are folds of squares over two labels
exhibits its long cell as the tensor of the first short cell whiskered with the second 1-morphism,
as soon as the second short cell is invertible.

## Main results

* `CobordismLow.DimensionTwo.DualPart.labelHom_map_edgeHom`: a map of labels sends the cell of a
  square to the cell of its image.
* `CobordismLow.DimensionTwo.DualPart.exists_comp_whiskerRight_of_triangle`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- A map of labels sends the cell of a square to the cell of the image of the square. -/
theorem labelHom_map_edgeHom {k k' : SegalGamma} (φ : k ⟶ k') {x y : LabelBicat hC k}
    {p q : LabelBicat hC k'} (hx : (labelMap hC φ).obj x = p) (hy : (labelMap hC φ).obj y = q)
    (K : ((pinned ((C.obj k).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌) {f f' : x ⟶ y}
    (hf : edgeSource _ K = f.edge) (hf' : edgeTarget _ K = f'.edge) :
    ∃ hs ht, (labelHom hC φ hx hy).map
        (HoPoint.edgeHom (p := f.point) (q := f'.point) K hf hf' : f ⟶ f') =
      HoPoint.edgeHom (p := ((labelHom hC φ hx hy).obj f).point)
        (q := ((labelHom hC φ hx hy).obj f').point)
        ((((pinnedMap (cellsMap 1 (C.map φ))).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K)
        hs ht := by
  refine ⟨(edgeSource_map _ K).trans ((congrArg _ hf).trans (edge_labelHom hC φ hx hy f).symm),
    (edgeTarget_map _ K).trans ((congrArg _ hf').trans (edge_labelHom hC φ hx hy f').symm),
    HoPoint.arrow_injective ?_⟩
  refine Eq.trans ?_ (HoPoint.arrow_edgeHom _ _ _).symm
  refine (cellArrowOf_labelHom hC φ hx hy (f := f) (f' := f') _).trans ?_
  exact (congrArg (HoArrow.map _) (HoPoint.arrow_edgeHom K hf hf')).trans (HoArrow.map_ofEdge _ K)

variable {a b c a' b' c' x y a'' b'' c'' : LabelBicat hC oneLabel}

/-- A triangle over the folds of two squares over two labels shows its long cell as the tensor of
the first short cell whiskered with the second 1-morphism, the second short cell invertible.  The
second square may start at another pair with the same fold. -/
theorem exists_comp_whiskerRight_of_triangle (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c')
    (v : TensorObj hC x y c') (w'' : TensorObj hC a'' b'' c'')
    (K : ((pinned ((C.obj oneLabel).cells 1) _⦋2⦌) _⦋1⦌) _⦋0⦌)
    (KL KR : ((pinned ((C.obj twoLabel).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hL : squareImage (SimplexCategory.δ (2 : Fin 3)) K =
      (((pinnedMap (cellsMap 1 (C.map gammaFold))).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) KL)
    (hR : squareImage (SimplexCategory.δ (0 : Fin 3)) K =
      (((pinnedMap (cellsMap 1 (C.map gammaFold))).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) KR)
    {f f' : w.pair ⟶ w'.pair} {g g' : v.pair ⟶ w''.pair} {l l' : c ⟶ c''}
    (hf : edgeSource _ KL = f.edge) (hf' : edgeTarget _ KL = f'.edge)
    (hg : edgeSource _ KR = g.edge) (hg' : edgeTarget _ KR = g'.edge)
    (hl : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l.edge)
    (hl' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l'.edge)
    (φ : f ⟶ f') (hφ : φ = HoPoint.edgeHom (p := f.point) (q := f'.point) KL hf hf')
    (ψ : g ⟶ g') [IsIso ψ] (hψ : ψ = HoPoint.edgeHom (p := g.point) (q := g'.point) KR hg hg')
    (χ : l ⟶ l') (hχ : χ = HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl') :
    ∃ (i : l ≅ (TensorObj.tensor w w').obj ((TensorObj.pairFun w w').obj f) ≫
        (TensorObj.tensor v w'').obj ((TensorObj.pairFun v w'').obj g))
      (j : l' ≅ (TensorObj.tensor w w').obj ((TensorObj.pairFun w w').obj f') ≫
        (TensorObj.tensor v w'').obj ((TensorObj.pairFun v w'').obj g)),
      χ ≫ j.hom = i.hom ≫ (TensorObj.tensor w w').map ((TensorObj.pairFun w w').map φ) ▷
        (TensorObj.tensor v w'').obj ((TensorObj.pairFun v w'').obj g) := by
  let L := labelHom hC gammaFold w.fold_eq w'.fold_eq
  let R := labelHom hC gammaFold v.fold_eq w''.fold_eq
  obtain ⟨hsL, htL, eL⟩ := labelHom_map_edgeHom gammaFold w.fold_eq w'.fold_eq KL hf hf'
  obtain ⟨hsR, htR, eR⟩ := labelHom_map_edgeHom gammaFold v.fold_eq w''.fold_eq KR hg hg'
  have folded : ∀ A B, squareImage (SimplexCategory.δ (2 : Fin 3)) K = A →
      squareImage (SimplexCategory.δ (0 : Fin 3)) K = B →
      ∀ (hs : edgeSource _ A = (L.obj f).edge) (ht : edgeTarget _ A = (L.obj f').edge)
        (hs' : edgeSource _ B = (R.obj g).edge) (ht' : edgeTarget _ B = (R.obj g').edge),
      ∃ (i : l.point ≅ (compArr (L.obj f) (R.obj g)).point)
        (j : l'.point ≅ (compArr (L.obj f') (R.obj g')).point),
        HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' ≫ j.hom = i.hom ≫
          horCell (HoPoint.edgeHom (p := (L.obj f).point) (q := (L.obj f').point) A hs ht)
            (HoPoint.edgeHom (p := (R.obj g).point) (q := (R.obj g').point) B hs' ht') := by
    rintro _ _ rfl rfl hs ht hs' ht'
    exact exists_bracket_horCell_of_triangles K hs ht hs' ht' hl hl'
  obtain ⟨i, j, e⟩ := folded _ _ hL hR hsL htL hsR htR
  have split : ∀ (u : (L.obj f).point ⟶ (L.obj f').point) (r : (R.obj g).point ⟶ (R.obj g').point),
      horCell u r = horCell u (𝟙 (R.obj g).point) ≫ horCell (𝟙 (L.obj f').point) r := fun u r => by
    rw [horCell_comp, Category.comp_id, Category.id_comp]
  rw [split] at e
  replace e : χ ≫ (isoOfCell j).hom =
      (isoOfCell i).hom ≫ L.map φ ▷ R.obj g ≫ L.obj f' ◁ R.map ψ := by
    rw [hφ, hψ, hχ]
    exact e.trans (by rw [eL, eR]; rfl)
  let T := TensorObj.pairFun w w' ⋙ TensorObj.tensor w w'
  let π := TensorObj.pairIso w w'
  let π' := TensorObj.pairIso v w''
  have nat : L.map φ ≫ π.inv.app f' = π.inv.app f ≫ T.map φ := π.inv.naturality φ
  refine ⟨isoOfCell i ≪≫ Bicategory.whiskerRightIso (π.app f).symm (R.obj g) ≪≫
      Bicategory.whiskerLeftIso (T.obj f) (π'.app g).symm,
    isoOfCell j ≪≫ (Bicategory.whiskerLeftIso (L.obj f') (asIso (R.map ψ))).symm ≪≫
      Bicategory.whiskerRightIso (π.app f').symm (R.obj g) ≪≫
      Bicategory.whiskerLeftIso (T.obj f') (π'.app g).symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, asIso_inv, Iso.app_inv,
    Category.assoc]
  rw [reassoc_of% e, ← Bicategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id,
    Bicategory.whiskerLeft_id, Category.id_comp, ← Bicategory.comp_whiskerRight_assoc, nat,
    Bicategory.comp_whiskerRight_assoc, ← Bicategory.whisker_exchange]
  rfl

end CobordismLow.DimensionTwo.DualPart
