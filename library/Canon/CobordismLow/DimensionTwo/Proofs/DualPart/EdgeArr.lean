import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport

/-!
# Edges as 1-morphisms of the labels

An edge over a finite pointed set is a 1-morphism between its ends, and maps of labels send it to
the edges of its images; so an edge over two labels has as fold the tensor product of its
components.  Degenerate edges are identities, edges in their components are invertible, and the
sides of a triangle compose.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.edgeArr`: an edge as a 1-morphism of the labels.
* `CobordismLow.DimensionTwo.DualPart.labelHom_obj_edgeArr`, `nonempty_tensor_edgeArr_iso`
* `CobordismLow.DimensionTwo.DualPart.isInvertible_edgeArr`, `nonempty_edgeArr_comp_iso`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- An edge of the value over a finite pointed set as a 1-morphism between its ends. -/
def edgeArr {k : SegalGamma} {S T : LabelBicat hC k} (e : levelPoint ((C.obj k).cells 1) 1)
    (hs : startOf e = S.mark) (ht : endOf e = T.mark) : S ⟶ T :=
  valueArr (isSegalSpace_cells_row hC k) (isSegalSpace_cells_column hC k) e hs ht

/-- An image of a 1-morphism of an edge is the 1-morphism of the image of the edge. -/
theorem labelHom_obj_edgeArr {k k' : SegalGamma} (g : k ⟶ k') {S T : LabelBicat hC k}
    {a b : LabelBicat hC k'} (ha : (labelMap hC g).obj S = a) (hb : (labelMap hC g).obj T = b)
    {e : levelPoint ((C.obj k).cells 1) 1} {e' : levelPoint ((C.obj k').cells 1) 1}
    (he : mapPoint (cellsMap 1 (C.map g)) e = e') (hs : startOf e = S.mark)
    (ht : endOf e = T.mark) (hs' : startOf e' = a.mark) (ht' : endOf e' = b.mark) :
    (labelHom hC g ha hb).obj (edgeArr e hs ht) = edgeArr e' hs' ht' :=
  MarkedArr.ext' ((edge_labelHom hC g ha hb _).trans
    ((mapPoint_pinnedMap_pinAt _ e).trans (congrArg pinAt he)))

/-- **The fold of an edge over two labels is the tensor product of its components.** -/
theorem nonempty_tensor_edgeArr_iso {a b c a' b' c' : LabelBicat hC oneLabel}
    (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c')
    {e : levelPoint ((C.obj twoLabel).cells 1) 1} (hs : startOf e = w.pair.mark)
    (ht : endOf e = w'.pair.mark) {f g h : levelPoint ((C.obj oneLabel).cells 1) 1}
    (hf : mapPoint (cellsMap 1 (C.map fstLabel)) e = f)
    (hg : mapPoint (cellsMap 1 (C.map sndLabel)) e = g)
    (hh : mapPoint (cellsMap 1 (C.map gammaFold)) e = h) {fs : startOf f = a.mark}
    {ft : endOf f = a'.mark} {gs : startOf g = b.mark} {gt : endOf g = b'.mark}
    {s : startOf h = c.mark} {t : endOf h = c'.mark} :
    Nonempty ((TensorObj.tensor w w').obj (edgeArr f fs ft, edgeArr g gs gt) ≅
      edgeArr h s t) :=
  ⟨eqToIso (congrArg (TensorObj.tensor w w').obj (Prod.ext
      (labelHom_obj_edgeArr fstLabel w.fst_eq w'.fst_eq hf hs ht fs ft).symm
      (labelHom_obj_edgeArr sndLabel w.snd_eq w'.snd_eq hg hs ht gs gt).symm)) ≪≫
    (TensorObj.pairIso w w').app (edgeArr e hs ht) ≪≫
    eqToIso (labelHom_obj_edgeArr gammaFold w.fold_eq w'.fold_eq hh hs ht s t)⟩

variable {k : SegalGamma} {S T : LabelBicat hC k}

/-- A degenerate edge is the identity of its vertex. -/
theorem nonempty_edgeArr_iso_id {e : levelPoint ((C.obj k).cells 1) 1}
    (he : e = levelMap (SimplexCategory.σ (0 : Fin 1)) S.mark) (hs : startOf e = S.mark)
    (ht : endOf e = S.mark) : Nonempty (edgeArr e hs ht ≅ 𝟙 S) := by
  subst he
  exact nonempty_valueArr_id_iso _ _ S.mark

/-- An edge in the component of a degenerate one is invertible. -/
theorem isInvertible_edgeArr {e : levelPoint ((C.obj k).cells 1) 1} (hs : startOf e = S.mark)
    (ht : endOf e = T.mark) {x : levelPoint ((C.obj k).cells 1) 0}
    (he : SSet.π₀.mk e = SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)) :
    IsInvertible (edgeArr e hs ht) := by
  have hx : startOf (levelMap (SimplexCategory.σ (0 : Fin 1)) x) = x :=
    (IsPinned.levelMap_levelMap (by decide) x).trans (levelMap_const_self x)
  have hx' : endOf (levelMap (SimplexCategory.σ (0 : Fin 1)) x) = x :=
    (IsPinned.levelMap_levelMap (by decide) x).trans (levelMap_const_self x)
  obtain ⟨j, l, hj, hl, ⟨i⟩⟩ := exists_conj_valueArr (isSegalSpace_cells_row hC k)
    (isSegalSpace_cells_column hC k) _ hx hx' (edgeArr e hs ht)
    ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinAt e)).trans he)
  obtain ⟨i'⟩ := nonempty_valueArr_id_iso (isSegalSpace_cells_row hC k)
    (isSegalSpace_cells_column hC k) x (hx := hx) (hx' := hx')
  exact (hj.comp ((isInvertible_id _).of_iso i'.symm |>.comp hl)).of_iso i.symm

/-- The sides of a triangle compose. -/
theorem nonempty_edgeArr_comp_iso {U : LabelBicat hC k} (t : levelPoint ((C.obj k).cells 1) 2)
    {p q r : levelPoint ((C.obj k).cells 1) 1} (hp : edgeOf _ t 0 1 = p)
    (hq : edgeOf _ t 1 2 = q) (hr : edgeOf _ t 0 2 = r) (ps : startOf p = S.mark)
    (pt : endOf p = T.mark) (qs : startOf q = T.mark) (qt : endOf q = U.mark)
    (rs : startOf r = S.mark) (rt : endOf r = U.mark) :
    Nonempty (edgeArr r rs rt ≅ edgeArr p ps pt ≫ edgeArr q qs qt) := by
  subst hp hq hr
  exact nonempty_valueArr_comp_iso _ _ t

end CobordismLow.DimensionTwo.DualPart
