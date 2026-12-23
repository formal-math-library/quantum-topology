import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.TriangleTensor
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendEquivalence

/-!
# The components of pinned squares over two labels

The rows of a pinned square run between the marks of its columns.  A map of labels takes the cell
of a pinned square over some labels to the cell of its image, invertible when that lies in the
component of a degenerate square; in a tensor product a factor isomorphic to an identity at both
ends may be taken out.

## Main definitions

* `CobordismLow.DimensionTwo.DualPart.rowArr`: a row as a 1-morphism.
* `CobordismLow.DimensionTwo.DualPart.imageTensor`: the pair of two images of an object.

## Main results

* `CobordismLow.DimensionTwo.DualPart.isIso_labelHom_map_edgeHom`,
  `nonempty_iso_id_labelHom_obj`, `isInvertible_of_π₀_mk_eq_σ`
* `CobordismLow.DimensionTwo.DualPart.TensorObj.map_eq_of_fst`, `TensorObj.map_eq_of_snd`,
  `TensorObj.exists_eq_of_isIso_fst`, `TensorObj.exists_eq_of_isIso_snd`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

section Rows

variable {m : SegalGamma} {a b : LabelBicat hC m}
  (k : ((pinned ((C.obj m).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌)

/-- A row of a pinned square as a 1-morphism between the marks of its columns. -/
def rowArr (i : Fin 2) (ha : columnMark (columnAt 0 k) = a.mark)
    (hb : columnMark (columnAt 1 k) = b.mark) : a ⟶ b where
  edge := rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) k
  start_eq := (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark ((C.obj m).cells 1))
      (levelMap θ (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) k)))
      (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
    ((markOf_edgeRow i 0 rfl).trans ha)
  end_eq := (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark ((C.obj m).cells 1))
      (levelMap θ (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) k)))
      (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
    ((markOf_edgeRow i 1 rfl).trans hb)

end Rows

/-- An object over some labels gives a pair: its image over two labels between its other images. -/
def imageTensor {k : SegalGamma} (W : LabelBicat hC k) (g : k ⟶ twoLabel)
    {g₀ g₁ h : k ⟶ oneLabel} (e₀ : g ≫ fstLabel = g₀) (e₁ : g ≫ sndLabel = g₁)
    (e : g ≫ gammaFold = h) : TensorObj hC ((labelMap hC g₀).obj W) ((labelMap hC g₁).obj W)
      ((labelMap hC h).obj W) where
  pair := (labelMap hC g).obj W
  fst_eq := (labelMap_obj_comp hC e₀ W).symm
  snd_eq := (labelMap_obj_comp hC e₁ W).symm
  fold_eq := (labelMap_obj_comp hC e W).symm

/-- The mark of an image of an object is the image of its mark. -/
theorem mark_labelMap_obj {m m' : SegalGamma} (g : m ⟶ m') (x : LabelBicat hC m) :
    ((labelMap hC g).obj x).mark = HigherCat.Bridge.mapPoint (cellsMap 1 (C.map g)) x.mark :=
  rfl

section Components

variable {m m' : SegalGamma} (g : m ⟶ m') {x y : LabelBicat hC m} {p q : LabelBicat hC m'}
  (hx : (labelMap hC g).obj x = p) (hy : (labelMap hC g).obj y = q)
  (k : ((pinned ((C.obj m).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌) {f f' : x ⟶ y}
  (hf : edgeSource _ k = f.edge) (hf' : edgeTarget _ k = f'.edge)

/-- The image of a square in the component of a degenerate one is an invertible cell. -/
theorem isIso_labelHom_map_edgeHom {u : levelPoint ((C.obj m').cells 1) 1}
    (h : SSet.π₀.mk (imageAt (pinnedι _) (imageAt (pinnedMap (cellsMap 1 (C.map g))) k)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u)) :
    IsIso ((labelHom hC g hx hy).map
      (HoPoint.edgeHom (p := f.point) (q := f'.point) k hf hf' : f ⟶ f')) := by
  obtain ⟨hs, ht, e⟩ := labelHom_map_edgeHom g hx hy k hf hf'
  rw [e]
  have := isIso_edgeHom_of_π₀_mk_eq_σ (isSegalSpace_cells_row hC m')
    (isSegalSpace_cells_column hC m') (imageAt (pinnedMap (cellsMap 1 (C.map g))) k)
    (p := ((labelHom hC g hx hy).obj f).point) (q := ((labelHom hC g hx hy).obj f').point)
    hs ht h
  exact (isoOfCell (@asIso _ _ _ _ _ this)).isIso_hom

/-- The image of a row over an idle one is an identity. -/
theorem nonempty_iso_id_labelHom_obj {p : LabelBicat hC m'} (hx : (labelMap hC g).obj x = p)
    (hy : (labelMap hC g).obj y = p) {f : x ⟶ y} {w : levelPoint (pinned ((C.obj m).cells 1)) 0}
    (h : SSet.π₀.mk f.edge = SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) w)) :
    Nonempty ((labelHom hC g hx hy).obj f ≅ 𝟙 p) :=
  (nonempty_iso_id_of_π₀_mk_eq_σ ((labelHom hC g hx hy).obj f)
    (mapPoint (pinnedMap (cellsMap 1 (C.map g))) w)
    (((congrArg SSet.π₀.mk (edge_labelHom hC g hx hy f)).trans
      (π₀_mk_app_eq (((pinnedMap (cellsMap 1 (C.map g))).app (op ⦋1⦌)).app (op ⦋0⦌)) h)).trans
      (congrArg SSet.π₀.mk (faceAt_imageAt _ _ _).symm))).map isoOfCell

end Components

/-- A 1-morphism over an edge in the component of a degenerate one is invertible. -/
theorem isInvertible_of_π₀_mk_eq_σ {m : SegalGamma} {a b : LabelBicat hC m} (f : a ⟶ b)
    (y : levelPoint ((C.obj m).cells 1) 0)
    (e : SSet.π₀.mk (mapPoint (pinnedι _) f.edge) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) y)) : IsInvertible f := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := exists_inverse_of_π₀_mk_eq_σ (isSegalSpace_cells_row hC m)
    (isSegalSpace_cells_column hC m) f y e
  exact ⟨g, ⟨(isoOfCell i).symm⟩, ⟨isoOfCell j⟩⟩

namespace TensorObj

variable {a b c : LabelBicat hC oneLabel} (w : TensorObj hC a b c)

/-- A first factor isomorphic to the identity at both ends may be taken out. -/
theorem map_eq_of_fst {f f' : a ⟶ a} {g g' : b ⟶ b} (i : f ≅ 𝟙 a) (j : f' ≅ 𝟙 a) (φ : f ⟶ f')
    (hφ : φ = i.hom ≫ j.inv) (ψ : g ⟶ g') :
    (tensor w w).map ((φ, ψ) : (f, g) ⟶ (f', g')) =
      (tensorConstCongr i (Iso.refl g)).hom ≫
        (tensor w w).map ((𝟙 (𝟙 a), ψ) : (𝟙 a, g) ⟶ (𝟙 a, g')) ≫
          (tensorConstCongr j (Iso.refl g')).inv := by
  simp only [tensorConstCongr, Functor.mapIso_hom, Functor.mapIso_inv, ← Functor.map_comp]
  refine congrArg (tensor w w).map ?_
  subst hφ
  simp

/-- A second factor isomorphic to the identity at both ends may be taken out. -/
theorem map_eq_of_snd {f f' : a ⟶ a} {g g' : b ⟶ b} (i : g ≅ 𝟙 b) (j : g' ≅ 𝟙 b) (φ : f ⟶ f')
    (ψ : g ⟶ g') (hψ : ψ = i.hom ≫ j.inv) :
    (tensor w w).map ((φ, ψ) : (f, g) ⟶ (f', g')) =
      (tensorConstCongr (Iso.refl f) i).hom ≫
        (tensor w w).map ((φ, 𝟙 (𝟙 b)) : (f, 𝟙 b) ⟶ (f', 𝟙 b)) ≫
          (tensorConstCongr (Iso.refl f') j).inv := by
  simp only [tensorConstCongr, Functor.mapIso_hom, Functor.mapIso_inv, ← Functor.map_comp]
  refine congrArg (tensor w w).map ?_
  subst hψ
  simp

variable {x y c' a' b' : LabelBicat hC oneLabel} (v : TensorObj hC x y c)
  (u : TensorObj hC a' b' c') {f f' : w.pair ⟶ w.pair} {g : v.pair ⟶ u.pair} {l l' : c ⟶ c'}
  {K : l ⟶ l'}
  (i : l ≅ (tensor w w).obj ((pairFun w w).obj f) ≫ (tensor v u).obj ((pairFun v u).obj g))
  (j : l' ≅ (tensor w w).obj ((pairFun w w).obj f') ≫ (tensor v u).obj ((pairFun v u).obj g))
  (φ : f ⟶ f')
  (e : K ≫ j.hom =
    i.hom ≫ (tensor w w).map ((pairFun w w).map φ) ▷ (tensor v u).obj ((pairFun v u).obj g))

include e in
/-- An invertible first component, idle at the target, leaves the second component alone. -/
theorem exists_eq_of_isIso_fst (hφ : IsIso ((labelHom hC fstLabel w.fst_eq w.fst_eq).map φ))
    (q : (labelHom hC fstLabel w.fst_eq w.fst_eq).obj f' ≅ 𝟙 a)
    {ψ : (labelHom hC sndLabel w.snd_eq w.snd_eq).obj f ⟶
      (labelHom hC sndLabel w.snd_eq w.snd_eq).obj f'}
    (hψ : (labelHom hC sndLabel w.snd_eq w.snd_eq).map φ = ψ) :
    ∃ (i' : l ≅ (tensor w w).obj (𝟙 a, (labelHom hC sndLabel w.snd_eq w.snd_eq).obj f) ≫
        (tensor v u).obj ((labelHom hC fstLabel v.fst_eq u.fst_eq).obj g,
          (labelHom hC sndLabel v.snd_eq u.snd_eq).obj g))
      (j' : l' ≅ (tensor w w).obj (𝟙 a, (labelHom hC sndLabel w.snd_eq w.snd_eq).obj f') ≫
        (tensor v u).obj ((labelHom hC fstLabel v.fst_eq u.fst_eq).obj g,
          (labelHom hC sndLabel v.snd_eq u.snd_eq).obj g)),
      K = i'.hom ≫ (tensor w w).map ((𝟙 (𝟙 a), ψ) : (𝟙 a, _) ⟶ (𝟙 a, _)) ▷
        (tensor v u).obj ((labelHom hC fstLabel v.fst_eq u.fst_eq).obj g,
          (labelHom hC sndLabel v.snd_eq u.snd_eq).obj g) ≫ j'.inv := by
  subst hψ
  dsimp only [pairFun, Functor.prod'_obj, Functor.prod'_map] at i j e ⊢
  refine ⟨i ≪≫ Bicategory.whiskerRightIso
      (tensorConstCongr (asIso ((labelHom hC fstLabel w.fst_eq w.fst_eq).map φ) ≪≫ q)
        (Iso.refl _)) _,
    j ≪≫ Bicategory.whiskerRightIso (tensorConstCongr q (Iso.refl _)) _, ?_⟩
  rw [← cancel_mono j.hom, e]
  refine (congrArg (fun t => i.hom ≫ t ▷ _) (map_eq_of_fst w
    (asIso ((labelHom hC fstLabel w.fst_eq w.fst_eq).map φ) ≪≫ q) q
    ((labelHom hC fstLabel w.fst_eq w.fst_eq).map φ) (by simp)
    ((labelHom hC sndLabel w.snd_eq w.snd_eq).map φ))).trans ?_
  simp

include e in
/-- An invertible second component, idle at the source, leaves the first component alone. -/
theorem exists_eq_of_isIso_snd (hφ : IsIso ((labelHom hC sndLabel w.snd_eq w.snd_eq).map φ))
    (q : (labelHom hC sndLabel w.snd_eq w.snd_eq).obj f ≅ 𝟙 b)
    {ψ : (labelHom hC fstLabel w.fst_eq w.fst_eq).obj f ⟶
      (labelHom hC fstLabel w.fst_eq w.fst_eq).obj f'}
    (hψ : (labelHom hC fstLabel w.fst_eq w.fst_eq).map φ = ψ) :
    ∃ (i' : l ≅ (tensor w w).obj ((labelHom hC fstLabel w.fst_eq w.fst_eq).obj f, 𝟙 b) ≫
        (tensor v u).obj ((labelHom hC fstLabel v.fst_eq u.fst_eq).obj g,
          (labelHom hC sndLabel v.snd_eq u.snd_eq).obj g))
      (j' : l' ≅ (tensor w w).obj ((labelHom hC fstLabel w.fst_eq w.fst_eq).obj f', 𝟙 b) ≫
        (tensor v u).obj ((labelHom hC fstLabel v.fst_eq u.fst_eq).obj g,
          (labelHom hC sndLabel v.snd_eq u.snd_eq).obj g)),
      K = i'.hom ≫ (tensor w w).map ((ψ, 𝟙 (𝟙 b)) : (_, 𝟙 b) ⟶ (_, 𝟙 b)) ▷
        (tensor v u).obj ((labelHom hC fstLabel v.fst_eq u.fst_eq).obj g,
          (labelHom hC sndLabel v.snd_eq u.snd_eq).obj g) ≫ j'.inv := by
  subst hψ
  dsimp only [pairFun, Functor.prod'_obj, Functor.prod'_map] at i j e ⊢
  refine ⟨i ≪≫ Bicategory.whiskerRightIso (tensorConstCongr (Iso.refl _) q) _,
    j ≪≫ Bicategory.whiskerRightIso (tensorConstCongr (Iso.refl _)
      ((asIso ((labelHom hC sndLabel w.snd_eq w.snd_eq).map φ)).symm ≪≫ q)) _, ?_⟩
  rw [← cancel_mono j.hom, e]
  refine (congrArg (fun t => i.hom ≫ t ▷ _) (map_eq_of_snd w q
    ((asIso ((labelHom hC sndLabel w.snd_eq w.snd_eq).map φ)).symm ≪≫ q)
    ((labelHom hC fstLabel w.fst_eq w.fst_eq).map φ)
    ((labelHom hC sndLabel w.snd_eq w.snd_eq).map φ) (by simp))).trans ?_
  simp

end TensorObj

end CobordismLow.DimensionTwo.DualPart
