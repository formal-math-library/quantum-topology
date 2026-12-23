/-
Bendings under a map of targets.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendTransport

/-!
# Bendings under a map of targets

A map of symmetric monoidal complete 2-fold Segal spaces gives pseudofunctors of their homotopy
bicategories over each set of labels, which commute with the maps of labels on the nose on edges
and cells. So it commutes with composition, with the tensor product and with bending, up to natural
isomorphism.

## Main definitions and results

* `FusionFieldTheory.Extension.targetMap`, `targetHom`: the pseudofunctors and their functors on
  1-morphisms between named images.
* `targetHomLabel`, `targetHomTrans`, `targetHomOfEqId`: maps of labels, composites, the identity.
* `tensorTargetIso`, `bendBeforeTargetIso`: the comparisons.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C C' C'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}
  {hC : IsSymmetricMonoidalComplete C} {hC' : IsSymmetricMonoidalComplete C'}
  {hC'' : IsSymmetricMonoidalComplete C''}

variable (hC hC') in
/-- The map of marked spaces of a map of targets. -/
def targetMarkMap (F : C ⟶ C') (m : SegalGamma) :
    MarkMap (isMarked_label hC m) (isMarked_label hC' m) :=
  pinnedMarkMap (cellsMap 1 (F.app m)) (isSegalSpace_cells_row hC m)
    (isSegalSpace_cells_column hC m) (isSegalSpace_cells_row hC' m)
    (isSegalSpace_cells_column hC' m)

variable (hC hC') in
/-- The pseudofunctor of a map of targets over a set of labels. -/
def targetMap (F : C ⟶ C') (m : SegalGamma) :
    Pseudofunctor (LabelBicat hC m) (LabelBicat hC' m) :=
  (targetMarkMap hC hC' F m).pseudofunctor

variable (F : C ⟶ C') {G : C' ⟶ C''} {H : C ⟶ C''} {k k' : SegalGamma}
  {x y z : LabelBicat hC k} {a b c : LabelBicat hC' k}

/-- The functor of a map of targets, between named images of the objects. -/
def targetHom (hx : (targetMap hC hC' F k).obj x = a) (hy : (targetMap hC hC' F k).obj y = b) :
    (x ⟶ y) ⥤ (a ⟶ b) := by
  subst hx hy
  exact (targetMap hC hC' F k).mapFunctor x y

/-- The images of objects compose as the maps do. -/
theorem targetMap_obj_trans (e : F ≫ G = H) (x : LabelBicat hC k) :
    (targetMap hC' hC'' G k).obj ((targetMap hC hC' F k).obj x) =
      (targetMap hC hC'' H k).obj x := by
  subst e
  exact congrArg MarkedBicat.mk rfl

/-- The identity map of a target keeps objects. -/
theorem targetMap_obj_of_eq_id {E : C ⟶ C} (e : E = 𝟙 C) (x : LabelBicat hC k) :
    (targetMap hC hC E k).obj x = x := by
  subst e
  rfl

/-- The images of objects commute with the maps of labels. -/
theorem labelMap_obj_targetMap (g : k ⟶ k') (x : LabelBicat hC k) :
    (labelMap hC' g).obj ((targetMap hC hC' F k).obj x) =
      (targetMap hC hC' F k').obj ((labelMap hC g).obj x) := by
  refine congrArg MarkedBicat.mk ?_
  show mapPoint (cellsMap 1 (C'.map g)) (mapPoint (cellsMap 1 (F.app k)) x.mark) =
    mapPoint (cellsMap 1 (F.app k')) (mapPoint (cellsMap 1 (C.map g)) x.mark)
  rw [← mapPoint_comp, ← mapPoint_comp]
  have hcomp : ∀ {X Y Z : NUpleSimplicialSpace.{u} 2} (φ : X ⟶ Y) (ψ : Y ⟶ Z),
      cellsMap 1 φ ≫ cellsMap 1 ψ = cellsMap 1 (φ ≫ ψ) := fun _ _ ↦ rfl
  rw [hcomp, hcomp, F.naturality g]

/-- The image of a pair is a pair. -/
def targetTensor {a b c : LabelBicat hC oneLabel} (w : TensorObj hC a b c) :
    TensorObj hC' ((targetMap hC hC' F oneLabel).obj a) ((targetMap hC hC' F oneLabel).obj b)
      ((targetMap hC hC' F oneLabel).obj c) where
  pair := (targetMap hC hC' F twoLabel).obj w.pair
  fst_eq := (labelMap_obj_targetMap F fstLabel w.pair).trans (congrArg _ w.fst_eq)
  snd_eq := (labelMap_obj_targetMap F sndLabel w.pair).trans (congrArg _ w.snd_eq)
  fold_eq := (labelMap_obj_targetMap F gammaFold w.pair).trans (congrArg _ w.fold_eq)

/-- The edge of an image is the image of the edge. -/
theorem edge_targetHom (hx : (targetMap hC hC' F k).obj x = a)
    (hy : (targetMap hC hC' F k).obj y = b) (f : x ⟶ y) :
    ((targetHom F hx hy).obj f).edge = mapPoint (pinnedMap (cellsMap 1 (F.app k))) f.edge := by
  subst hx hy
  rfl

/-- The arrow of an image is the image of the arrow. -/
theorem cellArrowOf_targetHom (hx : (targetMap hC hC' F k).obj x = a)
    (hy : (targetMap hC hC' F k).obj y = b) {f f' : x ⟶ y} (η : f ⟶ f') :
    cellArrowOf hC' ((targetHom F hx hy).map η) =
      (cellArrowOf hC η).map ((pinnedMap (cellsMap 1 (F.app k))).app (op ⦋1⦌)) := by
  subst hx hy
  exact IsPinned.arrow_mapCell (isMarked_label hC k).isPinned (isMarked_label hC' k).isPinned
    (pinnedMap (cellsMap 1 (F.app k))) (hx := rfl) (hy := rfl) η

/-- A map of targets commutes with composition of 1-morphisms. -/
def targetHomCompNat (hx : (targetMap hC hC' F k).obj x = a)
    (hy : (targetMap hC hC' F k).obj y = b) (hz : (targetMap hC hC' F k).obj z = c) :
    Bicategory.compFunctor x y z ⋙ targetHom F hx hz ≅
      (targetHom F hx hy).prod (targetHom F hy hz) ⋙ Bicategory.compFunctor a b c := by
  subst hx hy hz
  exact (targetMap hC hC' F k).mapCompNatIso x y z

/-- A map of targets keeps identities. -/
def targetHomId (hx : (targetMap hC hC' F k).obj x = a) :
    (targetHom F hx hx).obj (𝟙 x) ≅ 𝟙 a := by
  subst hx
  exact (targetMap hC hC' F k).mapId x

/-- The image of an invertible 1-morphism is invertible. -/
theorem isInvertible_targetHom
    (hx : (targetMap hC hC' F k).obj x = a) (hy : (targetMap hC hC' F k).obj y = b) {f : x ⟶ y}
    (hf : IsInvertible f) : IsInvertible ((targetHom F hx hy).obj f) := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := hf
  exact ⟨(targetHom F hy hx).obj g,
    ⟨(targetHomId F hx).symm ≪≫ (targetHom F hx hx).mapIso i ≪≫
      (targetHomCompNat F hx hy hx).app (f, g)⟩,
    ⟨((targetHomCompNat F hy hx hy).app (g, f)).symm ≪≫ (targetHom F hy hy).mapIso j ≪≫
      targetHomId F hy⟩⟩

/-- The maps of pinned cells of maps of labels and of targets commute. -/
theorem pinnedMap_cellsMap_naturality (g : k ⟶ k') :
    pinnedMap (cellsMap 1 (C.map g)) ≫ pinnedMap (cellsMap 1 (F.app k')) =
      pinnedMap (cellsMap 1 (F.app k)) ≫ pinnedMap (cellsMap 1 (C'.map g)) := by
  rw [Bridge.pinnedMap_comp, Bridge.pinnedMap_comp]
  have hcomp : ∀ {X Y Z : NUpleSimplicialSpace.{u} 2} (φ : X ⟶ Y) (ψ : Y ⟶ Z),
      cellsMap 1 φ ≫ cellsMap 1 ψ = cellsMap 1 (φ ≫ ψ) := fun _ _ ↦ rfl
  rw [hcomp, hcomp, F.naturality g]

/-- A map of targets commutes with the maps of labels. -/
def targetHomLabel (g : k ⟶ k') {p q : LabelBicat hC k'} {p' q' : LabelBicat hC' k'}
    (hx : (targetMap hC hC' F k).obj x = a) (hy : (targetMap hC hC' F k).obj y = b)
    (hp : (labelMap hC g).obj x = p) (hq : (labelMap hC g).obj y = q)
    (hp' : (targetMap hC hC' F k').obj p = p') (hq' : (targetMap hC hC' F k').obj q = q')
    (ha : (labelMap hC' g).obj a = p') (hb : (labelMap hC' g).obj b = q') :
    labelHom hC g hp hq ⋙ targetHom F hp' hq' ≅ targetHom F hx hy ⋙ labelHom hC' g ha hb :=
  eqToIso <| by
    have hobj : ∀ f : x ⟶ y, (labelHom hC g hp hq ⋙ targetHom F hp' hq').obj f =
        (targetHom F hx hy ⋙ labelHom hC' g ha hb).obj f := fun f => MarkedArr.ext' <| by
      rw [Functor.comp_obj, Functor.comp_obj, edge_targetHom, edge_labelHom, edge_labelHom,
        edge_targetHom, ← mapPoint_comp, ← mapPoint_comp, pinnedMap_cellsMap_naturality F g]
    refine Functor.hext hobj fun f f' η => heq_of_cellArrowOf_eq hC' _ _ (hobj f) (hobj f') ?_
    rw [Functor.comp_map, Functor.comp_map, cellArrowOf_targetHom, cellArrowOf_labelHom,
      cellArrowOf_labelHom, cellArrowOf_targetHom, HoArrow.map_map, HoArrow.map_map,
      ← NatTrans.comp_app, ← NatTrans.comp_app, pinnedMap_cellsMap_naturality F g]

/-- Maps of targets compose. -/
def targetHomTrans (e : F ≫ G = H) {p q : LabelBicat hC'' k}
    (hx : (targetMap hC hC' F k).obj x = a) (hy : (targetMap hC hC' F k).obj y = b)
    (ha : (targetMap hC' hC'' G k).obj a = p) (hb : (targetMap hC' hC'' G k).obj b = q)
    (hp : (targetMap hC hC'' H k).obj x = p) (hq : (targetMap hC hC'' H k).obj y = q) :
    targetHom F hx hy ⋙ targetHom G ha hb ≅ targetHom H hp hq :=
  eqToIso <| by
    have e' : pinnedMap (cellsMap 1 (H.app k)) =
        pinnedMap (cellsMap 1 (F.app k)) ≫ pinnedMap (cellsMap 1 (G.app k)) := by
      rw [Bridge.pinnedMap_comp, ← e]
      rfl
    have hobj : ∀ f : x ⟶ y, (targetHom F hx hy ⋙ targetHom G ha hb).obj f =
        (targetHom H hp hq).obj f := fun f => MarkedArr.ext' <| by
      rw [Functor.comp_obj, edge_targetHom, edge_targetHom, edge_targetHom, e', mapPoint_comp]
    refine Functor.hext hobj fun f f' η => heq_of_cellArrowOf_eq hC'' _ _ (hobj f) (hobj f') ?_
    rw [Functor.comp_map, cellArrowOf_targetHom, cellArrowOf_targetHom, cellArrowOf_targetHom,
      e', NatTrans.comp_app, ← HoArrow.map_map]

/-- The identity map of a target gives identity functors. -/
def targetHomOfEqId {E : C ⟶ C} (e : E = 𝟙 C) (hx : (targetMap hC hC E k).obj x = x)
    (hy : (targetMap hC hC E k).obj y = y) : targetHom E hx hy ≅ 𝟭 (x ⟶ y) :=
  eqToIso <| by
    have e' : pinnedMap (cellsMap 1 (E.app k)) = 𝟙 _ := by
      rw [e]
      exact pinnedMap_id _
    have hobj : ∀ f : x ⟶ y, (targetHom E hx hy).obj f = f := fun f => MarkedArr.ext' <| by
      rw [edge_targetHom, e']
      rfl
    refine Functor.hext hobj fun f f' η => heq_of_cellArrowOf_eq hC _ _ (hobj f) (hobj f') ?_
    rw [cellArrowOf_targetHom, e']
    exact HoPoint.map_id_arrow_eq _

variable {M : Type*} [Category M]

/-- A map of targets commutes with composites of families. -/
def composeTargetIso (hx : (targetMap hC hC' F k).obj x = a)
    (hy : (targetMap hC hC' F k).obj y = b) (hz : (targetMap hC hC' F k).obj z = c)
    (P : M ⥤ (x ⟶ y)) (Q : M ⥤ (y ⟶ z)) :
    Bicategory.compose P Q ⋙ targetHom F hx hz ≅
      Bicategory.compose (P ⋙ targetHom F hx hy) (Q ⋙ targetHom F hy hz) :=
  NatIso.ofComponents (fun m => (targetHomCompNat F hx hy hz).app (P.obj m, Q.obj m))
    fun {m m'} η => (targetHomCompNat F hx hy hz).hom.naturality
      (X := (P.obj m, Q.obj m)) (Y := (P.obj m', Q.obj m')) (P.map η, Q.map η)

section Tensor

variable {a b c a₁ b₁ c₁ : LabelBicat hC oneLabel} {a' b' c' a₁' b₁' c₁' : LabelBicat hC' oneLabel}
  (w : TensorObj hC a b c) (v : TensorObj hC a₁ b₁ c₁)
  (w' : TensorObj hC' a' b' c') (v' : TensorObj hC' a₁' b₁' c₁')
  (hw : (targetMap hC hC' F twoLabel).obj w.pair = w'.pair)
  (hv : (targetMap hC hC' F twoLabel).obj v.pair = v'.pair)
  (ha : (targetMap hC hC' F oneLabel).obj a = a') (hb : (targetMap hC hC' F oneLabel).obj b = b')
  (hc : (targetMap hC hC' F oneLabel).obj c = c')
  (ha₁ : (targetMap hC hC' F oneLabel).obj a₁ = a₁')
  (hb₁ : (targetMap hC hC' F oneLabel).obj b₁ = b₁')
  (hc₁ : (targetMap hC hC' F oneLabel).obj c₁ = c₁')

/-- A map of targets commutes with the tensor product. -/
def tensorTargetIso :
    TensorObj.tensor w v ⋙ targetHom F hc hc₁ ≅
      (targetHom F ha ha₁).prod (targetHom F hb hb₁) ⋙ TensorObj.tensor w' v' :=
  ((Functor.whiskeringLeft _ _ _).obj (TensorObj.pairFun w v)).preimageIso <|
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (TensorObj.pairIso w v) (targetHom F hc hc₁) ≪≫
      targetHomLabel F gammaFold hw hv w.fold_eq v.fold_eq hc hc₁ w'.fold_eq v'.fold_eq ≪≫
      Functor.isoWhiskerLeft (targetHom F hw hv) (TensorObj.pairIso w' v').symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (NatIso.ofComponents (F := targetHom F hw hv ⋙ TensorObj.pairFun w' v')
          (G := TensorObj.pairFun w v ⋙ (targetHom F ha ha₁).prod (targetHom F hb hb₁))
          (fun p => Iso.prod
            ((targetHomLabel F fstLabel hw hv w.fst_eq v.fst_eq ha ha₁ w'.fst_eq v'.fst_eq).app
              p).symm
            ((targetHomLabel F sndLabel hw hv w.snd_eq v.snd_eq hb hb₁ w'.snd_eq v'.snd_eq).app
              p).symm)
          fun {_ _} φ => Prod.ext
            ((targetHomLabel F fstLabel hw hv w.fst_eq v.fst_eq ha ha₁ w'.fst_eq
              v'.fst_eq).inv.naturality φ)
            ((targetHomLabel F sndLabel hw hv w.snd_eq v.snd_eq hb hb₁ w'.snd_eq
              v'.snd_eq).inv.naturality φ))
        (TensorObj.tensor w' v') ≪≫
      Functor.associator _ _ _

/-- A map of targets commutes with tensor products of families. -/
def tensorAtTargetIso (P : M ⥤ (a ⟶ a₁)) (Q : M ⥤ (b ⟶ b₁)) :
    TensorObj.tensorAt w v P Q ⋙ targetHom F hc hc₁ ≅
      TensorObj.tensorAt w' v' (P ⋙ targetHom F ha ha₁) (Q ⋙ targetHom F hb hb₁) :=
  NatIso.ofComponents
    (fun m => (tensorTargetIso F w v w' v' hw hv ha hb hc ha₁ hb₁ hc₁).app (P.obj m, Q.obj m))
    fun {m m'} η => (tensorTargetIso F w v w' v' hw hv ha hb hc ha₁ hb₁ hc₁).hom.naturality
      (X := (P.obj m, Q.obj m)) (Y := (P.obj m', Q.obj m')) (P.map η, Q.map η)

end Tensor

/-- A constant family followed by a functor. -/
def constCompIso {A B : Type*} [Category A] [Category B] (f : A) (G : A ⥤ B) {f' : B}
    (i : G.obj f ≅ f') : (Functor.const M).obj f ⋙ G ≅ (Functor.const M).obj f' :=
  NatIso.ofComponents (fun _ => i) fun _ => by simp

section Bending

variable {s b y t q o : LabelBicat hC oneLabel} {s' b' y' t' q' o' : LabelBicat hC' oneLabel}
  (w : TensorObj hC s y t) (v : TensorObj hC b y q)
  (w' : TensorObj hC' s' y' t') (v' : TensorObj hC' b' y' q')
  (hw : (targetMap hC hC' F twoLabel).obj w.pair = w'.pair)
  (hv : (targetMap hC hC' F twoLabel).obj v.pair = v'.pair)
  (hs : (targetMap hC hC' F oneLabel).obj s = s') (hb : (targetMap hC hC' F oneLabel).obj b = b')
  (hy : (targetMap hC hC' F oneLabel).obj y = y') (ht : (targetMap hC hC' F oneLabel).obj t = t')
  (hq : (targetMap hC hC' F oneLabel).obj q = q') (ho : (targetMap hC hC' F oneLabel).obj o = o')

/-- A map of targets commutes with bending. -/
def bendBeforeTargetIso (R : q ⟶ o) {R' : q' ⟶ o'} (iR : (targetHom F hq ho).obj R ≅ R') :
    TensorObj.bendBefore w v R ⋙ targetHom F ht ho ≅
      targetHom F hs hb ⋙ TensorObj.bendBefore w' v' R' :=
  composeTargetIso F ht hq ho _ _ ≪≫
    Bicategory.composeCongr
      (tensorAtTargetIso F w v w' v' hw hv hs hy ht hb hy hq _ _ ≪≫
        TensorObj.tensorCongr (Functor.leftUnitor (targetHom F hs hb))
          (constCompIso _ _ (targetHomId F hy)))
      (constCompIso _ _ iR) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end Bending

end FusionFieldTheory.Extension
