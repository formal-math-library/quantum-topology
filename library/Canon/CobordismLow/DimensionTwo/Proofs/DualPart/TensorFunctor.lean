import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.LabelHom

/-!
# The tensor product of 1-morphisms

A pair of objects is an object over two labels.  Between two pairs the tensor product of
1-morphisms and of cells is a functor: the lift to two labels followed by the fold.  It commutes
with composition, is associative and has units, naturally; each comparison holds after an
equivalence from the 1-morphisms over more labels, where both sides are the same map of labels.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.TensorObj`, `TensorObj.tensor`
* `TensorObj.labelIso`: a map of labels into two labels, read through the tensor.
* `TensorObj.interchange`, `TensorObj.unitRightIso`, `TensorObj.unitLeftIso`,
  `TensorObj.idIso`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open scoped Bicategory

noncomputable section

namespace CategoryTheory

/-- Isomorphic functors have isomorphic pairings. -/
def NatIso.prodPair {A B D : Type*} [Category A] [Category B] [Category D] {F G : A ⥤ B}
    {H K : A ⥤ D} (i : F ≅ G) (j : H ≅ K) : F.prod' H ≅ G.prod' K where
  hom := NatTrans.prod' i.hom j.hom
  inv := NatTrans.prod' i.inv j.inv

end CategoryTheory

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

/-- One label. -/
abbrev oneLabel : SegalGamma := (1 : ℕ)

/-- Two labels. -/
abbrev twoLabel : SegalGamma := (2 : ℕ)

/-- Three labels. -/
abbrev threeLabel : SegalGamma := (3 : ℕ)

/-- The first of two labels. -/
abbrev fstLabel : twoLabel ⟶ oneLabel := SegalGamma.segalMorphism 2 0

/-- The second of two labels. -/
abbrev sndLabel : twoLabel ⟶ oneLabel := SegalGamma.segalMorphism 2 1

/-- An object over two labels with given components and fold: a tensor product of objects. -/
structure TensorObj (a b c : LabelBicat hC oneLabel) where
  /-- The object over two labels. -/
  pair : LabelBicat hC twoLabel
  fst_eq : (labelMap hC fstLabel).obj pair = a
  snd_eq : (labelMap hC sndLabel).obj pair = b
  fold_eq : (labelMap hC gammaFold).obj pair = c

namespace TensorObj

variable {hC} {a b c a' b' c' a'' b'' c'' : LabelBicat hC oneLabel}
  (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c') (w'' : TensorObj hC a'' b'' c'')

/-- The two components of a 1-morphism over two labels. -/
def pairFun : (w.pair ⟶ w'.pair) ⥤ (a ⟶ a') × (b ⟶ b') :=
  (labelHom hC fstLabel w.fst_eq w'.fst_eq).prod' (labelHom hC sndLabel w.snd_eq w'.snd_eq)

instance isEquivalence_pairFun : (pairFun w w').IsEquivalence := by
  obtain ⟨p, rfl, rfl, rfl⟩ := w
  obtain ⟨p', rfl, rfl, rfl⟩ := w'
  exact isEquivalence_mapFunctor_pairing hC _ _ (isWeakEquivalence_lift_segalMorphism hC) p p'

/-- The tensor product of 1-morphisms and cells between two pairs. -/
def tensor : (a ⟶ a') × (b ⟶ b') ⥤ (c ⟶ c') :=
  (pairFun w w').inv ⋙ labelHom hC gammaFold w.fold_eq w'.fold_eq

/-- The tensor of the components is the fold. -/
def pairIso : pairFun w w' ⋙ tensor w w' ≅ labelHom hC gammaFold w.fold_eq w'.fold_eq :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pairFun w w').asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _

/-- A map of labels into two labels, read through the tensor. -/
def labelIso {k : SegalGamma} {g : k ⟶ twoLabel} {g₀ g₁ h : k ⟶ oneLabel}
    (e₀ : g ≫ fstLabel = g₀) (e₁ : g ≫ sndLabel = g₁) (e : g ≫ gammaFold = h)
    {x y : LabelBicat hC k} (hx : (labelMap hC g).obj x = w.pair)
    (hy : (labelMap hC g).obj y = w'.pair)
    (hx₀ : (labelMap hC g₀).obj x = a) (hy₀ : (labelMap hC g₀).obj y = a')
    (hx₁ : (labelMap hC g₁).obj x = b) (hy₁ : (labelMap hC g₁).obj y = b')
    (hxh : (labelMap hC h).obj x = c) (hyh : (labelMap hC h).obj y = c') :
    (labelHom hC g₀ hx₀ hy₀).prod' (labelHom hC g₁ hx₁ hy₁) ⋙ tensor w w' ≅
      labelHom hC h hxh hyh :=
  Functor.isoWhiskerRight
      (NatIso.ofComponents (F := (labelHom hC g₀ hx₀ hy₀).prod' (labelHom hC g₁ hx₁ hy₁))
        (G := labelHom hC g hx hy ⋙ pairFun w w')
        (fun f => Iso.prod
          ((labelHomComp hC e₀ hx hy w.fst_eq w'.fst_eq hx₀ hy₀).app f).symm
          ((labelHomComp hC e₁ hx hy w.snd_eq w'.snd_eq hx₁ hy₁).app f).symm)
        fun {_ _} φ => Prod.ext
          ((labelHomComp hC e₀ hx hy w.fst_eq w'.fst_eq hx₀ hy₀).inv.naturality φ)
          ((labelHomComp hC e₁ hx hy w.snd_eq w'.snd_eq hx₁ hy₁).inv.naturality φ))
      (tensor w w') ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (labelHom hC g hx hy) (pairIso w w') ≪≫
    labelHomComp hC e hx hy w.fold_eq w'.fold_eq hxh hyh

/-- The tensor of identities is the identity. -/
def idIso : (tensor w w).obj (𝟙 a, 𝟙 b) ≅ 𝟙 c :=
  (tensor w w).mapIso
      (Iso.prod (labelHomId hC fstLabel w.fst_eq).symm (labelHomId hC sndLabel w.snd_eq).symm) ≪≫
    (pairIso w w).app (𝟙 w.pair) ≪≫ labelHomId hC gammaFold w.fold_eq

/-- Composition of two pairs of composable 1-morphisms, in each factor. -/
def pairComp : ((a ⟶ a') × (b ⟶ b')) × ((a' ⟶ a'') × (b' ⟶ b'')) ⥤ (a ⟶ a'') × (b ⟶ b'') :=
  Functor.prod'
    ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙
      Bicategory.compFunctor a a' a'')
    ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙
      Bicategory.compFunctor b b' b'')

instance : ((pairFun w w').prod (pairFun w' w'')).IsEquivalence :=
  ((pairFun w w').asEquivalence.prod (pairFun w' w'').asEquivalence).isEquivalence_functor

/-- The tensor commutes with composition, naturally. -/
def interchange : (tensor w w').prod (tensor w' w'') ⋙ Bicategory.compFunctor c c' c'' ≅
    pairComp ⋙ tensor w w'' :=
  ((Functor.whiskeringLeft _ _ _).obj ((pairFun w w').prod (pairFun w' w''))).preimageIso <|
    Functor.isoWhiskerRight (NatIso.prod (pairIso w w') (pairIso w' w''))
        (Bicategory.compFunctor c c' c'') ≪≫
      (labelHomCompNat hC gammaFold w.fold_eq w'.fold_eq w''.fold_eq).symm ≪≫
      Functor.isoWhiskerLeft _ (pairIso w w'').symm ≪≫
      Functor.isoWhiskerRight
        (NatIso.ofComponents (F := Bicategory.compFunctor _ _ _ ⋙ pairFun w w'')
          (G := (pairFun w w').prod (pairFun w' w'') ⋙ pairComp)
          (fun p => Iso.prod ((labelHomCompNat hC fstLabel w.fst_eq w'.fst_eq w''.fst_eq).app p)
            ((labelHomCompNat hC sndLabel w.snd_eq w'.snd_eq w''.snd_eq).app p))
          fun {_ _} φ => Prod.ext
            ((labelHomCompNat hC fstLabel w.fst_eq w'.fst_eq w''.fst_eq).hom.naturality φ)
            ((labelHomCompNat hC sndLabel w.snd_eq w'.snd_eq w''.snd_eq).hom.naturality φ))
        (tensor w w'')

/-- The composite of two tensors is the tensor of the composites. -/
def interchangeApp (f : a ⟶ a') (g : b ⟶ b') (f' : a' ⟶ a'') (g' : b' ⟶ b'') :
    (tensor w w').obj (f, g) ≫ (tensor w' w'').obj (f', g') ≅
      (tensor w w'').obj (f ≫ f', g ≫ g') :=
  (interchange w w' w'').app ((f, g), (f', g'))

end TensorObj

section Unit

/-- One label put first of two. -/
abbrev inlLabel : oneLabel ⟶ twoLabel := SegalGamma.ofFun ![1]

/-- One label put second of two. -/
abbrev inrLabel : oneLabel ⟶ twoLabel := SegalGamma.ofFun ![2]

/-- One label sent to none and back. -/
abbrev unitLabel : oneLabel ⟶ oneLabel := gammaToZero 1 ≫ SegalGamma.unitHom (1 : ℕ)

variable {hC} {a a' u : LabelBicat hC oneLabel} {o : LabelBicat hC noLabel}
  (ha : (labelMap hC (gammaToZero 1)).obj a = o) (ha' : (labelMap hC (gammaToZero 1)).obj a' = o)
  (ho : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = u)

include ha ho in
/-- An object over a given one over no labels goes to its unit. -/
theorem obj_unitLabel : (labelMap hC unitLabel).obj a = u :=
  (labelMap_obj_comp hC (g := gammaToZero 1) (g' := SegalGamma.unitHom oneLabel) rfl a).trans
    ((congrArg (labelMap hC (SegalGamma.unitHom oneLabel)).obj ha).trans ho)

/-- Through no labels every 1-morphism goes to the identity. -/
def unitLabelIso : labelHom hC unitLabel (obj_unitLabel ha ho) (obj_unitLabel ha' ho) ≅
    (Functor.const (a ⟶ a')).obj (𝟙 u) :=
  (labelHomComp hC (g := gammaToZero 1) (g' := SegalGamma.unitHom oneLabel)
      rfl ha ha' ho ho _ _).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents (F := labelHom hC (gammaToZero 1) ha ha')
        (G := (Functor.const (a ⟶ a')).obj (𝟙 o))
        (fun _ => (unique_cell_gammaZero hC _ _).1.some)
        fun _ => (unique_cell_gammaZero hC _ _).2.elim _ _)
      (labelHom hC (SegalGamma.unitHom oneLabel) ho ho) ≪≫
    NatIso.ofComponents (fun _ => labelHomId hC (SegalGamma.unitHom oneLabel) ho)
      (fun _ => by simp)

/-- Identities of labels give identity functors. -/
def labelHomOfId {k : SegalGamma} (x y : LabelBicat hC k)
    (hx : (labelMap hC (𝟙 k)).obj x = x) (hy : (labelMap hC (𝟙 k)).obj y = y) :
    labelHom hC (𝟙 k) hx hy ≅ 𝟭 (x ⟶ y) :=
  eqToIso <| by
    have e : pinnedMap (cellsMap 1 (C.map (𝟙 k))) = 𝟙 _ := by
      rw [C.map_id]
      exact pinnedMap_id _
    have hobj : ∀ f : x ⟶ y, (labelHom hC (𝟙 k) hx hy).obj f = f := fun f =>
      MarkedArr.ext' <| by
        rw [edge_labelHom, e]
        rfl
    refine Functor.hext hobj fun f f' η => heq_of_cellArrowOf_eq hC _ _ (hobj f) (hobj f') ?_
    rw [cellArrowOf_labelHom, e]
    exact HoPoint.map_id_arrow_eq _

/-- The identity of labels fixes the objects. -/
theorem obj_idLabel {k : SegalGamma} (x : LabelBicat hC k) : (labelMap hC (𝟙 k)).obj x = x := by
  refine congrArg MarkedBicat.mk ?_
  show mapPoint (cellsMap 1 (C.map (𝟙 k))) x.mark = x.mark
  rw [C.map_id]
  rfl

/-- Tensoring with the unit on the right changes nothing. -/
def TensorObj.unitRightIso (w : TensorObj hC a u a) (w' : TensorObj hC a' u a')
    (hw : (labelMap hC inlLabel).obj a = w.pair) (hw' : (labelMap hC inlLabel).obj a' = w'.pair)
    (ha : (labelMap hC (gammaToZero 1)).obj a = o)
    (ha' : (labelMap hC (gammaToZero 1)).obj a' = o)
    (ho : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = u) :
    (𝟭 (a ⟶ a')).prod' ((Functor.const _).obj (𝟙 u)) ⋙ tensor w w' ≅ 𝟭 (a ⟶ a') :=
  Functor.isoWhiskerRight
      (NatIso.prodPair (labelHomOfId a a' (obj_idLabel a) (obj_idLabel a')).symm
        (unitLabelIso ha ha' ho).symm) (tensor w w') ≪≫
    TensorObj.labelIso w w' (g := inlLabel) (SegalGamma.hom_ext (by decide +revert))
      (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert)) hw hw'
      (obj_idLabel a) (obj_idLabel a') (obj_unitLabel ha ho) (obj_unitLabel ha' ho) (obj_idLabel a)
      (obj_idLabel a') ≪≫
    labelHomOfId a a' _ _

/-- Tensoring with the unit on the left changes nothing. -/
def TensorObj.unitLeftIso (w : TensorObj hC u a a) (w' : TensorObj hC u a' a')
    (hw : (labelMap hC inrLabel).obj a = w.pair) (hw' : (labelMap hC inrLabel).obj a' = w'.pair)
    (ha : (labelMap hC (gammaToZero 1)).obj a = o)
    (ha' : (labelMap hC (gammaToZero 1)).obj a' = o)
    (ho : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = u) :
    ((Functor.const _).obj (𝟙 u)).prod' (𝟭 (a ⟶ a')) ⋙ tensor w w' ≅ 𝟭 (a ⟶ a') :=
  Functor.isoWhiskerRight
      (NatIso.prodPair (unitLabelIso ha ha' ho).symm
        (labelHomOfId a a' (obj_idLabel a) (obj_idLabel a')).symm) (tensor w w') ≪≫
    TensorObj.labelIso w w' (g := inrLabel) (SegalGamma.hom_ext (by decide +revert))
      (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert)) hw hw'
      (obj_unitLabel ha ho) (obj_unitLabel ha' ho) (obj_idLabel a) (obj_idLabel a') (obj_idLabel a)
      (obj_idLabel a') ≪≫
    labelHomOfId a a' _ _

end Unit

end CobordismLow.DimensionTwo.DualPart
