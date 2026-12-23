/-
Products of tensor categories as pairs of labelled objects.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendTransport
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LabelReading
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PinsNaturality
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism

/-!
# Products of tensor categories as pairs of labelled objects

In the homotopy bicategories of a presentation every Deligne product of tensor categories has an
object over two labels, with invertible 1-morphisms from its components and its fold to the read
objects, and every external product of bimodule categories a 1-morphism between these objects
whose images are the read bimodule categories along them. A pair with named components that is
reached by an invertible 1-morphism over these then tensors the read bimodule categories to their
external product.

## Main definitions and results

* `FusionFieldTheory.Dualizable.exists_comp_arr_iso`,
  `FusionFieldTheory.Dualizable.isInvertible_arr`: classes of arrows as 1-morphisms.
* `FusionFieldTheory.Dualizable.levelMarkMap`: the cells of every level of the truncation.
* `FusionFieldTheory.Dualizable.exists_productPairs`: the objects of the products.
* `FusionFieldTheory.Dualizable.nonempty_tensor_iso_of_squares`: tensors of named pairs.
-/

universe u w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart TensorCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Dualizable

section Arrows

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y z : X.Obj}

/-- The 1-morphism of an arrow. -/
abbrev arr (a : (X.homSpace x y).Obj) : pt hX x ⟶ pt hX y :=
  (arrFunctor hX x y).obj (hoCat.mk a)

/-- Arrows with one class are isomorphic 1-morphisms. -/
theorem nonempty_arr_iso {a b : (X.homSpace x y).Obj}
    (h : hoCat.homMk a = hoCat.homMk b) : Nonempty (arr hX a ≅ arr hX b) :=
  (HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj ((homMk_eq_iff hX).1 h)).map
    (arrFunctor hX x y).mapIso

/-- The composite of two arrows is an arrow of the composite class. -/
theorem exists_comp_arr_iso (a : (X.homSpace x y).Obj) (b : (X.homSpace y z).Obj) :
    ∃ c : (X.homSpace x z).Obj, hoCat.homMk c = hoCat.homMk a ≫ hoCat.homMk b ∧
      Nonempty (arr hX a ≫ arr hX b ≅ arr hX c) := by
  obtain ⟨_, ⟨(t : (X.compSpace x y z).Obj), h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique
    (isCompleteSegalSpace_zeroSlice hX).1
    (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) (SSet.π₀.mk a) (SSet.π₀.mk b)
  have e₁ : hoCat.homMk (objMap (X.compFirst x y z) t) = hoCat.homMk a :=
    hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₁)
  have e₂ : hoCat.homMk (objMap (X.compSecond x y z) t) = hoCat.homMk b :=
    hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₂)
  obtain ⟨i⟩ := nonempty_arr_iso hX e₁
  obtain ⟨j⟩ := nonempty_arr_iso hX e₂
  refine ⟨objMap (X.compComposite x y z) t, ?_, ⟨?_⟩⟩
  · rw [← hoCat.homMk_comp, e₁, e₂]
  · exact Bicategory.whiskerRightIso i.symm _ ≪≫ Bicategory.whiskerLeftIso _ j.symm ≪≫
      compIso hX t

/-- Pairs of arrows with one composite class have isomorphic composites. -/
theorem nonempty_comp_arr_iso {y' : X.Obj} {a : (X.homSpace x y).Obj}
    {b : (X.homSpace y z).Obj} {a' : (X.homSpace x y').Obj} {b' : (X.homSpace y' z).Obj}
    (h : hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk a' ≫ hoCat.homMk b') :
    Nonempty (arr hX a ≫ arr hX b ≅ arr hX a' ≫ arr hX b') := by
  obtain ⟨c, hc, ⟨i⟩⟩ := exists_comp_arr_iso hX a b
  obtain ⟨c', hc', ⟨i'⟩⟩ := exists_comp_arr_iso hX a' b'
  obtain ⟨j⟩ := nonempty_arr_iso hX (hc.trans (h.trans hc'.symm))
  exact ⟨i ≪≫ j ≪≫ i'.symm⟩

/-- An arrow whose class is an isomorphism is an invertible 1-morphism. -/
theorem isInvertible_arr {a : (X.homSpace x y).Obj} (e : hoCat.mk x ≅ hoCat.mk y)
    (ha : hoCat.homMk a = e.hom) : IsInvertible (arr hX a) := by
  obtain ⟨b, hb⟩ := exists_homMk_eq hX e.inv
  have key : ∀ {p q : X.Obj} (f : (X.homSpace p q).Obj) (g : (X.homSpace q p).Obj),
      hoCat.homMk f ≫ hoCat.homMk g = 𝟙 _ → Nonempty (arr hX f ≫ arr hX g ≅ 𝟙 (pt hX p)) := by
    intro p q f g h
    obtain ⟨c, hc, ⟨i⟩⟩ := exists_comp_arr_iso hX f g
    obtain ⟨j⟩ := nonempty_arr_iso hX (hc.trans (h.trans (hoCat.homMk_idHom p).symm))
    exact ⟨i ≪≫ j ≪≫ arrIdIso hX p⟩
  obtain ⟨i⟩ := key a b (by rw [ha, hb, e.hom_inv_id])
  obtain ⟨j⟩ := key b a (by rw [ha, hb, e.inv_hom_id])
  exact ⟨arr hX b, ⟨i.symm⟩, ⟨j⟩⟩

end Arrows

/-- Images of invertible 1-morphisms are invertible. -/
theorem isInvertible_map {B B' : Type*} [Bicategory B] [Bicategory B'] (F : Pseudofunctor B B')
    {a b : B} {f : a ⟶ b} (h : IsInvertible f) : IsInvertible (F.map f) := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := h
  exact ⟨F.map g, ⟨(F.mapId a).symm ≪≫ (F.mapFunctor a a).mapIso i ≪≫ F.mapComp f g⟩,
    ⟨(F.mapComp g f).symm ≪≫ (F.mapFunctor b b).mapIso j ≪≫ F.mapId b⟩⟩

section Levels

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} (hA : IsSymmetricMonoidalComplete A)
  (hC : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))

/-- The map of marked spaces from the cells of a level to those of its truncation. -/
def levelMarkMap (m : SegalGamma) :
    MarkMap (isMarked_cells (hA.2 m)) (isMarked_label hC m) :=
  pinnedMarkMap (truncationCells (A.obj m)).hom
    (fun a => (hA.2 m).1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => (hA.2 m).1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (isSegalSpace_cells_row hC m) (isSegalSpace_cells_column hC m)

/-- An object of a level, as an object of the bicategory of its label. -/
abbrev levelPt (m : SegalGamma) (x : (A.obj m).Obj) : LabelBicat hC m :=
  (levelMarkMap hA hC m).pseudofunctor.obj (pt (hA.2 m) x)

/-- An arrow of a level, as a 1-morphism of the bicategory of its label. -/
abbrev levelArr {m : SegalGamma} {x y : (A.obj m).Obj} (a : ((A.obj m).homSpace x y).Obj) :
    levelPt hA hC m x ⟶ levelPt hA hC m y :=
  (levelMarkMap hA hC m).pseudofunctor.map (arr (hA.2 m) a)

variable {m l : SegalGamma} (g : m ⟶ l)

/-- The cells of the truncation are natural in the labels. -/
theorem cellsMap_comp_truncationCells :
    Bridge.cellsMap 1 (A.map g) ≫ (truncationCells (A.obj l)).hom =
      (truncationCells (A.obj m)).hom ≫ Bridge.cellsMap 1 ((A ⋙ truncation 2 1).map g) := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  exact ((A.map g).naturality _).symm

/-- A map of labels carries the object of an object to that of its image. -/
theorem labelMap_levelPt (x : (A.obj m).Obj) :
    (labelMap hC g).obj (levelPt hA hC m x) = levelPt hA hC l (objMap (A.map g) x) := by
  refine congrArg MarkedBicat.mk ?_
  change mapPoint (Bridge.cellsMap 1 ((A ⋙ truncation 2 1).map g))
      (mapPoint (truncationCells (A.obj m)).hom (objMark (A.obj m) x)) =
    mapPoint (truncationCells (A.obj l)).hom (objMark (A.obj l) (objMap (A.map g) x))
  rw [← mapPoint_objMark (n := 1) (A.map g) x]
  exact congrArg (fun φ => mapPoint φ (objMark (A.obj m) x))
    (cellsMap_comp_truncationCells g).symm

/-- A map of labels carries the 1-morphism of an arrow to that of its image. -/
theorem labelHom_levelArr {x y : (A.obj m).Obj} (a : ((A.obj m).homSpace x y).Obj) :
    (labelHom hC g (labelMap_levelPt hA hC g x) (labelMap_levelPt hA hC g y)).obj
        (levelArr hA hC a) = levelArr hA hC (objMap (homSpaceMap (A.map g) x y) a) := by
  refine MarkedArr.ext' ((edge_labelHom hC g _ _ _).trans ?_)
  change mapPoint (pinnedMap (Bridge.cellsMap 1 ((A ⋙ truncation 2 1).map g)))
      (mapPoint (pinnedMap (truncationCells (A.obj m)).hom) (arr (hA.2 m) a).edge) =
    mapPoint (pinnedMap (truncationCells (A.obj l)).hom)
      (arr (hA.2 l) (objMap (homSpaceMap (A.map g) x y) a)).edge
  have h := mapPoint_edge_arrFunctor (n := 1) (A.map g) (x' := objMap (A.map g) x)
    (y' := objMap (A.map g) y) rfl rfl (hA.2 m) (hA.2 l) a
  refine Eq.trans ?_ (congrArg (mapPoint (pinnedMap (truncationCells (A.obj l)).hom)) h)
  change mapPoint (pinnedMap (truncationCells (A.obj m)).hom ≫
      pinnedMap (Bridge.cellsMap 1 ((A ⋙ truncation 2 1).map g))) (arr (hA.2 m) a).edge =
    mapPoint (pinnedMap (Bridge.cellsMap 1 (A.map g)) ≫
      pinnedMap (truncationCells (A.obj l)).hom) (arr (hA.2 m) a).edge
  refine congrArg (fun φ => mapPoint φ (arr (hA.2 m) a).edge) ?_
  rw [Bridge.pinnedMap_comp, Bridge.pinnedMap_comp, cellsMap_comp_truncationCells g]

/-- A 1-morphism with its source carried along an equality of objects, kept as a definition so
that comparisons do not reduce the equality. -/
def castSource {B : Type*} [Bicategory B] {p q r : B} (e : p = q) (f : p ⟶ r) : q ⟶ r :=
  e ▸ f

/-- An isomorphism from an image of an object of a level, as a 1-morphism of the image of the
label. -/
def connArr {x : (A.obj m).Obj} {c : (A.obj l).Obj}
    (i : (hoCat.map (A.map g)).obj (hoCat.mk x) ≅ hoCat.mk c) :
    (labelMap hC g).obj (levelPt hA hC m x) ⟶ levelPt hA hC l c :=
  castSource (labelMap_levelPt hA hC g x).symm
    (levelArr hA hC (exists_homMk_eq (hA.2 l) i.hom).choose)

/-- It is invertible. -/
theorem isInvertible_connArr {x : (A.obj m).Obj} {c : (A.obj l).Obj}
    (i : (hoCat.map (A.map g)).obj (hoCat.mk x) ≅ hoCat.mk c) :
    IsInvertible (connArr hA hC g i) := by
  have key : ∀ {p q r : LabelBicat hC l} (e : p = q) (f : p ⟶ r),
      IsInvertible f → IsInvertible (castSource e f) := by
    intro p q r e f hf
    subst e
    exact hf
  exact key _ _ (isInvertible_map _ (isInvertible_arr (hA.2 l) i
    (exists_homMk_eq (hA.2 l) i.hom).choose_spec))

/-- **A square of classes over a map of labels** gives one of 1-morphisms. -/
theorem nonempty_square {x x' : (A.obj m).Obj} {c c' : (A.obj l).Obj}
    {i : (hoCat.map (A.map g)).obj (hoCat.mk x) ≅ hoCat.mk c}
    {i' : (hoCat.map (A.map g)).obj (hoCat.mk x') ≅ hoCat.mk c'}
    {a : ((A.obj m).homSpace x x').Obj} {f : ((A.obj l).homSpace c c').Obj}
    (h : (hoCat.map (A.map g)).map (hoCat.homMk a) ≫ i'.hom = i.hom ≫ hoCat.homMk f) :
    Nonempty ((labelHom hC g rfl rfl).obj (levelArr hA hC a) ≫ connArr hA hC g i' ≅
      connArr hA hC g i ≫ levelArr hA hC f) := by
  have key : ∀ {p p' : LabelBicat hC l} (e : (labelMap hC g).obj (levelPt hA hC m x) = p)
      (e' : (labelMap hC g).obj (levelPt hA hC m x') = p') (d : p ⟶ levelPt hA hC l c)
      (d' : p' ⟶ levelPt hA hC l c'),
      Nonempty ((labelHom hC g e e').obj (levelArr hA hC a) ≫ d' ≅ d ≫ levelArr hA hC f) →
        Nonempty ((labelHom hC g rfl rfl).obj (levelArr hA hC a) ≫ castSource e'.symm d' ≅
          castSource e.symm d ≫ levelArr hA hC f) := by
    intro p p' e e' d d' hd
    subst e e'
    exact hd
  refine key (labelMap_levelPt hA hC g x) (labelMap_levelPt hA hC g x') _ _ ?_
  rw [labelHom_levelArr hA hC g a]
  have h' : hoCat.homMk (objMap (homSpaceMap (A.map g) x x') a) ≫
        hoCat.homMk (exists_homMk_eq (hA.2 l) i'.hom).choose =
      hoCat.homMk (exists_homMk_eq (hA.2 l) i.hom).choose ≫ hoCat.homMk f := by
    refine (congrArg (_ ≫ ·) (exists_homMk_eq (hA.2 l) i'.hom).choose_spec).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (exists_homMk_eq (hA.2 l) i.hom).choose_spec).symm
    exact (congrArg (· ≫ i'.hom) (hoCat.map_map_homMk (A.map g) a)).symm.trans h
  let F := (levelMarkMap hA hC l).pseudofunctor
  exact (nonempty_comp_arr_iso (hA.2 l) h').map fun j =>
    (F.mapComp _ _).symm ≪≫ (F.mapFunctor _ _).mapIso j ≪≫ F.mapComp _ _

/-- A transported 1-morphism composes as the given one. -/
theorem nonempty_labelHom_subst_iso {k k' : SegalGamma} (g : k ⟶ k') {p q x : LabelBicat hC k}
    {a c : LabelBicat hC k'} (hq : p = q) (d : q ⟶ x) (hp : (labelMap hC g).obj p = a)
    (hgq : (labelMap hC g).obj q = a) (φ : (labelMap hC g).obj x ⟶ c) (ψ : a ⟶ c)
    (h : Nonempty ((labelHom hC g hgq rfl).obj d ≫ φ ≅ ψ)) :
    Nonempty ((labelHom hC g hp rfl).obj (castSource hq.symm d) ≫ φ ≅ ψ) := by
  subst hq
  exact h

/-- Comparisons of connections pass to transported connections. -/
theorem nonempty_labelHom_connection_iso {k k' : SegalGamma} (g : k ⟶ k')
    {p x : LabelBicat hC k} {q r r' c : LabelBicat hC k'} (er : q = r)
    (er' : (labelMap hC g).obj x = r') (f : p ⟶ x) (d : r ⟶ c) (d' : r' ⟶ c)
    (hq : (labelMap hC g).obj p = q)
    (h : Nonempty ((labelHom hC g (hq.trans er) er').obj f ≫ d' ≅ d)) :
    Nonempty ((labelHom hC g hq rfl).obj f ≫ castSource er'.symm d' ≅
      castSource er.symm d) := by
  subst er er'
  exact h

/-- A composite of classes gives one of the images of their 1-morphisms. -/
theorem nonempty_levelArr_comp_iso {z w : (A.obj m).Obj} {c y : (A.obj l).Obj}
    (a : ((A.obj m).homSpace z w).Obj) (hy : objMap (A.map g) z = y)
    (b : ((A.obj l).homSpace (objMap (A.map g) w : (A.obj l).Obj) c).Obj)
    (d : ((A.obj l).homSpace y c).Obj)
    (hq : (labelMap hC g).obj (levelPt hA hC m z) = levelPt hA hC l y)
    (hb : (hoCat.map (A.map g)).map (hoCat.homMk a) ≫ hoCat.homMk b =
      eqToHom (congrArg hoCat.mk hy) ≫ hoCat.homMk d) :
    Nonempty ((labelHom hC g hq (labelMap_levelPt hA hC g w)).obj (levelArr hA hC a) ≫
      levelArr hA hC b ≅ levelArr hA hC d) := by
  subst hy
  have key : ∀ {p x : LabelBicat hC m} {q r s : LabelBicat hC l} {e e' : (labelMap hC g).obj p = q}
      {ex : (labelMap hC g).obj x = r} (f : p ⟶ x) (φ : r ⟶ s) (ψ : q ⟶ s),
      Nonempty ((labelHom hC g e ex).obj f ≫ φ ≅ ψ) →
        Nonempty ((labelHom hC g e' ex).obj f ≫ φ ≅ ψ) := fun _ _ _ h => h
  refine key (e := labelMap_levelPt hA hC g z) _ _ _ ?_
  rw [labelHom_levelArr hA hC g a]
  obtain ⟨e, he, ⟨k⟩⟩ := exists_comp_arr_iso (hA.2 l) (objMap (homSpaceMap (A.map g) z w) a) b
  have hed : hoCat.homMk e = hoCat.homMk d := by
    refine he.trans ((congrArg (· ≫ _) (hoCat.map_map_homMk (A.map g) a).symm).trans ?_)
    exact hb.trans (Category.id_comp _)
  obtain ⟨k'⟩ := nonempty_arr_iso (hA.2 l) hed
  let F := (levelMarkMap hA hC l).pseudofunctor
  exact ⟨(F.mapComp _ _).symm ≪≫ (F.mapFunctor _ _).mapIso (k ≪≫ k')⟩

/-- **A square of classes over an exchange of labels.** An arrow out of an exchanged object gives
a 1-morphism out of the exchanged label, which compares the connections as the classes do. -/
theorem exists_exchange {m' : SegalGamma} (s : m' ⟶ m) {x : (A.obj m').Obj} {x' : (A.obj m).Obj}
    (a : ((A.obj m).homSpace (objMap (A.map s) x : (A.obj m).Obj) x').Obj) {q : LabelBicat hC m'}
    {q' : LabelBicat hC m} (hq : q = levelPt hA hC m' x) (hq' : q' = levelPt hA hC m x') :
    ∃ e : (labelMap hC s).obj q ⟶ q',
      ∀ {l : SegalGamma} (g : m ⟶ l) (g' : m' ⟶ l) (hg : s ≫ g = g') {c : (A.obj l).Obj}
        (i : (hoCat.map (A.map g)).obj (hoCat.mk x') ≅ hoCat.mk c)
        (j : (hoCat.map (A.map g')).obj (hoCat.mk x) ≅ hoCat.mk c)
        (h₀ : (hoCat.map (A.map g)).obj (hoCat.mk (objMap (A.map s) x)) =
          (hoCat.map (A.map g')).obj (hoCat.mk x)) {z : LabelBicat hC l}
        (α : (labelMap hC g).obj q' ⟶ z) (β : (labelMap hC g').obj q ⟶ z),
        z = levelPt hA hC l c → HEq α (connArr hA hC g i) → HEq β (connArr hA hC g' j) →
        (hoCat.map (A.map g)).map (hoCat.homMk a) ≫ i.hom = eqToHom h₀ ≫ j.hom →
        Nonempty ((labelHom hC g (labelMap_obj_comp hC hg _).symm rfl).obj e ≫ α ≅ β) := by
  subst hq hq'
  refine ⟨castSource (labelMap_levelPt hA hC s x).symm (levelArr hA hC a),
    fun {l} g g' hg {c} i j h₀ {z} α β hz hα hβ h => ?_⟩
  subst hz hα hβ
  refine nonempty_labelHom_subst_iso hC g (labelMap_levelPt hA hC s x) _
    (labelMap_obj_comp hC hg _).symm
    (((congrArg (labelMap hC g).obj (labelMap_levelPt hA hC s x)).symm).trans
      (labelMap_obj_comp hC hg _).symm) _ _ ?_
  refine nonempty_labelHom_connection_iso hC g (labelMap_levelPt hA hC g' x)
    (labelMap_levelPt hA hC g x') _ _ _ _ ?_
  have hy : objMap (A.map g) (objMap (A.map s) x) = objMap (A.map g') x :=
    congrArg (fun q : hoCat (A.obj l) => q.as) h₀
  refine nonempty_levelArr_comp_iso hA hC g a (y := objMap (A.map g') x) hy _ _ _ ?_
  refine (congrArg (_ ≫ ·) (exists_homMk_eq (hA.2 l) i.hom).choose_spec).trans (h.trans ?_)
  exact congrArg (_ ≫ ·) (exists_homMk_eq (hA.2 l) j.hom).choose_spec.symm

end Levels

section Pairs

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) (hC : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))

/-- **The objects over two labels of the Deligne products**, with the 1-morphisms of external
products and of exchanges of factors. -/
theorem exists_productPairs :
    ∃ (p : ∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
        LabelBicat hC twoLabel)
      (a : ∀ {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E),
        (labelMap hC fstLabel).obj (p T) ⟶ (labelReading P hC).pt C)
      (b : ∀ {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E),
        (labelMap hC sndLabel).obj (p T) ⟶ (labelReading P hC).pt D)
      (c : ∀ {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E),
        (labelMap hC gammaFold).obj (p T) ⟶ (labelReading P hC).pt E),
      (∀ {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E),
        IsInvertible (a T) ∧ IsInvertible (b T) ∧ IsInvertible (c T)) ∧
      (∀ {C C' D D' E E' : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C C'}
        {N : FinBimodCat k D D'} {T : FinTensorCat.Product C D E}
        {T' : FinTensorCat.Product C' D' E'} {Q : FinBimodCat k E E'},
        FinBimodCat.ExternalProduct M N T T' Q → ∃ u : p T ⟶ p T',
          Nonempty ((labelHom hC fstLabel rfl rfl).obj u ≫ a T' ≅
            a T ≫ (labelReading P hC).one M) ∧
          Nonempty ((labelHom hC sndLabel rfl rfl).obj u ≫ b T' ≅
            b T ≫ (labelReading P hC).one N) ∧
          Nonempty ((labelHom hC gammaFold rfl rfl).obj u ≫ c T' ≅
            c T ≫ (labelReading P hC).one Q)) ∧
      ∀ {C D E : FinTensorCat.{w, w, w + 1} k} {T : FinTensorCat.Product C D E}
        {T' : FinTensorCat.Product D C E}, T.IsFlip T' →
        ∃ e : (labelMap hC TensorObj.swapLabel).obj (p T) ⟶ p T',
          Nonempty ((labelHom hC fstLabel (labelMap_obj_comp hC (h := sndLabel)
            (SegalGamma.hom_ext (by decide +revert)) (p T)).symm rfl).obj e ≫ a T' ≅ b T) ∧
          Nonempty ((labelHom hC sndLabel (labelMap_obj_comp hC (h := fstLabel)
            (SegalGamma.hom_ext (by decide +revert)) (p T)).symm rfl).obj e ≫ b T' ≅ a T) ∧
          Nonempty ((labelHom hC (k := twoLabel) gammaFold (labelMap_obj_comp hC (k' := twoLabel)
            (k := twoLabel) (h := gammaFold) (SegalGamma.hom_ext (by decide +revert)) (p T)).symm
            rfl).obj e ≫ c T' ≅ c T) := by
  obtain ⟨t, a, b, c, hS, hB⟩ := P.symmetry.2
  have hg : (foldMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) = gammaFold :=
    SegalGamma.hom_ext (by decide)
  have hs : (swapMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ)) = TensorObj.swapLabel :=
    SegalGamma.hom_ext (by decide)
  refine ⟨fun {C D E} T => levelPt P.monoidal hC twoLabel (t ⟨C, D, E, T⟩).as,
    fun {C D E} T => connArr P.monoidal hC fstLabel (a ⟨C, D, E, T⟩),
    fun {C D E} T => connArr P.monoidal hC sndLabel (b ⟨C, D, E, T⟩),
    fun {C D E} T => connArr P.monoidal hC gammaFold
      (eqToIso (congrArg (fun g => (hoCat.map (A.map g)).obj (hoCat.mk (t ⟨C, D, E, T⟩).as))
        hg.symm) ≪≫ c ⟨C, D, E, T⟩),
    fun T => ⟨isInvertible_connArr _ _ _ _, isInvertible_connArr _ _ _ _,
      isInvertible_connArr _ _ _ _⟩, ?_, ?_⟩
  · intro C C' D D' E E' M N T T' Q e
    obtain ⟨u, h₀, h₁, h₂⟩ := @hS ⟨C, D, E, T⟩ ⟨C', D', E', T'⟩ ⟨M, N, Q, e⟩
    obtain ⟨u', rfl⟩ := exists_homMk_eq (P.monoidal.2 (2 : ℕ)) u
    refine ⟨levelArr P.monoidal hC u', nonempty_square P.monoidal hC fstLabel h₀,
      nonempty_square P.monoidal hC sndLabel h₁, nonempty_square P.monoidal hC gammaFold ?_⟩
    generalize gammaFold = g at hg ⊢
    subst hg
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (h₂.trans (congrArg (· ≫ _) (Category.id_comp _).symm))
  · intro C D E T T' hT
    obtain ⟨e, h₀, h₁, h₂⟩ := hB ⟨C, D, E, T, T', ⟨hT⟩⟩
    dsimp only at e h₀ h₁ h₂
    rw [hoCat.homMk_idHom, Category.comp_id] at h₀ h₁ h₂
    have hx : (hoCat.mk (objMap (A.map TensorObj.swapLabel) (t ⟨C, D, E, T⟩).as) :
          hoCat (A.obj (2 : ℕ))) =
        (hoCat.map (A.map swapMorphism)).obj (t ⟨C, D, E, T⟩) :=
      congrArg (fun s => (hoCat.map (A.map s)).obj (t ⟨C, D, E, T⟩)) hs.symm
    obtain ⟨a', ha⟩ := exists_homMk_eq (P.monoidal.2 (2 : ℕ))
      (x := objMap (A.map TensorObj.swapLabel) (t ⟨C, D, E, T⟩).as)
      (y := (t ⟨D, C, E, T'⟩).as) (eqToHom hx ≫ e)
    have key : ∀ (g g' : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)),
        TensorObj.swapLabel ≫ g = g' →
        (hoCat.map (A.map g)).obj (hoCat.mk (objMap (A.map TensorObj.swapLabel)
          (t ⟨C, D, E, T⟩).as)) = (hoCat.map (A.map g')).obj (t ⟨C, D, E, T⟩) := fun g g' h => by
      subst h
      exact congrArg hoCat.mk (by rw [A.map_comp]; rfl)
    have conv : ∀ (g g' : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
        (h : TensorObj.swapLabel ≫ g = g')
        {w : FinTensorCat.{w, w, w + 1} k}
        {h' : (hoCat.map (A.map g)).obj ((hoCat.map (A.map swapMorphism)).obj (t ⟨C, D, E, T⟩)) =
          (hoCat.map (A.map g')).obj (t ⟨C, D, E, T⟩)}
        {i : (hoCat.map (A.map g)).obj (t ⟨D, C, E, T'⟩) ≅ hoCat.mk (P.obj w)}
        {j : (hoCat.map (A.map g')).obj (t ⟨C, D, E, T⟩) ≅ hoCat.mk (P.obj w)},
        (hoCat.map (A.map g)).map e ≫ i.hom = eqToHom h' ≫ j.hom →
          (hoCat.map (A.map g)).map (hoCat.homMk a') ≫ i.hom = eqToHom (key g g' h) ≫ j.hom := by
      intro g g' h w h' i j hij
      refine (congrArg (fun f => (hoCat.map (A.map g)).map f ≫ i.hom) ha).trans ?_
      refine (congrArg (· ≫ i.hom) (((hoCat.map (A.map g)).map_comp _ _).trans
        (congrArg (· ≫ _) (eqToHom_map (hoCat.map (A.map g)) hx)))).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hij).trans ?_))
      exact eqToHom_trans_assoc _ _ _
    have e₀ : TensorObj.swapLabel ≫ fstLabel = sndLabel := SegalGamma.hom_ext (by decide +revert)
    have e₁ : TensorObj.swapLabel ≫ sndLabel = fstLabel := SegalGamma.hom_ext (by decide +revert)
    have e₂ : TensorObj.swapLabel ≫ gammaFold = gammaFold := SegalGamma.hom_ext (by decide +revert)
    refine (exists_exchange P.monoidal hC TensorObj.swapLabel a' ?hq ?hq').imp fun d hd =>
      ⟨hd fstLabel sndLabel (SegalGamma.hom_ext (by decide +revert)) _ _ (key _ _ e₀) _ _ rfl
          HEq.rfl HEq.rfl (conv _ _ e₀ h₀),
        hd sndLabel fstLabel (SegalGamma.hom_ext (by decide +revert)) _ _ (key _ _ e₁) _ _ rfl
          HEq.rfl HEq.rfl (conv _ _ e₁ h₁),
        hd gammaFold gammaFold (SegalGamma.hom_ext (by decide +revert)) _ _ (key _ _ e₂) _ _ rfl
          HEq.rfl HEq.rfl ?_⟩
    case hq => rfl
    case hq' => rfl
    generalize gammaFold = g at hg e₂ ⊢
    subst hg
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((conv _ _ e₂ h₂).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))

end Pairs

section Transfer

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- A square over an invertible 1-morphism, read on its conjugate. -/
theorem nonempty_labelHom_conj_iso {k k' : SegalGamma} (g : k ⟶ k') {p p' q q' : LabelBicat hC k}
    {a a' : LabelBicat hC k'} (hq : (labelMap hC g).obj q = a)
    (hq' : (labelMap hC g).obj q' = a') {Θ : p ⟶ q} {Ψ : q ⟶ p} (j : Ψ ≫ Θ ≅ 𝟙 q) (u : p ⟶ p')
    (Θ' : p' ⟶ q') (f : a ⟶ a')
    (h : Nonempty ((labelHom hC g rfl rfl).obj u ≫ (labelHom hC g rfl hq').obj Θ' ≅
      (labelHom hC g rfl hq).obj Θ ≫ f)) :
    Nonempty ((labelHom hC g hq hq').obj (Ψ ≫ u ≫ Θ') ≅ f) := by
  subst hq hq'
  obtain ⟨h⟩ := h
  exact ⟨((labelMap hC g).mapComp _ _) ≪≫
    Bicategory.whiskerLeftIso _ ((labelMap hC g).mapComp _ _ ≪≫ h) ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (((labelMap hC g).mapComp _ _).symm ≪≫
      ((labelMap hC g).mapFunctor _ _).mapIso j ≪≫ (labelMap hC g).mapId _) f ≪≫
    Bicategory.leftUnitor f⟩

/-- **Tensors of named pairs.** A 1-morphism of pairs over invertible 1-morphisms to named pairs,
with given components and fold along them, makes the fold the tensor product of the components. -/
theorem nonempty_tensor_iso_of_squares {a b c a' b' c' : LabelBicat hC oneLabel}
    (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c') {p p' : LabelBicat hC twoLabel}
    {Θ : p ⟶ w.pair} (hΘ : IsInvertible Θ) (Θ' : p' ⟶ w'.pair) (u : p ⟶ p')
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (h₀ : Nonempty ((labelHom hC fstLabel rfl rfl).obj u ≫
        (labelHom hC fstLabel rfl w'.fst_eq).obj Θ' ≅
      (labelHom hC fstLabel rfl w.fst_eq).obj Θ ≫ f))
    (h₁ : Nonempty ((labelHom hC sndLabel rfl rfl).obj u ≫
        (labelHom hC sndLabel rfl w'.snd_eq).obj Θ' ≅
      (labelHom hC sndLabel rfl w.snd_eq).obj Θ ≫ g))
    (h₂ : Nonempty ((labelHom hC gammaFold rfl rfl).obj u ≫
        (labelHom hC gammaFold rfl w'.fold_eq).obj Θ' ≅
      (labelHom hC gammaFold rfl w.fold_eq).obj Θ ≫ h)) :
    Nonempty ((TensorObj.tensor w w').obj (f, g) ≅ h) := by
  obtain ⟨Ψ, -, ⟨j⟩⟩ := hΘ
  obtain ⟨i₀⟩ := nonempty_labelHom_conj_iso fstLabel w.fst_eq w'.fst_eq j u Θ' f h₀
  obtain ⟨i₁⟩ := nonempty_labelHom_conj_iso sndLabel w.snd_eq w'.snd_eq j u Θ' g h₁
  obtain ⟨i₂⟩ := nonempty_labelHom_conj_iso gammaFold w.fold_eq w'.fold_eq j u Θ' h h₂
  exact ⟨(TensorObj.tensor w w').mapIso (Iso.prod i₀.symm i₁.symm) ≪≫
    (TensorObj.pairIso w w').app (Ψ ≫ u ≫ Θ') ≪≫ i₂⟩

end Transfer

end FusionFieldTheory.Dualizable
