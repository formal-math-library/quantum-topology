import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorAssociator
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.CobordismLow.DimensionTwo.Compose
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism

/-!
# Bending along a pair of dual objects is an equivalence

Let an object over six labels be given, with components `a`, `b`, `x`, `y`, `x'`, `y'`, a
coevaluation into each of the two tensor products `x ⊗ y` and `x' ⊗ y'` and an evaluation out of
`y ⊗ x'`.  When the two zigzags are invertible, tensoring with `y` after the coevaluation is an
equivalence from the 1-morphisms `a ⊗ x ⟶ b` to those `a ⟶ b ⊗ y`, and tensoring with `x'`
before the evaluation is one back to those `a ⊗ x' ⟶ b`: composed in either order they are
composition with a zigzag, naturally.  The labels of `a` and `b` may be empty, so this contains
the bendings of endomorphisms by a coevaluation and by an evaluation.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.img`, `pairAt`, `tripleAt`: the objects, pairs and triples
  which are images of one point.
* `CobordismLow.DimensionTwo.DualPart.BendData`: the coevaluations, the evaluation, the zigzags.
* `CobordismLow.DimensionTwo.DualPart.BendData.isEquivalence_bendPair`, `isEquivalence_bendBack`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

namespace TensorObj

variable {a b c a' b' c' a'' b'' c'' : LabelBicat hC oneLabel} {M : Type*} [Category M]

/-- The tensor product of two families of 1-morphisms. -/
def tensorAt (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c') (F : M ⥤ (a ⟶ a'))
    (G : M ⥤ (b ⟶ b')) : M ⥤ (c ⟶ c') :=
  F.prod' G ⋙ tensor w w'

variable {w : TensorObj hC a b c} {w' : TensorObj hC a' b' c'} {w'' : TensorObj hC a'' b'' c''}

/-- Isomorphic families have isomorphic tensor products. -/
def tensorCongr {F F' : M ⥤ (a ⟶ a')} {G G' : M ⥤ (b ⟶ b')} (i : F ≅ F') (j : G ≅ G') :
    tensorAt w w' F G ≅ tensorAt w w' F' G' :=
  Functor.isoWhiskerRight (NatIso.prodPair i j) _

/-- The composite of tensor products of families is the tensor product of the composites. -/
def tensorCompose (F : M ⥤ (a ⟶ a')) (G : M ⥤ (b ⟶ b')) (F' : M ⥤ (a' ⟶ a''))
    (G' : M ⥤ (b' ⟶ b'')) :
    Bicategory.compose (tensorAt w w' F G) (tensorAt w' w'' F' G') ≅
      tensorAt w w'' (Bicategory.compose F F') (Bicategory.compose G G') :=
  NatIso.ofComponents (fun m => interchangeApp w w' w'' _ _ _ _) fun {m m'} η => by
    have h := (interchange w w' w'').hom.naturality
      (X := ((F.obj m, G.obj m), (F'.obj m, G'.obj m)))
      (Y := ((F.obj m', G.obj m'), (F'.obj m', G'.obj m')))
      ((F.map η, G.map η), (F'.map η, G'.map η))
    simp only [tensorAt, Functor.comp_map, pairComp, Bicategory.compFunctor, interchangeApp,
      Bicategory.compose, Functor.prod_map, Functor.prod'_map, CategoryTheory.Prod.fst_map,
      CategoryTheory.Prod.snd_map, Functor.comp_obj, Functor.prod_obj, Functor.prod'_obj,
      CategoryTheory.Prod.fst_obj, CategoryTheory.Prod.snd_obj] at h ⊢
    exact h

/-- The tensor product of constant families is constant. -/
def tensorConst (f : a ⟶ a') (g : b ⟶ b') :
    tensorAt w w' ((Functor.const M).obj f) ((Functor.const M).obj g) ≅
      (Functor.const M).obj ((tensor w w').obj (f, g)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun η => by
    simp only [tensorAt, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact (tensor w w').map_id _

section Assoc

variable {d d' e e' t t' : LabelBicat hC oneLabel} {z : TripleObj hC a b c}
  {z' : TripleObj hC a' b' c'} {l : TensorObj hC a b d} {ol : TensorObj hC d c t}
  {r : TensorObj hC b c e} {or' : TensorObj hC a e t} {l' : TensorObj hC a' b' d'}
  {ol' : TensorObj hC d' c' t'} {r' : TensorObj hC b' c' e'} {or'' : TensorObj hC a' e' t'}

/-- The tensor product of families is associative. -/
def tensorAssoc (hz : TripleObj.Bracketing z l ol r or')
    (hz' : TripleObj.Bracketing z' l' ol' r' or'') (F : M ⥤ (a ⟶ a')) (G : M ⥤ (b ⟶ b'))
    (H : M ⥤ (c ⟶ c')) :
    tensorAt ol ol' (tensorAt l l' F G) H ≅ tensorAt or' or'' F (tensorAt r r' G H) :=
  NatIso.ofComponents (fun m => (TripleObj.assocIso hz hz').app (F.obj m, (G.obj m, H.obj m)))
    fun {m m'} η => (TripleObj.assocIso hz hz').hom.naturality
      (X := (F.obj m, (G.obj m, H.obj m))) (Y := (F.obj m', (G.obj m', H.obj m')))
      (F.map η, (G.map η, H.map η))

end Assoc

/-- The tensor product of invertible 1-morphisms is invertible. -/
theorem isInvertible_tensor {f : a ⟶ a'} {g : b ⟶ b'} (hf : IsInvertible f)
    (hg : IsInvertible g) : IsInvertible ((tensor w w').obj (f, g)) := by
  obtain ⟨f', ⟨i⟩, ⟨j⟩⟩ := hf
  obtain ⟨g', ⟨k⟩, ⟨l⟩⟩ := hg
  exact ⟨(tensor w' w).obj (f', g'),
    ⟨(idIso w).symm ≪≫ (tensor w w).mapIso (Iso.prod i k) ≪≫
      (interchangeApp w w' w _ _ _ _).symm⟩,
    ⟨interchangeApp w' w w' _ _ _ _ ≪≫ (tensor w' w').mapIso (Iso.prod j l) ≪≫ idIso w'⟩⟩

/-- Isomorphic 1-morphisms have isomorphic tensor products. -/
def tensorConstCongr {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} (i : f ≅ f₁) (j : g ≅ g₁) :
    (tensor w w').obj (f, g) ≅ (tensor w w').obj (f₁, g₁) :=
  (tensor w w').mapIso (Iso.prod i j)

end TensorObj

/-- Six labels. -/
abbrev sixLabel : SegalGamma := (6 : ℕ)

/-- The images of a point over six labels: objects. -/
def img (W : LabelBicat hC sixLabel) (v : Fin 6 → Fin 2) : LabelBicat hC oneLabel :=
  (labelMap hC (SegalGamma.ofFun v)).obj W

/-- The images of a point over six labels: pairs. -/
def pairAt (W : LabelBicat hC sixLabel) (v : Fin 6 → Fin 3) {a b c : Fin 6 → Fin 2}
    (ea : SegalGamma.ofFun v ≫ fstLabel = SegalGamma.ofFun a := by
      exact SegalGamma.hom_ext (by decide +revert))
    (eb : SegalGamma.ofFun v ≫ sndLabel = SegalGamma.ofFun b := by
      exact SegalGamma.hom_ext (by decide +revert))
    (ec : SegalGamma.ofFun v ≫ gammaFold = SegalGamma.ofFun c := by
      exact SegalGamma.hom_ext (by decide +revert)) :
    TensorObj hC (img W a) (img W b) (img W c) where
  pair := (labelMap hC (SegalGamma.ofFun v)).obj W
  fst_eq := (labelMap_obj_comp hC ea W).symm
  snd_eq := (labelMap_obj_comp hC eb W).symm
  fold_eq := (labelMap_obj_comp hC ec W).symm

/-- The images of a point over six labels: triples. -/
def tripleAt (W : LabelBicat hC sixLabel) (v : Fin 6 → Fin 4) {a b c : Fin 6 → Fin 2}
    (ea : SegalGamma.ofFun v ≫ headLabel = SegalGamma.ofFun a := by
      exact SegalGamma.hom_ext (by decide +revert))
    (eb : SegalGamma.ofFun v ≫ midLabel = SegalGamma.ofFun b := by
      exact SegalGamma.hom_ext (by decide +revert))
    (ec : SegalGamma.ofFun v ≫ lastLabel = SegalGamma.ofFun c := by
      exact SegalGamma.hom_ext (by decide +revert)) :
    TripleObj hC (img W a) (img W b) (img W c) where
  triple := (labelMap hC (SegalGamma.ofFun v)).obj W
  head_eq := (labelMap_obj_comp hC ea W).symm
  mid_eq := (labelMap_obj_comp hC eb W).symm
  last_eq := (labelMap_obj_comp hC ec W).symm

variable (W : LabelBicat hC sixLabel)

/-- An image of an image of a point is the image along the composite map of labels. -/
theorem img_comp {k l : SegalGamma} {f : sixLabel ⟶ k} {g : k ⟶ l} {h : sixLabel ⟶ l}
    (e : f ≫ g = h := by exact SegalGamma.hom_ext (by decide +revert)) :
    (labelMap hC g).obj ((labelMap hC f).obj W) = (labelMap hC h).obj W :=
  (labelMap_obj_comp hC e W).symm

/-- The unit. -/
abbrev imgU : LabelBicat hC oneLabel := img W ![0, 0, 0, 0, 0, 0]

/-- The first component. -/
abbrev imgA : LabelBicat hC oneLabel := img W ![1, 0, 0, 0, 0, 0]

/-- The second component. -/
abbrev imgB : LabelBicat hC oneLabel := img W ![0, 1, 0, 0, 0, 0]

/-- The third component. -/
abbrev imgX : LabelBicat hC oneLabel := img W ![0, 0, 1, 0, 0, 0]

/-- The fourth component. -/
abbrev imgY : LabelBicat hC oneLabel := img W ![0, 0, 0, 1, 0, 0]

/-- The fifth component. -/
abbrev imgX' : LabelBicat hC oneLabel := img W ![0, 0, 0, 0, 1, 0]

/-- The sixth component. -/
abbrev imgY' : LabelBicat hC oneLabel := img W ![0, 0, 0, 0, 0, 1]

/-- The first and third component. -/
abbrev imgAX : LabelBicat hC oneLabel := img W ![1, 0, 1, 0, 0, 0]

/-- The first and fifth component. -/
abbrev imgAX' : LabelBicat hC oneLabel := img W ![1, 0, 0, 0, 1, 0]

/-- The second and fourth component. -/
abbrev imgBY : LabelBicat hC oneLabel := img W ![0, 1, 0, 1, 0, 0]

/-- The second and sixth component. -/
abbrev imgBY' : LabelBicat hC oneLabel := img W ![0, 1, 0, 0, 0, 1]

/-- The first component beside the unit. -/
abbrev pairAU : TensorObj hC (imgA W) (imgU W) (imgA W) :=
  pairAt W ![1, 0, 0, 0, 0, 0]

/-- The first component beside the third and the fourth. -/
abbrev pairAWithXY : TensorObj hC (imgA W) (img W ![0, 0, 1, 1, 0, 0])
    (img W ![1, 0, 1, 1, 0, 0]) :=
  pairAt W ![1, 0, 2, 2, 0, 0]

/-- The first component beside the third. -/
abbrev pairAX : TensorObj hC (imgA W) (imgX W) (imgAX W) :=
  pairAt W ![1, 0, 2, 0, 0, 0]

/-- The first component beside the fifth. -/
abbrev pairAX' : TensorObj hC (imgA W) (imgX' W) (imgAX' W) :=
  pairAt W ![1, 0, 0, 0, 2, 0]

/-- The first and the third component beside the fourth. -/
abbrev pairAXWithY : TensorObj hC (imgAX W) (imgY W) (img W ![1, 0, 1, 1, 0, 0]) :=
  pairAt W ![1, 0, 1, 2, 0, 0]

/-- The first and the fifth component beside the sixth. -/
abbrev pairAX'WithY' : TensorObj hC (imgAX' W) (imgY' W) (img W ![1, 0, 0, 0, 1, 1]) :=
  pairAt W ![1, 0, 0, 0, 1, 2]

/-- The first component beside the last two. -/
abbrev pairAWithX'Y' : TensorObj hC (imgA W) (img W ![0, 0, 0, 0, 1, 1])
    (img W ![1, 0, 0, 0, 1, 1]) :=
  pairAt W ![1, 0, 0, 0, 2, 2]

/-- The first component beside the third, fourth and fifth. -/
abbrev pairAWithXYX' : TensorObj hC (imgA W) (img W ![0, 0, 1, 1, 1, 0])
    (img W ![1, 0, 1, 1, 1, 0]) :=
  pairAt W ![1, 0, 2, 2, 2, 0]

/-- The first, third and fourth component beside the fifth. -/
abbrev pairAXYWithX' : TensorObj hC (img W ![1, 0, 1, 1, 0, 0]) (imgX' W)
    (img W ![1, 0, 1, 1, 1, 0]) :=
  pairAt W ![1, 0, 1, 1, 2, 0]

/-- The first and third component beside the fourth and fifth. -/
abbrev pairAXWithYX' : TensorObj hC (imgAX W) (img W ![0, 0, 0, 1, 1, 0])
    (img W ![1, 0, 1, 1, 1, 0]) :=
  pairAt W ![1, 0, 1, 2, 2, 0]

/-- The first and third component beside the unit. -/
abbrev pairAXU : TensorObj hC (imgAX W) (imgU W) (imgAX W) :=
  pairAt W ![1, 0, 1, 0, 0, 0]

/-- The second component beside the fourth. -/
abbrev pairBY : TensorObj hC (imgB W) (imgY W) (imgBY W) :=
  pairAt W ![0, 1, 0, 2, 0, 0]

/-- The second component beside the sixth. -/
abbrev pairBY' : TensorObj hC (imgB W) (imgY' W) (imgBY' W) :=
  pairAt W ![0, 1, 0, 0, 0, 2]

/-- The second component beside the unit. -/
abbrev pairBU : TensorObj hC (imgB W) (imgU W) (imgB W) :=
  pairAt W ![0, 1, 0, 0, 0, 0]

/-- The second and fourth component beside the unit. -/
abbrev pairBYWithU : TensorObj hC (imgBY W) (imgU W) (imgBY W) :=
  pairAt W ![0, 1, 0, 1, 0, 0]

/-- The second and fourth component beside the fifth. -/
abbrev pairBYWithX' : TensorObj hC (imgBY W) (imgX' W) (img W ![0, 1, 0, 1, 1, 0]) :=
  pairAt W ![0, 1, 0, 1, 2, 0]

/-- The second and fourth component beside the last two. -/
abbrev pairBYWithX'Y' : TensorObj hC (imgBY W) (img W ![0, 0, 0, 0, 1, 1])
    (img W ![0, 1, 0, 1, 1, 1]) :=
  pairAt W ![0, 1, 0, 1, 2, 2]

/-- The second, fourth and fifth component beside the sixth. -/
abbrev pairBYX'WithY' : TensorObj hC (img W ![0, 1, 0, 1, 1, 0]) (imgY' W)
    (img W ![0, 1, 0, 1, 1, 1]) :=
  pairAt W ![0, 1, 0, 1, 1, 2]

/-- The second component beside the fourth and fifth. -/
abbrev pairBWithYX' : TensorObj hC (imgB W) (img W ![0, 0, 0, 1, 1, 0])
    (img W ![0, 1, 0, 1, 1, 0]) :=
  pairAt W ![0, 1, 0, 2, 2, 0]

/-- The second component beside the last three. -/
abbrev pairBWithYX'Y' : TensorObj hC (imgB W) (img W ![0, 0, 0, 1, 1, 1])
    (img W ![0, 1, 0, 1, 1, 1]) :=
  pairAt W ![0, 1, 0, 2, 2, 2]

/-- The unit beside the fifth component. -/
abbrev pairUX' : TensorObj hC (imgU W) (imgX' W) (imgX' W) :=
  pairAt W ![0, 0, 0, 0, 2, 0]

/-- The third and fourth component beside the fifth. -/
abbrev pairXYWithX' : TensorObj hC (img W ![0, 0, 1, 1, 0, 0]) (imgX' W)
    (img W ![0, 0, 1, 1, 1, 0]) :=
  pairAt W ![0, 0, 1, 1, 2, 0]

/-- The third component beside the fourth and fifth. -/
abbrev pairXWithYX' : TensorObj hC (imgX W) (img W ![0, 0, 0, 1, 1, 0])
    (img W ![0, 0, 1, 1, 1, 0]) :=
  pairAt W ![0, 0, 1, 2, 2, 0]

/-- The third component beside the unit. -/
abbrev pairXU : TensorObj hC (imgX W) (imgU W) (imgX W) :=
  pairAt W ![0, 0, 1, 0, 0, 0]

/-- The fourth component beside the unit. -/
abbrev pairYU : TensorObj hC (imgY W) (imgU W) (imgY W) :=
  pairAt W ![0, 0, 0, 1, 0, 0]

/-- The fourth component beside the last two. -/
abbrev pairYWithX'Y' : TensorObj hC (imgY W) (img W ![0, 0, 0, 0, 1, 1])
    (img W ![0, 0, 0, 1, 1, 1]) :=
  pairAt W ![0, 0, 0, 1, 2, 2]

/-- The fourth component beside the fifth. -/
abbrev pairYX' : TensorObj hC (imgY W) (imgX' W) (img W ![0, 0, 0, 1, 1, 0]) :=
  pairAt W ![0, 0, 0, 1, 2, 0]

/-- The fifth component beside the sixth. -/
abbrev pairX'Y' : TensorObj hC (imgX' W) (imgY' W) (img W ![0, 0, 0, 0, 1, 1]) :=
  pairAt W ![0, 0, 0, 0, 1, 2]

/-- The fourth and fifth component beside the sixth. -/
abbrev pairYX'WithY' : TensorObj hC (img W ![0, 0, 0, 1, 1, 0]) (imgY' W)
    (img W ![0, 0, 0, 1, 1, 1]) :=
  pairAt W ![0, 0, 0, 1, 1, 2]

/-- The unit beside the sixth component. -/
abbrev pairUY' : TensorObj hC (imgU W) (imgY' W) (imgY' W) :=
  pairAt W ![0, 0, 0, 0, 0, 2]

/-- Coevaluations and an evaluation between consecutive components. -/
structure BendData where
  /-- The first coevaluation. -/
  coev : imgU W ⟶ img W ![0, 0, 1, 1, 0, 0]
  /-- The evaluation. -/
  ev : img W ![0, 0, 0, 1, 1, 0] ⟶ imgU W
  /-- The second coevaluation. -/
  coev' : imgU W ⟶ img W ![0, 0, 0, 0, 1, 1]

namespace BendData

variable {W} (d : BendData W)

/-- The first coevaluation beside the fifth component. -/
abbrev coevSide : imgX' W ⟶ img W ![0, 0, 1, 1, 1, 0] :=
  (TensorObj.tensor (pairUX' W) (pairXYWithX' W)).obj (d.coev, 𝟙 _)

/-- The evaluation beside the third component. -/
abbrev evSide : img W ![0, 0, 1, 1, 1, 0] ⟶ imgX W :=
  (TensorObj.tensor (pairXWithYX' W) (pairXU W)).obj (𝟙 _, d.ev)

/-- The zigzag from the fifth component to the third. -/
def leftZigzag : imgX' W ⟶ imgX W :=
  d.coevSide ≫ d.evSide

/-- The zigzag from the fourth component to the sixth. -/
def rightZigzag : imgY W ⟶ imgY' W :=
  (TensorObj.tensor (pairYU W) (pairYWithX'Y' W)).obj (𝟙 _, d.coev') ≫
    (TensorObj.tensor (pairYX'WithY' W) (pairUY' W)).obj (d.ev, 𝟙 _)

variable {M : Type*} [Category M]

/-- The first coevaluation beside the first component. -/
abbrev coevBeside : imgA W ⟶ img W ![1, 0, 1, 1, 0, 0] :=
  (TensorObj.tensor (pairAU W) (pairAWithXY W)).obj (𝟙 _, d.coev)

/-- The evaluation beside the second component. -/
abbrev evBeside : img W ![0, 1, 0, 1, 1, 0] ⟶ imgB W :=
  (TensorObj.tensor (pairBWithYX' W) (pairBU W)).obj (𝟙 _, d.ev)

/-- Bending by the first coevaluation. -/
def bendPair : (imgAX W ⟶ imgB W) ⥤ (imgA W ⟶ imgBY W) :=
  Bicategory.compose ((Functor.const _).obj d.coevBeside)
    (TensorObj.tensorAt (pairAXWithY W) (pairBY W) (𝟭 _) ((Functor.const _).obj (𝟙 _)))

/-- Bending back by the evaluation. -/
def bendBack (F : M ⥤ (imgA W ⟶ imgBY W)) : M ⥤ (imgAX' W ⟶ imgB W) :=
  Bicategory.compose
    (TensorObj.tensorAt (pairAX' W) (pairBYWithX' W) F ((Functor.const M).obj (𝟙 _)))
    ((Functor.const M).obj d.evBeside)

/-- Bending by the second coevaluation. -/
def bendLast (F : M ⥤ (imgAX' W ⟶ imgB W)) : M ⥤ (imgA W ⟶ imgBY' W) :=
  Bicategory.compose
    ((Functor.const M).obj ((TensorObj.tensor (pairAU W) (pairAWithX'Y' W)).obj (𝟙 _, d.coev')))
    (TensorObj.tensorAt (pairAX'WithY' W) (pairBY' W) F ((Functor.const M).obj (𝟙 _)))

/-- The zigzag of the third component beside the first. -/
abbrev backSide : imgAX' W ⟶ imgAX W :=
  (TensorObj.tensor (pairAX' W) (pairAX W)).obj (𝟙 _, d.leftZigzag)

/-- The zigzag of the fourth component beside the second. -/
abbrev frontSide : imgBY W ⟶ imgBY' W :=
  (TensorObj.tensor (pairBY W) (pairBY' W)).obj (𝟙 _, d.rightZigzag)

/-- The coevaluation and the evaluation beside the other components are the first component
beside the zigzag. -/
def backSideIso :
    (TensorObj.tensor (pairAX' W) (pairAXYWithX' W)).obj (d.coevBeside, 𝟙 _) ≫
        (TensorObj.tensor (pairAXWithYX' W) (pairAXU W)).obj (𝟙 _, d.ev) ≅ d.backSide :=
  Bicategory.whiskerRightIso
      ((TripleObj.assocIso (ol := pairAX' W) (ol' := pairAXYWithX' W) (l := pairAU W)
        (l' := pairAWithXY W) (z := tripleAt W ![1, 0, 0, 0, 3, 0]) (z' := tripleAt W
            ![1, 0, 2, 2, 3, 0])
        (r := pairUX' W) (r' := pairXYWithX' W) (or' := pairAX' W) (or'' := pairAWithXYX' W)
        source target).app (𝟙 _, (d.coev, 𝟙 _))) _ ≪≫
    Bicategory.whiskerLeftIso _
      (TensorObj.tensorConstCongr (TensorObj.idIso (pairAX W)).symm (Iso.refl d.ev) ≪≫
        (TripleObj.assocIso (ol := pairAXWithYX' W) (ol' := pairAXU W) (l := pairAX W)
          (l' := pairAX W) (z := tripleAt W ![1, 0, 2, 3, 3, 0]) (z' := tripleAt W
              ![1, 0, 2, 0, 0, 0])
          (r := pairXWithYX' W) (r' := pairXU W) (or' := pairAWithXYX' W) (or'' := pairAX W)
          middle last).app (𝟙 _, (𝟙 _, d.ev))) ≪≫
    TensorObj.interchangeApp (pairAX' W) (pairAWithXYX' W) (pairAX W) _ _ _ _ ≪≫
    TensorObj.tensorConstCongr (Bicategory.leftUnitor _) (Iso.refl _)
where
  source : TripleObj.Bracketing (tripleAt W ![1, 0, 0, 0, 3, 0]) (pairAU W) (pairAX' W) (pairUX' W)
      (pairAX' W) := ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
  target : TripleObj.Bracketing (tripleAt W ![1, 0, 2, 2, 3, 0]) (pairAWithXY W) (pairAXYWithX' W)
      (pairXYWithX' W) (pairAWithXYX' W) := ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
  middle : TripleObj.Bracketing (tripleAt W ![1, 0, 2, 3, 3, 0]) (pairAX W) (pairAXWithYX' W)
      (pairXWithYX' W) (pairAWithXYX' W) := ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
  last : TripleObj.Bracketing (tripleAt W ![1, 0, 2, 0, 0, 0]) (pairAX W) (pairAXU W) (pairXU W)
      (pairAX W) := ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩

/-- Bending back after bending is composition with the zigzag. -/
def backIso : d.bendBack d.bendPair ≅
    Bicategory.compose ((Functor.const _).obj d.backSide) (𝟭 (imgAX W ⟶ imgB W)) :=
  let K {o o' : LabelBicat hC oneLabel} (f : o ⟶ o') :=
    (Functor.const (imgAX W ⟶ imgB W)).obj f
  Bicategory.composeCongr
      (TensorObj.tensorCongr (Iso.refl _) (Bicategory.composeIdRight (K (𝟙 _))).symm ≪≫
        (TensorObj.tensorCompose (w' := pairAXYWithX' W) _ _ _ _).symm ≪≫
        Bicategory.composeCongr (TensorObj.tensorConst _ _)
          (TensorObj.tensorAssoc (or' := pairAXWithYX' W) (or'' := pairBWithYX' W) (r := pairYX' W)
              (r' := pairYX' W) (l := pairAXWithY W) (l' := pairBY W) bracketSource bracketTarget
              (𝟭 _) (K (𝟙 _)) (K (𝟙 _)) ≪≫
            TensorObj.tensorCongr (Iso.refl _)
              (TensorObj.tensorConst _ _ ≪≫ (Functor.const _).mapIso (TensorObj.idIso _))))
      (TensorObj.tensorConst _ _).symm ≪≫
    Bicategory.composeAssoc _ _ _ ≪≫
    Bicategory.composeCongr (Iso.refl _)
      (TensorObj.tensorCompose (w' := pairBWithYX' W) _ _ _ _ ≪≫
        TensorObj.tensorCongr
          (Bicategory.composeIdRight _ ≪≫ (Bicategory.composeIdLeft _).symm)
          (Bicategory.composeIdLeft _ ≪≫ (Bicategory.composeIdRight (K d.ev)).symm) ≪≫
        (TensorObj.tensorCompose (w' := pairAXU W) _ _ _ _).symm ≪≫
        Bicategory.composeCongr (TensorObj.tensorConst _ _) unitRight) ≪≫
    (Bicategory.composeAssoc _ _ _).symm ≪≫
    Bicategory.composeCongr
      (Bicategory.composeConst _ _ ≪≫ (Functor.const _).mapIso d.backSideIso) (Iso.refl _)
where
  bracketSource : TripleObj.Bracketing (tripleAt W ![1, 0, 1, 2, 3, 0]) (pairAXWithY W)
      (pairAXYWithX' W) (pairYX' W) (pairAXWithYX' W) :=
    ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
  bracketTarget : TripleObj.Bracketing (tripleAt W ![0, 1, 0, 2, 3, 0]) (pairBY W)
      (pairBYWithX' W) (pairYX' W) (pairBWithYX' W) :=
    ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
  /-- Tensoring the identity with the unit on the right is the identity. -/
  unitRight : TensorObj.tensorAt (pairAXU W) (pairBU W) (𝟭 (imgAX W ⟶ imgB W))
      ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _ :=
    TensorObj.unitRightIso _ _ (img_comp W) (img_comp W)
      (o := (labelMap hC (SegalGamma.ofFun (m' := 0) ![0, 0, 0, 0, 0, 0])).obj W)
      (img_comp W) (img_comp W) (img_comp W)

/-- The second coevaluation and the evaluation beside the other components are the second
component beside the zigzag. -/
def frontSideIso :
    (TensorObj.tensor (pairBYWithU W) (pairBYWithX'Y' W)).obj (𝟙 _, d.coev') ≫
        (TensorObj.tensor (pairBYX'WithY' W) (pairBY' W)).obj (d.evBeside, 𝟙 _) ≅ d.frontSide :=
  Bicategory.whiskerRightIso
      (TensorObj.tensorConstCongr (TensorObj.idIso (pairBY W)).symm (Iso.refl d.coev') ≪≫
        (TripleObj.assocIso (ol := pairBYWithU W) (ol' := pairBYWithX'Y' W) (l := pairBY W)
          (l' := pairBY W) (z := tripleAt W ![0, 1, 0, 2, 0, 0]) (z' := tripleAt W
              ![0, 1, 0, 2, 3, 3])
          (r := pairYU W) (r' := pairYWithX'Y' W) (or' := pairBY W) (or'' := pairBWithYX'Y' W)
          source target).app (𝟙 _, (𝟙 _, d.coev'))) _ ≪≫
    Bicategory.whiskerLeftIso _
      ((TripleObj.assocIso (ol := pairBYX'WithY' W) (ol' := pairBY' W) (l := pairBWithYX' W)
          (l' := pairBU W) (z := tripleAt W ![0, 1, 0, 2, 2, 3]) (z' := tripleAt W
              ![0, 1, 0, 0, 0, 3])
          (r := pairYX'WithY' W) (r' := pairUY' W) (or' := pairBWithYX'Y' W) (or'' := pairBY' W)
          middle last).app (𝟙 _, (d.ev, 𝟙 _))) ≪≫
    TensorObj.interchangeApp (pairBY W) (pairBWithYX'Y' W) (pairBY' W) _ _ _ _ ≪≫
    TensorObj.tensorConstCongr (Bicategory.leftUnitor _) (Iso.refl _)
where
  source : TripleObj.Bracketing (tripleAt W ![0, 1, 0, 2, 0, 0]) (pairBY W) (pairBYWithU W)
      (pairYU W) (pairBY W) := ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
  target : TripleObj.Bracketing (tripleAt W ![0, 1, 0, 2, 3, 3]) (pairBY W) (pairBYWithX'Y' W)
      (pairYWithX'Y' W) (pairBWithYX'Y' W) := ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
  middle : TripleObj.Bracketing (tripleAt W ![0, 1, 0, 2, 2, 3]) (pairBWithYX' W) (pairBYX'WithY' W)
      (pairYX'WithY' W) (pairBWithYX'Y' W) := ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
  last : TripleObj.Bracketing (tripleAt W ![0, 1, 0, 0, 0, 3]) (pairBU W) (pairBY' W) (pairUY' W)
      (pairBY' W) := ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩

/-- Bending after bending back is composition with the second component beside the zigzag. -/
def frontIso : d.bendLast (d.bendBack (𝟭 _)) ≅
    Bicategory.compose (𝟭 (imgA W ⟶ imgBY W)) ((Functor.const _).obj d.frontSide) :=
  let K {o o' : LabelBicat hC oneLabel} (f : o ⟶ o') :=
    (Functor.const (imgA W ⟶ imgBY W)).obj f
  Bicategory.composeCongr (Iso.refl _)
      (TensorObj.tensorCongr (Iso.refl _) (Bicategory.composeIdRight (K (𝟙 _))).symm ≪≫
        (TensorObj.tensorCompose (w' := pairBYX'WithY' W) _ _ _ _).symm ≪≫
        Bicategory.composeCongr
          (TensorObj.tensorAssoc (l := pairAX' W) (l' := pairBYWithX' W) (or' := pairAWithX'Y' W)
              (or'' := pairBYWithX'Y' W) (r := pairX'Y' W) (r' := pairX'Y' W) bracketSource
              bracketTarget _ _ _ ≪≫
            TensorObj.tensorCongr (Iso.refl _)
              (TensorObj.tensorConst _ _ ≪≫ (Functor.const _).mapIso (TensorObj.idIso _)))
          (TensorObj.tensorConst _ _)) ≪≫
    (Bicategory.composeAssoc _ _ _).symm ≪≫
    Bicategory.composeCongr
      (Bicategory.composeCongr (TensorObj.tensorConst _ _).symm (Iso.refl _) ≪≫
        TensorObj.tensorCompose _ _ _ _ ≪≫
        TensorObj.tensorCongr
          (Bicategory.composeIdLeft _ ≪≫ (Bicategory.composeIdRight _).symm)
          (Bicategory.composeIdRight (K d.coev') ≪≫ (Bicategory.composeIdLeft _).symm) ≪≫
        (TensorObj.tensorCompose (w' := pairBYWithU W) _ _ _ _).symm ≪≫
        Bicategory.composeCongr unitRight (TensorObj.tensorConst _ _))
      (Iso.refl _) ≪≫
    Bicategory.composeAssoc _ _ _ ≪≫
    Bicategory.composeCongr (Iso.refl _)
      (Bicategory.composeConst _ _ ≪≫ (Functor.const _).mapIso d.frontSideIso)
where
  bracketSource : TripleObj.Bracketing (tripleAt W ![1, 0, 0, 0, 2, 3]) (pairAX' W)
      (pairAX'WithY' W) (pairX'Y' W) (pairAWithX'Y' W) :=
    ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
  bracketTarget : TripleObj.Bracketing (tripleAt W ![0, 1, 0, 1, 2, 3]) (pairBYWithX' W)
      (pairBYX'WithY' W) (pairX'Y' W) (pairBYWithX'Y' W) :=
    ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
  /-- Tensoring the identity with the unit on the right is the identity. -/
  unitRight : TensorObj.tensorAt (pairAU W) (pairBYWithU W) (𝟭 (imgA W ⟶ imgBY W))
      ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _ :=
    TensorObj.unitRightIso _ _ (img_comp W) (img_comp W)
      (o := (labelMap hC (SegalGamma.ofFun (m' := 0) ![0, 0, 0, 0, 0, 0])).obj W)
      (img_comp W) (img_comp W) (img_comp W)

/-- Bending and bending back compose to precomposition with the first component beside the
zigzag. -/
def backComp : d.bendPair ⋙ d.bendBack (𝟭 _) ≅
    (Bicategory.precomposing (imgAX' W) (imgAX W) (imgB W)).obj d.backSide :=
  NatIso.ofComponents (F := d.bendPair ⋙ d.bendBack (𝟭 _))
    (G := d.bendBack d.bendPair) (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
  d.backIso ≪≫ Bicategory.composeConstLeft d.backSide (𝟭 _) ≪≫ Functor.leftUnitor _

/-- Bending back and bending compose to composition with the second component beside the
zigzag. -/
def frontComp : d.bendBack (𝟭 _) ⋙ d.bendLast (𝟭 _) ≅
    (Bicategory.postcomposing (imgA W) (imgBY W) (imgBY' W)).obj d.frontSide :=
  NatIso.ofComponents (F := d.bendBack (𝟭 _) ⋙ d.bendLast (𝟭 _))
    (G := d.bendLast (d.bendBack (𝟭 _))) (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
  d.frontIso ≪≫ Bicategory.composeConstRight (𝟭 _) d.frontSide ≪≫ Functor.leftUnitor _

/-- Bending is an equivalence when the two zigzags are invertible. -/
theorem isEquivalence_bendPair (hl : IsInvertible d.leftZigzag) (hr : IsInvertible d.rightZigzag) :
    d.bendPair.IsEquivalence := by
  obtain ⟨f', ⟨i⟩, ⟨j⟩⟩ := TensorObj.isInvertible_tensor (w := pairAX' W) (w' := pairAX W)
    (f := 𝟙 _) (isInvertible_id _) hl
  obtain ⟨g', ⟨k⟩, ⟨l⟩⟩ := TensorObj.isInvertible_tensor (w := pairBY W) (w' := pairBY' W)
    (f := 𝟙 _) (isInvertible_id _) hr
  have h₁ : (d.bendPair ⋙ d.bendBack (𝟭 _)).IsEquivalence :=
    have := (Bicategory.precompEquivalenceOfIso i j (imgB W)).isEquivalence_functor
    Functor.isEquivalence_of_iso (F := (Bicategory.precompEquivalenceOfIso i j _).functor)
      d.backComp.symm
  have h₂ : (d.bendBack (𝟭 _) ⋙ d.bendLast (𝟭 _)).IsEquivalence :=
    have := (Bicategory.postcompEquivalenceOfIso k l (imgA W)).isEquivalence_functor
    Functor.isEquivalence_of_iso (F := (Bicategory.postcompEquivalenceOfIso k l _).functor)
      d.frontComp.symm
  exact Functor.isEquivalence_of_comp_comp d.bendPair (d.bendBack (𝟭 _)) (d.bendLast (𝟭 _))

/-- Bending back is an equivalence when the two zigzags are invertible. -/
theorem isEquivalence_bendBack (hl : IsInvertible d.leftZigzag) (hr : IsInvertible d.rightZigzag) :
    (d.bendBack (𝟭 _)).IsEquivalence := by
  have := d.isEquivalence_bendPair hl hr
  obtain ⟨f', ⟨i⟩, ⟨j⟩⟩ := TensorObj.isInvertible_tensor (w := pairAX' W) (w' := pairAX W)
    (f := 𝟙 _) (isInvertible_id _) hl
  have := (Bicategory.precompEquivalenceOfIso i j (imgB W)).isEquivalence_functor
  have := Functor.isEquivalence_of_iso (F := (Bicategory.precompEquivalenceOfIso i j _).functor)
    d.backComp.symm
  exact Functor.isEquivalence_of_comp_left d.bendPair (d.bendBack (𝟭 _))

end BendData

end CobordismLow.DimensionTwo.DualPart
