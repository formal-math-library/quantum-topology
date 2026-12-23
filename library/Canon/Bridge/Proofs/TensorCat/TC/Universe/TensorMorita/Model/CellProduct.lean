import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellBasic
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageProductCell
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.LevelTwoRestrict

/-!
# Deligne products of tensor and bimodule categories as pairs

In the diagram of strings of the Morita 3-category a Deligne product of finite tensor categories
gives an object over two points whose components and product are the objects of the factors and of
the product, and a Deligne product of bimodule categories an edge over two points between those of
its ends.

## Main definitions

* `Canon.FiniteTensorCat.ExternalProduct.moritaPair`: the pair of a product of tensor categories;
* `Canon.FiniteBimoduleCat.ExternalProduct.moritaPair`: the pair of a product of bimodule
  categories.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Kong, Zheng,
Semisimple and separable algebras in multi-fusion categories, arXiv:1706.06904, Remark 2.9; Heunen,
Vicary, Categorical Quantum Mechanics: An Introduction, Lemma 8.47 (after Segal, 1974).
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k]

namespace moritaCondition

variable {P Q : Type} [Preorder P] [Preorder Q] {A B C : Collage k P}

/-- The diagram on two points of a Deligne product of collages of the Morita 3-category. -/
def ofProduct (Φ : CollageProduct A B C) (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram)
    (hC : C.IsMoritaDiagram) (hΦ : ∀ i j h, IsDeligneProduct k (Φ.functor i j h)) :
    (moritaCondition k).Obj 2 P :=
  ⟨LevelData.ofProduct Φ, LevelData.isMoritaLevel_ofProduct hA hB hC hΦ,
    LevelData.hasCanonicalUnits_ofProduct Φ⟩

/-- Restricted to a colour, the diagram of a product is that of the collage of the colour. -/
theorem pullback_ofProduct (Φ : CollageProduct A B C) (hA : A.IsMoritaDiagram)
    (hB : B.IsMoritaDiagram) (hC : C.IsMoritaDiagram)
    (hΦ : ∀ i j h, IsDeligneProduct k (Φ.functor i j h)) (φ : ColourMap 1 2) {D : Collage k P}
    (hD : D.IsMoritaDiagram)
    (e : UnitVect.twoCollage A B C (UnitVect.twoColour (φ.toFun (fullColour 1))) = D) :
    (ofProduct Φ hA hB hC hΦ).pullback φ OrderHom.id = ofCollage D hD := by
  subst e
  exact Subtype.ext (LevelData.hasCanonicalUnits_ofProduct Φ φ)

/-- Restricted along a map of points, the diagram of a product is that of the restricted
product. -/
theorem pullback_ofProduct_id (Φ : CollageProduct A B C) (hA : A.IsMoritaDiagram)
    (hB : B.IsMoritaDiagram) (hC : C.IsMoritaDiagram)
    (hΦ : ∀ i j h, IsDeligneProduct k (Φ.functor i j h)) (f : Q →o P) {A' B' C' : Collage k Q}
    {Ψ : CollageProduct A' B' C'} (hA' : A'.IsMoritaDiagram) (hB' : B'.IsMoritaDiagram)
    (hC' : C'.IsMoritaDiagram) (hΨ : ∀ i j h, IsDeligneProduct k (Ψ.functor i j h))
    (eA : A.restrict f = A') (eB : B.restrict f = B') (eC : C.restrict f = C')
    (e : HEq (Φ.restrict f) Ψ) :
    (ofProduct Φ hA hB hC hΦ).pullback (ColourMap.id 2) f = ofProduct Ψ hA' hB' hC' hΨ := by
  subst eA eB eC
  obtain rfl := eq_of_heq e
  exact Subtype.ext (LevelData.pullback_id_ofProduct Φ f)

end moritaCondition

open LevelCondition TensorMoritaDiagram UnitVect

/-- The colour of the first component of a pair. -/
theorem twoColour_fstMap :
    twoColour ((SegalGamma.colour fstMap).toFun (fullColour 1)) = some TwoPart.fst :=
  rfl

/-- The colour of the second component of a pair. -/
theorem twoColour_sndMap :
    twoColour ((SegalGamma.colour sndMap).toFun (fullColour 1)) = some TwoPart.snd :=
  rfl

/-- The colour of the product of a pair. -/
theorem twoColour_mulMap :
    twoColour ((SegalGamma.colour mulMap).toFun (fullColour 1)) = some TwoPart.both :=
  rfl

namespace FiniteTensorCat.ExternalProduct

variable {C C' P : FiniteTensorCat.{w, w, w + 1} k} (e : FiniteTensorCat.ExternalProduct C C' P)

/-- The diagram on two points of a Deligne product of finite tensor categories. -/
def moritaPairLevel : (moritaCondition k).Obj 2 (Fin ((⦋0⦌ : SimplexCategory).len + 1)) :=
  moritaCondition.ofProduct e.collageProduct C.isMoritaDiagram_collage C'.isMoritaDiagram_collage
    P.isMoritaDiagram_collage e.isDeligneProduct_collageProduct

/-- The pair of a Deligne product of finite tensor categories. -/
def moritaPair : (moritaStrings k).cat 2 0 0 :=
  constString e.moritaPairLevel

/-- The first component of the pair is the first factor. -/
theorem moritaPair_fst :
    ((moritaStrings k).restrGamma fstMap 0 0).obj e.moritaPair = C.moritaObj :=
  congrArg (constString (R := Fin 1))
    (show e.moritaPairLevel.pullback (SegalGamma.colour fstMap) OrderHom.id = _ from
      moritaCondition.pullback_ofProduct e.collageProduct _ _ _ _ (SegalGamma.colour fstMap)
        C.isMoritaDiagram_collage (congrArg (twoCollage _ _ _) twoColour_fstMap))

/-- The second component of the pair is the second factor. -/
theorem moritaPair_snd :
    ((moritaStrings k).restrGamma sndMap 0 0).obj e.moritaPair = C'.moritaObj :=
  congrArg (constString (R := Fin 1))
    (show e.moritaPairLevel.pullback (SegalGamma.colour sndMap) OrderHom.id = _ from
      moritaCondition.pullback_ofProduct e.collageProduct _ _ _ _ (SegalGamma.colour sndMap)
        C'.isMoritaDiagram_collage (congrArg (twoCollage _ _ _) twoColour_sndMap))

/-- The product of the pair is the Deligne product. -/
theorem moritaPair_mul :
    ((moritaStrings k).restrGamma mulMap 0 0).obj e.moritaPair = P.moritaObj :=
  congrArg (constString (R := Fin 1))
    (show e.moritaPairLevel.pullback (SegalGamma.colour mulMap) OrderHom.id = _ from
      moritaCondition.pullback_ofProduct e.collageProduct _ _ _ _ (SegalGamma.colour mulMap)
        P.isMoritaDiagram_collage (congrArg (twoCollage _ _ _) twoColour_mulMap))

end FiniteTensorCat.ExternalProduct

namespace FiniteBimoduleCat.ExternalProduct

variable {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}
  {eC : FiniteTensorCat.ExternalProduct C C' P} {eD : FiniteTensorCat.ExternalProduct D D' Q}
  {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
  {R : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}
  (e : FiniteBimoduleCat.ExternalProduct eC eD M M' R)

/-- The diagram on two points of a Deligne product of bimodule categories. -/
def moritaPairLevel : (moritaCondition k).Obj 2 (Fin ((⦋1⦌ : SimplexCategory).len + 1)) :=
  moritaCondition.ofProduct e.collageProduct M.isMoritaDiagram_collage M'.isMoritaDiagram_collage
    R.isMoritaDiagram_collage e.isDeligneProduct_collageProduct

/-- The pair of a Deligne product of bimodule categories. -/
def moritaPair : (moritaStrings k).cat 2 1 0 :=
  constString e.moritaPairLevel

/-- The first component of the pair is the first factor. -/
theorem moritaPair_fst :
    ((moritaStrings k).restrGamma fstMap 1 0).obj e.moritaPair = M.moritaEdge :=
  congrArg (constString (R := Fin 1))
    (show e.moritaPairLevel.pullback (SegalGamma.colour fstMap) OrderHom.id = _ from
      moritaCondition.pullback_ofProduct e.collageProduct _ _ _ _ (SegalGamma.colour fstMap)
        M.isMoritaDiagram_collage (congrArg (twoCollage _ _ _) twoColour_fstMap))

/-- The second component of the pair is the second factor. -/
theorem moritaPair_snd :
    ((moritaStrings k).restrGamma sndMap 1 0).obj e.moritaPair = M'.moritaEdge :=
  congrArg (constString (R := Fin 1))
    (show e.moritaPairLevel.pullback (SegalGamma.colour sndMap) OrderHom.id = _ from
      moritaCondition.pullback_ofProduct e.collageProduct _ _ _ _ (SegalGamma.colour sndMap)
        M'.isMoritaDiagram_collage (congrArg (twoCollage _ _ _) twoColour_sndMap))

/-- The product of the pair is the Deligne product. -/
theorem moritaPair_mul :
    ((moritaStrings k).restrGamma mulMap 1 0).obj e.moritaPair = R.moritaEdge :=
  congrArg (constString (R := Fin 1))
    (show e.moritaPairLevel.pullback (SegalGamma.colour mulMap) OrderHom.id = _ from
      moritaCondition.pullback_ofProduct e.collageProduct _ _ _ _ (SegalGamma.colour mulMap)
        R.isMoritaDiagram_collage (congrArg (twoCollage _ _ _) twoColour_mulMap))

/-- The pair begins at the pair of the sources. -/
theorem moritaPair_source :
    ((moritaStrings k).restrA 2 (SimplexCategory.δ 1) 0).obj e.moritaPair = eC.moritaPair :=
  congrArg (constString (R := Fin 1))
    (show e.moritaPairLevel.pullback (ColourMap.id 2)
        (SimplexCategory.δ (n := 0) 1).toOrderHom = _ from
      moritaCondition.pullback_ofProduct_id e.collageProduct _ _ _ _
        (SimplexCategory.δ (n := 0) 1).toOrderHom C.isMoritaDiagram_collage
        C'.isMoritaDiagram_collage P.isMoritaDiagram_collage eC.isDeligneProduct_collageProduct
        M.collage_source M'.collage_source R.collage_source e.collageProduct_source)

/-- The pair ends at the pair of the targets. -/
theorem moritaPair_target :
    ((moritaStrings k).restrA 2 (SimplexCategory.δ 0) 0).obj e.moritaPair = eD.moritaPair :=
  congrArg (constString (R := Fin 1))
    (show e.moritaPairLevel.pullback (ColourMap.id 2)
        (SimplexCategory.δ (n := 0) 0).toOrderHom = _ from
      moritaCondition.pullback_ofProduct_id e.collageProduct _ _ _ _
        (SimplexCategory.δ (n := 0) 0).toOrderHom D.isMoritaDiagram_collage
        D'.isMoritaDiagram_collage Q.isMoritaDiagram_collage eD.isDeligneProduct_collageProduct
        M.collage_target M'.collage_target R.collage_target e.collageProduct_target)

end FiniteBimoduleCat.ExternalProduct

end Canon

end
