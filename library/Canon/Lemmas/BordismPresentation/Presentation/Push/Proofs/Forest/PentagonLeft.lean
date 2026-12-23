/-
The first side of the pentagon of the pants at the head of a nested product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonReading
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.RibbonMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.PentagonatorMatched
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonWords

/-!
# The first side of the pentagon at the head

When cells of paths of pants match the associator, the first side of the pentagon matches the
composite of these cells in front of the slots.

## Main results

* `Push.exists_matches_pentagon_left`: the first side read in front of a list.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂ tensorObj
  associatorNat pentagonator compTensorLeft compTensorRight)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.RigidityLaw)


variable (T : ∀ L : List PUnit.{u + 1},
    pathValue D (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _))) ≅
      pathValue D (.cons (.cons letter (.of (.pants L))) (.cons (.of (.pants L)) (.nil _))))
  (hT : ∀ L, (ribbonReading D h).Matches (f := mulLeft) (g := mulRight) D.assoc.hom L (T L).hom)

-- The cell composed of eleven steps is normalised by one simplification.
set_option maxHeartbeats 1000000 in
include hT in
/-- The first side of the pentagon, read in front of a list. -/
theorem exists_matches_pentagon_left (L : List PUnit.{u + 1}) :
    ∃ η, (ribbonReading D h).Matches
        (f := .comp (.tensor (.tensor mulSentence circleSentence) circleSentence) mulLeft)
        (g := .comp (.assoc (.tensor circle circle) circle circle)
          (.comp (.assoc circle circle (.tensor circle circle))
            (.comp (.tensor circleSentence (.tensor circleSentence mulSentence))
                (.comp (.tensor circleSentence mulSentence) mulSentence))))
        η L
        (𝟙 (pathValue D (.cons (.of (.pants (letter :: letter :: L)))
            (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _))))) ⊗≫
          (T (letter :: L)).hom ▷ pathValue D (.cons (.of (.pants L)) (.nil _)) ⊗≫
          Layer.eval (letterValue D) (fun f => layerValue D f) (.cons letter
              (.of (.pants (letter :: L)))) ◁
            (T L).hom ⊗≫
          (circle.liftCell (T L).hom) ▷ pathValue D (.cons (.of (.pants L)) (.nil _)) ⊗≫
          𝟙 (pathValue D (.cons (.cons letter (.cons letter (.of (.pants L))))
            (.cons (.cons letter (.of (.pants L))) (.cons (.of (.pants L)) (.nil _)))))) ∧
      η = (𝟙 (N.monoidal.tensorHom (N.monoidal.tensorHom D.mul (𝟙 D.obj)) (𝟙 D.obj) ≫
          N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ⊗≫ (N.monoidal.tensorRightIso₂₃ D.assoc
              D.obj).hom ▷ D.mul ⊗≫
        (N.monoidal.tensorHom (N.monoidal.assocApp D.obj D.obj D.obj) (𝟙 D.obj) ≫
          N.monoidal.tensorHom (N.monoidal.tensorHom (𝟙 D.obj) D.mul) (𝟙 D.obj)) ◁ D.assoc.hom ⊗≫
        N.monoidal.tensorHom (N.monoidal.assocApp D.obj D.obj D.obj) (𝟙 D.obj) ◁
          (N.monoidal.assocNat (𝟙 D.obj) D.mul (𝟙 D.obj)).hom ▷
            (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul) ⊗≫
        (N.monoidal.tensorHom (N.monoidal.assocApp D.obj D.obj D.obj) (𝟙 D.obj) ≫
          N.monoidal.assocApp D.obj (N.monoidal.tensorObj D.obj D.obj) D.obj) ◁
          (N.monoidal.tensorLeftIso₂₃ D.obj D.assoc).hom ▷ D.mul ⊗≫
        (N.monoidal.pentagonator.app D.obj D.obj D.obj D.obj).hom ▷
          (N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
            N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul) ⊗≫
        𝟙 (N.monoidal.assocApp (N.monoidal.tensorObj D.obj D.obj) D.obj D.obj ≫
          N.monoidal.assocApp D.obj D.obj (N.monoidal.tensorObj D.obj D.obj) ≫
            N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
              N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul)) := by
  have hI := Canon.SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
    (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
  have idm := fun {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
      {η : f.eval (letterValue D) (generatorValue D) ≅ g.eval (letterValue D) (generatorValue D)}
      (hη : (ribbonReading D h).IsMatched (fun {_ _ _ _} m =>
        Canon.SymmetricMonoidalBicategoryData.IsIdentification (obj := letterValue D)
          (hom := fun f => layerValue D f) m) η) (l : List PUnit.{u + 1}) (e) =>
    LayerReading.Matches.of_identification hη l e
  have t1 := idm (x := .tensor (.tensor (.tensor circle circle) circle) circle)
    ((LayerReading.isMatched_compAssoc hI (.tensor (.tensor mulSentence circleSentence)
        circleSentence)
      (.tensor mulSentence circleSentence) mulSentence).symm hI) L rfl
  have t2 := (idm (LayerReading.matches_compTensorRight (R := ribbonReading D h)
      (.tensor mulSentence circleSentence) mulSentence circle)
    L rfl).whiskerRight mulSentence
  have t3 := ((hT (letter :: L)).tensor (LayerReading.Matches.refl (R := ribbonReading D h)
      circleSentence L)).whiskerRight mulSentence
  have t4 := (idm ((LayerReading.matches_compTensorRight (R := ribbonReading D h)
      (Sentence.assoc circle circle circle)
    (.comp (.tensor circleSentence mulSentence) mulSentence) circle).symm hI) L rfl).whiskerRight
        mulSentence
  have t5 := ((idm ((LayerReading.matches_compTensorRight (R := ribbonReading D h)
      (.tensor circleSentence mulSentence) mulSentence
    circle).symm hI) L rfl).whiskerLeft (.tensor (Sentence.assoc circle circle circle)
        circleSentence)).whiskerRight mulSentence
  have t6 := idm (LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI
      (.tensor (Sentence.assoc circle circle circle) circleSentence)
    (.comp (.tensor (.tensor circleSentence mulSentence) circleSentence)
        (.tensor mulSentence circleSentence)) mulSentence) L rfl
  have t7 := (idm (LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI
      (.tensor (.tensor circleSentence mulSentence) circleSentence)
    (.tensor mulSentence circleSentence) mulSentence) L rfl).whiskerLeft
        (.tensor (Sentence.assoc circle circle circle) circleSentence)
  have t8 := ((hT L).whiskerLeft (.tensor (.tensor circleSentence mulSentence)
      circleSentence)).whiskerLeft (.tensor (Sentence.assoc circle circle circle) circleSentence)
  let W := Sentence.comp (Sentence.tensor circleSentence mulSentence) mulSentence
  let As : Sentence GeneratorHom _ _ := .assoc circle (.tensor circle circle) circle
  have t9 := (((idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI
      (.tensor (.tensor circleSentence mulSentence) circleSentence) (Sentence.assoc circle circle
          circle) W).symm hI) L rfl).trans
    ((idm (LayerReading.isMatched_assocNat (R := ribbonReading D h) hI circleSentence mulSentence
        circleSentence) L rfl).whiskerRight W)).trans
    (idm (LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI As
      (.tensor circleSentence (.tensor mulSentence circleSentence)) W) L rfl)).whiskerLeft
          (.tensor (Sentence.assoc circle circle circle) circleSentence)
  have cl1 := idm (LayerReading.isMatched_compTensorLeft (R := ribbonReading D h) hI circle
    (.tensor mulSentence circleSentence) mulSentence) L rfl
  have cl2 := (LayerReading.Matches.refl (R := ribbonReading D h) circleSentence
    (Word.flatten (Word.tensor (Word.tensor circle circle) circle) L)).tensor (hT L)
  have cl3 := idm ((LayerReading.isMatched_compTensorLeft (R := ribbonReading D h) hI circle
      (Sentence.assoc circle circle circle) W).symm hI) L rfl
  have cl4 := (idm ((LayerReading.isMatched_compTensorLeft (R := ribbonReading D h) hI circle
    (.tensor circleSentence mulSentence) mulSentence).symm hI) L rfl).whiskerLeft
        (.tensor circleSentence (Sentence.assoc circle circle circle))
  let Z₁ := Sentence.tensor circleSentence (Sentence.assoc circle circle circle)
  let Z₂ := Sentence.comp (Sentence.tensor circleSentence (Sentence.tensor circleSentence
      mulSentence)) (Sentence.tensor circleSentence mulSentence)
  have t10 := (((((idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI
      (.tensor circleSentence (.tensor mulSentence circleSentence)) (.tensor circleSentence
          mulSentence) mulSentence).symm hI) L rfl).trans
    ((((cl1.trans cl2).trans cl3).trans cl4).whiskerRight mulSentence)).trans
    (idm (LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI Z₁ Z₂ mulSentence) L
        rfl)).trans
    ((idm (LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI
      (.tensor circleSentence (.tensor circleSentence mulSentence)) (.tensor circleSentence
          mulSentence) mulSentence) L rfl).whiskerLeft Z₁)).whiskerLeft
      As).whiskerLeft (.tensor (Sentence.assoc circle circle circle) circleSentence)
  let tl := Sentence.comp (Sentence.tensor circleSentence (Sentence.tensor circleSentence
      mulSentence)) W
  have t11 := ((((idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI As Z₁ tl).symm
      hI) L
      rfl).whiskerLeft (.tensor (Sentence.assoc circle circle circle) circleSentence)).trans
    (idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI
        (.tensor (Sentence.assoc circle circle circle) circleSentence) (.comp As Z₁) tl).symm
      hI) L rfl)).trans
    ((idm (LayerReading.isMatched_pentagonator (R := ribbonReading D h) hI circle circle circle
        circle) L
      rfl).whiskerRight tl)).trans
    (idm (LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI
      (.assoc (.tensor circle circle) circle circle)
      (.assoc circle circle (.tensor circle circle)) tl) L rfl)
  have all := (((((((((t1.trans t2).trans t3).trans t4).trans t5).trans t6).trans t7).trans
    t8).trans t9).trans t10).trans t11
  refine ⟨_, Eq.mp (congrArg₂ (fun a b => (ribbonReading D h).Matches a L b) ?_ ?_) all, rfl⟩
  · have r1 : ∀ {a a' a'' : N.carrier} (f : a ⟶ a') (g : a' ⟶ a'') (c : N.carrier),
        compTensorRight f g c = (N.monoidal.tensorCompRight f g c).symm := fun _ _ _ => rfl
    have r2 : ∀ {b b' b'' : N.carrier} (a : N.carrier) (g : b ⟶ b') (k : b' ⟶ b''),
        compTensorLeft a g k = (N.monoidal.tensorCompLeft a g k).symm := fun _ _ _ => rfl
    have r3 : tensorHom₂ D.assoc.hom (𝟙 (𝟙 D.obj)) =
        (N.monoidal.tensorHomIso D.assoc (Iso.refl (𝟙 D.obj))).hom := rfl
    have r4 : tensorHom₂ (𝟙 (𝟙 D.obj)) D.assoc.hom =
        (N.monoidal.tensorHomIso (Iso.refl (𝟙 D.obj)) D.assoc).hom := rfl
    unfold TensorAssociator.tensorRightIso₂₃ TensorAssociator.tensorLeftIso₂₃
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, r1, r2, Iso.symm_inv]
    dsimp only [Sentence.eval, Word.eval, generatorValue, letterValue, W, As, Z₁, Z₂, tl]
    erw [r3, r4]
    bicategory
  · dsimp only [Layers.evalAppend, eqToHom_refl, LayerReading.layers, Word.liftLayers, Word.flatten,
      generatorReading, pantsReading, Layers.append, Layers.lift, Layers.eval, Word.liftCell,
      pathValue, eqToHom, Eq.mpr, W, As, Z₁, Z₂, tl]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
      Iso.symm_inv, Canon.HomFunctor.tensorHom₂_id,
      Category.id_comp, Category.comp_id, Iso.hom_inv_id, whiskerLeft_id,
      id_whiskerRight]
    bicategory

end BordismPresentation.Push
