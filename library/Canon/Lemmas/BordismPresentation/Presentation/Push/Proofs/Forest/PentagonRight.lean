/-
The second side of the pentagon of the pants at the head of a nested product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonReading
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.RibbonMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.NaturalityMatched
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonWords

/-!
# The second side of the pentagon at the head

When cells of paths of pants match the associator, the second side of the pentagon matches the
composite of these cells in front of the slots.

## Main results

* `Push.exists_matches_interchange_pants`: the interchange of two multiplications matches
  the exchange of their paths.
* `Push.exists_matches_pentagon_right`: the second side read in front of a list.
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

/-- The interchange of two multiplications matches the exchange of their paths. -/
theorem exists_matches_interchange_pants (L : List PUnit.{u + 1}) :
    ∃ η, (ribbonReading D h).Matches
        (f := .comp (Sentence.tensor mulSentence (Sentence.tensor circleSentence circleSentence))
            (.tensor circleSentence mulSentence)) (g := .comp (Sentence.tensor
                (Sentence.tensor circleSentence circleSentence) mulSentence)
                    (.tensor mulSentence circleSentence)) η L
        (𝟙 (pathValue D (.cons (.of (.pants (letter :: letter :: L))) (.cons
            (.cons letter (.of (.pants L)))
            (.nil _)))) ⊗≫
          (show pathValue D (.cons (.of (.pants (letter :: letter :: L))) (.nil _)) ≫
                pathValue D (.cons (.cons letter (.of (.pants L))) (.nil _)) ≅
              pathValue D (.cons (.cons letter (.cons letter (.of (.pants L)))) (.nil _)) ≫
                pathValue D (.cons (.of (.pants (letter :: L))) (.nil _))
            from LayerReading.exchange ((pantsReading D).square (letter :: letter :: L))
              ((pantsReading D).square (letter :: L)) (.cons (.of (.pants L)) (.nil _))).hom ⊗≫
          𝟙 (pathValue D (.cons (.cons letter (.cons letter (.of (.pants L))))
            (.cons (.of (.pants (letter :: L))) (.nil _))))) ∧
      η = (N.monoidal.tensorInterchange₂ D.mul D.mul).hom := by
  have hI := Canon.SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
    (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
  have tI := LayerReading.isMatched_tensorId (R := ribbonReading D h) hI circle circle
  have t1 := (LayerReading.Matches.of_identification
    ((LayerReading.IsMatched.refl hI mulSentence).tensor hI tI) L rfl).whiskerRight
        (.tensor circleSentence mulSentence)
  have t2 := LayerReading.Matches.of_identification
    (((LayerReading.isMatched_tensorComp (R := ribbonReading D h) hI mulSentence
        (Sentence.id (Word.tensor circle circle)) mulSentence
      (f' := circleSentence) (LayerReading.slides_id hI circle)).symm hI).trans hI
      (((LayerReading.isMatched_compId hI mulSentence).trans hI
          ((LayerReading.isMatched_idComp hI mulSentence).symm hI)).tensor hI
        ((LayerReading.isMatched_idComp hI mulSentence).trans hI
          ((LayerReading.isMatched_compId hI mulSentence).symm hI)))) L rfl
  have t3 := LayerReading.matches_tensorComp (R := ribbonReading D h) (Sentence.id
      (Word.tensor circle circle)) mulSentence mulSentence circleSentence L
  have t4 := (LayerReading.Matches.of_identification
    ((tI.symm hI).tensor hI (LayerReading.IsMatched.refl hI mulSentence)) L rfl).whiskerRight
        (.tensor mulSentence circleSentence)
  have all := ((t1.trans t2).trans t3).trans t4
  refine ⟨_, Eq.mp (congrArg₂ (fun a b => (ribbonReading D h).Matches a L b) ?_ ?_) all, rfl⟩
  · unfold TensorAssociator.tensorInterchange₂
    dsimp only [Sentence.eval, Word.eval, generatorValue, letterValue]
    simp only [TensorAssociator.tensorInterchange, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      Category.assoc]
    rfl
  · dsimp only [Layers.evalAppend, LayerReading.layers, Word.liftLayers, Word.flatten,
      generatorReading, pantsReading, Layers.append, Layers.lift, Layers.eval, Word.liftCell,
      pathValue, eqToHom, Eq.mpr, LayerReading.tensorCompCell]
    have hs : ∀ l, (ribbonReading D h).square (.of GeneratorHom.pants) l =
      headSquare D (circle.tensor circle) circle D.mul l := fun _ => rfl
    rw [hs, hs]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
      Iso.symm_inv]
    bicategory

variable (T : ∀ L : List PUnit.{u + 1},
    pathValue D (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _))) ≅
      pathValue D (.cons (.cons letter (.of (.pants L))) (.cons (.of (.pants L)) (.nil _))))
  (hT : ∀ L, (ribbonReading D h).Matches (f := mulLeft) (g := mulRight) D.assoc.hom L (T L).hom)

include hT in
/-- The second side of the pentagon, read in front of a list. -/
theorem exists_matches_pentagon_right (L : List PUnit.{u + 1}) :
    ∃ η, (ribbonReading D h).Matches
        (f := .comp (.tensor (.tensor mulSentence circleSentence) circleSentence) mulLeft)
        (g := .comp (.assoc (.tensor circle circle) circle circle)
          (.comp (.assoc circle circle (.tensor circle circle))
            (.comp (.tensor circleSentence (.tensor circleSentence mulSentence))
                (.comp (.tensor circleSentence mulSentence) mulSentence))))
        η L
        (𝟙 (pathValue D (.cons (.of (.pants (letter :: letter :: L)))
            (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _))))) ⊗≫
          Layer.eval (letterValue D) (fun f => layerValue D f) (.of
              (.pants (letter :: letter :: L))) ◁
            (T L).hom ⊗≫
          (show pathValue D (.cons (.of (.pants (letter :: letter :: L))) (.nil _)) ≫
                pathValue D (.cons (.cons letter (.of (.pants L))) (.nil _)) ≅
              pathValue D (.cons (.cons letter (.cons letter (.of (.pants L)))) (.nil _)) ≫
                pathValue D (.cons (.of (.pants (letter :: L))) (.nil _))
            from LayerReading.exchange ((pantsReading D).square (letter :: letter :: L))
              ((pantsReading D).square (letter :: L)) (.cons (.of (.pants L)) (.nil _))).hom ▷
            pathValue D (.cons (.of (.pants L)) (.nil _)) ⊗≫
          Layer.eval (letterValue D) (fun f => layerValue D f)
              (.cons letter (.cons letter (.of (.pants L)))) ◁ (T L).hom ⊗≫
          𝟙 (pathValue D (.cons (.cons letter (.cons letter (.of (.pants L))))
            (.cons (.cons letter (.of (.pants L))) (.cons (.of (.pants L)) (.nil _)))))) ∧
      η = N.monoidal.tensorHom (N.monoidal.tensorHom D.mul (𝟙 D.obj)) (𝟙 D.obj) ◁ D.assoc.hom ⊗≫
        (N.monoidal.assocNat D.mul (𝟙 D.obj) (𝟙 D.obj)).hom ▷
          (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul) ⊗≫
        N.monoidal.assocApp (N.monoidal.tensorObj D.obj D.obj) D.obj D.obj ◁
          (N.monoidal.tensorInterchange₂ D.mul D.mul).hom ▷ D.mul ⊗≫
        (N.monoidal.assocApp (N.monoidal.tensorObj D.obj D.obj) D.obj D.obj ≫
          N.monoidal.tensorHom (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj)) D.mul) ◁ D.assoc.hom ⊗≫
        N.monoidal.assocApp (N.monoidal.tensorObj D.obj D.obj) D.obj D.obj ◁
          (N.monoidal.assocNat (𝟙 D.obj) (𝟙 D.obj) D.mul).hom ▷
            (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul) ⊗≫
        𝟙 (N.monoidal.assocApp (N.monoidal.tensorObj D.obj D.obj) D.obj D.obj ≫
          N.monoidal.assocApp D.obj D.obj (N.monoidal.tensorObj D.obj D.obj) ≫
            N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
              N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul) := by
  have hI := Canon.SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
    (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
  have idm := fun {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
      {η : f.eval (letterValue D) (generatorValue D) ≅ g.eval (letterValue D) (generatorValue D)}
      (hη : (ribbonReading D h).IsMatched (fun {_ _ _ _} m =>
        Canon.SymmetricMonoidalBicategoryData.IsIdentification (obj := letterValue D)
          (hom := fun f => layerValue D f) m) η) (l : List PUnit.{u + 1}) (e) =>
    LayerReading.Matches.of_identification hη l e
  obtain ⟨η, hη, rfl⟩ := exists_matches_interchange_pants h L
  let A' : Sentence GeneratorHom _ _ := .assoc (.tensor circle circle) circle circle
  let A'' : Sentence GeneratorHom _ _ := .assoc circle circle (.tensor circle circle)
  let W := Sentence.comp (Sentence.tensor circleSentence mulSentence) mulSentence
  let X₁ := Sentence.tensor (Sentence.tensor mulSentence circleSentence) circleSentence
  have u1 := (hT L).whiskerLeft X₁
  have u2 := ((idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI X₁
      (Sentence.assoc circle circle circle) W).symm hI) L
      rfl).trans
    ((idm (LayerReading.isMatched_assocNat (R := ribbonReading D h) hI mulSentence circleSentence
        circleSentence) L
      rfl).whiskerRight W)).trans
    (idm (LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI A'
        (Sentence.tensor mulSentence (Sentence.tensor circleSentence circleSentence)) W) L rfl)
  have u3 := (((idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI
      (Sentence.tensor mulSentence (Sentence.tensor circleSentence circleSentence))
      (.tensor circleSentence mulSentence) mulSentence).symm hI) L rfl).trans
          (hη.whiskerRight mulSentence)).trans
    (idm (LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI
        (Sentence.tensor (Sentence.tensor circleSentence circleSentence) mulSentence)
            (.tensor mulSentence circleSentence) mulSentence) L
      rfl)).whiskerLeft A'
  have u4 := ((hT L).whiskerLeft (Sentence.tensor (Sentence.tensor circleSentence circleSentence)
      mulSentence)).whiskerLeft A'
  have u5 := (((idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI
      (Sentence.tensor (Sentence.tensor circleSentence circleSentence) mulSentence)
          (Sentence.assoc circle circle circle) W).symm hI)
      L rfl).trans
    ((idm (LayerReading.isMatched_assocNat (R := ribbonReading D h) hI circleSentence circleSentence
        mulSentence) L
      rfl).whiskerRight W)).trans
    (idm (LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI A''
      (.tensor circleSentence (.tensor circleSentence mulSentence)) W) L rfl)).whiskerLeft A'
  have all := (((u1.trans u2).trans u3).trans u4).trans u5
  refine ⟨_, Eq.mp (congrArg₂ (fun a b => (ribbonReading D h).Matches a L b) ?_ ?_) all, rfl⟩
  · simp only [Iso.symm_hom]
    dsimp only [Sentence.eval, Word.eval, generatorValue, letterValue, W, A', A'', X₁]
    bicategory
  · dsimp only [Layers.evalAppend, LayerReading.layers, Word.liftLayers, Word.flatten,
      generatorReading, pantsReading, Layers.append, Layers.lift, Layers.eval, Word.liftCell,
      pathValue, eqToHom, Eq.mpr, W, A', A'', X₁]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
      Iso.symm_inv]
    bicategory

end BordismPresentation.Push
