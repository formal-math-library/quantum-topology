/-
The triangle of the pants at the head of a nested product, as cells of paths.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonReading
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.RightUnitCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LeftUnitCell
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.MiddleUnitMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.NaturalityMatched

/-!
# The triangle at the head, read on paths

The cells at the head of the associator and the two unitors satisfy the triangle as cells of
paths of a cup and two pants, once the data do.

## Main results

* `Push.triangle_paths`: the triangle as an equation of cells of paths.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂ tensorObj
  associatorNat middleUnit compTensorLeft compTensorRight tensorId tensorIso)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading)

noncomputable section

namespace BordismPresentation.Push

section Abstract

variable {B : Type u₁} [Bicategory.{w, v} B] {b b' c c' d z : B} {p : d ⟶ b} {X : b ⟶ c}
  {T₁ : c ⟶ d} {m : d ⟶ z} {As : c ⟶ c'} {T₂ : c' ⟶ d} {As' : b ⟶ b'} {X' : b' ⟶ c'}
  {E : b' ⟶ d} {R : b ⟶ d}

/-- A triangle behind a 1-cell which cancels its last side. -/
theorem triangle_behind {E' : b' ⟶ d} {R' : b ⟶ d} (α' : T₁ ≫ m ⟶ As ≫ T₂ ≫ m)
    (n : X ≫ As ⟶ As' ≫ X') (cl : X' ≫ T₂ ⟶ E') (cl' : E' ⟶ E) (mid : As' ≫ E ⟶ R)
    (cr : X ≫ T₁ ⟶ R') (cr' : R' ⟶ R) (Z : p ≫ R ⟶ 𝟙 d)
    (H : X ◁ α' ⊗≫ n ▷ (T₂ ≫ m) ⊗≫ As' ◁ (cl ≫ cl') ▷ m ⊗≫ mid ▷ m =
      𝟙 _ ⊗≫ (cr ≫ cr') ▷ m) :
    p ◁ (((((X ◁ α' ≫ (α_ _ _ _).inv) ≫ n ▷ (T₂ ≫ m)) ≫ (α_ _ _ _).hom) ≫
          As' ◁ ((α_ _ _ _).inv ≫ (cl ≫ cl') ▷ m)) ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv ≫ (p ◁ mid ≫ Z) ▷ m =
      (p ◁ (((α_ _ _ _).inv ≫ cr ▷ m) ≫ cr' ▷ m) ≫ (α_ _ _ _).inv) ≫ Z ▷ m := by
  calc _ = 𝟙 _ ⊗≫ p ◁ (X ◁ α' ⊗≫ n ▷ (T₂ ≫ m) ⊗≫ As' ◁ (cl ≫ cl') ▷ m ⊗≫ mid ▷ m) ⊗≫
        Z ▷ m := by bicategory
    _ = _ := by rw [H]; bicategory

end Abstract

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.RigidityLaw)

-- The cells composed of the steps of both sides are normalised by one simplification.
set_option maxHeartbeats 1000000 in
include h in
/-- The triangle as an equation between cells of paths of a cup and two pants. -/
theorem triangle_paths
    (ht : Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
      D.rightUnit) (L : List PUnit.{u + 1}) :
    𝟙 (pathValue D (.cons (.cons letter (.of (.cup (letter :: L))))
        (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _))))) ⊗≫
      Layer.eval (letterValue D) (fun f => layerValue D f)
          (.cons letter (.of (.cup (letter :: L)))) ◁ (assocHead D L).hom ⊗≫
      (circle.liftCell (leftUnitHead D L).hom) ▷
        pathValue D (.cons (.of (.pants L)) (.nil _)) ⊗≫
      𝟙 (pathValue D (.cons (.of (.pants L)) (.nil _))) =
    𝟙 (pathValue D (.cons (.cons letter (.of (.cup (letter :: L))))
        (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _))))) ⊗≫
      (rightUnitHead D (letter :: L)).hom ▷ pathValue D (.cons (.of (.pants L)) (.nil _)) ⊗≫
      𝟙 (pathValue D (.cons (.of (.pants L)) (.nil _))) := by
  have hI := Canon.SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
    (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
  let M₀ : Sentence GeneratorHom (Word.tensor circle circle) circle := .of GeneratorHom.pants
  let K₀ : Sentence GeneratorHom Word.unit circle := .of GeneratorHom.cup
  let I₀ : Sentence GeneratorHom circle circle := .id circle
  let A₀ : Sentence GeneratorHom _ _ := .assoc circle circle circle
  let A₁ : Sentence GeneratorHom _ _ := .assoc circle Word.unit circle
  let P₀ : Sentence GeneratorHom _ _ := .tensor (.rightUnitor circle) I₀
  let X₀ : Sentence GeneratorHom _ _ := .tensor (.tensor I₀ K₀) I₀
  let E₀ : Sentence GeneratorHom _ _ := .tensor I₀ (.leftUnitor circle)
  have idm := fun {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
      {η : f.eval (letterValue D) (generatorValue D) ≅ g.eval (letterValue D) (generatorValue D)}
      (hη : (ribbonReading D h).IsMatched (fun {_ _ _ _} m =>
        Canon.SymmetricMonoidalBicategoryData.IsIdentification (obj := letterValue D)
          (hom := fun f => layerValue D f) m) η) (l : List PUnit.{u + 1}) (e) =>
    LayerReading.Matches.of_identification hη l e
  have l1 := (matches_assocHead D h L).whiskerLeft X₀
  have l2 := idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI X₀ A₀
    (.comp (.tensor I₀ M₀) M₀)).symm hI) L rfl
  have l3 := (idm (LayerReading.isMatched_assocNat (R := ribbonReading D h) hI I₀ K₀ I₀) L
    rfl).whiskerRight (.comp (.tensor I₀ M₀) M₀)
  have l4 := idm (LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI A₁
    (.tensor I₀ (.tensor K₀ I₀)) (.comp (.tensor I₀ M₀) M₀)) L rfl
  have c1 := idm (LayerReading.isMatched_compTensorLeft (R := ribbonReading D h) hI circle
    (.tensor K₀ I₀) M₀) L rfl
  have c2 := (LayerReading.Matches.refl (R := ribbonReading D h) I₀
    (Word.flatten (Word.tensor Word.unit circle) L)).tensor (matches_leftUnitHead D h L)
  have l5 := ((idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI
      (.tensor I₀ (.tensor K₀ I₀)) (.tensor I₀ M₀) M₀).symm hI) L rfl).trans
    ((c1.trans c2).whiskerRight M₀)).whiskerLeft A₁
  have l6 := idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI A₁ E₀ M₀).symm hI)
    L rfl
  have l7 := idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI P₀
    (.comp A₁ E₀) M₀).symm hI) L rfl
  have l8 := (idm (LayerReading.isMatched_middleUnit (R := ribbonReading D h) hI circle circle) L
    rfl).whiskerRight M₀
  have left := ((((((l1.trans l2).trans l3).trans l4).trans l5).trans l6).whiskerLeft
    P₀).trans (l7.trans l8)
  let RI : Sentence GeneratorHom (Word.tensor (Word.tensor circle Word.unit) circle)
    (Word.tensor circle circle) := .tensor (.rightUnitorInv circle) I₀
  have r1 := idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI X₀
    (.tensor M₀ I₀) M₀).symm hI) L rfl
  have r2 := (idm (LayerReading.matches_compTensorRight (R := ribbonReading D h)
    (.tensor I₀ K₀) M₀ circle) L rfl).whiskerRight M₀
  have r3 := ((matches_rightUnitHead D h (letter :: L)).tensor
    (LayerReading.Matches.refl (R := ribbonReading D h) I₀ L)).whiskerRight M₀
  have r4 := idm ((LayerReading.isMatched_compAssoc (R := ribbonReading D h) hI P₀ RI M₀).symm hI)
    L rfl
  have r5 := (idm (((LayerReading.matches_compTensorRight (R := ribbonReading D h)
      (.rightUnitor circle) (.rightUnitorInv circle) circle).trans hI
    (((LayerReading.isMatched_rightUnitorUnit (R := ribbonReading D h) hI circle).symm hI).tensor hI
      (LayerReading.IsMatched.refl hI I₀))).trans hI
    (LayerReading.isMatched_tensorId hI circle circle)) L rfl).whiskerRight M₀
  have right := ((((r1.trans r2).trans r3).whiskerLeft P₀).trans r4).trans r5
  have key := left.move_eq ((congrArg (fun a => (ribbonReading D h).Matches a L _) ?law).mpr right)
  case law =>
    clear left right l1 l2 l3 l4 l5 l6 l7 l8 c1 c2 r1 r2 r3 r4 r5
    unfold Pseudomonoid.TriangleLaw at ht
    dsimp only [Sentence.eval, Word.eval, generatorValue, letterValue, RI, M₀, K₀, I₀, A₀, A₁, P₀,
      X₀, E₀]
    have r₁ : ∀ {a a' a'' : N.carrier} (f : a ⟶ a') (g : a' ⟶ a'') (c : N.carrier),
        (compTensorRight f g c).hom = (N.monoidal.tensorCompRight f g c).inv := fun _ _ _ => rfl
    have r₂ : ∀ {a a' a'' : N.carrier} (c : N.carrier) (f : a ⟶ a') (g : a' ⟶ a''),
        (compTensorLeft c f g).hom = (N.monoidal.tensorCompLeft c f g).inv := fun _ _ _ => rfl
    rw [r₁, r₂]
    simp only [Iso.symm_hom]
    simp only [Iso.trans_hom, Iso.symm_hom] at ht
    have hm : (middleUnit D.obj D.obj).hom =
        tensorHom (Canon.SymmetricMonoidalBicategoryData.rightUnitor D.obj).hom (𝟙 D.obj) ◁
          (N.monoidal.twoUnitors.middleApp D.obj D.obj).hom ≫
        ((compTensorRight (Canon.SymmetricMonoidalBicategoryData.rightUnitor D.obj).hom
          (Canon.SymmetricMonoidalBicategoryData.rightUnitor D.obj).inv D.obj ≪≫
          tensorIso (Canon.SymmetricMonoidalBicategoryData.rightUnitor D.obj).unit.symm
            (Iso.refl (𝟙 D.obj))) ≪≫ tensorId D.obj D.obj).hom := by
      change (SymMonBicat.middleUnitorIso N D.obj D.obj).hom = _
      unfold SymMonBicat.middleUnitorIso
      simp only [Iso.trans_hom, whiskerLeftIso_hom]
      congr 1
      simp only [Category.assoc]
      refine congrArg₂ CategoryStruct.comp rfl ?_
      rw [← Category.assoc]
      refine congrArg₂ CategoryStruct.comp ?_ rfl
      refine Eq.trans ?_ (Canon.HomFunctor.tensorHom₂_comp _ _ _ _)
      exact congrArg₂ tensorHom₂ (Category.id_comp _).symm (Category.comp_id _).symm
    rw [hm]
    exact triangle_behind (p := tensorHom
      (Canon.SymmetricMonoidalBicategoryData.rightUnitor D.obj).hom (𝟙 D.obj)) _ _ _ _ _ _ _ _ ht
  dsimp only [Layers.evalAppend, eqToHom_refl, LayerReading.layers, Word.liftLayers, Word.flatten,
    generatorReading, pantsReading, cupReading, Layers.append, Layers.lift, Layers.eval,
    Word.liftCell, pathValue, eqToHom, Eq.mpr, RI, M₀, K₀, I₀, A₀, A₁, P₀, X₀, E₀] at key
  dsimp only [Layers.eval, Layers.lift, Word.liftCell, pathValue]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
    Iso.symm_inv, Canon.HomFunctor.tensorHom₂_id,
    Category.id_comp, Category.comp_id, Iso.hom_inv_id, whiskerLeft_id,
    id_whiskerRight] at key ⊢
  calc _ = _ := by bicategory
    _ = _ := key
    _ = _ := by bicategory

end BordismPresentation.Push
