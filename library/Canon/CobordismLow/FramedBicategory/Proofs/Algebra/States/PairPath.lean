import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Agrees
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Related
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Robust
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.SwapSlides

/-!
# An inserted pair pulled through a path

A path followed by the insertion at the head is the insertion followed by the path behind the two
letters, naturally in cells of paths and compatibly with layers in front.

## Main definitions

* `CobordismLow.pairPath`: the comparison.

## Main results

* `CobordismLow.pairPath_nil`, `CobordismLow.pairPath_cons`, `CobordismLow.pairPath_natural`.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad.PathReading

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {G : List O → List O → Type o}
  (hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L'))
  (d : unit ⟶ tensorObj (obj a) (obj b)) {L L' L'' : List O}

/-- A square through one layer and one path. -/
theorem square_step {B : Type u} [Bicategory.{w, v} B] {x y z x' y' z' : B} {f : x ⟶ y}
    {h : y ⟶ z} {P : x ⟶ x'} {P' : y ⟶ y'} {P'' : z ⟶ z'} {f' : x' ⟶ y'} {h' k' : y' ⟶ z'}
    {fh' : x' ⟶ z'} (N : f ≫ P' ≅ P ≫ f') (N' : h ≫ P'' ≅ P' ≫ h') (T : f' ≫ h' ≅ fh')
    (J : k' ≅ h') :
    ((BicatSquare.changeSides (Iso.refl _) T
          (BicatSquare.comp (u := P) (v := P') (N : BicatSquare P P' f f')
            (N' : BicatSquare P' P'' h h'))) ≪≫
        whiskerLeftIso P (whiskerLeftIso f' J ≪≫ T).symm).hom =
      (α_ _ _ _).hom ≫ f ◁ (N' ≪≫ whiskerLeftIso P' J.symm).hom ≫ (α_ _ _ _).inv ≫
        N.hom ▷ k' ≫ (α_ _ _ _).hom := by
  simp [BicatSquare.changeSides, BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
  calc
    _ = f ◁ N'.hom ⊗≫ (N.hom ▷ h' ≫ (P ≫ f') ◁ J.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Two letters in front of a layer and a path are two letters in front of the path and then of
the layer. -/
theorem liftTwiceIso_cons_tensorComp (g : Layer G L L') (q : Layers G L' L'') :
    liftTwiceIso (obj := obj) (layerHom := hom) a b (.cons g q) =
      whiskerLeftIso _ (liftTwiceIso (obj := obj) (layerHom := hom) a b q) ≪≫
        (tensorComp (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) (g.eval obj hom)) (𝟙 (obj a))
            (tensorHom (𝟙 (obj b)) (q.eval obj hom)) ≪≫
          tensorIso (λ_ (𝟙 (obj a))) (compTensorLeft (obj b) _ _)) := by
  rw [← compTensorLeft_eq]
  exact liftTwiceIso_cons a b g q

/-- An inserted pair is pulled through a path. -/
def pairPath (q : Layers G L L') :
    q.eval obj hom ≫ coevHead d (nest obj L') ≅
      coevHead d (nest obj L) ≫ ((q.lift b).lift a).eval obj hom :=
  coevHeadNat d (q.eval obj hom) ≪≫
    whiskerLeftIso _ (liftTwiceIso (obj := obj) (layerHom := hom) a b q).symm

/-- Pulling a pair through the empty path is no change. -/
theorem pairPath_nil (L : List O) :
    (pairPath hom d (.nil L)).hom = (λ_ _).hom ≫ (ρ_ _).inv := by
  have e : liftTwiceIso (obj := obj) (layerHom := hom) a b (.nil L : Layers G L L) =
      (tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
        tensorId (obj a) (tensorObj (obj b) (nest obj L))).symm := rfl
  simp only [pairPath, coevHeadNat_id, e]
  generalize coevHead d (nest obj L) = P, tensorIso (Iso.refl (𝟙 (obj a)))
    (tensorId (obj b) (nest obj L)) ≪≫ tensorId (obj a) (tensorObj (obj b) (nest obj L)) = T
  simp [BicatSquare.changeSides, BicatSquare.idSides, whiskerLeftIso, whiskerRightIso]

/-- Pulling a pair through a layer and a path is pulling it through the path and then the
layer. -/
theorem pairPath_cons (g : Layer G L L') (q : Layers G L' L'') :
    (pairPath hom d (.cons g q)).hom =
      (α_ _ _ _).hom ≫ g.eval obj hom ◁ (pairPath hom d q).hom ≫ (α_ _ _ _).inv ≫
        (coevHeadNat d (g.eval obj hom)).hom ▷ ((q.lift b).lift a).eval obj hom ≫
          (α_ _ _ _).hom := by
  simp only [pairPath, coevHeadNat_comp]
  rw [liftTwiceIso_cons_tensorComp]
  exact square_step _ _ _ _

/-- Pulling a pair through a path is natural in cells of paths. -/
theorem pairPath_natural {q q' : Layers G L L'} (m : q.eval obj hom ≅ q'.eval obj hom) :
    m.hom ▷ coevHead d (nest obj L') ≫ (pairPath hom d q').hom =
      (pairPath hom d q).hom ≫ coevHead d (nest obj L) ◁
        (Layers.liftIso obj hom a (Layers.liftIso obj hom b m)).hom := by
  have h := coevHeadNat_natural d m.hom
  simp only [BicatSquare.IsNatural] at h
  simp only [pairPath, Iso.trans_hom, whiskerLeftIso_hom, reassoc_of% h, Category.assoc]
  simp only [← Bicategory.whiskerLeft_comp, liftTwiceIso, Layers.liftIso, Iso.trans_hom,
    Iso.symm_hom]
  congr 2
  simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv]
  erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
  simp

end CobordismLow
