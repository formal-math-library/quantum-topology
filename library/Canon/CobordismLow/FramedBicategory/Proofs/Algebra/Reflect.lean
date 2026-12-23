/-
Reflection of compatibility through an inserted coevaluation.
-/
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Reflect

/-!
# Reflecting compatibility through a coevaluation in front

Let `X : v ⟶ x ⊗ w` and `k : w ⊗ z ⟶ 1` be such that applying `X` and then folding `w` and `z`
by `k` is invertible up to invertible 2-cells. A 2-morphism out of `x` of a presented bicategory
commutes with given squares as soon as its product with `w`, preceded by `X`, does.

## Main results

* `CobordismLow.isSquareCompatible_of_whiskerLeft_tensor`: a 2-morphism is compatible when its
  product with `w`, preceded by `X`, is.
-/

universe w₀ v₀ u u'

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalComputad
open Canon.SymmetricMonoidalPresentation.Free Canon.SymmetricMonoidalPresentation.Free.Components

namespace CobordismLow

variable {P : SymmetricMonoidalPresentation.{u}}

/-- The 1-morphism removing `w ⊗ z` behind `x` by the pairing `k`. -/
abbrev removal {w z : P.Free} (k : tensorObj w z ⟶ unit) (x : P.Free) :
    tensorObj (tensorObj x w) z ⟶ x :=
  (SymmetricMonoidalBicategoryData.associator x w z).hom ≫ tensorHom (𝟙 x) k ≫
    (SymmetricMonoidalBicategoryData.rightUnitor x).inv

/-- The square removing `w ⊗ z` behind a 1-morphism. -/
abbrev removeSquare {x y w z : P.Free} (k : tensorObj w z ⟶ unit) (f : x ⟶ y) :
    BicatSquare (removal k x) (removal k y) (tensorHom (tensorHom f (𝟙 w)) (𝟙 z)) f :=
  BicatSquare.paste (associatorNat f (𝟙 w) (𝟙 z)) (BicatSquare.paste
    (BicatSquare.changeSides (tensorIso (Iso.refl f) (tensorId w z).symm) (Iso.refl _)
      (BicatSquare.tensor (BicatSquare.id f) (BicatSquare.idSides k)))
    (rightUnitorNat f).mate)

/-- Removing `w ⊗ z` is natural. -/
theorem isNatural_removeSquare {x y w z : P.Free} (k : tensorObj w z ⟶ unit) {f g : x ⟶ y}
    (η : f ⟶ g) :
    BicatSquare.IsNatural (removeSquare k f) (removeSquare k g)
      (tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 w))) (𝟙 (𝟙 z))) η := by
  have h₁ : BicatSquare.IsNatural (associatorNat f (𝟙 w) (𝟙 z)) (associatorNat g (𝟙 w) (𝟙 z))
      (tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 w))) (𝟙 (𝟙 z)))
      (tensorHom₂ η (tensorHom₂ (𝟙 (𝟙 w)) (𝟙 (𝟙 z)))) :=
    SymmetricMonoidalBicategory.isTransformation.associatorNat_natural η (𝟙 (𝟙 w)) (𝟙 (𝟙 z))
  have h₂ : BicatSquare.IsNatural
      (BicatSquare.changeSides (tensorIso (Iso.refl f) (tensorId w z).symm) (Iso.refl _)
        (BicatSquare.tensor (BicatSquare.id f) (BicatSquare.idSides k)))
      (BicatSquare.changeSides (tensorIso (Iso.refl g) (tensorId w z).symm) (Iso.refl _)
        (BicatSquare.tensor (BicatSquare.id g) (BicatSquare.idSides k)))
      (tensorHom₂ η (tensorHom₂ (𝟙 (𝟙 w)) (𝟙 (𝟙 z)))) (tensorHom₂ η (𝟙 (𝟙 unit))) := by
    refine ((BicatSquare.isNatural_id η).tensor
      (BicatSquare.isNatural_refl (BicatSquare.idSides k))).changeSides ?_ (by simp)
    change tensorHom₂ (𝟙 f) (tensorId w z).inv ≫ tensorHom₂ η (tensorHom₂ (𝟙 (𝟙 w)) (𝟙 (𝟙 z))) =
      tensorHom₂ η (𝟙 (𝟙 (tensorObj w z))) ≫ tensorHom₂ (𝟙 g) (tensorId w z).inv
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp, HomFunctor.tensorHom₂_id]
    simp
  have h₃ : BicatSquare.IsNatural (rightUnitorNat f).mate (rightUnitorNat g).mate
      (tensorHom₂ η (𝟙 (𝟙 unit))) η :=
    BicatSquare.mate_natural _ _ _ _
      (SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_natural η)
  exact h₁.paste (h₂.paste h₃)

variable {C : Type u'} [Bicategory.{w₀, v₀} C] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism P.Free C}
  {D : Components H.toSymmetricMonoidalHomomorphismData K.toSymmetricMonoidalHomomorphismData}
  {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), D.SquareAt (ofHom f)}

set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- A 2-morphism is compatible when its product with `w`, preceded by `X`, is. -/
theorem isSquareCompatible_of_whiskerLeft_tensor {x y w z v : P.Free} {f g : x ⟶ y} {η : f ⟶ g}
    (k : tensorObj w z ⟶ unit) (X : v ⟶ tensorObj x w) {k₀ : x ⟶ tensorObj v z}
    (i : WeakInverse (tensorHom X (𝟙 z) ≫ removal k x) k₀)
    (h : D.IsSquareCompatible σ (X ◁ tensorHom₂ η (𝟙 (𝟙 w)))) :
    D.IsSquareCompatible σ η := by
  have e := tensor.map₂_whisker_left (X ×ₘ 𝟙 z) (g := (tensorHom f (𝟙 w)) ×ₘ (𝟙 z))
    (h := (tensorHom g (𝟙 w)) ×ₘ (𝟙 z)) (tensorHom₂ η (𝟙 (𝟙 w)), 𝟙 (𝟙 z))
  change tensorHom₂ (X ◁ tensorHom₂ η (𝟙 (𝟙 w))) (𝟙 z ◁ 𝟙 (𝟙 z)) = _ at e
  have : D.IsSquareCompatible σ (tensorHom₂ (X ◁ tensorHom₂ η (𝟙 (𝟙 w))) (𝟙 z ◁ 𝟙 (𝟙 z))) :=
    inferInstance
  have h₁ := (congrArg (D.IsSquareCompatible σ) e).mp this
  change D.IsSquareCompatible σ
    ((tensor.mapComp (X ×ₘ 𝟙 z) ((tensorHom f (𝟙 w)) ×ₘ (𝟙 z))).hom ≫
      tensorHom X (𝟙 z) ◁ tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 w))) (𝟙 (𝟙 z)) ≫
        (tensor.mapComp (X ×ₘ 𝟙 z) ((tensorHom g (𝟙 w)) ×ₘ (𝟙 z))).inv) at h₁
  rw [IsSquareCompatible.comp_left_iff, IsSquareCompatible.comp_right_iff] at h₁
  have hn : tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 w))) (𝟙 (𝟙 z)) ▷ removal k y ≫
      (removeSquare k g).hom = (removeSquare k f).hom ≫ removal k x ◁ η :=
    isNatural_removeSquare k η
  refine IsSquareCompatible.of_whiskerLeft i ?_
  rw [comp_whiskerLeft, IsSquareCompatible.comp_left_iff, IsSquareCompatible.comp_right_iff]
  rw [← Iso.inv_comp_eq] at hn
  rw [← hn]
  have e' : ∀ {a b c d : P.Free} (X : a ⟶ b) {p q : b ⟶ c} (ζ : p ⟶ q) (k : c ⟶ d),
      X ◁ ζ ▷ k = (α_ X p k).inv ≫ (X ◁ ζ) ▷ k ≫ (α_ X q k).hom :=
    fun _ _ _ _ _ => by simp
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, e']
  have := h₁
  infer_instance

end CobordismLow
