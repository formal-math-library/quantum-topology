/-
The homomorphism of a model at the tautological pseudomonoid.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.BordismPresentation.Presentation.Classification.FreeModel
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Pseudomonoid

/-!
# The homomorphism of a model at the tautological pseudomonoid

On the objects and 1-morphisms of the tautological pseudomonoid the homomorphism given by a model
`φ` takes the values of `φ` by definition and its constraint cells are those of the identity; on
the 2-cells it takes the values of `φ` by `CarriesComposites`. So, followed by any homomorphism, it makes
of the tautological pseudomonoid what the identity followed by that homomorphism makes of the
pseudomonoid of `φ`.

* `BordismPresentation.Classification.cells_homomorphism_comp`: this, for every property of the
  cells of an image.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Classification

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

set_option maxHeartbeats 4000000 in
-- The composite is unfolded at the cells of the tautological model.
/-- A property holds of the cells and of a loop `w₀` of the image of the tautological pseudomonoid
under the homomorphism of a model `φ` followed by `K` exactly when it holds of those of the image
of the pseudomonoid of `φ`, with the value of `w₀`, under the identity followed by `K`. -/
theorem cells_homomorphism_comp {S : ParagraphRelation.{u}} (hS : RefinesModular S)
    (φ : (refinedPresentation S).Model M)
    (K : SymmetricMonoidalHomomorphism M M')
    (R : ∀ (A : M'.carrier) (m : M'.monoidal.tensorObj A A ⟶ A)
      (e : M'.monoidal.tensorUnit.unit ⟶ A),
      (M'.monoidal.tensorHom m (𝟙 A) ≫ m ≅
        M'.monoidal.assocApp A A A ≫ M'.monoidal.tensorHom (𝟙 A) m ≫ m) →
      (M'.monoidal.tensorHom e (𝟙 A) ≫ m ≅ M'.monoidal.tensorUnit.lApp A) →
      (M'.monoidal.tensorHom (𝟙 A) e ≫ m ≅ M'.monoidal.tensorUnit.rApp A) →
      (m ≅ M'.symmetric.braiding.bApp A A ≫ m) → (𝟙 A ≅ 𝟙 A) → (𝟙 A ≅ 𝟙 A) → Prop)
    (w₀ : 𝟙 (refinedData hS (refinedPresentation S).freeModel).obj ≅
      𝟙 (refinedData hS (refinedPresentation S).freeModel).obj) :
    let P := refinedPresentation.{u} S
    let H := ((freeCoordinates P).homomorphism φ).comp K
    let H' := (SymMonBicat.idHom M).comp K
    R _ _ _ (H.mapAssoc (pseudomonoidOfRefined hS P.freeModel))
        (H.mapLeftUnit (pseudomonoidOfRefined hS P.freeModel))
        (H.mapRightUnit (pseudomonoidOfRefined hS P.freeModel))
        (H.mapBraid (refinedData hS P.freeModel).braid)
        (H.mapTwist (refinedData hS P.freeModel).twist) (H.mapTwist w₀) ↔
      R _ _ _ (H'.mapAssoc (pseudomonoidOfRefined hS φ))
        (H'.mapLeftUnit (pseudomonoidOfRefined hS φ))
        (H'.mapRightUnit (pseudomonoidOfRefined hS φ)) (H'.mapBraid (refinedData hS φ).braid)
        (H'.mapTwist (refinedData hS φ).twist)
        (H'.mapTwist (show 𝟙 (refinedData hS φ).obj ≅ 𝟙 (refinedData hS φ).obj from
          ((freeCoordinates P).homomorphism φ).map₂Iso w₀)) := by
  intro P H H'
  let G := ((freeCoordinates P).homomorphism φ).toPseudofunctor
  let D := refinedData hS φ
  have h := carriesTo_freeCoordinates P φ
  have hα : G.map₂Iso (refinedData hS P.freeModel).assoc = D.assoc :=
    Iso.ext (eq_of_heq (h.paragraph (.ofGen RibbonGen₂.alpha)))
  have hl : G.map₂Iso (refinedData hS P.freeModel).leftUnit = D.leftUnit :=
    Iso.ext (eq_of_heq (h.paragraph (.ofGen RibbonGen₂.lam)))
  have hr : G.map₂Iso (refinedData hS P.freeModel).rightUnit = D.rightUnit :=
    Iso.ext (eq_of_heq (h.paragraph (.ofGen RibbonGen₂.rho)))
  have hb : G.map₂Iso (refinedData hS P.freeModel).braid = D.braid :=
    Iso.ext (eq_of_heq (h.paragraph (.ofGen RibbonGen₂.beta)))
  have ht : G.map₂Iso (refinedData hS P.freeModel).twist = D.twist :=
    Iso.ext (eq_of_heq (h.paragraph (.ofGen RibbonGen₂.theta)))
  let w : 𝟙 D.obj ≅ 𝟙 D.obj := G.map₂Iso w₀
  -- cells equal to those of `φ` give the same image
  have key : ∀ (α' : M.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≅
        M.monoidal.assocApp D.obj D.obj D.obj ≫ M.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul)
      (l' : M.monoidal.tensorHom D.unit (𝟙 D.obj) ≫ D.mul ≅ M.monoidal.tensorUnit.lApp D.obj)
      (r' : M.monoidal.tensorHom (𝟙 D.obj) D.unit ≫ D.mul ≅ M.monoidal.tensorUnit.rApp D.obj)
      (b' : D.mul ≅ M.symmetric.braiding.bApp D.obj D.obj ≫ D.mul) (t' : 𝟙 D.obj ≅ 𝟙 D.obj)
      (eα : α' = D.assoc) (el : l' = D.leftUnit) (er : r' = D.rightUnit) (eb : b' = D.braid)
      (et : t' = D.twist),
      let Q : Pseudomonoid M.monoidal :=
        { pseudomonoidOfRefined hS φ with
          assoc := α'
          leftUnit := l'
          rightUnit := r'
          pentagon := eα ▸ (pseudomonoidOfRefined hS φ).pentagon
          triangle := eα ▸ el ▸ er ▸ (pseudomonoidOfRefined hS φ).triangle }
      R _ _ _ (H'.mapAssoc Q) (H'.mapLeftUnit Q) (H'.mapRightUnit Q) (H'.mapBraid b')
          (H'.mapTwist t') (H'.mapTwist w) ↔
        R _ _ _ (H'.mapAssoc (pseudomonoidOfRefined hS φ))
          (H'.mapLeftUnit (pseudomonoidOfRefined hS φ))
          (H'.mapRightUnit (pseudomonoidOfRefined hS φ)) (H'.mapBraid D.braid)
          (H'.mapTwist D.twist) (H'.mapTwist w) := by
    rintro _ _ _ _ _ rfl rfl rfl rfl rfl
    exact Iff.rfl
  exact Iff.trans Iff.rfl (key _ _ _ _ _ hα hl hr hb ht)

end BordismPresentation.Classification
