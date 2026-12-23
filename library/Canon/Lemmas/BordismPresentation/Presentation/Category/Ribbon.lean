/-
The twist of the category of a modular object is a ribbon structure.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Data
import Canon.TensorCat.Ribbon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The Ribbon relation gives a ribbon structure

* `CategoryOfModularObject.isRibbon_of_ribbonLaw`: if the cap sees no difference between the
  twist on the first and on the second factor, a twist is compatible with duals.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace CategoryOfModularObject

open FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  (K : V.BraidedCells A) {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adje : K.e.functor ⊣ cap.functor) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  (h : Bicategory.whiskerRight (Bicategory.tensorMap₂ V.monoidal.tensor (twistCell θ).hom
      (𝟙 (𝟙 A))) (K.m ≫ cap) =
    Bicategory.whiskerRight (Bicategory.tensorMap₂ V.monoidal.tensor (𝟙 (𝟙 A))
      (twistCell θ).hom) (K.m ≫ cap))

include adje h in
/-- Under the Ribbon relation the twist passes from the first to the second factor of a product
under a morphism out of the unit object. -/
theorem comp_twist_whiskerRight_of_ribbonLaw {x y : A.carrier} (q : 𝟙_ A.carrier ⟶ x ⊗ y) :
    q ≫ θ.hom.app x ▷ y = q ≫ x ◁ θ.hom.app y := by
  have h0 := congrArg (fun η => NatTrans.app η (V.box.pure x y)) h
  have h1 : cap.functor.map (K.m.functor.map (NatTrans.app (V.monoidal.tensor.map₂
        ((twistCell θ).hom ×ₘ 𝟙 (𝟙 A))) (V.box.pure x y))) =
      cap.functor.map (K.m.functor.map (NatTrans.app (V.monoidal.tensor.map₂
        (𝟙 (𝟙 A) ×ₘ (twistCell θ).hom)) (V.box.pure x y))) := h0
  rw [app_map₂_pure, app_map₂_pure] at h1
  simp only [Functor.map_comp] at h1
  have h2 : cap.functor.map (K.mulMap (θ.hom.app x) (𝟙 y)) =
      cap.functor.map (K.mulMap (𝟙 x) (θ.hom.app y)) :=
    (cancel_mono (cap.functor.map (K.m.functor.map (V.box.mapPure (𝟙 A) (𝟙 A) x y).inv))).1
      ((cancel_epi (cap.functor.map (K.m.functor.map (V.box.mapPure (𝟙 A) (𝟙 A) x y).hom))).1 h1)
  have h3 : adje.homEquiv _ _ ((K.ν.inv ≫ q ≫ (K.μ x y).hom) ≫ K.mulMap (θ.hom.app x) (𝟙 y)) =
      adje.homEquiv _ _ ((K.ν.inv ≫ q ≫ (K.μ x y).hom) ≫ K.mulMap (𝟙 x) (θ.hom.app y)) := by
    simp only [Adjunction.homEquiv_naturality_right, h2]
  have h4 := (adje.homEquiv _ _).injective h3
  simp only [K.mulMap_eq, tensorHom_id, id_tensorHom, Category.assoc,
    Iso.hom_inv_id_assoc] at h4
  rw [cancel_epi K.ν.inv, ← Category.assoc, ← Category.assoc] at h4
  exact (cancel_mono (K.μ x y).hom).1 h4

include K adje h in
/-- A twist with the Ribbon relation is a ribbon structure. -/
theorem isRibbon_of_ribbonLaw [RightRigidCategory A.carrier] (hθ : TensorCat.IsTwist θ) :
    TensorCat.IsRibbon θ := by
  refine ⟨hθ, fun X => ?_⟩
  intro f
  have h1 : η_ X (Xᘁ : A.carrier) ≫ X ◁ rightAdjointMate f =
      η_ X (Xᘁ : A.carrier) ≫ X ◁ θ.hom.app (Xᘁ : A.carrier) :=
    (coevaluation_comp_rightAdjointMate f).trans
      (comp_twist_whiskerRight_of_ribbonLaw K adje h (η_ X (Xᘁ : A.carrier)))
  have key : ∀ g : (Xᘁ : A.carrier) ⟶ (Xᘁ : A.carrier),
      g = (ρ_ _).inv ≫ (Xᘁ : A.carrier) ◁ (η_ X (Xᘁ : A.carrier) ≫ X ◁ g) ≫
        (α_ _ _ _).inv ≫ ε_ X (Xᘁ : A.carrier) ▷ (Xᘁ : A.carrier) ≫ (λ_ _).hom := by
    intro g
    symm
    calc _ = 𝟙 _ ⊗≫ (Xᘁ : A.carrier) ◁ η_ X (Xᘁ : A.carrier) ⊗≫
          (((Xᘁ : A.carrier) ⊗ X) ◁ g ≫ ε_ X (Xᘁ : A.carrier) ▷ (Xᘁ : A.carrier)) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((Xᘁ : A.carrier) ◁ η_ X (Xᘁ : A.carrier) ⊗≫
          ε_ X (Xᘁ : A.carrier) ▷ (Xᘁ : A.carrier)) ⊗≫ g ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = g := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [key (rightAdjointMate f), key (θ.hom.app (Xᘁ : A.carrier)), h1]

end CategoryOfModularObject

end BordismPresentation
