/-
The Ribbon relation of the modular object of a category.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Data
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.PartialTrace

/-!
# The Ribbon relation

* `ModularObjectOfCategory.ribbonLaw_of_comp_whiskerRight`: the cap sees no difference between an
  automorphism of the identity on the first and on the second factor of a product, once that
  automorphism passes a morphism out of the unit object from one factor to the other.
* `ModularObjectOfCategory.ribbonLaw`: this holds for the twist of a ribbon structure.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace ModularObjectOfCategory

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)
  (hθ : ∀ {x y : A.carrier} (q : 𝟙_ A.carrier ⟶ x ⊗ y),
    q ≫ θ.hom.app x ▷ y = q ≫ x ◁ θ.hom.app y)

include hθ adje in
/-- The cap takes the twist on the first factor of a product to the twist on the second. -/
theorem map_cap_twist (x y : A) :
    cap.functor.map (K.mulMap (θ.hom.app x) (𝟙 y)) =
      cap.functor.map (K.mulMap (𝟙 x) (θ.hom.app y)) := by
  have key : ∀ p : V.unitObj ⟶ cap.functor.obj (K.mul x y),
      p ≫ cap.functor.map (K.mulMap (θ.hom.app x) (𝟙 y)) =
        p ≫ cap.functor.map (K.mulMap (𝟙 x) (θ.hom.app y)) := by
    intro p
    refine (adje.homEquiv _ _).symm.injective ?_
    rw [adje.homEquiv_naturality_right_symm, adje.homEquiv_naturality_right_symm]
    generalize (adje.homEquiv V.unitObj (K.mul x y)).symm p = r
    obtain ⟨q, rfl⟩ : ∃ q : 𝟙_ A.carrier ⟶ x ⊗ y, K.ν.inv ≫ q ≫ (K.μ x y).hom = r :=
      ⟨K.ν.hom ≫ r ≫ (K.μ x y).inv, by simp⟩
    simp only [K.mulMap_eq, tensorHom_id, id_tensorHom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% (hθ q)]
    rfl
  obtain ⟨n, j, π, ι, h⟩ := V.generates_unitObj (cap.functor.obj (K.mul x y))
  have ext : ∀ f g : cap.functor.obj (K.mul x y) ⟶ cap.functor.obj (K.mul x y),
      (∀ p : V.unitObj ⟶ cap.functor.obj (K.mul x y), p ≫ f = p ≫ g) → f = g := fun f g hfg => by
    rw [← Category.id_comp f, ← Category.id_comp g, ← h, Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, Category.assoc, hfg]
  exact ext _ _ key

include hθ in
/-- The Ribbon relation holds for an automorphism which passes from one factor to the other. -/
theorem ribbonLaw_of_comp_whiskerRight : (data K θ adjm adje tA t₂ t₁).RibbonLaw := by
  have h : Bicategory.whiskerRight (Bicategory.tensorMap₂ V.monoidal.tensor (twistCell θ).hom
      (𝟙 (𝟙 A))) (K.m ≫ cap) =
    Bicategory.whiskerRight (Bicategory.tensorMap₂ V.monoidal.tensor (𝟙 (𝟙 A))
      (twistCell θ).hom) (K.m ≫ cap) := by
    refine V.box.generates_pure.natTrans_ext fun p => ?_
    rw [app_whiskerRight, app_whiskerRight]
    change cap.functor.map (K.m.functor.map (NatTrans.app (V.monoidal.tensor.map₂
        ((twistCell θ).hom ×ₘ 𝟙 (𝟙 A))) (V.box.pure p.1 p.2))) =
      cap.functor.map (K.m.functor.map (NatTrans.app (V.monoidal.tensor.map₂
        (𝟙 (𝟙 A) ×ₘ (twistCell θ).hom)) (V.box.pure p.1 p.2)))
    rw [app_map₂_pure, app_map₂_pure]
    simp only [Functor.map_comp]
    exact congrArg (fun t => _ ≫ t ≫ _) (map_cap_twist K θ adje hθ p.1 p.2)
  exact h

omit hθ in
/-- The Ribbon relation holds for the twist of a ribbon structure. -/
theorem ribbonLaw [RightRigidCategory A] (hR : TensorCat.IsRibbon θ) :
    (data K θ adjm adje tA t₂ t₁).RibbonLaw :=
  ribbonLaw_of_comp_whiskerRight K θ adjm adje tA t₂ t₁
    fun q => RibbonTraces.comp_twist_whiskerRight hR q

end ModularObjectOfCategory

end BordismPresentation
