/-
Central endomorphisms of the unit objects of central algebras and of their composites.
-/
import Canon.Lemmas.BraidedDualizability.UnitEnd
import Canon.PrTensor.Central

/-!
# Central endomorphisms of units of central algebras

* `BraidedDualizability.isCentralUnitEnd_f`: an endomorphism of the unit of the Drinfeld centre
  is a central endomorphism of the unit.
* `BraidedDualizability.isCentralUnitEnd_composite`: in a composite of central algebras a pair
  of central endomorphisms of the units gives a central one.
* `BraidedDualizability.unitEndMap_comp_forget`: endomorphisms of units carried into the
  centre and then forgotten.
* `BraidedDualizability.unitEndMap_sub_smul_of_linear_left` (`_right`): a monoidal
  functor takes `r - c • 𝟙` to the image of `r` minus `c • 𝟙` when it is linear.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

/-- An endomorphism of the unit object of the Drinfeld centre is a central endomorphism of the
unit object: it commutes with the half-braidings of the unit, the unitors. -/
theorem isCentralUnitEnd_f {C : Type*} [Category C] [MonoidalCategory C]
    (r : 𝟙_ (Center C) ⟶ 𝟙_ (Center C)) : IsCentralUnitEnd (C := C) r.f := by
  intro x
  have h : (r.f ▷ x) ≫ (λ_ x).hom ≫ (ρ_ x).inv =
      ((λ_ x).hom ≫ (ρ_ x).inv) ≫ (x ◁ r.f) := r.comm x
  change (λ_ x).inv ≫ r.f ▷ x ≫ (λ_ x).hom = (ρ_ x).inv ≫ x ◁ r.f ≫ (ρ_ x).hom
  rw [Iso.inv_comp_eq, ← cancel_mono (ρ_ x).inv]
  refine (Category.assoc _ _ _).trans (h.trans ?_)
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  rfl

/-- The endomorphism of the unit that a functor into the Drinfeld centre makes of one, and
then forgets, is the one made by the composite with the forgetful functor. -/
theorem unitEndMap_comp_forget {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] (F : C ⥤ Center D) [F.Monoidal] (s : 𝟙_ C ⟶ 𝟙_ C) :
    unitEndMap (F ⋙ Center.forget D) s = (unitEndMap F s).f := by
  change (𝟙 (𝟙_ D) ≫ (ε F).f) ≫ (F.map s).f ≫ (η F).f ≫ 𝟙 _ = (ε F).f ≫ (F.map s).f ≫ (η F).f
  erw [Category.id_comp, Category.comp_id]
  rfl

variable {k : Type u} [Field k]

section Linear

variable {C D E : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D] [Category.{u} E] [MonoidalCategory E] [Preadditive E] [Linear k E]

/-- A monoidal functor of two variables that is linear in the first takes `r - c • 𝟙` there to
the image of `r` minus `c • 𝟙`. -/
theorem unitEndMap_sub_smul_of_linear_left [Preadditive C] [Linear k C] (F : C × D ⥤ E) [F.Monoidal]
    (hF : IsCocontinuousLinear k ((Functor.curry.obj F).flip.obj (𝟙_ D)))
    (r : 𝟙_ C ⟶ 𝟙_ C) (c : k) :
    unitEndMap F (Prod.mkHom (r - c • 𝟙 _) (𝟙 (𝟙_ D))) =
      unitEndMap F (Prod.mkHom r (𝟙 (𝟙_ D))) - c • 𝟙 _ := by
  have := hF.1
  have := hF.2.1
  have h : F.map (Prod.mkHom (r - c • 𝟙 _) (𝟙 (𝟙_ D))) =
      F.map (Prod.mkHom r (𝟙 (𝟙_ D))) - c • 𝟙 (F.obj (𝟙_ (C × D))) := by
    have h1 := ((Functor.curry.obj F).flip.obj (𝟙_ D)).map_sub (f := r) (g := c • 𝟙 _)
    have h2 := ((Functor.curry.obj F).flip.obj (𝟙_ D)).map_smul c (𝟙 (𝟙_ C))
    rw [h2, CategoryTheory.Functor.map_id] at h1
    exact h1
  simp only [unitEndMap, h, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]

/-- A monoidal functor of two variables that is linear in the second takes `r - c • 𝟙` there to
the image of `r` minus `c • 𝟙`. -/
theorem unitEndMap_sub_smul_of_linear_right [Preadditive D] [Linear k D]
    (F : C × D ⥤ E) [F.Monoidal]
    (hF : IsCocontinuousLinear k ((Functor.curry.obj F).obj (𝟙_ C)))
    (r : 𝟙_ D ⟶ 𝟙_ D) (c : k) :
    unitEndMap F (Prod.mkHom (𝟙 (𝟙_ C)) (r - c • 𝟙 _)) =
      unitEndMap F (Prod.mkHom (𝟙 (𝟙_ C)) r) - c • 𝟙 _ := by
  have := hF.1
  have := hF.2.1
  have h : F.map (Prod.mkHom (𝟙 (𝟙_ C)) (r - c • 𝟙 _)) =
      F.map (Prod.mkHom (𝟙 (𝟙_ C)) r) - c • 𝟙 (F.obj (𝟙_ (C × D))) := by
    have h1 := ((Functor.curry.obj F).obj (𝟙_ C)).map_sub (f := r) (g := c • 𝟙 _)
    have h2 := ((Functor.curry.obj F).obj (𝟙_ C)).map_smul c (𝟙 (𝟙_ D))
    rw [h2, CategoryTheory.Functor.map_id] at h1
    exact h1
  simp only [unitEndMap, h, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]

end Linear

section Comp

variable {C D E : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  [Category E] [MonoidalCategory E]

/-- The endomorphism of the unit made of a product in the second variable. -/
theorem unitEndMap_mkHom_id_comp (F : C × D ⥤ E) [F.Monoidal] (r r' : 𝟙_ D ⟶ 𝟙_ D) :
    unitEndMap F (Prod.mkHom (𝟙 (𝟙_ C)) (r ≫ r')) =
      unitEndMap F (Prod.mkHom (𝟙 (𝟙_ C)) r) ≫ unitEndMap F (Prod.mkHom (𝟙 (𝟙_ C)) r') := by
  rw [← TensorCat.unitEndMap_comp]
  exact congrArg (unitEndMap F) (Prod.ext (Category.id_comp _).symm rfl)

/-- The endomorphism of the unit made of a product in the first variable. -/
theorem unitEndMap_mkHom_comp_id (F : C × D ⥤ E) [F.Monoidal] (r r' : 𝟙_ C ⟶ 𝟙_ C) :
    unitEndMap F (Prod.mkHom (r ≫ r') (𝟙 (𝟙_ D))) =
      unitEndMap F (Prod.mkHom r (𝟙 (𝟙_ D))) ≫ unitEndMap F (Prod.mkHom r' (𝟙 (𝟙_ D))) := by
  rw [← TensorCat.unitEndMap_comp]
  exact congrArg (unitEndMap F) (Prod.ext rfl (Category.id_comp _).symm)

end Comp

section Composite

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

variable {A B X : BrTensCat k} {C : CentralAlg A B} {D : CentralAlg B X} {E : CentralAlg A X}

/-- In a composite of central algebras a pair of central endomorphisms of the unit objects
gives a central endomorphism of the unit object. -/
theorem isCentralUnitEnd_composite (Z : CentralAlg.Composite C D E)
    {s : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier} {t : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier}
    (hs : IsCentralUnitEnd s) (ht : IsCentralUnitEnd t) :
    IsCentralUnitEnd (unitEndMap (Functor.uncurry.obj Z.balanced.functor) (Prod.mkHom s t)) := by
  intro x
  have := E.toTensCat.isPrTensor.locallyPresentable
  let l : 𝟭 E.carrier ⟶ 𝟭 E.carrier :=
    { app := fun x =>
        unitLeftMul (unitEndMap (Functor.uncurry.obj Z.balanced.functor) (Prod.mkHom s t)) x
      naturality := fun _ _ f => (unitLeftMul_naturality _ f).symm }
  let r : 𝟭 E.carrier ⟶ 𝟭 E.carrier :=
    { app := fun x =>
        unitRightMul (unitEndMap (Functor.uncurry.obj Z.balanced.functor) (Prod.mkHom s t)) x
      naturality := fun _ _ f => (unitRightMul_naturality _ f).symm }
  have h : l = r := Z.isRelativeDeligneKellyProduct.natTrans_ext_balanced
    (isCocontinuousLinear_id k) (isCocontinuousLinear_id k) (fun c d => by
      change unitLeftMul (unitEndMap (Functor.uncurry.obj Z.balanced.functor) (Prod.mkHom s t))
          ((Functor.uncurry.obj Z.balanced.functor).obj (c, d)) =
        unitRightMul (unitEndMap (Functor.uncurry.obj Z.balanced.functor) (Prod.mkHom s t))
          ((Functor.uncurry.obj Z.balanced.functor).obj (c, d))
      rw [unitLeftMul_unitEndMap, unitRightMul_unitEndMap]
      congr 1
      exact Prod.ext (hs c) (ht d))
  exact congrArg (fun t => t.app x) h

end Composite

end BraidedDualizability
