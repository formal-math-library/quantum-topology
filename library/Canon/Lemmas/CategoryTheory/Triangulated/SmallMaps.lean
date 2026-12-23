import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Modules of maps in a smaller universe

The maps from an object `A` of a locally small category are modules over the endomorphisms of `A`
in a smaller universe. They form a functor, which is homological if the category is triangulated,
and preserves coproducts if `A` is compact.

## Main definitions and results

* `CategoryTheory.Triangulated.smallMaps`: the functor.
* `CategoryTheory.Triangulated.finite_smallMaps_iff`
* `CategoryTheory.Triangulated.preservesColimitsOfShape_smallMaps`
-/

universe w v u

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated

open CompactThick

/-- A functor to modules preserves a coproduct if the elements of its value there are finite sums of
their projections. -/
theorem preservesColimit_of_exists_sum {C : Type u} [Category.{v} C] [Preadditive C] {R : Type*}
    [Ring R] (F : C ⥤ ModuleCat.{w} R) [F.PreservesZeroMorphisms] {J : Type w} (Y : J → C)
    [HasCoproduct Y] (h : ∀ x : F.obj (∐ Y), ∃ s : Finset J,
      ∑ j ∈ s, F.map (sigmaProj Y j ≫ Sigma.ι Y j) x = x) :
    PreservesColimit (Discrete.functor Y) F := by
  classical
  refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct Y)
    ((isColimitMapCoconeCofanMkEquiv F Y (Sigma.ι Y)).symm ?_)
  let M (j : J) := F.obj (Y j)
  let d : DirectSum J (fun j => M j) →ₗ[R] F.obj (∐ Y) :=
    DirectSum.toModule R J _ fun j => (F.map (Sigma.ι Y j)).hom
  have hι (j : J) (y : M j) : d (DirectSum.lof R J (fun j => M j) j y) = F.map (Sigma.ι Y j) y :=
    DirectSum.toModule_lof (φ := fun j => (F.map (Sigma.ι Y j)).hom) R j y
  have hπ (j : J) (x) : F.map (sigmaProj Y j) (d x) = x j := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, DirectSum.zero_apply]
    | of i y =>
      refine (congrArg (F.map (sigmaProj Y j)) (hι i y)).trans ?_
      rw [← ConcreteCategory.comp_apply, ← F.map_comp]
      by_cases hij : i = j
      · subst hij
        rw [ι_sigmaProj_self, F.map_id, ConcreteCategory.id_apply]
        exact (DirectSum.of_eq_same (β := fun j => M j) _ _).symm
      · rw [ι_sigmaProj_of_ne _ hij, F.map_zero]
        exact (DirectSum.of_eq_of_ne (β := fun j => M j) _ _ _ (Ne.symm hij)).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply]
  have hd : Function.Bijective d := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun j => ?_, fun x => ?_⟩
    · exact (hπ j x).symm.trans ((congrArg (F.map (sigmaProj Y j)) hx).trans (map_zero _))
    · obtain ⟨s, hs⟩ := h x
      refine ⟨∑ j ∈ s, DirectSum.lof R J (fun j => M j) j (F.map (sigmaProj Y j) x),
        (map_sum _ _ _).trans ((Finset.sum_congr rfl fun j _ => ?_).trans hs)⟩
      rw [hι, F.map_comp, ConcreteCategory.comp_apply]
  have : IsIso ((ModuleCat.coproductCoconeIsColimit M).desc
      (Cofan.mk _ fun j => F.map (Sigma.ι Y j))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hd
  exact (ModuleCat.coproductCoconeIsColimit M).ofPointIso

variable {C : Type u} [Category.{v} C] [Preadditive C] [LocallySmall.{w} C] (A : C)

instance : Small.{w} (End A)ᵐᵒᵖ :=
  small_map (β := A ⟶ A) MulOpposite.opEquiv.symm

/-- The maps from `A` as a module over the endomorphisms of `A` in a smaller universe. -/
noncomputable local instance (X : C) : Module (Shrink.{w} (End A)ᵐᵒᵖ) (A ⟶ X) :=
  Module.compHom _ (Shrink.ringEquiv (End A)ᵐᵒᵖ).toRingHom

/-- The maps from `A` as a functor to modules in a smaller universe. -/
noncomputable def smallMaps : C ⥤ ModuleCat.{w} (Shrink.{w} (End A)ᵐᵒᵖ) where
  obj X := ModuleCat.of _ (Shrink.{w} (A ⟶ X))
  map {X Y} f := ModuleCat.ofHom
    { toFun x := equivShrink _ ((equivShrink _).symm x ≫ f)
      map_add' x y := by simp [equivShrink_symm_add, equivShrink_add]
      map_smul' a x := congrArg (equivShrink (A ⟶ Y)) (by
        have h : (equivShrink (A ⟶ X)).symm (a • x) = a • (equivShrink _).symm x :=
          (equivShrink _).symm_apply_apply _
        rw [h, Equiv.toFun_as_coe, Equiv.symm_apply_apply]
        exact Category.assoc _ _ _) }
  map_id X := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

variable {A}

/-- The elements of the modules are the maps. -/
noncomputable def smallMapsEquiv {X : C} : (smallMaps.{w} A).obj X ≃+ (A ⟶ X) :=
  Shrink.addEquiv (α := A ⟶ X)

theorem smallMapsEquiv_map {X Y : C} (f : X ⟶ Y) (x : (smallMaps.{w} A).obj X) :
    smallMapsEquiv ((smallMaps.{w} A).map f x) = smallMapsEquiv x ≫ f :=
  (equivShrink (A ⟶ Y)).symm_apply_apply _

theorem smallMapsEquiv_smul {X : C} (a : Shrink.{w} (End A)ᵐᵒᵖ) (x : (smallMaps.{w} A).obj X) :
    smallMapsEquiv (a • x) = Shrink.ringEquiv (End A)ᵐᵒᵖ a • smallMapsEquiv x :=
  (equivShrink (A ⟶ X)).symm_apply_apply _

/-- Finitely generated modules of maps. -/
theorem finite_smallMaps_iff {X : C} :
    Module.Finite (Shrink.{w} (End A)ᵐᵒᵖ) ((smallMaps.{w} A).obj X) ↔
      Module.Finite (End A)ᵐᵒᵖ (A ⟶ X) := by
  let e := Shrink.ringEquiv.{w} (End A)ᵐᵒᵖ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let f : (smallMaps.{w} A).obj X →ₛₗ[e.toRingHom] (A ⟶ X) :=
      { smallMapsEquiv.toAddMonoidHom with map_smul' := smallMapsEquiv_smul }
    exact Module.Finite.of_surjective f smallMapsEquiv.surjective
  · let f : (A ⟶ X) →ₛₗ[e.symm.toRingHom] (smallMaps.{w} A).obj X :=
      { smallMapsEquiv.symm.toAddMonoidHom with
        map_smul' := fun a x => (AddEquiv.symm_apply_eq _).2 (by
          refine Eq.trans ?_ (smallMapsEquiv_smul _ _).symm
          exact congr($((e.apply_symm_apply a).symm) •
            $((smallMapsEquiv.apply_symm_apply x).symm))) }
    exact Module.Finite.of_surjective f smallMapsEquiv.symm.surjective

instance : (smallMaps.{w} A).PreservesZeroMorphisms where
  map_zero _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => smallMapsEquiv.injective
    ((smallMapsEquiv_map _ _).trans (comp_zero.trans (map_zero _).symm)))

instance [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] : (smallMaps.{w} A).IsHomological where
  exact T hT := (ShortComplex.moduleCat_exact_iff _).2 fun x hx => by
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT (smallMapsEquiv (X := T.obj₂) x)
      ((smallMapsEquiv_map _ _).symm.trans ((congrArg smallMapsEquiv hx).trans (map_zero _)))
    exact ⟨smallMapsEquiv.symm g, smallMapsEquiv.injective ((smallMapsEquiv_map _ _).trans
      ((congrArg (· ≫ T.mor₁) (smallMapsEquiv.apply_symm_apply g)).trans hg.symm))⟩

/-- Maps from a compact object preserve coproducts. -/
theorem preservesColimitsOfShape_smallMaps (hA : factorsFiniteSums.{w} C A) [HasCoproducts.{w} C]
    (J : Type w) : PreservesColimitsOfShape (Discrete J) (smallMaps.{w} A) := by
  have (Y : J → C) : PreservesColimit (Discrete.functor Y) (smallMaps.{w} A) :=
    preservesColimit_of_exists_sum _ Y fun x => by
      obtain ⟨s, hs⟩ := hA Y (smallMapsEquiv x)
      refine ⟨s, smallMapsEquiv.injective (Eq.trans ?_ hs)⟩
      simp_rw [map_sum, smallMapsEquiv_map, sigmaRestrict, Preadditive.comp_sum]
  exact preservesColimitsOfShape_of_discrete _

end CategoryTheory.Triangulated
