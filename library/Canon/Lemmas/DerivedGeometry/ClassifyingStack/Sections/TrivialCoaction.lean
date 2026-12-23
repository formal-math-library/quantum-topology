import Canon.DerivedGeometry.Representation.VectorSpaces
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Functor
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Points
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.SatakeTheory.RankOne.NerveFunctors

/-!
# Complexes with trivial coaction as sections over algebras

A point of the group acts as the identity on a complex of comodules with trivial coaction.  So
the sections over the trivial torsors of tuples of such complexes only depend on the algebras
under the torsors: they are restricted along forgetting the torsor from sections over algebras.

## Main definitions and results

* `DerivedGeometry.TrivialTorsors.ofBase`: an algebra as its trivial torsor.
* `DerivedGeometry.ComoduleComplex.twist_restrict_unit`: the points act trivially.
* `DerivedGeometry.ComoduleTuple.resolvedBaseChange_trivial`: the resolved base change of trivial
  coactions forgets the points.
* `DerivedGeometry.ComoduleTuple.toSections_trivial`: the sections are restricted from algebras.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

namespace TrivialTorsors

/-- An algebra as its trivial torsor, maps with the neutral point. -/
def ofBase : CommAlgCat.{u} k ⥤ TrivialTorsors k H where
  obj R := Translation.torsor R
  map f := ⟨f, 1, rfl⟩
  map_id _ := rfl
  map_comp {_ _ T} _ _ := ActedFunctor.QuotientPoint.Hom.ext rfl
    ((mul_one (M := (affineGroupFunctor k H).obj T) 1).symm.trans
      (congrArg (fun x => (1 : (affineGroupFunctor k H).obj T) * x) (map_one _).symm))

/-- The algebra under a trivial torsor. -/
abbrev toBase : TrivialTorsors k H ⥤ CommAlgCat.{u} k :=
  ActedFunctor.QuotientPoint.forget (ActedFunctor.point (affineGroupFunctor k H))

/-- The resolutions along the trivial torsors of algebras. -/
theorem ofBase_resolutionsMap [CharZero k] :
    nerveMap (ofBase k H) ≫ resolutionsMap k H = resolvedPoints k :=
  rfl

end TrivialTorsors

variable {k H}

namespace ComoduleComplex

/-- A point of the group acts trivially on a trivial coaction. -/
theorem twist_restrict_unit (M : ComoduleComplex k k) {R : CommAlgCat.{u} k} (g : H →ₐ[k] R)
    (x : M.toComod.carrier) :
    (M.restrict (Bialgebra.unitBialgHom k H)).twist g x =
      (M.restrict (Bialgebra.unitBialgHom k H)).toExtension R x := by
  let N := M.restrict (Bialgebra.unitBialgHom k H)
  have h₁ : M.toComod.coact x = x ⊗ₜ[k] (1 : k) := by
    have hc := M.toComod.counit_apply x
    have key : ∀ t : M.toComod.carrier ⊗[k] k, t = TensorProduct.rid k M.toComod.carrier
        ((Coalgebra.counit (R := k) (A := k)).lTensor M.toComod.carrier t) ⊗ₜ[k] (1 : k) :=
      fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul y c => simp [TensorProduct.smul_tmul]
      | add a b ha hb =>
        conv_lhs => rw [ha, hb]
        rw [map_add, map_add, TensorProduct.add_tmul]
    exact (key _).trans (congrArg (fun y => y ⊗ₜ[k] (1 : k))
      ((congrArg (TensorProduct.rid k M.toComod.carrier) hc).trans (by simp)))
  have h₂ : N.toComod.coact x = x ⊗ₜ[k] (1 : H) := by
    change (Bialgebra.unitBialgHom k H).toLinearMap.lTensor M.toComod.carrier
      (M.toComod.coact x) = _
    rw [h₁, LinearMap.lTensor_tmul]
    exact congrArg (fun c => x ⊗ₜ[k] c) (map_one (Bialgebra.unitBialgHom k H))
  refine (congrArg (N.evalTensor g) h₂).trans ((N.evalTensor_tmul g x 1).trans ?_)
  rw [map_one, one_smul]

end ComoduleComplex

namespace ComoduleTuple

open TrivialTorsors

/-- Maps of trivial coactions twisted by two maps of torsors over one map of algebras agree. -/
theorem extensionMap_restrict_unit {a b : TrivialTorsors k H} (h h' : a ⟶ b) (e : h.base = h'.base)
    {X Y : ComoduleTuple k k}
    (μ : (restrict (Bialgebra.unitBialgHom k H)).obj X ⟶
      (restrict (Bialgebra.unitBialgHom k H)).obj Y) :
    extensionMap h μ = extensionMap h' μ := by
  obtain ⟨f, g, he⟩ := h
  obtain ⟨f', g', he'⟩ := h'
  obtain rfl : f = f' := e
  refine ModuleTuple.Hom.ext rfl rfl fun j x => ?_
  suffices e : ComoduleComplex.twistMap f (pointHom (⟨f, g, he⟩ : a ⟶ b)) (μ.1.maps j) =
      ComoduleComplex.twistMap f (pointHom (⟨f, g', he'⟩ : a ⟶ b)) (μ.1.maps j) from
    congrArg (fun G : MultilinearMap _ _ _ _ => G.toFun x) e
  refine ComoduleComplex.eq_extend fun y => ?_
  refine (ComoduleComplex.twistMap_apply _ _ _ y).trans ?_
  exact (ComoduleComplex.twist_restrict_unit (Y.obj j) _ _).trans
    (ComoduleComplex.twist_restrict_unit (Y.obj j) _ _).symm

variable (k H) [CharZero k]

/-- The resolved base change of trivial coactions forgets the points of the torsors. -/
theorem resolvedBaseChange_trivial :
    (toBase k H ⋙ ofBase k H).prod (restrict (Bialgebra.unitBialgHom k H)) ⋙
        resolvedBaseChange k H =
      (𝟭 (TrivialTorsors k H)).prod (restrict (Bialgebra.unitBialgHom k H)) ⋙
        resolvedBaseChange k H :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (congrArg (ModuleTuple.toSemifreeTuples k).map
      (extensionMap_restrict_unit ((toBase k H ⋙ ofBase k H).map f.1) f.1 rfl
        ((restrict (Bialgebra.unitBialgHom k H)).map f.2)))

/-- Tuples with trivial coaction, as sections over algebras. -/
def toBaseSections :
    nerve (ComoduleTuple k k) ⟶
      (coCartesianSections (moduleFamilyProj k) (resolvedPoints k ▷ NFin.{u + 1}) : SSet.{u + 1}) :=
  nerveMap (restrict (Bialgebra.unitBialgHom k H)) ≫ toSections k H ≫
    coCartesianSectionsRestrictTo (moduleFamilyProj k) (nerveMap (ofBase k H))
      ((comp_whiskerRight _ _ _).symm.trans
        (congrArg (· ▷ NFin.{u + 1}) (ofBase_resolutionsMap k H)))

/-- The sections over algebras lie over the positions. -/
theorem toBaseSections_proj :
    toBaseSections k H ≫ coCartesianSectionsProj _ _ = ComoduleTuple.proj k k := by
  rw [toBaseSections, Category.assoc, Category.assoc, coCartesianSectionsRestrictTo_proj]
  exact (congrArg (nerveMap _ ≫ ·) (toSections_proj k H)).trans rfl

/-- Sections of trivial coactions over the trivial torsors are restricted from algebras. -/
theorem toSections_trivial :
    toBaseSections k H ≫
        coCartesianSectionsRestrictTo (moduleFamilyProj k) (nerveMap (toBase k H))
          ((comp_whiskerRight _ _ _).symm.trans
            (congrArg (· ▷ NFin.{u + 1}) (resolutionsMap_eq (H := H)).symm)) =
      nerveMap (restrict (Bialgebra.unitBialgHom k H)) ≫ toSections k H := by
  rw [toBaseSections, Category.assoc, Category.assoc, coCartesianSectionsRestrictTo_comp]
  refine coCartesianSections_hom_ext ?_ ?_
  · have hpre : ∀ {W : SSet.{u + 1}} (h : W ⟶ (TrivialTorsors.sections k H : SSet.{u + 1})),
        MonoidalClosed.uncurry ((h ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k)
            (g := resolutionsMap k H ▷ NFin.{u + 1}) (g₁ := resolutionsMap k H ▷ NFin.{u + 1})
            (nerveMap (toBase k H ⋙ ofBase k H))
            ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) rfl))) ≫
              (TrivialTorsors.sections k H).ι ≫ fst _ _) =
          nerveMap (toBase k H ⋙ ofBase k H) ▷ W ≫
            MonoidalClosed.uncurry (h ≫ (TrivialTorsors.sections k H).ι ≫ fst _ _) := fun h => by
      rw [← MonoidalClosed.uncurry_pre_app, Category.assoc h,
        reassoc_of% (coCartesianSectionsRestrictTo_ι (q := moduleFamilyProj k)
          (g := resolutionsMap k H ▷ NFin.{u + 1}) (g₁ := resolutionsMap k H ▷ NFin.{u + 1})
          (nerveMap (toBase k H ⋙ ofBase k H)) _), whiskerRight_fst]
      simp only [Category.assoc]
    refine (congrArg (fun e => MonoidalClosed.uncurry (e ≫ (TrivialTorsors.sections k H).ι ≫
      fst _ _))
      (Category.assoc _ _ _).symm).trans ((hpre _).trans ?_)
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, uncurry_toSections]
    exact SatakeTheory.RankOne.whisker_nerveMap_pairs (resolvedBaseChange_trivial k H)
      (tupleConstantForms k) (pairs := pairChains k H) (fun _ _ _ => rfl)
      (CoherentNerve.ofNerve (moduleTuples k).Obj)
  · simp only [Category.assoc]
    exact congrArg (nerveMap _ ≫ toSections k H ≫ ·) (coCartesianSectionsRestrictTo_proj _ _)

end ComoduleTuple

end DerivedGeometry
