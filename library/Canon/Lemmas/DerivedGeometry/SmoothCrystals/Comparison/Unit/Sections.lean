import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsSections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower.CrystalMaps
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps

/-!
# The shifted unit over the points under the universal point

The points under the universal point carry the base changes of the shifts of the model of `R`, a
coCartesian section, and sections over all points restrict to them.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.ClassicalPoint.underPoints`: the points, in a small index;
* `DerivedGeometry.SmoothCrystals.PointModels.underStructureMap`: their models under that of `R`;
* `DerivedGeometry.SmoothCrystals.PointModels.restrictUnder`: restriction, with
  `DerivedGeometry.SmoothCrystals.PointModels.whiskerLeft_restrictUnder`;
* `DerivedGeometry.SmoothCrystals.PointModels.shiftedUnitSection`: the section, with
  `DerivedGeometry.SmoothCrystals.PointModels.value_shiftedUnitSection`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.SmoothCrystals

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- The points under the universal point. -/
abbrev ClassicalPoint.UnderUniversal : Type (u + 1) := Under (ClassicalPoint.universal k R)

/-- The points under the universal point, in the index of strict models. -/
abbrev ClassicalPoint.underPoints :
    AsSmall.{u + 1} (ClassicalPoint.UnderUniversal k R) ⥤ ClassicalPoint k R :=
  AsSmall.down ⋙ Under.forget _

namespace PointModels

open ClassicalPoint (UnderUniversal underPoints)

variable {k R} (Q : PointModels k R)

/-- The models of these points receive that of `R`. -/
def underStructureMap :
    (Functor.const (AsSmall.{u + 1} (UnderUniversal k R))).obj Q.universalAlg.1 ⟶
      (underPoints k R ⋙ Q.alg) ⋙ inducedFunctor _ where
  app w := (Q.alg.map (AsSmall.down.obj w).hom).hom
  naturality v w g := by
    refine (Category.id_comp _).trans ?_
    change _ = (Q.alg.map (AsSmall.down.obj v).hom ≫ Q.alg.map ((underPoints k R).map g)).hom
    refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom (Q.alg.map_comp _ _))
    exact congrArg (fun p => (Q.alg.map p).hom) (Under.w (AsSmall.down.map g)).symm

/-- The models of the points under the universal point. -/
abbrev underAlgebras : nerve (UnderUniversal k R) ⟶ DGAlgebra k :=
  nerveMap (Under.forget (ClassicalPoint.universal k R)) ≫ Q.pointAlgebras

/-- The coCartesian sections over these points in one position. -/
abbrev underSections : SSet.{u + 1} :=
  (sectionsAt (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) :
    SSet.{u + 1})

/-- Restriction of sections to the points under the universal point. -/
def restrictUnder : Q.sections ⟶ Q.underSections :=
  (sectionsAt.exists_restriction (q := moduleFamilyProj k) (t := NFin.pt.{u + 1} 1)
    (G' := Q.pointAlgebras ▷ NFin.{u + 1})
    (j := nerveMap (Under.forget (ClassicalPoint.universal k R)))
    (comp_whiskerRight _ Q.pointAlgebras _).symm).choose

/-- The family of restricted sections. -/
theorem whiskerLeft_restrictUnder :
    nerve (UnderUniversal k R) ◁ Q.restrictUnder ≫
        sectionsAt.family (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) =
      nerveMap (Under.forget (ClassicalPoint.universal k R)) ▷ _ ≫
        sectionsAt.family (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) :=
  (sectionsAt.exists_restriction (q := moduleFamilyProj k) (t := NFin.pt.{u + 1} 1)
    (G' := Q.pointAlgebras ▷ NFin.{u + 1})
    (j := nerveMap (Under.forget (ClassicalPoint.universal k R)))
    (comp_whiskerRight _ Q.pointAlgebras _).symm).choose_spec

/-- The base changes of the shifted unit, on the nerve of the points under the universal point. -/
abbrev shiftedUnitValues (n : ℤ) : nerve (UnderUniversal k R) ⟶ moduleFamily k :=
  nerveToAsSmall (UnderUniversal k R) ≫ StrictModels.strictSection Q.underStructureMap
    (Q.shiftedUnitModule (ClassicalPoint.universal k R) n)

variable [Algebra ℚ k]

/-- There is a section with these values. -/
theorem exists_shiftedUnitSection (n : ℤ) : ∃ o : Q.underSections _⦋0⦌,
    sectionsAt.value (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) o =
      Q.shiftedUnitValues n := by
  obtain ⟨h, hh⟩ := sectionsAt.exists_lift (q := moduleFamilyProj k)
    (G := Q.underAlgebras ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1) (L := Δ[0])
    (fst _ _ ≫ Q.shiftedUnitValues n) (by
      rw [Category.assoc]
      refine congrArg (fst _ _ ≫ ·) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [moduleFamilyProj, Category.assoc, lift_fst, Category.assoc,
          StrictModels.strictSection_algebra, sectionsAt.base, lift_whiskerRight, lift_fst,
          Category.id_comp]
        exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
      · rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc,
          StrictModels.strictSection_toNFin, sectionsAt.base, lift_whiskerRight, lift_snd,
          SSet.comp_const])
    (fun s e => by
      rw [lift_fst_assoc, Category.id_comp, NatTrans.comp_app_apply]
      exact StrictModels.isCoCartesianEdge_strictSection _ _ _)
  refine ⟨h.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
  rw [sectionsAt.value, ← SSet.const_comp, ← lift_whiskerLeft_assoc, hh, lift_fst_assoc,
    Category.id_comp]

/-- The section of the shifted unit. -/
def shiftedUnitSection (n : ℤ) : Q.underSections _⦋0⦌ :=
  (Q.exists_shiftedUnitSection n).choose

/-- Its values are the base changes of the shifted unit. -/
theorem value_shiftedUnitSection (n : ℤ) :
    sectionsAt.value (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
      (Q.shiftedUnitSection n) = Q.shiftedUnitValues n :=
  (Q.exists_shiftedUnitSection n).choose_spec

end PointModels

end DerivedGeometry.SmoothCrystals

end
