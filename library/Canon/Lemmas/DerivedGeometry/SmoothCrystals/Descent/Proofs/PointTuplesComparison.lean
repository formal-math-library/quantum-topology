import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Proofs.AffineEquivalence
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CrystalFamily.Family
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.PointTuples
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.FibrePairs
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.StrictFamily
import Canon.Lemmas.InfinityCat.TensorExchange

/-!
# The crystal family at classical points of one scheme

On the pairs of a chain of classical points of a scheme `X` and a chain of K-flat complexes of
D-modules on it, as tuples of length one, the family of crystals at points in reductions is the
family of modules of the complexes at classical points.

## Main results

* `DerivedGeometry.reductionPairs.whiskerLeft_pairsAt_family`: that comparison.
-/

universe u

noncomputable section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.diagramMappingSimplex SSet
open DerivedGeometry.SmoothCrystals (IndexedCrystalPoint AffineCrystalPoint CrystalPoint)

namespace DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- A functor on pairs of chains. -/
theorem nerveProdMap_nerveMap_app {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    {C : Type (u + 1)} [Category.{u} C] (F : A × B ⥤ C) {d : SimplexCategoryᵒᵖ}
    (z : (nerve A).obj d) (σ : (nerve B).obj d) :
    (nerveProdMap A B ≫ nerveMap F).app d (z, σ) = Functor.prod' z σ ⋙ F :=
  rfl

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] [CharZero k] (X : P.FullSubcategory)

/-- The family of modules of complexes at classical points is that of the affine points. -/
theorem ReductionPoint.nerveMap_affineCrystalPoint_family :
    nerveMap (ReductionPoint.affineCrystalPoint X) ≫ AffineCrystalPoint.family P =
      ReductionPoint.crystalFamily X :=
  (comp_affineFamily (IndexedCrystalPoint.crystal P (affineSchemes k))
    (IndexedCrystalPoint.base P (affineSchemes k)) (IndexedCrystalPoint.crystal_proj P _)
    (ReductionPoint.affineCrystalPoint X)).trans
      (affineFamily_congr (Functor.assoc _ _ _).symm rfl _ _)

namespace reductionPairs

omit [CharZero k] in
/-- The value of the map to chains of affine points. -/
theorem toAffinePoint_app {d : SimplexCategoryᵒᵖ} (x : (reductionPairs P : SSet.{u + 1}).obj d) :
    (toAffinePoint P).app d x = chainAt x.1.1 x.1.2.1 x.2 x.1.2.2 :=
  rfl

omit [CharZero k] in
/-- A chain of complexes with a chain of points: the chain of affine points. -/
theorem chain_single {n : ℕ}
    (σ : ComposableArrows (isKFlatDModuleComplex X.obj).FullSubcategory n)
    (s : ComposableArrows (ReductionPoint X.obj) n) :
    chain (σ ⋙ DModuleTuple.single X) s =
      Functor.prod' s σ ⋙ ReductionPoint.affineCrystalPoint X := by
  have key : ∀ (a a' b b' : AffineCrystalPoint P) (_ : a = a') (_ : b = b') (f : a ⟶ b)
      (f' : a' ⟶ b'), HEq f.point.tuple f'.point.tuple → HEq f.index f'.index → HEq f f' := by
    rintro a _ b _ rfl rfl f f' ht hi
    exact heq_of_eq (IndexedCrystalPoint.hom_ext (eq_of_heq ht) (eq_of_heq hi))
  have ho : ∀ i, (chain (σ ⋙ DModuleTuple.single X) s).obj i =
      (Functor.prod' s σ ⋙ ReductionPoint.affineCrystalPoint X).obj i := fun i =>
    congrArg (fun q => (⟨(DModuleTuple.single X).obj (σ.obj i), (s.obj i).1.obj, q⟩ :
      AffineCrystalPoint P)) (congrArg (ReductionPoint.pointLift (s.obj i).1) (Category.comp_id _))
  exact CategoryTheory.Functor.hext ho fun i j g =>
    key _ _ _ _ (ho i) (ho j) _ _ HEq.rfl HEq.rfl

variable (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet)
  (hs : s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X))

include hs in
/-- The chains of affine points of the pairs on `X`. -/
theorem whiskerLeft_pairsAt_toAffinePoint :
    nerve (ReductionPoint X.obj) ◁ s ≫
        pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X ≫ toAffinePoint P =
      nerveProdMap (ReductionPoint X.obj) (isKFlatDModuleComplex X.obj).FullSubcategory ≫
        nerveMap (ReductionPoint.affineCrystalPoint X) := by
  ext d ⟨z, σ⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hs d) σ
  have h₀ : (s.app d σ).1 =
      (σ ⋙ DModuleTuple.single X : ComposableArrows (DModuleTuple P) d.unop.len) := h₁
  change (toAffinePoint P).app d
    ((pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X).app d (z, s.app d σ)) = _
  rw [toAffinePoint_app]
  exact ((chainAt_eq (σ' := σ ⋙ DModuleTuple.single X) h₀ _ _ _ z HEq.rfl).trans
    (chain_single X σ z)).trans
      (nerveProdMap_nerveMap_app (ReductionPoint.affineCrystalPoint X) z σ).symm

include hs in
/-- **The family at points in reductions, on complexes on one scheme.** -/
theorem whiskerLeft_pairsAt_family :
    nerve (ReductionPoint X.obj) ◁ s ≫
        pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X ≫ family P =
      nerveProdMap (ReductionPoint X.obj) (isKFlatDModuleComplex X.obj).FullSubcategory ≫
        ReductionPoint.crystalFamily X := by
  have h := congrArg (· ≫ AffineCrystalPoint.family P)
    (whiskerLeft_pairsAt_toAffinePoint X s hs)
  simp only [Category.assoc] at h
  rw [← ReductionPoint.nerveMap_affineCrystalPoint_family X]
  exact h

end reductionPairs

end DerivedGeometry
