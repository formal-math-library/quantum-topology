import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.SectionPointValues

/-!
# The values of sheaves at dg points, as modules over their algebras

At a dg point over the semifree algebra `R` every quasi-coherent sheaf has a module over `R`,
compatibly with pullback; at a strongly initial point this is an equivalence.  Along a map of
points over `φ : R → S` the value at the end is naturally the base change of that at the start.

## Main definitions and results

* `DerivedGeometry.Prestack.pointValue`: the value, with `underlyingPullback_comp_pointValue`;
* `DerivedGeometry.Prestack.isEquivalence_pointValue`: at a strongly initial point;
* `DerivedGeometry.Prestack.areNaturallyEquivalent_pointValue`: along a map of points.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace Prestack

variable [Algebra ℚ k] {X Y : Prestack k} {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- The family of all sheaves lies over the algebras of the points and one position. -/
theorem qcohFamily_comp_proj (Y : Prestack k) :
    qcohFamily Y ≫ moduleFamilyProj k =
      fst _ _ ≫ lift (dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)) := by
  refine (MarkedPair.sectionFamily_comp (q := moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1})
    (t := InfinityCat.NFin.pt.{u + 1} 1)).trans (congrArg (fst _ _ ≫ ·) ?_)
  ext d x <;> rfl

/-- The modules of all sheaves at a dg point lie over its algebra and one position. -/
theorem qcohFamily_point_comp_proj (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    (lift (SSet.const y) (𝟙 _) ≫ qcohFamily Y) ≫ moduleFamilyProj k =
      SSet.const (modulePoint R) := by
  rw [Category.assoc, qcohFamily_comp_proj, lift_fst_assoc, comp_lift, SSet.const_comp,
    SSet.comp_const, hy]
  ext d x <;> rfl

/-- The value of sheaves at a dg point over `R`: a module over `R`. -/
def pointValue (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    (QCoh Y : SSet.{u + 1}) ⟶ moduleCategory R :=
  Subcomplex.lift (lift (SSet.const y) (𝟙 _) ≫ qcohFamily Y)
    (range_le_fibre _ _ _ (qcohFamily_point_comp_proj hy)) ≫ (modulePointIso R).hom

theorem pointValue_incl (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    pointValue hy ≫ moduleCategoryIncl R = lift (SSet.const y) (𝟙 _) ≫ qcohFamily Y := by
  rw [pointValue, Category.assoc, modulePointIso_hom_incl, Subcomplex.lift_ι]

/-- The value of a pullback is the value at the image point. -/
theorem underlyingPullback_comp_pointValue (f : X ⟶ Y) {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (hx : (dgPoints.algebra X).app _ x = algebraVertex R)
    (hfx : (dgPointsMap f).app _ x = y) (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    underlyingPullback f ≫ pointValue hx = pointValue hy := by
  rw [← cancel_mono (moduleCategoryIncl R), Category.assoc, pointValue_incl, pointValue_incl,
    ← hfx]
  calc underlyingPullback f ≫ lift (SSet.const x) (𝟙 _) ≫ qcohFamily X
      = lift (SSet.const x) (𝟙 _) ≫ (dgPoints X : SSet.{u + 1}) ◁ underlyingPullback f ≫
          qcohFamily X := by
        rw [← Category.assoc, ← Category.assoc]
        congr 1
    _ = lift (SSet.const x) (𝟙 _) ≫ dgPointsMap f ▷ (QCoh Y : SSet.{u + 1}) ≫ qcohFamily Y := by
        rw [whiskerLeft_underlyingPullback]
    _ = lift (SSet.const ((dgPointsMap f).app _ x)) (𝟙 _) ≫ qcohFamily Y := by
        rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]

/-- The value at a strongly initial dg point is an equivalence. -/
theorem isEquivalence_pointValue (hq : IsCoCartesianFibration (moduleFamilyProj k))
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) (h : IsStronglyInitial y) :
    IsEquivalence (pointValue hy) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (e : (QCoh Y : SSet.{u + 1}) ⟶ underlying (modProj v)),
      e ≫ (underlying (modProj v)).ι ≫ (Mod v).ι = pointValue hy ≫ moduleCategoryIncl R →
        IsEquivalence e → IsEquivalence (pointValue hy) := by
    rintro v rfl e he hi
    exact (cancel_mono (moduleCategoryIncl R)).1 he ▸ hi
  have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) := by
    rw [hy]
    exact quasicategory_moduleCategory R
  obtain ⟨e, he, hι⟩ := exists_isEquivalence_of_isStronglyInitial hq Y h
  refine key _ hy e ?_ he
  rw [pointValue_incl, reassoc_of% hι]
  refine (congrArg ((QCoh Y).ι ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
  ext d z
  rfl

/-- **The value at the end of a map of points is the base change of that at the start.** -/
theorem areNaturallyEquivalent_pointValue (φ : R.1 ⟶ S.1)
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hy' : (dgPoints.algebra Y).app _ y' = algebraVertex S) (e : SSet.Edge y y')
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge) :
    AreNaturallyEquivalent (pointValue hy') (pointValue hy ≫ moduleCategoryBaseChange φ) :=
  areNaturallyEquivalent_sectionPointValue rfl φ hy hy' e he

end Prestack

end DerivedGeometry
