import Canon.DerivedGeometry.PullbackHomotopy
import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.MarkedDescent.SectionsBaseChange

/-!
# Quasi-coherent sheaves as sections over the algebras of the points

Quasi-coherent sheaves on a prestack are the coCartesian sections of the modules over semifree
algebras along the algebras of its dg points.  Under this identification pullback along a map of
prestacks is restriction of sections along its map of dg points, on the nose, the transformation
of a homotopy is restriction along the homotopy of dg points, and evaluation at a dg point is the
value of a section.

## Main definitions and results

* `DerivedGeometry.Prestack.sectionsIso`: the identification.
* `DerivedGeometry.Prestack.sectionsIso_hom_comp_underlyingPullback`,
  `DerivedGeometry.Prestack.whiskerLeft_pullbackHomotopy_sectionsIso`,
  `DerivedGeometry.Prestack.sectionsIso_hom_comp_underlyingEvaluation`: what it carries.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace DerivedGeometry.Prestack

open InfinityCat InfinityCat.MarkedPair

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The family of modules over the dg points of all quasi-coherent sheaves. -/
noncomputable abbrev qcohFamily (Y : Prestack k) :
    (dgPoints Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k :=
  sectionFamily (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)

/-- The family of sections over the algebras of the dg points. -/
noncomputable abbrev pointsSectionFamily (Y : Prestack k) :
    (dgPoints Y : SSet.{u + 1}) ⊗ sectionsOver (moduleOneProj k) (dgPoints.algebra Y) ⟶
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
  sectionFamily (moduleOneProj k) (fst _ (Δ[0] : SSet.{u + 1}) ≫ dgPoints.algebra Y)
    (stdSimplex.obj₀Equiv.symm 0)

/-- Maps to quasi-coherent sheaves are determined by their families of modules. -/
theorem qcoh_hom_ext {Y : Prestack k} {L : SSet.{u + 1}} {a b : L ⟶ (QCoh Y : SSet.{u + 1})}
    (h : (dgPoints Y : SSet.{u + 1}) ◁ a ≫ qcohFamily Y =
      (dgPoints Y : SSet.{u + 1}) ◁ b ≫ qcohFamily Y) : a = b :=
  sectionsAt_hom_ext h

variable (hM : IsCoCartesianFibration (moduleFamilyProj k))

include hM in
/-- Sections over the algebras of the dg points are quasi-coherent sheaves. -/
theorem exists_isIso_sectionsOver_qcoh (Y : Prestack k) :
    ∃ φ : sectionsOver (moduleOneProj k) (dgPoints.algebra Y) ⟶ (QCoh Y : SSet.{u + 1}),
      IsIso φ ∧ (dgPoints Y : SSet.{u + 1}) ◁ φ ≫ qcohFamily Y =
        pointsSectionFamily Y ≫ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι :=
  exists_isIso_sectionsAt_of_isPullback isPullback_moduleOneProj hM _ _
    (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) (by
      rw [baseAt_fst]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)

/-- **The dictionary**: quasi-coherent sheaves on a prestack as the coCartesian sections of the
modules over semifree algebras along the algebras of its dg points. -/
noncomputable def sectionsIso (Y : Prestack k) :
    sectionsOver (moduleOneProj k) (dgPoints.algebra Y) ≅ (QCoh Y : SSet.{u + 1}) :=
  @asIso _ _ _ _ (exists_isIso_sectionsOver_qcoh hM Y).choose
    (exists_isIso_sectionsOver_qcoh hM Y).choose_spec.1

/-- The family of modules of a section over the algebras of the dg points. -/
theorem whiskerLeft_sectionsIso_hom (Y : Prestack k) :
    (dgPoints Y : SSet.{u + 1}) ◁ (sectionsIso hM Y).hom ≫ qcohFamily Y =
      pointsSectionFamily Y ≫ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι :=
  (exists_isIso_sectionsOver_qcoh hM Y).choose_spec.2

/-- The section of a quasi-coherent sheaf has the family of modules of the sheaf. -/
theorem whiskerLeft_sectionsIso_inv (Y : Prestack k) :
    (dgPoints Y : SSet.{u + 1}) ◁ (sectionsIso hM Y).inv ≫ pointsSectionFamily Y ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι = qcohFamily Y := by
  rw [← whiskerLeft_sectionsIso_hom hM, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The family of modules of a pulled back sheaf. -/
theorem whiskerLeft_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y) :
    (dgPoints X : SSet.{u + 1}) ◁ underlyingPullback f ≫ qcohFamily X =
      dgPointsMap f ▷ (QCoh Y : SSet.{u + 1}) ≫ qcohFamily Y :=
  whiskerLeft_sectionFamily_of_pre (by ext d x; rfl)

/-- **Pullback is restriction of sections along the map of dg points.** -/
theorem sectionsIso_hom_comp_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y) :
    (sectionsIso hM Y).hom ≫ underlyingPullback f =
      restriction (moduleOneProj k) (dgPointsMap f) (dgPointsMap_algebra f) ≫
        (sectionsIso hM X).hom := by
  refine qcoh_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_underlyingPullback, whiskerLeft_sectionsIso_hom, whisker_exchange_assoc,
    whiskerLeft_sectionsIso_hom, ← Category.assoc, ← Category.assoc, restriction_family]

/-- Pullback is conjugate to restriction of sections. -/
theorem underlyingPullback_eq_restriction {X Y : Prestack k} (f : X ⟶ Y) :
    underlyingPullback f = (sectionsIso hM Y).inv ≫
      restriction (moduleOneProj k) (dgPointsMap f) (dgPointsMap_algebra f) ≫
        (sectionsIso hM X).hom := by
  rw [← sectionsIso_hom_comp_underlyingPullback, Iso.inv_hom_id_assoc]

/-- The family of modules of the transformation of a homotopy. -/
theorem whiskerLeft_pullbackHomotopy {X Y : Prestack k} (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    (dgPoints X : SSet.{u + 1}) ◁ pullbackHomotopy h hh ≫ qcohFamily X =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ dgPointsHomotopy h hh) (snd _ _ ≫ fst _ _) ≫
        qcohFamily Y := by
  have e : pullbackHomotopy h hh ≫ (QCoh X).ι ≫ (QCohTensor X).ι ≫ fst _ _ =
      (QCoh Y).ι ▷ (Δ[1] : SSet.{u + 1}) ≫ pullbackHomotopyFamily h hh := by
    rw [pullbackHomotopy, Subcomplex.lift_ι_assoc, Category.assoc, pullbackHomotopyTensor,
      Subcomplex.lift_ι_assoc, lift_fst]
  refine (MonoidalClosed.uncurry_natural_left _ _).symm.trans
    ((congrArg MonoidalClosed.uncurry e).trans ?_)
  rw [pullbackHomotopyFamily, ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry]
  refine Eq.trans ?_ (congrArg (lift _ _ ≫ ·)
    (MonoidalClosed.uncurry_natural_left (QCoh Y).ι ((QCohTensor Y).ι ≫ fst _ _)).symm)
  rw [← Category.assoc, ← Category.assoc (lift _ _) ((dgPoints Y : SSet.{u + 1}) ◁ _)]
  congr 1

/-- **The transformation of a homotopy is restriction along the homotopy of dg points.** -/
theorem whiskerLeft_pullbackHomotopy_sectionsIso {X Y : Prestack k}
    (h : X.points ⊗ Δ[1] ⟶ Y.points) (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    (dgPoints X : SSet.{u + 1}) ◁
        ((sectionsIso hM Y).hom ▷ Δ[1] ≫ pullbackHomotopy h hh ≫ (sectionsIso hM X).inv) ≫
          pointsSectionFamily X =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ dgPointsHomotopy h hh) (snd _ _ ≫ fst _ _) ≫
        pointsSectionFamily Y := by
  rw [← cancel_mono (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sectionsIso_inv,
    whiskerLeft_pullbackHomotopy, ← whiskerLeft_sectionsIso_hom hM Y]
  rw [← Category.assoc, ← Category.assoc (lift _ _) ((dgPoints Y : SSet.{u + 1}) ◁ _)]
  congr 1

/-- **Evaluation at a dg point is the value of a section.** -/
theorem sectionsIso_hom_comp_underlyingEvaluation (Y : Prestack k)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ((sectionsIso hM Y).hom ≫ underlyingEvaluation Y y ≫ (moduleFibreIso _).inv) ≫
        (InfinityCat.fibre (moduleOneProj k) _).ι =
      lift (SSet.const y) (𝟙 _) ≫ pointsSectionFamily Y := by
  rw [← cancel_mono (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι]
  have he : underlyingEvaluation Y y ≫ (moduleFibreIso ((dgPoints.algebra Y).app _ y)).inv ≫
      (InfinityCat.fibre (moduleOneProj k) _).ι ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      lift (SSet.const y) (𝟙 _) ≫ qcohFamily Y := by
    rw [← fibreFibreIso_hom_ι]
    refine (congrArg (underlyingEvaluation Y y ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_
    refine ((Subcomplex.lift_ι_assoc _ _ _).trans (Category.assoc _ _ _)).trans ?_
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    rfl
  simp only [Category.assoc]
  rw [he, ← whiskerLeft_sectionsIso_hom hM Y, ← Category.assoc, ← Category.assoc (lift _ _)
    ((dgPoints Y : SSet.{u + 1}) ◁ _), comp_lift, lift_whiskerLeft, Category.id_comp,
    Category.comp_id, SSet.comp_const]

end DerivedGeometry.Prestack
