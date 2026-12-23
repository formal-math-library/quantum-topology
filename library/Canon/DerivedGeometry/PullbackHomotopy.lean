import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Pullback along homotopies of maps of prestacks

A homotopy between two maps of prestacks over animated algebras gives a natural transformation
between the two pullback functors of quasi-coherent sheaves, over pointed finite sets.

## Main definitions

* `DerivedGeometry.Prestack.dgPointsHomotopy`: the homotopy on dg points.
* `DerivedGeometry.Prestack.pullbackHomotopyTensor`: the transformation of symmetric monoidal
  pullbacks.
* `DerivedGeometry.Prestack.pullbackHomotopy`: the transformation on quasi-coherent sheaves.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- A homotopy of maps of points over animated algebras carries pairs of a dg point and a
parameter to dg points. -/
theorem range_dgPointsHomotopy_le (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    Subcomplex.range (lift (((dgPoints X).ι ≫ fst _ _) ▷ Δ[1] ≫ h)
      (fst _ _ ≫ dgPoints.algebra X)) ≤ dgPoints Y := by
  rintro d _ ⟨z, rfl⟩
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hh d)
    ((((dgPoints X).ι ≫ fst _ _) ▷ Δ[1]).app d z)
  exact h1.trans z.1.2

/-- The homotopy that a homotopy of maps of prestacks induces on dg points, constant on the dg
algebras. -/
noncomputable def dgPointsHomotopy (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    (dgPoints X : SSet.{u + 1}) ⊗ Δ[1] ⟶ dgPoints Y :=
  Subcomplex.lift (lift (((dgPoints X).ι ≫ fst _ _) ▷ Δ[1] ≫ h)
    (fst _ _ ≫ dgPoints.algebra X)) (range_dgPointsHomotopy_le h hh)

/-- The homotopy of dg points keeps the dg algebra. -/
theorem dgPointsHomotopy_algebra (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    dgPointsHomotopy h hh ≫ dgPoints.algebra Y = fst _ _ ≫ dgPoints.algebra X := by
  rw [dgPointsHomotopy, Subcomplex.lift_ι_assoc, lift_snd]

variable [Algebra ℚ k]

/-- The family over the dg points of `X` that a pair of a sheaf on `Y` and a parameter gives: the
sheaf at the values of the homotopy. -/
noncomputable def pullbackHomotopyFamily (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    (QCohTensor Y : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (ihom (dgPoints X : SSet.{u + 1})).obj (moduleFamily k) :=
  MonoidalClosed.curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ dgPointsHomotopy h hh)
    (snd _ _ ≫ fst _ _) ≫ MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _))

/-- The family lies over the dg algebras of the dg points of `X`. -/
theorem pullbackHomotopyFamily_comp (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    pullbackHomotopyFamily h hh ≫ (ihom _).map (moduleFamilyProj k) =
      (fst _ _ ≫ qcohProj Y) ≫
        MonoidalClosed.curry (dgPoints.algebra X ▷ InfinityCat.NFin.{u + 1}) := by
  have key : ((QCohTensor Y).ι ≫ fst _ _) ≫ (ihom _).map (moduleFamilyProj k) =
      qcohProj Y ≫ MonoidalClosed.curry (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) :=
    (Category.assoc _ _ _).trans (InfinityCat.coCartesianSectionsFamily_comp _ _)
  rw [pullbackHomotopyFamily, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, key, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  congr 1

/-- The families at the values of a homotopy are coCartesian sections. -/
theorem range_pullbackHomotopyTensor_le (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    Subcomplex.range (lift (pullbackHomotopyFamily h hh) (fst _ _ ≫ qcohProj Y)) ≤
      QCohTensor X := by
  have hvertex : ∀ w : ((QCohTensor Y : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌,
      (pullbackHomotopyFamily h hh).app _ w ∈ ({s | ∀ e : (dgPoints X : SSet.{u + 1}) _⦋1⦌,
        InfinityCat.IsCoCartesianEdge (moduleFamilyProj k)
          (((InfinityCat.homVertexEquiv _ _).symm s).app _ e)} :
        Set (((ihom (dgPoints X : SSet.{u + 1})).obj (moduleFamily k)) _⦋0⦌)) := by
    intro w e
    have hs' : InfinityCat.IsCoCartesianEdge (moduleFamilyProj k)
        (((InfinityCat.homVertexEquiv _ _).symm
          (((QCohTensor Y).ι ≫ fst _ _).app _ w.1)).app _
            ((dgPointsHomotopy h hh).app _ (e, (Δ[1] : SSet.{u + 1}).σ 0 w.2))) :=
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 w.1.2.2 _
    rw [InfinityCat.homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply,
      InfinityCat.lift_id_const_app_one] at hs'
    rw [pullbackHomotopyFamily, InfinityCat.homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry, NatTrans.comp_app_apply, InfinityCat.lift_id_const_app_one]
    exact hs'
  rintro d _ ⟨z, rfl⟩
  refine ⟨?_, InfinityCat.range_le_fullSubcomplex (pullbackHomotopyFamily h hh) hvertex d
    ⟨z, rfl⟩⟩
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullbackHomotopyFamily_comp h hh) d) z :)

/-- The natural transformation between the pullbacks along the two ends of a homotopy of maps of
prestacks, on the symmetric monoidal infinity-categories of quasi-coherent sheaves: the value at a
point is the sheaf at the path of its images.

See more: gaitsgory-rozenblyum-vol1 p.180
Convention: a homotopy of maps of prestacks is a map of points from the product with Δ[1] over animated algebras; it is constant on the dg algebra that presents the algebra of a point. -/
noncomputable def pullbackHomotopyTensor (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    (QCohTensor Y : SSet.{u + 1}) ⊗ Δ[1] ⟶ QCohTensor X :=
  Subcomplex.lift (lift (pullbackHomotopyFamily h hh) (fst _ _ ≫ qcohProj Y))
    (range_pullbackHomotopyTensor_le h hh)

/-- The transformation lies over pointed finite sets. -/
theorem pullbackHomotopyTensor_proj (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    pullbackHomotopyTensor h hh ≫ qcohProj X = fst _ _ ≫ qcohProj Y := by
  exact (Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

/-- The natural transformation between the pullbacks of quasi-coherent sheaves along the two ends
of a homotopy of maps of prestacks.

See more: gaitsgory-rozenblyum-vol1 p.180
Convention: a homotopy of maps of prestacks is a map of points from the product with Δ[1] over animated algebras; it is constant on the dg algebra that presents the algebra of a point. -/
noncomputable def pullbackHomotopy (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    (QCoh Y : SSet.{u + 1}) ⊗ Δ[1] ⟶ QCoh X :=
  Subcomplex.lift ((QCoh Y).ι ▷ Δ[1] ≫ pullbackHomotopyTensor h hh)
    (InfinityCat.range_le_fibre _ _ _ (by
      rw [Category.assoc, pullbackHomotopyTensor_proj, whiskerRight_fst_assoc,
        InfinityCat.fibre_ι_comp, SSet.comp_const]))

end DerivedGeometry.Prestack
