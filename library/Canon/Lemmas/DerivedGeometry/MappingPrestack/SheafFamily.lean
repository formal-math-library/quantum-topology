import Canon.Lemmas.DerivedGeometry.MappingPrestack.PointValues
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnitFrames
import Canon.Lemmas.DerivedGeometry.StructureSheaf

/-!
# The modules of quasi-coherent sheaves at the dg points

A quasi-coherent sheaf on `Z` has a module at each dg point of `Z`, naturally in the sheaf and in
the point.  The sheaf pulled back from the point has the values of that sheaf, the structure
sheaf has the unit modules, and an edge of sheaves gives a family of arrows between modules over
constant algebras.

## Main definitions and results

* `DerivedGeometry.Prestack.sheafFamily`, `DerivedGeometry.Prestack.sheafValues`
* `DerivedGeometry.Prestack.sheafValues_underlyingPullback`
* `DerivedGeometry.Prestack.sheafValues_structureSheaf`
* `DerivedGeometry.Prestack.edgeValues`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}

/-- The family of a single sheaf at the dg points lies over the set with one element. -/
theorem uncurry_qcoh_comp (Z : Prestack k) :
    MonoidalClosed.uncurry ((QCoh Z).ι ≫ (QCohTensor Z).ι ≫ fst _ _) ≫ moduleFamilyProj k =
      lift (fst _ _ ≫ dgPoints.algebra Z) (SSet.const (NFin.pt.{u + 1} 1)) := by
  have hs : (QCoh Z).ι ≫ qcohProj Z = SSet.const (NFin.pt.{u + 1} 1) := fibre_ι_comp _ _
  rw [← Category.assoc ((QCoh Z).ι)]
  refine (uncurry_coCartesianSections_comp _).trans ?_
  refine (congrArg (fun z => (dgPoints Z : SSet.{u + 1}) ◁ z ≫
    dgPoints.algebra Z ▷ NFin.{u + 1}) hs).trans ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc, lift_fst]
  · rw [Category.assoc, whiskerRight_snd, whiskerLeft_snd, lift_snd, comp_const]

/-- The module of a sheaf at a dg point, as a map of the pairs of a point and a sheaf. -/
def sheafFamily (Z : Prestack k) :
    (dgPoints Z : SSet.{u + 1}) ⊗ (QCoh Z : SSet.{u + 1}) ⟶ singleModules k :=
  Subcomplex.lift (MonoidalClosed.uncurry ((QCoh Z).ι ≫ (QCohTensor Z).ι ≫ fst _ _))
    (range_le_fibre _ _ _ (by
      have h := uncurry_qcoh_comp Z =≫ snd _ _
      rwa [moduleFamilyProj, Category.assoc, lift_snd, lift_snd] at h))

/-- The module lies over the algebra of the point. -/
theorem sheafFamily_algebra (Z : Prestack k) :
    sheafFamily Z ≫ (InfinityCat.underlying (moduleFamilyToNFin k)).ι ≫ moduleFamilyToAlgebra k =
      fst _ _ ≫ dgPoints.algebra Z := by
  rw [sheafFamily, Subcomplex.lift_ι_assoc]
  have h := uncurry_qcoh_comp Z =≫ fst _ _
  rwa [moduleFamilyProj, Category.assoc, lift_fst, lift_fst] at h

/-- The modules of one sheaf at the dg points. -/
def sheafValues (x : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    (dgPoints Z : SSet.{u + 1}) ⟶ singleModules k :=
  lift (𝟙 _) (SSet.const x) ≫ sheafFamily Z

/-- The modules of a sheaf are those of its section. -/
theorem sheafValues_ι (x : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    sheafValues x ≫ (InfinityCat.underlying (moduleFamilyToNFin k)).ι =
      (homVertexEquiv _ _).symm x.1.1.1 := by
  rw [sheafValues, Category.assoc, sheafFamily, Subcomplex.lift_ι]
  exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((QCoh Z).ι ≫ (QCohTensor Z).ι ≫ fst _ _) x).symm

omit [Algebra ℚ k] in
/-- The dg point of the terminal prestack over the algebra of a dg point is that point. -/
theorem algebra_pointSection :
    dgPoints.algebra (point k) ≫ pointOfAlgebra (k := k) = 𝟙 _ := by
  ext d x
  exact Subtype.ext (Prod.ext x.2.symm rfl)

/-- **A sheaf pulled back from the point has the values of the sheaf.** -/
theorem sheafValues_underlyingPullback (f : Z ⟶ point k)
    (s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    sheafValues ((underlyingPullback f).app _ s) = dgPoints.algebra Z ≫ valuesOnPoint s := by
  have hι : pullback f ≫ (QCohTensor Z).ι = (QCohTensor (point k)).ι ≫
      (MonoidalClosed.pre (dgPointsMap f)).app (moduleFamily k) ▷ NFin.{u + 1} := rfl
  rw [← cancel_mono (InfinityCat.underlying (moduleFamilyToNFin k)).ι, sheafValues_ι,
    Category.assoc, valuesOnPoint, Subcomplex.lift_ι, valuesOnPointFamily]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) s.1
  refine (congrArg (fun z => (homVertexEquiv _ _).symm z.1) h).trans ?_
  refine (homVertexEquiv_symm_pre_app (dgPointsMap f) _).trans ?_
  have hs : (homVertexEquiv _ _).symm (((QCohTensor (point k)).ι ≫ fst _ _).app _ s.1) =
      lift (𝟙 _) (SSet.const s.1) ≫
        MonoidalClosed.uncurry ((QCohTensor (point k)).ι ≫ fst _ _) :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _
  refine (congrArg (dgPointsMap f ≫ ·) hs).trans ?_
  rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, SSet.comp_const, SSet.comp_const,
    Category.comp_id]
  congr 2
  rw [← dgPointsMap_algebra f, Category.assoc, algebra_pointSection, Category.comp_id]

/-- **The structure sheaf has the unit modules.** -/
theorem sheafValues_structureSheaf (Z : Prestack k) :
    sheafValues (structureSheaf Z) = dgPoints.algebra Z ≫ unitObjectsSection k := by
  rw [← cancel_mono (InfinityCat.underlying (moduleFamilyToNFin k)).ι, sheafValues_ι,
    Category.assoc, unitObjectsSection, Subcomplex.lift_ι]
  exact Equiv.symm_apply_apply _ _

/-- The arrows of modules of an edge of sheaves. -/
def edgeValues {x y : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) :
    (dgPoints Z : SSet.{u + 1}) ⊗ Δ[1] ⟶ singleModules k :=
  (_ ◁ yonedaEquiv.symm e.edge) ≫ sheafFamily Z

/-- The arrows start at the modules of the source. -/
theorem ι₀_edgeValues {x y : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) :
    ι₀ ≫ edgeValues e = sheafValues x := by
  rw [edgeValues, sheafValues, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, ι₀_snd, const_comp,
      yonedaEquiv_symm_app_zero, e.src_eq, lift_snd]

/-- The arrows end at the modules of the target. -/
theorem ι₁_edgeValues {x y : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) :
    ι₁ ≫ edgeValues e = sheafValues y := by
  rw [edgeValues, sheafValues, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, ι₁_snd, const_comp,
      yonedaEquiv_symm_app_one, e.tgt_eq, lift_snd]

/-- The arrows lie over constant algebras. -/
theorem edgeValues_algebra {x y : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) :
    edgeValues e ≫ (InfinityCat.underlying (moduleFamilyToNFin k)).ι ≫ moduleFamilyToAlgebra k =
      fst _ _ ≫ dgPoints.algebra Z := by
  rw [edgeValues, Category.assoc, sheafFamily_algebra, whiskerLeft_fst_assoc]

end DerivedGeometry.Prestack

end
