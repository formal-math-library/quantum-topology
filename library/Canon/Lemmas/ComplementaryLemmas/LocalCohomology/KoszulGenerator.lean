import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.CompactGenerator
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint
import Canon.Lemmas.CategoryTheory.UniversalArrowShift
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellTransport
import Canon.Lemmas.DerivedGeometry.ClosedSupport.TorsionBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleCategoryBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.TransportBaseChange
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesGenerated

/-!
# Modules over a dg algebra with support in a closed subscheme

Let `f₁, …, fₘ` be functions on a semifree commutative dg algebra `R`. The modules over `R` that
become zero after inverting any one of the functions are those with torsion homology. They have a
compact generator, the dual of the Koszul algebra, so they form a coreflective subcategory.

## Main results

* `ComplementaryLemmas.LocalCohomology.preservesSmallColimits_baseChange`: base change of modules.
* `ComplementaryLemmas.LocalCohomology.isZero_hoBaseChange_iff`: modules killed by base change.
* `ComplementaryLemmas.LocalCohomology.exists_isLeftAdjoint_supported`: sections with support.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat InfinityFoundations DerivedGeometry
open CategoryTheory.Triangulated.CompactThick FurtherNotions.PerfectModules
open CommDGAlgCat
open SatakeTheory (StableHomotopy)

noncomputable section

namespace ComplementaryLemmas.LocalCohomology

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Base change of modules preserves small colimits. -/
theorem preservesSmallColimits_baseChange (φ : R.1 ⟶ S.1) :
    SSet.PreservesSmallColimits.{u} (moduleCategoryBaseChange φ) := by
  obtain ⟨F, F₁, G, hF, hFm, hF₁, -, _, _, ⟨adj⟩⟩ := exists_transport_restriction φ
  have h := areNaturallyEquivalent_underlyingMap_baseChange φ hF hFm
  obtain rfl : F₁ = InfinityCat.underlyingMap F hFm.1 := by
    rw [← cancel_mono (underlying (modProj (algebraVertex S))).ι, InfinityCat.underlyingMap_ι, hF₁]
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun _ hK => hasColimitsOfShape_of_isCocomplete (isCocomplete_moduleCategory S) hK)
    (fun _ _ _ _ hc => adj.mapsToColimit hc) h

/-- A module, as an object of the triangulated category of modules. -/
abbrev hoModule (M : SemifreeModule R.1.obj) :
    StableHomotopy (isStableCategory_moduleCategory R) :=
  hoObj (moduleObject R M)

/-- Base change on the homotopy categories of modules. -/
abbrev hoBaseChange (φ : R.1 ⟶ S.1) : StableHomotopy (isStableCategory_moduleCategory R) ⥤
    StableHomotopy (isStableCategory_moduleCategory S) :=
  StableHomotopy.map _ _ (moduleCategoryBaseChange φ)

/-- A module is a zero object of the homotopy category exactly if it is acyclic. -/
theorem isZero_hoModule_iff (M : SemifreeModule R.1.obj) :
    IsZero (hoModule M) ↔ M.toDGModule.IsAcyclic := by
  refine ⟨fun h n x hx => ?_, fun h => isZero_hoObj_moduleObject fun n => h n⟩
  obtain ⟨f, hf⟩ := SemifreeModule.exists_hom_unitShift hx
  have h := (SemifreeModule.homClass_eq_iff_unitShift f 0 PUnit.unit).1
    (homMk_chainMapEdge_eq_iff.1 (h.eq_of_tgt (moduleClass (R := R) f) (moduleClass 0)))
  rw [DGModule.zero_apply, sub_zero] at h
  exact Eq.mpr (congrArg (· ∈ _) (hf PUnit.unit).symm) h

/-- A base change of a module is a zero object exactly if it is acyclic. -/
theorem isZero_hoBaseChange_iff (φ : R.1 ⟶ S.1) (M : SemifreeModule R.1.obj) :
    IsZero ((hoBaseChange φ).obj (hoModule M)) ↔ (M.baseChange φ.hom).toDGModule.IsAcyclic := by
  have h : (hoBaseChange φ).obj (hoModule M) = hoModule (M.baseChange φ.hom) :=
    congrArg hoObj (moduleCategoryBaseChange_moduleObject φ M)
  rw [h]
  exact isZero_hoModule_iff _

variable {m : ℕ} (f : Fin m → zeroCycles R.1)

/-- The algebra with a function inverted, as a semifree algebra. -/
abbrev openSemifree (f : zeroCycles R.1) : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨openPoint f, isSemifree_openPoint R.2 f⟩

/-- **The Koszul algebra has a universal arrow to the base change of a torsion module.** -/
theorem exists_isUniversalArrowTo : ∃ (D : SemifreeModule R.1.obj)
    (η : hoModule (R := koszulSemifree f) (SemifreeModule.unit (koszulAlgebra f).obj) ⟶
      (hoBaseChange (S := koszulSemifree f) (koszulIncl f)).obj (hoModule D)),
    (∀ i, D.toDGModule.IsTorsionAt (f i).1) ∧ Functor.IsUniversalArrowTo _ η := by
  obtain ⟨D, -, e, hD, -, he, -⟩ :=
    exists_isUniversalArrow_koszul f (SemifreeModule.unit (koszulAlgebra f).obj)
  have := quasicategory_moduleCategory R
  have := quasicategory_moduleCategory (koszulSemifree f)
  have hq (B : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
      Quasicategory (fibre (moduleFamilyProj k) (modulePoint B) : SSet.{u + 1}) := by
    have := (isCoCartesianFibration_moduleFamilyProj k).1
    exact quasicategory_fibre _ _
  have := hq R
  have := hq (koszulSemifree f)
  let a (B : {R : CommDGAlgCat.{u} k // IsSemifree R}) := (semifreeFibreIso B).symm ≪≫
    moduleNerveIso B
  have ha (B : {R : CommDGAlgCat.{u} k // IsSemifree R}) (M : SemifreeModule B.1.obj) :
      (a B).hom.app _ (moduleFibreVertex B M) = moduleObject B M :=
    (congrArg ((moduleNerveIso B).hom.app _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (semifreeFibreIso B).hom_inv_id (op ⦋0⦌)) _)).trans
        (toModuleCategory_vertexOf M)
  have hF : (a R).hom ≫ moduleCategoryBaseChange (R := R) (S := koszulSemifree f) (koszulIncl f) =
      fibreBaseChange (R := R) (S := koszulSemifree f) (koszulIncl f) ≫
        (a (koszulSemifree f)).hom := by
    simp [a, fibreBaseChange, moduleCategoryBaseChange]
  let e' : Edge ((a (koszulSemifree f)).hom.app _ (moduleFibreVertex (koszulSemifree f) _))
      ((moduleCategoryBaseChange (R := R) (S := koszulSemifree f) (koszulIncl f)).app _
        ((a R).hom.app _ (moduleFibreVertex R D))) :=
    Edge.mk ((a (koszulSemifree f)).hom.app _ e.edge) (e.map (a (koszulSemifree f)).hom).src_eq
      ((e.map (a (koszulSemifree f)).hom).tgt_eq.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) _).symm)
  have h := IsUniversalArrow.of_isos (a R) (a (koszulSemifree f)) hF he e' rfl
  let η := e'.ofEq (ha _ _) (congrArg _ (ha R D))
  have hη : IsUniversalArrow _ η := h.of_endpoints_eq (ha _ _) (ha R D) η rfl
  exact ⟨D, Truncated.HomotopyCategory.homMk η.toTruncated, hD, fun W => hη.bijective_homMk W.as.as⟩

/-- **The modules that become zero after inverting any one of the functions have a compact
generator**, the dual of the Koszul algebra. -/
theorem exists_compactGenerator :
    ∃ D : StableHomotopy (isStableCategory_moduleCategory R), factorsFiniteSums.{u} _ D ∧
      (∀ i, IsZero ((hoBaseChange (S := openSemifree (f i)) (openPointIncl (f i))).obj D)) ∧
      ∀ Z, (∀ i, IsZero ((hoBaseChange (S := openSemifree (f i)) (openPointIncl (f i))).obj Z)) →
        (∀ (n : ℤ) (g : D⟦n⟧ ⟶ Z), g = 0) → IsZero Z := by
  obtain ⟨D, η, hD, hη⟩ := exists_isUniversalArrowTo f
  have hB := preservesSmallColimits_baseChange (R := R) (S := koszulSemifree f) (koszulIncl f)
  have := FurtherTheory.StableHomotopy.hasCoproducts
    (hC := isStableCategory_moduleCategory (koszulSemifree f)) (isCocomplete_moduleCategory _)
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_moduleCategory R)
    (hD := isStableCategory_moduleCategory (koszulSemifree f)) (isCocomplete_moduleCategory R) hB
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_moduleCategory R)
    (hD := isStableCategory_moduleCategory (koszulSemifree f)) hB
  refine ⟨hoModule D, hη.factorsFiniteSums (factorsFiniteSums_unit (koszulSemifree f)),
    fun i => (isZero_hoBaseChange_iff (S := openSemifree (f i)) _ D).2
      ((isAcyclic_baseChange_openPointIncl_iff (f i) D).2 (hD i)), fun Z hZ h₀ => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, hoModule M = Z := exists_hoObj_moduleObject_eq (R := R) Z
  have hM (i : Fin m) : M.toDGModule.IsTorsionAt (f i).1 :=
    (isAcyclic_baseChange_openPointIncl_iff (f i) M).1
      ((isZero_hoBaseChange_iff (S := openSemifree (f i)) (openPointIncl (f i)) M).1 (hZ i))
  have hK := isZero_hoBaseChange_iff (S := koszulSemifree f) (koszulIncl f) M
  refine (isZero_hoModule_iff M).2 (isAcyclic_of_baseChange_koszulIncl M f hM (hK.1 ?_))
  refine isZero_of_forall_isShift_unit _ fun n y hy => ⟨fun a b => ?_⟩
  obtain ⟨i⟩ := StableHomotopy.nonempty_shift_iso
    (isStableCategory_moduleCategory (koszulSemifree f)) hy
  obtain ⟨a', ha⟩ := (hη.shift n _).2 (i.hom ≫ a)
  obtain ⟨b', hb⟩ := (hη.shift n _).2 (i.hom ≫ b)
  exact (i.cancel_iso_hom_left a b).1 (ha.symm.trans (Eq.trans (by rw [h₀ n a', h₀ n b']) hb))

/-- A module is a zero object exactly if it is acyclic. -/
theorem isZeroVertex_moduleObject_iff (M : SemifreeModule R.1.obj) :
    IsZeroVertex (moduleCategory R) (moduleObject R M) ↔ M.toDGModule.IsAcyclic :=
  (FurtherTheory.isZeroVertex_iff_isZero (isStableCategory_moduleCategory R)).trans
    (isZero_hoModule_iff M)

/-- A base change of a module is a zero object exactly if it is acyclic. -/
theorem isZeroVertex_baseChange_iff (φ : R.1 ⟶ S.1) (M : SemifreeModule R.1.obj) :
    IsZeroVertex (moduleCategory S) ((moduleCategoryBaseChange φ).app _ (moduleObject R M)) ↔
      (M.baseChange φ.hom).toDGModule.IsAcyclic := by
  rw [moduleCategoryBaseChange_moduleObject]
  exact isZeroVertex_moduleObject_iff _

/-- **Support is torsion**: a module becomes acyclic over the algebras where the functions generate
the unit ideal exactly if its homology is torsion at each of them. -/
theorem forall_isAcyclic_baseChange_iff (M : SemifreeModule R.1.obj) :
    (∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      Ideal.span (Set.range fun i => toZeroHomology S.1 (zeroCyclesMap φ (f i))) = ⊤ →
        (M.baseChange φ.hom).toDGModule.IsAcyclic) ↔
      ∀ i, M.toDGModule.IsTorsionAt (f i).1 :=
  ⟨fun h i => (isAcyclic_baseChange_openPointIncl_iff (f i) M).1 (h (openSemifree (f i)) _
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
      (isUnit_toZeroHomology_openPointIncl (f i)))),
    fun h _ φ hφ => DGModule.isAcyclic_of_span_eq_top hφ fun i =>
      isTorsionAt_baseChange φ (f i) (h i)⟩

/-- Torsion of a module at some functions, on its object. -/
theorem forall_isZeroVertex_baseChange_iff (M : SemifreeModule R.1.obj) :
    (∀ i, IsZeroVertex (moduleCategory (openSemifree (f i)))
      ((moduleCategoryBaseChange (S := openSemifree (f i)) (openPointIncl (f i))).app _
        (moduleObject R M))) ↔ ∀ i, M.toDGModule.IsTorsionAt (f i).1 :=
  forall_congr' fun i => (isZeroVertex_baseChange_iff (S := openSemifree (f i)) _ M).trans
    (isAcyclic_baseChange_openPointIncl_iff (f i) M)

/-- The objects of the modules that become acyclic where the functions generate the unit ideal. -/
theorem moduleObject_mem_image_iff (M : SemifreeModule R.1.obj) :
    moduleObject R M ∈ moduleObject R '' {M | ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (φ : R.1 ⟶ S.1),
      Ideal.span (Set.range fun i => toZeroHomology S.1 (zeroCyclesMap φ (f i))) = ⊤ →
        ∀ n, (M.baseChange φ.hom).toDGModule.HomologyVanishes n} ↔
      ∀ i, M.toDGModule.IsTorsionAt (f i).1 := by
  refine ⟨fun ⟨N, hN, e⟩ => ?_, fun h => ⟨M, (forall_isAcyclic_baseChange_iff f M).2 h, rfl⟩⟩
  rw [← forall_isZeroVertex_baseChange_iff, ← e, forall_isZeroVertex_baseChange_iff]
  exact (forall_isAcyclic_baseChange_iff f N).1 hN

/-- **The modules with support in the zero locus of functions form a coreflective subcategory.** -/
theorem exists_isLeftAdjoint_supported {P : Set ((moduleCategory R) _⦋0⦌)}
    (hP : ∀ M, moduleObject R M ∈ P ↔ ∀ i, M.toDGModule.IsTorsionAt (f i).1) :
    ∃ G : moduleCategory R ⟶ InfinityCat.fullSubcomplex (moduleCategory R) P,
      InfinityCat.IsLeftAdjoint (InfinityCat.fullSubcomplex (moduleCategory R) P).ι G := by
  obtain ⟨D, hD, hDf, hdet⟩ := exists_compactGenerator f
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_moduleCategory R)) :=
    locallySmall_moduleCategory R
  obtain rfl : P = {x | ∀ i, IsZeroVertex (moduleCategory (openSemifree (f i)))
      ((moduleCategoryBaseChange (S := openSemifree (f i)) (openPointIncl (f i))).app _ x)} := by
    ext x
    obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
    exact (hP M).trans (forall_isZeroVertex_baseChange_iff f M).symm
  exact exists_isLeftAdjoint_killed (isStableCategory_moduleCategory R)
    (isCocomplete_moduleCategory R) (fun i => isStableCategory_moduleCategory (openSemifree (f i)))
    (fun i => preservesSmallColimits_baseChange (S := openSemifree (f i)) (openPointIncl (f i)))
    hD hDf hdet

end ComplementaryLemmas.LocalCohomology
