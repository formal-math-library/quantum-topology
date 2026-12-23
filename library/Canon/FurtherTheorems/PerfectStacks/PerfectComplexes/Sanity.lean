import Canon.FurtherTheorems.PerfectStacks.PerfectComplexes
import Canon.DerivedGeometry.SimplicialMonoidalPullback.Sanity
import Canon.Models.FurtherNotions.PerfectStack
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.FurtherTheorems.PerfectStacks.PerfectPullback
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Rigid
import Canon.Models.FurtherTheorems.PerfectStacks.TwoPoints

/-!
# Tests for perfect complexes on a prestack

* `mem_iff_isPerfectComplex`: the objects of `Perf(Y)` are the sheaves whose value at every affine
  is a perfect module; on an affine derived scheme `Spec A` they are the perfect `A`-modules,
  `exists_isEquivalence_of_isStronglyInitial`, and on a perfect stack the compact sheaves,
  `mem_iff_isCardinalCompact`.
* `structureSheaf_mem`, `exists_notMem`: the structure sheaf is a perfect complex, and over a
  nonzero ring some sheaf on `Spec k` is none.
* `mem_iff_forall`: a family of sheaves is one of perfect complexes if all its members are.
* `isFullyFaithful_ι`, `isSymmetricMonoidal`, `isSymMonFunctor_ι`, `isDualisable`: the perfect
  complexes form a full symmetric monoidal subcategory of the sheaves, and each has a dual in it.
* `perfMonoidalPullback_comp_inclusion`, `perfMonoidalPullback_id`, `perfMonoidalPullback_comp`,
  `isMonoidalFunctor_perfMonoidalPullback`: pullback of perfect complexes is that of sheaves, it is
  functorial and monoidal.
* `exists_pullback_depends_on_map`: a perfect complex on two points that is the structure sheaf at
  one of them and zero at the other.
-/

namespace FurtherTheorems.PerfectStacks.PerfectComplexesSanity

universe u

open CategoryTheory Simplicial Limits SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The objects of the symmetric monoidal infinity-category `Perf(Y)` are the perfect complexes: the
quasi-coherent sheaves whose value at every affine is a perfect module. -/
theorem mem_iff_isPerfectComplex {Y : Prestack k} (M : (QC Y : SSet.{u + 1}) _⦋0⦌) :
    M.1 ∈ (perfTensor Y).obj _ ↔ M ∈ (FurtherNotions.perfectComplexes Y).obj _ :=
  mem_perfTensor_iff.trans (FurtherNotions.isDualisable_iff_mem_perfectComplexes M)

/-- On a perfect stack the perfect complexes are the compact sheaves. -/
theorem mem_iff_isCardinalCompact {Y : Prestack k} (hY : IsPerfectQC Y)
    (M : (QC Y : SSet.{u + 1}) _⦋0⦌) :
    M.1 ∈ (perfTensor Y).obj _ ↔ SSet.IsCardinalCompact Cardinal.aleph0.{u} M :=
  mem_perfTensor_iff.trans (FurtherNotions.isCardinalCompact_iff_isDualisable hY M).symm

/-- On an affine derived scheme `Spec A` the perfect complexes are the perfect `A`-modules: the
equivalence of the sheaves with the modules over the algebra of an initial point identifies them. -/
theorem exists_isEquivalence_of_isStronglyInitial {Y : Prestack k}
    {v : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v) :
    ∃ (e : (QCTensor Y : SSet.{u + 1}) ⟶
        (fibre (simplicialModuleFamilyProj k ≫ CartesianMonoidalCategory.fst _ NFin.{u + 1})
          ((simplicialPointsOf.algebra Y).app _ v) : SSet.{u + 1}))
      (he : e ≫ familyFibreProj (simplicialModuleFamilyProj k)
        ((simplicialPointsOf.algebra Y).app _ v) = qcProj Y), InfinityCat.IsEquivalence e ∧
      ∀ M : (QC Y : SSet.{u + 1}) _⦋0⦌, M.1 ∈ (perfTensor Y).obj _ ↔
        FurtherNotions.IsPerfectModule ((simplicialPointsOf.algebra Y).app _ v)
          ((fibreMap e he (NFin.pt 1)).app _ M) := by
  obtain ⟨e, h, he⟩ := FurtherTheory.exists_isEquivalence_qc_of_isStronglyInitial Y hv
  let D : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, familyFibreProj _ _,
    (isCoCartesianFamily_simplicialModuleFamilyProj k).2 ((simplicialPointsOf.algebra Y).app _ v)⟩
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hC := (qcMonoidal Y).isSymmetricMonoidal.isCoCartesianFibration
  have hD := D.isSymmetricMonoidal.isCoCartesianFibration
  have hsm : IsSymMonFunctor (qcProj Y) D.proj e :=
    ⟨he, (CatTransfer.exists_inverse_preserving hC hD (h.isEquivalenceOver hC hD he)).2.1⟩
  exact ⟨e, he, h, fun M => mem_perfTensor_iff.trans (Iff.trans
    ⟨Operators.isDualisable_map (C := qcMonoidal Y) (D := D) hsm,
      InfinityCat.IsEquivalence.isDualisable_of_app (C := qcMonoidal Y) (D := D) hsm h⟩
    (FurtherNotions.isDualisable_iff_isPerfectModule _ _))⟩

/-- The structure sheaf is a perfect complex on every prestack. -/
theorem structureSheaf_mem {Y : Prestack k} {M : (QC Y : SSet.{u + 1}) _⦋0⦌}
    (hM : IsUnitVertex (qcProj Y) M.1) : M.1 ∈ (perfTensor Y).obj _ := by
  obtain ⟨i⟩ := Operators.nonempty_objColour_iso_unit (C := qcMonoidal Y) (hM.isUnitObject _)
  exact mem_perfTensor_iff.2 ((Operators.isDualisable_iff_exactPairing (C := qcMonoidal Y)).2
    ⟨MonoidalCategory.tensorUnit _,
      ⟨@exactPairingCongrLeft _ _ _ _ _ _ exactPairingUnit i⟩⟩)

/-- Over a nonzero ring there is a sheaf on `Spec k` that is no perfect complex. -/
theorem exists_notMem [Nontrivial k] :
    ∃ M : (QC (point k) : SSet.{u + 1}) _⦋0⦌, M.1 ∉ (perfTensor (point k)).obj _ :=
  (FurtherTheory.exists_not_isDualisable_point k).imp fun _ h hM => h.2 (mem_perfTensor_iff.1 hM)

/-- A family of sheaves, with members `M i` given by coCartesian edges, lies in `Perf(Y)` exactly
when all its members are perfect complexes. -/
theorem mem_iff_forall {Y : Prestack k} {n : ℕ} {x : (QCTensor Y : SSet.{u + 1}) _⦋0⦌}
    {M : Fin n → (QC Y : SSet.{u + 1}) _⦋0⦌} (e : ∀ i, Edge x (M i).1)
    (he : ∀ i, (qcProj Y).app _ (e i).edge = (NFin.rho n i).edge)
    (hc : ∀ i, IsCoCartesianEdge (qcProj Y) (e i).edge)
    (hx : (qcProj Y).app _ x = NFin.pt n) :
    x ∈ (perfTensor Y).obj _ ↔ ∀ i, (M i).1 ∈ (perfTensor Y).obj _ := by
  refine ⟨fun h i => ?_, fun h => (vertex_mem_fullSubcomplex_iff _).2 fun m hm i => ?_⟩
  · have h' : x ∈ dualisableFamilies (qcMonoidal Y) := (vertex_mem_fullSubcomplex_iff _).1 h
    exact mem_perfTensor_iff.2 (isDualisable_of_isCoCartesianEdge (C := qcMonoidal Y) hx (h' n hx)
      (hc i))
  · obtain rfl : n = m := NFin.pt_injective (hx.symm.trans hm)
    exact ⟨M i, mem_perfTensor_iff.1 (h i), e i, he i, hc i⟩

/-- Perfect complexes form a full subcategory: the maps between them are all maps of sheaves. -/
theorem isFullyFaithful_ι (Y : Prestack k) : InfinityCat.IsFullyFaithful (perfTensor Y).ι := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := (qcMonoidal Y).isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (QCTensor Y : SSet.{u + 1}) := quasicategory_of_innerFibration (qcProj Y)
  exact isFullyFaithful_fullSubcomplex_ι _

/-- Perfect complexes form a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal (Y : Prestack k) : IsSymmetricMonoidal (perfProj Y) :=
  isSymmetricMonoidal_perfProj Y

/-- The inclusion in the quasi-coherent sheaves is a symmetric monoidal functor. -/
theorem isSymMonFunctor_ι (Y : Prestack k) :
    IsSymMonFunctor (perfProj Y) (qcProj Y) (perfTensor Y).ι :=
  isSymMonFunctor_perfTensor_ι Y

/-- Every perfect complex has a dual that is a perfect complex. -/
theorem isDualisable (Y : Prestack k) (M : (underlying (perfProj Y) : SSet.{u + 1}) _⦋0⦌) :
    IsDualisable (perfProj Y) M :=
  isDualisable_perfProj Y M

section Pullback

variable {X Y Z : Prestack k}

/-- The inclusion of the perfect complexes in the sheaves, over `N(Δᵒᵖ)`. -/
noncomputable abbrev inclusion (Y : Prestack k) :
    associativeMonoidalTotal (perfProj Y) ⟶ associativeMonoidalTotal (qcProj Y) :=
  pullback.lift (pullback.fst _ _ ≫ (perfTensor Y).ι) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

/-- Pullback of a perfect complex is its pullback as a quasi-coherent sheaf. -/
theorem perfMonoidalPullback_comp_inclusion (f : X ⟶ Y) :
    perfMonoidalPullback f ≫ inclusion X = inclusion Y ≫ qcMonoidalPullback f := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, perfMonoidalPullback_fst,
      SimplicialMonoidalPullbackSanity.qcMonoidalPullback_fst, pullback.lift_fst_assoc,
      Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, Category.assoc]
    exact (perfMonoidalPullback_proj f).trans
      ((congrArg _ (qcMonoidalPullback_proj f)).trans (pullback.lift_snd _ _ _)).symm

/-- Pullback of perfect complexes along the identity changes nothing. -/
theorem perfMonoidalPullback_id (Y : Prestack k) : perfMonoidalPullback (𝟙 Y) = 𝟙 _ := by
  refine perf_hom_ext ?_ ?_
  · rw [perfMonoidalPullback_fst, SimplicialQCohSanity.qcPullback_id, Category.comp_id,
      Category.id_comp]
  · rw [perfMonoidalPullback_proj, Category.id_comp]

/-- Pullback of perfect complexes along a composite is the composite, in the opposite order. -/
theorem perfMonoidalPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    perfMonoidalPullback (f ≫ g) = perfMonoidalPullback g ≫ perfMonoidalPullback f :=
  PerfectStacks.perfMonoidalPullback_comp f g

/-- Pullback of perfect complexes is a monoidal functor. -/
theorem isMonoidalFunctor_perfMonoidalPullback (f : X ⟶ Y) :
    IsMonoidalFunctor (associativeMonoidal (perfProj Y)) (associativeMonoidal (perfProj X))
      (perfMonoidalPullback f) :=
  PerfectStacks.isMonoidalFunctor_perfMonoidalPullback f

/-- On the constant prestack with two points there is a perfect complex that is the structure sheaf
at one point and zero at the other: its pullback along the one inclusion of the point is a unit, its
pullback along the other is none. -/
theorem exists_pullback_depends_on_map [Nontrivial k] :
    ∃ (Y : Prestack k) (f g : point k ⟶ Y) (a : (associativeMonoidalTotal (perfProj Y)) _⦋0⦌),
      IsUnitVertex (qcProj (point k))
        ((perfMonoidalPullback f ≫ pullback.fst _ _ ≫ (perfTensor _).ι).app _ a) ∧
      ¬ IsUnitVertex (qcProj (point k))
        ((perfMonoidalPullback g ≫ pullback.fst _ _ ≫ (perfTensor _).ι).app _ a) := by
  obtain ⟨M, hM, h₁, h₀⟩ := exists_isDualisable_twoPoints k
  obtain ⟨a, ha, -⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (perfProj (FurtherTheory.IntegralKernel.twoPoints k)) (NDelta.cut.{u + 1} 1))
      (Δ := Opposite.op ⦋0⦌) ⟨M.1, mem_perfTensor_iff.2 hM⟩ (NDelta.corolla 1)
        (((vertex_mem_fibre_iff _ _ _).1 M.2).trans (NDelta.cut_corolla 1).symm)
  refine ⟨_, FurtherTheory.IntegralKernel.atPoint k true,
    FurtherTheory.IntegralKernel.atPoint k false, a, ?_, ?_⟩
  · rw [perfMonoidalPullback_fst, NatTrans.comp_app_apply, ha]
    exact h₁
  · rw [perfMonoidalPullback_fst, NatTrans.comp_app_apply, ha]
    exact h₀

end Pullback

end FurtherTheorems.PerfectStacks.PerfectComplexesSanity
