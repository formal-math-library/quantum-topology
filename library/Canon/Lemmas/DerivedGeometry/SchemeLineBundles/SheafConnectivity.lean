import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Connective
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.ComplexVanishing
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.TupleSheaves
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.UniversalPowers
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Connectivity of the sheaf of a complex

The sheaf on the stack of a scheme that comes from a K-flat complex without terms in positive
cohomological degrees is connective.

## Main definitions and results

* `DerivedGeometry.IsSheafFunctor.sheaf`: the sheaf of a complex;
* `DerivedGeometry.IsSheafFunctor.sheaf_mem_connectiveSheaves`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace DerivedGeometry

open Scheme (KFlatTuple)

variable {k : Type u} [Field k] [CharZero k]
  {c : CocartesianLifts (KFlatTuple.proj (P := qcsSchemes k))} {X : (qcsSchemes k).FullSubcategory}
  {Z : Prestack k} {s : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
    (Prestack.dgPoints Z : SSet.{u + 1})}
  {Λ : kFlatFibre X ⟶ (Prestack.QCohTensor Z : SSet.{u + 1})} (h : IsSheafFunctor c X s Λ)

include h in
/-- The sheaf of a complex lies over one point. -/
theorem IsSheafFunctor.tupleSheaf_mem
    (K : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    tupleSheaf Λ (fun _ : Fin 1 => K) ∈ (Prestack.QCoh Z).obj (op ⦋0⦌) := by
  let v : (kFlatFibre X) _⦋0⦌ :=
    (nerveFamilyFibreIso _ X).hom.app _ (nerveEquiv.symm (overScheme fun _ : Fin 1 => K))
  exact (vertex_mem_fibre_iff _ _ _).2 ((ConcreteCategory.congr_hom
    (NatTrans.congr_app h.comp_proj (op ⦋0⦌)) v).trans (ComposableArrows.ext₀ rfl))

/-- The sheaf of a complex. -/
def IsSheafFunctor.sheaf (K : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌ :=
  ⟨tupleSheaf Λ fun _ : Fin 1 => K, h.tupleSheaf_mem K⟩

variable (c X) in
/-- The positions of the modules of a tuple are those of the tuple. -/
theorem tupleValues_toNFin : tupleValues c X ≫ moduleFamilyToNFin k = snd _ _ ≫ tuplePositions X := by
  have h : moduleFamilyToNFin k = moduleFamilyProj k ≫ snd _ _ := (lift_snd _ _).symm
  refine (congrArg (tupleValues c X ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ snd _ _) (tupleValues_proj c X)).trans ?_))
  rw [Category.assoc, whiskerRight_snd, whiskerLeft_snd]

variable (c) in
/-- The modules of a complex at an affine point, over the fixed point. -/
theorem homologyVanishes_const_tupleValues
    (K : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory)
    (x : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements) _⦋0⦌)
    {v : (kFlatFibre X) _⦋0⦌} (hv : v.1 = ComposableArrows.mk₀ ((KFlatTuple.single X).obj K))
    {n : ℤ} (hK : Limits.IsZero (K.obj.X (-n))) :
    ∀ a, ((tupleOf ((lift (SSet.const x) (𝟙 (kFlatFibre X)) ≫ tupleValues c X).app _ v)).obj
      a).toDGModule.HomologyVanishes n := by
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
  rw [NatTrans.comp_app_apply]
  exact homologyVanishes_tupleValues_single c K x _ (ComposableArrows.ext₀ rfl) hv hK

omit [CharZero k] in
/-- The position of a complex. -/
theorem tuplePositions_app_single {K : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory}
    {v : (kFlatFibre X) _⦋0⦌} (hv : v.1 = ComposableArrows.mk₀ ((KFlatTuple.single X).obj K)) :
    (tuplePositions X).app _ v = NFin.pt 1 := by
  refine (congrArg ((operatorToNFin (KFlatTuple.proj (P := qcsSchemes k))).app _) hv).trans ?_
  exact ComposableArrows.ext₀ rfl

include h in
/-- The modules of the sheaf of a complex at the affine points have no homology in a degree in
which the complex is zero. -/
theorem IsSheafFunctor.homologyVanishes_app
    (K : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory)
    (x : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements) _⦋0⦌)
    {v : (kFlatFibre X) _⦋0⦌} (hv : v.1 = ComposableArrows.mk₀ ((KFlatTuple.single X).obj K))
    {n : ℤ} (hK : Limits.IsZero (K.obj.X (-n))) :
    ∀ a, ((tupleOf ((Λ ≫ coCartesianSectionsEval (moduleFamilyProj k)
      (Prestack.dgPoints.algebra Z ▷ NFin.{u + 1}) (s.app _ x)).app _ v)).obj
        a).toDGModule.HomologyVanishes n := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hM : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have hE : (lift (SSet.const x) (𝟙 (kFlatFibre X)) ≫ tupleValues c X) ≫ moduleFamilyToNFin k =
      tuplePositions X := by
    rw [Category.assoc, tupleValues_toNFin, lift_snd_assoc, Category.id_comp]
  refine homologyVanishes_of_areNaturallyEquivalentOver
    (CatTransfer.areNaturallyEquivalentOver_symm hM (h.values x)) v ?_
      (homologyVanishes_const_tupleValues c K x hv hK)
  rw [← NatTrans.comp_app_apply, hE]
  exact tuplePositions_app_single hv

open Prestack in
/-- **The sheaf of a complex in non-positive cohomological degrees is connective.** -/
theorem IsSheafFunctor.sheaf_mem_connectiveSheaves {η : (schemeOrdinaryPoints k).obj X.obj ⟶ Z.obj}
    (hη : IsUniversalMapTo IsDerivedStack η)
    (hs : AreNaturallyEquivalent (η.left : nerve _ ⟶ Z.points)
      (s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _))
    (K : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory)
    (hK : ∀ m, 0 < m → Limits.IsZero (K.obj.X m)) : h.sheaf K ∈ connectiveSheaves Z := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Z.proj := Z.2.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  have : Quasicategory ((schemeOrdinaryPoints k).obj X.obj).left := inferInstanceAs
    (Quasicategory (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements))
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  obtain ⟨i⟩ := hs.nonempty_iso_hoFunctor
  refine mem_connectiveSheaves_of_isUniversalMapTo hT hη fun t => ?_
  rintro w ⟨j⟩
  obtain ⟨e, -⟩ := exists_dgPointsEdge_of_hom hT (w := s.app _ t) (w' := w)
    ((i.app (hoObj t)).inv ≫ j.inv)
  exact IsConnectiveValue.of_edge (fun a n hn =>
    h.homologyVanishes_app K t (ComposableArrows.ext₀ rfl) (hK (-n) (by omega)) a) e

end DerivedGeometry
