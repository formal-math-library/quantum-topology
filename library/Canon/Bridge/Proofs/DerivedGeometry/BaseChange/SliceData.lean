import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineConservative
import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.LocalPushforward
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PushoutCommas

/-!
# The hypotheses of base change at the slices of a stack

Let `Y` be a prestack with affine diagonal and `f : X ⟶ Y`.  A left fibration to `Y` out of the
slice of a prestack under a dg point is affine, so are its base change to the path replacement of
`f` and the maps between slices.  So if pushforwards along affine left fibrations are pointwise,
preserve colimits and are conservative, and sheaves on the path replacement are compactly
generated with dualisable compact objects and colimit preserving pushforward to `Y`, then
pushforward from the fibre product of every such slice to the slice is pointwise (Ben-Zvi,
Francis and Nadler, proof of Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.exists_map_fibreProduct`: fibre products over a map into the source.
* `DerivedGeometry.Prestack.exists_sliceData`: the data at a slice of `Y`.
* `DerivedGeometry.Prestack.hasPointwisePushforward_fst_slice`: the local pushforward.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace DerivedGeometry.Prestack

open InfinityFoundations CategoryTheory.Pretriangulated

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The fibre product over a composite is the strict base change of the fibre product. -/
theorem exists_map_fibreProduct {X Y U U' : Prestack k} (r : U' ⟶ U) (u : U ⟶ Y) (f : X ⟶ Y) :
    ∃ a : fibreProduct (r ≫ u) f ⟶ fibreProduct u f,
      fibreProduct.fst (r ≫ u) f ≫ r = a ≫ fibreProduct.fst u f ∧
        IsPullback (dgPointsMap a) (dgPointsMap (fibreProduct.fst (r ≫ u) f))
          (dgPointsMap (fibreProduct.fst u f)) (dgPointsMap r) := by
  have hW := isPullback_points_toPathReplacement u f
  have hW' := isPullback_points_toPathReplacement (r ≫ u) f
  let m := hW.lift (Hom.points (fibreProduct.toPathReplacement (r ≫ u) f))
    (Hom.points (fibreProduct.fst (r ≫ u) f) ≫ Hom.points r)
    (hW'.w.trans (by rw [Category.assoc]; rfl))
  have hm : m ≫ Hom.points (fibreProduct.fst u f) =
      Hom.points (fibreProduct.fst (r ≫ u) f) ≫ Hom.points r := hW.lift_snd _ _ _
  let a : fibreProduct (r ≫ u) f ⟶ fibreProduct u f := ObjectProperty.homMk (Over.homMk m (by
    change m ≫ (fibreProduct u f).proj = (fibreProduct (r ≫ u) f).proj
    rw [← Hom.points_proj (fibreProduct.fst u f), ← Category.assoc, hm, Category.assoc,
      Hom.points_proj, Hom.points_proj]))
  have w : fibreProduct.fst (r ≫ u) f ≫ r = a ≫ fibreProduct.fst u f :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hm.symm)
  refine ⟨a, w, isPullback_dgPointsMap_of_points ?_ w.symm⟩
  refine IsPullback.of_right ?_ hm hW
  rw [show Hom.points a = m from rfl, hW.lift_fst]
  exact hW'

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hT : InfinityCat.IsEquivalence (toAnimated k))

omit hT in
include hq in
/-- Pullback along an affine left fibration has a right adjoint that preserves colimits and is
conservative. -/
theorem exists_adjunction_affine {U V : Prestack k} (j : U ⟶ V)
    (hj : leftFibrations (dgPointsMap j)) (ha : IsAffineMorphism (dgPointsMap j)) :
    ∃ G, ∃ _ : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq V) (D := qcohMonoidal hq U)
          (isSymMonFunctor_pullback hq j)) G,
      SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom := by
  have := quasicategory_dgPoints V
  obtain ⟨hP, hG⟩ := hasPointwisePushforward_and_forall_adjoint j hj ha
    (underlyingQCat (qcohMonoidal hq V)).property (underlyingQCat (qcohMonoidal hq U)).property
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_extensions hq.1 j rfl
    (hq.1.of_isPullback isPullback_moduleOneProj) hP
    (underlyingQCat (qcohMonoidal hq U)).property (underlyingQCat (qcohMonoidal hq V)).property
  exact ⟨G, adj, hG G adj⟩

include hT in
/-- A left fibration between slices is affine. -/
theorem isAffineMorphism_pointSlice_toBase {Z : Prestack k}
    (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
    (p : (dgPoints (pointSlice Z z.1.1) : SSet.{u + 1}) _⦋0⦌) :
    IsAffineMorphism (dgPointsMap (pointSlice.toBase (pointSlice Z z.1.1) p.1.1)) :=
  isAffineMorphism_of_hasPushouts (hasPushouts_dgAlgebra k) (leftFibrations_dgPointsAlgebra _)
    (by rw [dgPointsMap_algebra]; exact leftFibrations_dgPointsAlgebra _)
    (pointSlice.isStronglyInitial_identityDGPoint Z z hT)
    (pointSlice.isStronglyInitial_identityDGPoint _ p hT)

variable (htri : ∀ C : SSet.{u + 1}, IsStableCategory C →
    ∃ (_ : Limits.HasZeroObject (hoFunctor.obj C)) (_ : Preadditive (hoFunctor.obj C))
      (_ : HasShift (hoFunctor.obj C) ℤ)
      (_ : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive)
      (_ : Pretriangulated (hoFunctor.obj C))
      (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))),
        CategoryTheory.IsTriangulated (hoFunctor.obj C) ∧
          ∀ T : Triangle (hoFunctor.obj C),
            T ∈ distTriang (hoFunctor.obj C) ↔ IsCofiberTriangle φ T)
  {X Y : Prestack k} (f : X ⟶ Y) (hdiag : HasAffineDiagonal Y.proj)

omit [Quasicategory (DGAlgebra k)] in
include hT hdiag in
/-- A left fibration from a slice to `Y` and its base change to the path replacement are affine. -/
theorem isAffineMorphism_slice_and_baseChange {Z : Prestack k} (g₀ : Z ⟶ Y)
    (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) (hg : leftFibrations (dgPointsMap g₀)) :
    let u := pointSlice.toBase Z z.1.1 ≫ g₀
    leftFibrations (dgPointsMap u) ∧ IsAffineMorphism (dgPointsMap u) ∧
      leftFibrations (dgPointsMap (fibreProduct.toPathReplacement u f)) ∧
        IsAffineMorphism (dgPointsMap (fibreProduct.toPathReplacement u f)) := by
  intro u
  have := pointSlice.quasicategory_base Z
  have := quasicategory_dgPoints Y
  have := quasicategory_dgPoints (pathReplacement f)
  have hu : leftFibrations (dgPointsMap u) := by
    rw [dgPointsMap_comp]
    exact MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (pointSlice.leftFibrations_dgPointsMap Z _) hg
  have ha := isAffineMorphism_dgPointsMap_of_isStronglyInitial hT hdiag u hu
    ⟨_, HomInitial.isStronglyInitial_identity z.1.1⟩
  have hsq := isPullback_dgPoints_toPathReplacement u f
  exact ⟨hu, ha, MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq.flip hu,
    ha.of_isPullback hsq.flip (pathReplacement.leftFibrations_dgPoints f)⟩

variable (hP : InfinityCat.IsCompactlyGenerated.{u} (QCoh (pathReplacement f) : SSet.{u + 1}))
  (hPdual : ∀ x : (QCoh (pathReplacement f) : SSet.{u + 1}) _⦋0⦌,
    SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (qcohProj (pathReplacement f)) x)
  {Gπ : underlyingQCat (qcohMonoidal hq (pathReplacement f)) ⟶ underlyingQCat (qcohMonoidal hq Y)}
  (adjπ : InfinityCat.Adjunction
    (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq (pathReplacement f))
      (isSymMonFunctor_pullback hq (pathReplacement.proj f))) Gπ)
  (hπ : SSet.PreservesSmallColimits.{u} Gπ.hom)

include hq hT htri hdiag hP hPdual adjπ hπ in
/-- **Pushforward to a slice is pointwise.** -/
theorem hasPointwisePushforward_fst_slice (Z : Prestack k) (g₀ : Z ⟶ Y)
    (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) (hg : leftFibrations (dgPointsMap g₀)) :
    HasPointwisePushforward (fibreProduct.fst (pointSlice.toBase Z z.1.1 ≫ g₀) f) := by
  obtain ⟨hu, hua, hv, hva⟩ := isAffineMorphism_slice_and_baseChange hT f hdiag g₀ z hg
  have := quasicategory_dgPoints (pointSlice Z z.1.1)
  obtain ⟨Gu, adju, huc, hucons⟩ := exists_adjunction_affine hq _ hu hua
  obtain ⟨Gv, adjv, hvc, hvcons⟩ := exists_adjunction_affine hq _ hv hva
  have hπl : leftFibrations
      (dgPointsMap (fibreProduct.fst (pointSlice.toBase Z z.1.1 ≫ g₀) f)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_dgPoints_toPathReplacement (pointSlice.toBase Z z.1.1 ≫ g₀) f)
      (pathReplacement.leftFibrations_dgPoints f)
  refine hasPointwisePushforward_local hq htri
    (pointSlice.isEquivalence_underlyingEvaluation Z z hT hq.1) hP adjv adjπ hπ adju huc hucons
    hvc hPdual hvcons (fibreProduct.toPathReplacement_proj _ f).symm hπl fun p => ?_
  obtain ⟨a, wa, hsq⟩ := exists_map_fibreProduct (pointSlice.toBase (pointSlice Z z.1.1) p.1.1)
    (pointSlice.toBase Z z.1.1 ≫ g₀) f
  have hr := pointSlice.leftFibrations_dgPointsMap (pointSlice Z z.1.1) p.1.1
  have hra := isAffineMorphism_pointSlice_toBase hT z p
  have := quasicategory_dgPoints (fibreProduct (pointSlice.toBase Z z.1.1 ≫ g₀) f)
  obtain ⟨Ga, adja, hac, -⟩ := exists_adjunction_affine hq a
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq.flip hr)
    (hra.of_isPullback hsq.flip hπl)
  obtain ⟨hPr, hGr⟩ := hasPointwisePushforward_and_forall_adjoint _ hr hra
    (underlyingQCat (qcohMonoidal hq (pointSlice Z z.1.1))).property
    (underlyingQCat (qcohMonoidal hq (pointSlice (pointSlice Z z.1.1) p.1.1))).property
  exact ⟨_, _, _, a, _, pointSlice.identityDGPoint _ p, wa, hsq, hr,
    pointSlice.dgPointsMap_identityDGPoint _ p, pointSlice.isStronglyInitial_identityDGPoint _ p hT,
    pointSlice.isEquivalence_underlyingEvaluation _ p hT hq.1, hPr, hGr,
    Ga, adja, hac⟩

include hq hT htri hdiag hP in
/-- **The data at the slice under a dg point of `Y`.** -/
theorem exists_sliceData (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    HasPointwisePushforward (pointSlice.toBase Y y.1.1) ∧
      (∀ (G : underlyingQCat (qcohMonoidal hq (pointSlice Y y.1.1)) ⟶
          underlyingQCat (qcohMonoidal hq Y))
        (_ : InfinityCat.Adjunction
          (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq (pointSlice Y y.1.1))
            (isSymMonFunctor_pullback hq (pointSlice.toBase Y y.1.1))) G),
        SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom) ∧
      (∃ G, ∃ _ : InfinityCat.Adjunction
          (underlyingFunctor (C := qcohMonoidal hq (pathReplacement f))
            (D := qcohMonoidal hq (fibreProduct (pointSlice.toBase Y y.1.1) f))
            (isSymMonFunctor_pullback hq
              (fibreProduct.toPathReplacement (pointSlice.toBase Y y.1.1) f))) G,
        SSet.PreservesSmallColimits.{u} G.hom) ∧
      ∃ G, Nonempty (InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq (pointSlice Y y.1.1))
          (D := qcohMonoidal hq (fibreProduct (pointSlice.toBase Y y.1.1) f))
          (isSymMonFunctor_pullback hq (fibreProduct.fst (pointSlice.toBase Y y.1.1) f))) G) := by
  have h := isAffineMorphism_slice_and_baseChange hT f hdiag (𝟙 Y) y
    (by rw [dgPointsMap_id]; exact MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _)
  rw [Category.comp_id] at h
  obtain ⟨hu, hua, hv, hva⟩ := h
  obtain ⟨Gv, adjv, hvc, -⟩ := exists_adjunction_affine hq _ hv hva
  obtain ⟨hPu, hGu⟩ := hasPointwisePushforward_and_forall_adjoint _ hu hua
    (underlyingQCat (qcohMonoidal hq Y)).property
    (underlyingQCat (qcohMonoidal hq (pointSlice Y y.1.1))).property
  exact ⟨hPu, hGu, ⟨Gv, adjv, hvc⟩,
    exists_adjunction_localPushforward hq htri
      (pointSlice.isEquivalence_underlyingEvaluation Y y hT hq.1) hP adjv⟩

end DerivedGeometry.Prestack
