import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PointPushforward
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.SlicePushforward
import Canon.Bridge.Proofs.DerivedGeometry.ModulePerfectCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleDualisable
import Canon.Lemmas.InfinityCat.AdjunctionTransport

/-!
# Pushforward along maps with perfect fibres over affines

Let `f : X ⟶ Y` be a map of prestacks whose fibre product over every affine prestack over `Y` has
compactly generated sheaves, the compact ones being the dualisable ones; neither `X` nor `Y` need
be a stack.  Over an affine the pushforward from the fibre product preserves colimits and is
pointwise, so pullback along `f` has a right adjoint that preserves small colimits (Ben-Zvi,
Francis and Nadler, proof of Proposition 3.10; Gaitsgory and Rozenblyum, I.3, 2.2).

## Main results

* `DerivedGeometry.Prestack.isDualisable_of_isStronglyInitial`: compact sheaves on an affine.
* `DerivedGeometry.Prestack.hasPointwisePushforward_fst_of_isStronglyInitial`: to an affine.
* `DerivedGeometry.Prestack.exists_cocontinuous_pushforward_of_perfect_fibres`: the general case.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.LocalComma
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- **Compact sheaves on a prestack with a strongly initial dg point are dualisable.** -/
theorem isDualisable_of_isStronglyInitial {Y : Prestack k}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hx : SSet.IsCardinalCompact.{u} ℵ₀ x) :
    InfinityCat.IsDualisable (qcohProj Y) x := by
  have hqf := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
  have hy₀ : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) :
      SSet.{u + 1}) := hR ▸ quasicategory_moduleCategory R
  obtain ⟨e, he, hι⟩ := exists_isEquivalence_of_isStronglyInitial hqf.1 Y hy
  have hE := isSymMonFunctor_evaluation hqf Y y
  have heq : e = InfinityCat.underlyingMap (evaluation Y y) hE.1 :=
    (cancel_mono (underlying _).ι).1 (hι.trans (underlyingMap_ι _ _).symm)
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : algebraVertex R = v)
      (E : (QCohTensor Y : SSet.{u + 1}) ⟶ Mod v) (hE : IsSymMonFunctor (qcohProj Y) (modProj v) E),
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E →
      IsEquivalence (InfinityCat.underlyingMap E hE.1) →
      InfinityCat.IsDualisable (qcohProj Y) x := by
    rintro v rfl E hE hr he
    refine Operators.isDualisable_of_rlp (C := qcohMonoidal hqf Y)
      (D := ⟨_, modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩) hE hr ?_
    have hxc := (he.isCardinalCompact_iff ℵ₀ x).2 hx
    obtain ⟨M, hM⟩ := exists_eq_moduleObject ((InfinityCat.underlyingMap E hE.1).app _ x)
    rw [hM] at hxc
    rw [hM]
    obtain ⟨_, _, _, _, _, φ, -, hdist⟩ := InfinityFoundations.exists_isTriangulated_hoFunctor
      (moduleCategory R) (isStableCategory_moduleCategory R)
    exact SemifreeModule.IsRetractOfFinite.isDualisable
      ((isCardinalCompact_moduleObject_iff φ hdist M).1 hxc)
  exact key _ hR (evaluation Y y) hE (rlp_evaluation_of_isStronglyInitial hqf.1 Y hy) (heq ▸ he)

variable (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k}

section Affine

variable {U : Prestack k} {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
  (u₀ : U ⟶ Y) (f : X ⟶ Y)
  (hW : InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct u₀ f) : SSet.{u + 1}))
  (hWc : ∀ x : (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) _⦋0⦌,
    SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcohProj (fibreProduct u₀ f)) x)

include hq hy hW hWc in
/-- Pushforward from a fibre product with perfect sheaves to an affine preserves small
colimits. -/
theorem exists_pushforward_fst_of_isStronglyInitial :
    ∃ G, ∃ _ : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq U) (D := qcohMonoidal hq (fibreProduct u₀ f))
          (isSymMonFunctor_pullback hq (fibreProduct.fst u₀ f))) G,
      SSet.PreservesSmallColimits.{u} G.hom := by
  obtain ⟨adjv₀, adjv, -⟩ := exists_adjunction_pullback_id hq (fibreProduct u₀ f)
  have hE := isEquivalence_underlyingEvaluation_of_isStronglyInitial U hy
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_localPushforward (π' := fibreProduct.fst u₀ f) hq
    InfinityFoundations.exists_isTriangulated_hoFunctor hE hW adjv
  refine ⟨G, adj, ?_⟩
  have hU := isCompactlyGenerated_of_isStronglyInitial hy
  have : Quasicategory (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) := hW.1
  have : Quasicategory (QCoh U : SSet.{u + 1}) := hU.1
  obtain ⟨S, -, hS, hSdet⟩ := hU.exists_detectsInvertible
  obtain ⟨T, _, hT, hTdet⟩ := hW.exists_detectsInvertible
  exact adj.preservesSmallColimits_of_detectsInvertible (isStableCategory_qcoh U)
    (isStableCategory_qcoh _) hU.2.1 hW.2.1 hU.2.2.1 hW.2.2.1 hS
    (fun s hs => (hWc _).2 (Operators.isDualisable_map (C := qcohMonoidal hq U)
      (D := qcohMonoidal hq (fibreProduct u₀ f))
      (isSymMonFunctor_pullback hq (fibreProduct.fst u₀ f))
      (isDualisable_of_isStronglyInitial hy (hS s hs)))) hSdet T hT hTdet

include hq hy hW hWc in
/-- **Pushforward from a fibre product with perfect sheaves to an affine is pointwise.** -/
theorem hasPointwisePushforward_fst_of_isStronglyInitial :
    HasPointwisePushforward (fibreProduct.fst u₀ f) := by
  have hT := isEquivalence_toAnimated k
  have hE := isEquivalence_underlyingEvaluation_of_isStronglyInitial U hy
  obtain ⟨Gu, adju, huc, hucons⟩ := exists_adjunction_pullback_id hq U
  obtain ⟨Gv, adjv, hvc, hvcons⟩ := exists_adjunction_pullback_id hq (fibreProduct u₀ f)
  obtain ⟨Gπ, adjπ, hπ⟩ := exists_pushforward_fst_of_isStronglyInitial hq hy u₀ f hW hWc
  have hπl : leftFibrations (dgPointsMap (fibreProduct.fst u₀ f)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_dgPoints_toPathReplacement u₀ f) (pathReplacement.leftFibrations_dgPoints f)
  refine hasPointwisePushforward_local hq InfinityFoundations.exists_isTriangulated_hoFunctor hE hW
    adjv adjπ hπ adju huc hucons hvc (fun e => (hWc e).1) hvcons
    ((Category.comp_id _).trans (Category.id_comp _).symm) hπl fun p => ?_
  have := quasicategory_dgPoints U
  have := quasicategory_dgPoints (fibreProduct u₀ f)
  let r := pointSlice.toBase U p.1.1
  have hr : leftFibrations (dgPointsMap r) := pointSlice.leftFibrations_dgPointsMap U p.1.1
  have hra : IsAffineMorphism (dgPointsMap r) :=
    isAffineMorphism_of_hasPushouts (hasPushouts_dgAlgebra k) (leftFibrations_dgPointsAlgebra U)
      (by rw [dgPointsMap_algebra]; exact leftFibrations_dgPointsAlgebra _)
      hy (pointSlice.isStronglyInitial_identityDGPoint U p hT)
  obtain ⟨a, wa, hsq⟩ := exists_map_fibreProduct r u₀ f
  obtain ⟨Ga, adja, hac, -⟩ := exists_adjunction_affine hq a
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq.flip hr)
    (hra.of_isPullback hsq.flip hπl)
  obtain ⟨hPr, hGr⟩ := hasPointwisePushforward_and_forall_adjoint _ hr hra
    (underlyingQCat (qcohMonoidal hq U)).property
    (underlyingQCat (qcohMonoidal hq (pointSlice U p.1.1))).property
  exact ⟨_, _, r, a, _, pointSlice.identityDGPoint _ p, wa, hsq, hr,
    pointSlice.dgPointsMap_identityDGPoint _ p, pointSlice.isStronglyInitial_identityDGPoint _ p hT,
    pointSlice.isEquivalence_underlyingEvaluation _ p hT hq.1, hPr, hGr, Ga, adja, hac⟩

end Affine

variable (f : X ⟶ Y)
  (hf : ∀ (U : Prestack k) (u₀ : U ⟶ Y),
    (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
      InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) ∧
        ∀ x : (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
          InfinityCat.IsDualisable (qcohProj (fibreProduct u₀ f)) x)

include hq hf in
/-- Pushforward from the path replacement, along its projection, preserves small colimits. -/
theorem exists_cocontinuous_pushforward_proj_of_perfect_fibres :
    ∃ G, ∃ _ : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq (fibreProduct (𝟙 Y) f))
          (isSymMonFunctor_pullback hq (fibreProduct.fst (𝟙 Y) f))) G,
      SSet.PreservesSmallColimits.{u} G.hom := by
  have hT := isEquivalence_toAnimated k
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  have := quasicategory_dgPoints Y
  have hid : leftFibrations (dgPointsMap (𝟙 Y)) := by
    rw [dgPointsMap_id]
    exact MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have hinit : ∀ (Z : Prestack k) (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌),
      ∃ y : (dgPoints (pointSlice Z z.1.1) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y :=
    fun Z z => ⟨_, pointSlice.isStronglyInitial_identityDGPoint Z z hT⟩
  have hloc : ∀ (Z : Prestack k) (g₀ : Z ⟶ Y) (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌),
      leftFibrations (dgPointsMap g₀) →
        HasPointwisePushforward (fibreProduct.fst (pointSlice.toBase Z z.1.1 ≫ g₀) f) :=
    fun Z g₀ z _ =>
      have h := hf _ (pointSlice.toBase Z z.1.1 ≫ g₀) (hinit Z z)
      let ⟨_, hy⟩ := hinit Z z
      hasPointwisePushforward_fst_of_isStronglyInitial hq hy _ f h.1 h.2
  have hP : HasPointwisePushforward (fibreProduct.fst (𝟙 Y) f) := fun d => by
    obtain ⟨u, -, hu⟩ := (hasSliceFinals_fst f (𝟙 Y) hT hloc hid).exists_isPointwiseFinal_toComma
      hq₁ d
    exact ⟨u, hu⟩
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_extensions hq.1 (fibreProduct.fst (𝟙 Y) f) rfl hq₁ hP
    (underlyingQCat (qcohMonoidal hq (fibreProduct (𝟙 Y) f))).property
    (underlyingQCat (qcohMonoidal hq Y)).property
  have : Quasicategory (underlyingQCat (qcohMonoidal hq (fibreProduct (𝟙 Y) f))).obj :=
    (underlyingQCat (qcohMonoidal hq (fibreProduct (𝟙 Y) f))).property
  refine ⟨G, adj, preservesSmallColimits_of_comp_slices fun z => ?_⟩
  let r := pointSlice.toBase Y z.1.1
  obtain ⟨y, hy⟩ := hinit Y z
  have h := hf _ (r ≫ 𝟙 Y) ⟨y, hy⟩
  obtain ⟨G', adj', hG'⟩ :=
    exists_pushforward_fst_of_isStronglyInitial hq hy (r ≫ 𝟙 Y) f h.1 h.2
  obtain ⟨w, hsq⟩ := exists_fibreProduct_slice r (𝟙 Y) f
  have hQ : underlyingPullback (fibreProduct.fst (𝟙 Y) f) ≫
      underlyingPullback (fibreProduct.mapLeft (g := f) r rfl) =
        underlyingPullback r ≫ underlyingPullback (fibreProduct.fst (r ≫ 𝟙 Y) f) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]
  have := quasicategory_dgPoints (pointSlice Y z.1.1)
  obtain ⟨d, ⟨-, -, h₀, h₁, -⟩, hd⟩ := Adjunction.isExchangeEquivalence_of_isStronglyFinal adj adj'
    (ObjectProperty.homMk (underlyingPullback r))
    (ObjectProperty.homMk (underlyingPullback (fibreProduct.mapLeft (g := f) r rfl))) hQ
    fun x => isStronglyFinal_mapSquare_counitObject hq.1 (fibreProduct.fst (𝟙 Y) f) rfl hq₁ hP
      adj (pointSlice.leftFibrations_dgPointsMap Y _) hsq hQ x
  have he : AreNaturallyEquivalent (G.hom ≫ underlyingPullback r)
      (underlyingPullback (fibreProduct.mapLeft (g := f) r rfl) ≫ G'.hom) := ⟨d, h₀, h₁, hd⟩
  have := (isStableCategory_qcoh (pointSlice Y z.1.1)).quasicategory
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => hasColimitsOfShape_of_isCocomplete (qcoh_stable_cocomplete hq.1
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange (pointSlice Y z.1.1)).2.1 hK)
    (PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_underlyingPullback_field (fibreProduct.mapLeft (g := f) r rfl)) hG')
    he.symm

include hf in
/-- **Pushforward along a map with perfect fibres over affines**: pullback along it has a right
adjoint that preserves small colimits. -/
theorem exists_cocontinuous_pushforward_of_perfect_fibres
    (hX : Quasicategory (QCoh X : SSet.{u + 1})) (hY : Quasicategory (QCoh Y : SSet.{u + 1})) :
    ∃ G, Nonempty (InfinityCat.Adjunction (C := ⟨_, hY⟩) (D := ⟨_, hX⟩)
        (ObjectProperty.homMk (underlyingPullback f)) G) ∧
      SSet.PreservesSmallColimits.{u} G.hom := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨G, adj, hG⟩ := exists_cocontinuous_pushforward_proj_of_perfect_fibres hq f hf
  let Φ : underlyingQCat (qcohMonoidal hq (pathReplacement f)) ⟶
      underlyingQCat (qcohMonoidal hq X) :=
    ObjectProperty.homMk (underlyingPullback (pathReplacement.incl f))
  obtain ⟨Ψ, ⟨a⟩, ⟨b⟩, -, -⟩ := exists_adjoints_of_isEquivalence (Φ := Φ)
    (pathReplacement.isEquivalence_underlyingPullback_incl f)
  obtain ⟨c⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩
  obtain ⟨b'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨b⟩
  obtain ⟨ac⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨c.comp a⟩
  have : Quasicategory (underlyingQCat (qcohMonoidal hq (pathReplacement f))).obj :=
    (underlyingQCat (qcohMonoidal hq (pathReplacement f))).property
  have hΨ : SSet.PreservesSmallColimits.{u} Ψ.hom :=
    (preservesSmallColimits_iff _).2 fun _ _ _ _ hh => b'.isColimitCocone_comp hh
  have e : ObjectProperty.homMk (underlyingPullback (pathReplacement.proj f)) ≫ Φ =
      (ObjectProperty.homMk (underlyingPullback f) :
        underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq X)) :=
    ObjectProperty.hom_ext _ (by
      change underlyingPullback (pathReplacement.proj f) ≫
        underlyingPullback (pathReplacement.incl f) = underlyingPullback f
      rw [← underlyingPullback_comp, pathReplacement.incl_proj])
  exact ⟨Ψ ≫ G, ⟨e ▸ ac⟩, PresentableObj.preservesSmallColimits_comp hΨ hG⟩

end DerivedGeometry.Prestack
