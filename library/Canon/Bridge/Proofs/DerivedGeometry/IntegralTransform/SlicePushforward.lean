import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PerfectStacks
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.InfinityCat.PrL
import Canon.Lemmas.DerivedGeometry.BaseChange.FibreProductExtensions
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence

/-!
# Pushforward from a fibre product to the source of a left fibration

Let `π : Z ⟶ Y` be a left fibration on dg points, for instance a path replacement, and `f : X ⟶ Y`
a map of perfect Artin stacks.  Over the slice `U` of `Z` under a dg
point the fibre product is affine over the path replacement of `f` and pushforward from it to `U`
preserves colimits.  So pushforward from the fibre product to `Z` is pointwise, preserves colimits
and commutes with restriction to the slices (Ben-Zvi, Francis and Nadler, proof of
Proposition 3.24).

## Main results

* `DerivedGeometry.Prestack.exists_fibreProduct_slice`: the square over one slice.
* `DerivedGeometry.Prestack.hasPointwisePushforward_fst_of_leftFibration`: it is pointwise.
* `DerivedGeometry.Prestack.areNaturallyEquivalent_pullback_slice`: base change to a slice.
* `DerivedGeometry.Prestack.exists_cocontinuous_pushforward_fst`: it preserves colimits.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityCat.MarkedPair InfinityCat.LocalComma
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The fibre product over a map into the source is the strict base change of the fibre product,
compatibly with the maps to the path replacement. -/
theorem exists_fibreProduct_slice {X Y U Z : Prestack k} (r : U ⟶ Z) (π : Z ⟶ Y) (f : X ⟶ Y) :
    fibreProduct.fst (r ≫ π) f ≫ r =
        fibreProduct.mapLeft (g := f) r rfl ≫ fibreProduct.fst π f ∧
      IsPullback (dgPointsMap (fibreProduct.mapLeft (g := f) r (rfl : r ≫ π = r ≫ π)))
        (dgPointsMap (fibreProduct.fst (r ≫ π) f)) (dgPointsMap (fibreProduct.fst π f))
        (dgPointsMap r) := by
  refine ⟨(fibreProduct.mapLeft_fst r rfl).symm, IsPullback.of_right ?_ ?_
    (isPullback_dgPoints_toPathReplacement π f)⟩
  · rw [← dgPointsMap_comp, ← dgPointsMap_comp, fibreProduct.mapLeft_toPathReplacement]
    exact isPullback_dgPoints_toPathReplacement (r ≫ π) f
  · rw [← dgPointsMap_comp, ← dgPointsMap_comp, fibreProduct.mapLeft_fst]

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {X Y Z : Prestack k} (f : X ⟶ Y) (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y)
  (π : Z ⟶ Y) (hπl : leftFibrations (dgPointsMap π))

include hq hX hY hπl in
/-- **Pushforward to the source of a left fibration is pointwise.** -/
theorem hasPointwisePushforward_fst_of_leftFibration :
    HasPointwisePushforward (fibreProduct.fst π f) := by
  intro d
  have := quasicategory_dgPoints Z
  obtain ⟨u, -, hu⟩ := (hasSliceFinals_fst f π (isEquivalence_toAnimated k)
    (hasPointwisePushforward_fst hq f hX hY) hπl).exists_isPointwiseFinal_toComma
      (hq.1.of_isPullback isPullback_moduleOneProj) d
  exact ⟨u, hu⟩

include hq hX hY hπl in
/-- **Base change to a slice**: pushforward to `Z` followed by pullback along a left fibration
into `Z` is pullback followed by pushforward. -/
theorem areNaturallyEquivalent_pullback_slice {U : Prestack k} (r : U ⟶ Z)
    (hr : leftFibrations (dgPointsMap r))
    {G : underlyingQCat (qcohMonoidal hq (fibreProduct π f)) ⟶ underlyingQCat (qcohMonoidal hq Z)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq Z) (D := qcohMonoidal hq (fibreProduct π f))
        (isSymMonFunctor_pullback hq (fibreProduct.fst π f))) G)
    {G' : underlyingQCat (qcohMonoidal hq (fibreProduct (r ≫ π) f)) ⟶
      underlyingQCat (qcohMonoidal hq U)}
    (adj' : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq U) (D := qcohMonoidal hq (fibreProduct (r ≫ π) f))
        (isSymMonFunctor_pullback hq (fibreProduct.fst (r ≫ π) f))) G') :
    AreNaturallyEquivalent (G.hom ≫ underlyingPullback r)
      (underlyingPullback (fibreProduct.mapLeft (g := f) r rfl) ≫ G'.hom) := by
  obtain ⟨w, hsq⟩ := exists_fibreProduct_slice r π f
  have hQ : underlyingPullback (fibreProduct.fst π f) ≫
      underlyingPullback (fibreProduct.mapLeft (g := f) r rfl) =
        underlyingPullback r ≫ underlyingPullback (fibreProduct.fst (r ≫ π) f) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]
  have := quasicategory_dgPoints Z
  have := quasicategory_dgPoints U
  obtain ⟨d, ⟨-, -, h₀, h₁, -⟩, hd⟩ := Adjunction.isExchangeEquivalence_of_isStronglyFinal adj adj'
    (ObjectProperty.homMk (underlyingPullback r))
    (ObjectProperty.homMk (underlyingPullback (fibreProduct.mapLeft (g := f) r rfl))) hQ
    (fun y => isStronglyFinal_mapSquare_counitObject hq.1 (fibreProduct.fst π f) rfl
      (hq.1.of_isPullback isPullback_moduleOneProj)
      (hasPointwisePushforward_fst_of_leftFibration hq f hX hY π hπl)
      adj hr hsq hQ y)
  exact ⟨d, h₀, h₁, hd⟩

include hq hX hY hπl in
/-- The pushforward from the fibre product over a slice of `Z` exists and preserves small
colimits, and that to the path replacement of `f` is conservative too. -/
theorem exists_pushforward_slice (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) :
    let u := pointSlice.toBase Z z.1.1 ≫ π
    (∃ G, ∃ _ : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq (pointSlice Z z.1.1))
          (D := qcohMonoidal hq (fibreProduct u f))
          (isSymMonFunctor_pullback hq (fibreProduct.fst u f))) G,
      SSet.PreservesSmallColimits.{u} G.hom) ∧
    ∃ G, ∃ _ : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq (pathReplacement f))
          (D := qcohMonoidal hq (fibreProduct u f))
          (isSymMonFunctor_pullback hq (fibreProduct.toPathReplacement u f))) G,
      IsConservative G.hom := by
  intro u
  have := hq.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨⟨Gf, ⟨adjf⟩⟩, hf⟩ := pathReplacement.exists_pushforward_proj hq
    (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory isCompatibleWithColimitsOfShape_modProj
    exists_adjunction_baseChange f hX hY
  have hT := isEquivalence_toAnimated k
  obtain ⟨hu, hua, hv, hva⟩ := isAffineMorphism_slice_and_baseChange hT f hY.1.2.1 π z hπl
  obtain ⟨Gu, adju, huc, hucons⟩ := exists_adjunction_affine hq _ hu hua
  obtain ⟨Gv, adjv, hvc, hvcons⟩ := exists_adjunction_affine hq _ hv hva
  obtain ⟨G', ⟨adj'⟩⟩ := exists_adjunction_localPushforward (π' := fibreProduct.fst u f) hq
    InfinityFoundations.exists_isTriangulated_hoFunctor
    (pointSlice.isEquivalence_underlyingEvaluation Z z hT hq.1)
    (pathReplacement.isCompactlyGenerated_qcoh f hX.2.1) adjv
  exact ⟨⟨G', adj', preservesSmallColimits_localPushforward hq adjv adjf (hf Gf adjf).1 adju huc
    hucons hvc (fibreProduct.toPathReplacement_proj u f).symm adj'⟩, Gv, adjv, hvcons⟩

omit [Quasicategory (DGAlgebra k)] in
/-- A functor to sheaves preserves small colimits when its composites with the pullbacks to the
slices under the dg points do. -/
theorem preservesSmallColimits_of_comp_slices {C : SSet.{u + 1}} [Quasicategory C] {Z : Prestack k}
    {F : C ⟶ (QCoh Z : SSet.{u + 1})}
    (h : ∀ z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌,
      SSet.PreservesSmallColimits.{u} (F ≫ underlyingPullback (pointSlice.toBase Z z.1.1))) :
    SSet.PreservesSmallColimits.{u} F := by
  have := quasicategory_dgAlgebra k
  have hdet := fun W : Prestack k => (qcoh_stable_cocomplete
    (isCoCartesianFibration_moduleFamilyProj k) exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange W).2.2
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  refine (preservesSmallColimits_iff _).2 fun K hK d x hd => (hdet Z K hK _ _ ?_).2 fun z => ?_
  · rw [reassoc_of% hd.1, SSet.const_comp]
  have hU := (preservesSmallColimits_iff _).1 (h z) K hK d x hd
  have hz := ((hdet (pointSlice Z z.1.1) K hK _ _
    (by rw [reassoc_of% hd.1, SSet.const_comp])).1 hU) (pointSlice.identityDGPoint Z z)
  rw [← pointSlice.underlyingPullback_comp_evaluation Z z]
  simp only [Category.assoc, NatTrans.comp_app_apply] at hz ⊢
  exact hz

include hq hX hY hπl in
/-- **Pullback to the fibre product has a right adjoint that preserves small colimits.** -/
theorem exists_cocontinuous_pushforward_fst :
    ∃ G, ∃ _ : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq Z) (D := qcohMonoidal hq (fibreProduct π f))
          (isSymMonFunctor_pullback hq (fibreProduct.fst π f))) G,
      SSet.PreservesSmallColimits.{u} G.hom := by
  have := quasicategory_dgPoints Z
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_extensions hq.1 (fibreProduct.fst π f) rfl
    (hq.1.of_isPullback isPullback_moduleOneProj)
    (hasPointwisePushforward_fst_of_leftFibration hq f hX hY π hπl)
    (underlyingQCat (qcohMonoidal hq (fibreProduct π f))).property
    (underlyingQCat (qcohMonoidal hq Z)).property
  have : Quasicategory (underlyingQCat (qcohMonoidal hq (fibreProduct π f))).obj :=
    (underlyingQCat (qcohMonoidal hq (fibreProduct π f))).property
  refine ⟨G, adj, preservesSmallColimits_of_comp_slices fun z => ?_⟩
  let r := pointSlice.toBase Z z.1.1
  obtain ⟨⟨G', adj', hG'⟩, -⟩ :=
    exists_pushforward_slice hq f hX hY π hπl z
  have := (isStableCategory_qcoh (pointSlice Z z.1.1)).quasicategory
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => hasColimitsOfShape_of_isCocomplete (qcoh_stable_cocomplete hq.1
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange (pointSlice Z z.1.1)).2.1 hK)
    (PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_underlyingPullback_field (fibreProduct.mapLeft (g := f) r rfl)) hG')
    (areNaturallyEquivalent_pullback_slice hq f hX hY π hπl r
      (pointSlice.leftFibrations_dgPointsMap Z _) adj adj').symm

end DerivedGeometry.Prestack
