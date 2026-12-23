import Canon.Lemmas.DerivedGeometry.BaseChange.Extensions
import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleFinalObjects
import Canon.Lemmas.DerivedGeometry.BaseChange.PointwiseFinal
import Canon.Lemmas.DerivedGeometry.BaseChange.TransportAdjoints
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineTriples
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgeFinal
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExtensionColimits
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MonoRestriction

/-!
# Pushforward along affine maps

Let `j : U → X` be a map of prestacks whose map of dg points is affine and a left fibration.
Pullback of sheaves along `j` has a right adjoint with pointwise final extensions, computed at a
dg point by
restriction of scalars from the affine part of `U` under it.  It preserves small colimits, and it
is fully faithful when the map of dg points is a monomorphism, as for the inclusion of an affine
open of a stack with affine diagonal (Ben-Zvi, Francis and Nadler, Propositions 3.10 and 3.19).

## Main results

* `DerivedGeometry.Prestack.exists_affinePushforward`: the pushforward, with its values.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open SSet.ArrowRetraction
open InfinityCat InfinityCat.MarkedPair InfinityCat.LocalComma DerivedGeometry

noncomputable section

namespace DerivedGeometry.Prestack

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] {U X : Prestack k} (j : U ⟶ X)
  (hj : leftFibrations (dgPointsMap j))
  (haff : IsAffineMorphism (dgPointsMap j))

omit [CharZero k] in
/-- Evaluation of sheaves is the value of sections. -/
theorem sectionsIso_inv_comp_valueIn [Algebra ℚ k]
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (Y : Prestack k)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (sectionsIso hM Y).inv ≫ valueIn (dgPoints.algebra Y) (moduleOneProj k) y rfl =
      underlyingEvaluation Y y ≫ (moduleFibreIso _).inv := by
  rw [← cancel_epi (sectionsIso hM Y).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (InfinityCat.fibre (moduleOneProj k) ((dgPoints.algebra Y).app _ y)).ι,
    sectionsIso_hom_comp_underlyingEvaluation, Subcomplex.lift_ι]

include hj haff in
/-- **Pushforward along an affine map** exists pointwise, preserves small colimits, is restriction
of scalars at each dg point, and is fully faithful along a monomorphism. -/
theorem exists_affinePushforward (hX : Quasicategory (QCoh X : SSet.{u + 1}))
    (hU : Quasicategory (QCoh U : SSet.{u + 1})) :
    ∃ (G : (⟨_, hU⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX⟩)
      (adj : InfinityCat.Adjunction (C := ⟨_, hX⟩) (D := ⟨_, hU⟩)
        (ObjectProperty.homMk (underlyingPullback j)) G),
      (Mono (dgPointsMap j) → IsInvertibleTransformation adj.counit) ∧
        HasPointwisePushforward j ∧ SSet.PreservesSmallColimits.{u} G.hom ∧
        ∀ (hq : IsCoCartesianFibration (moduleOneProj k)) [Quasicategory (DGAlgebra k)]
          (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
          (w : (Limits.pullback (dgPointsMap j) (altSlice.forget (SSet.const y : Δ[0] ⟶ _))) _⦋0⦌),
          IsStronglyInitial w →
            let c := (Limits.pullback.fst (dgPointsMap j) (altSlice.forget _)).app _ w
            ∃ f : Edge ((dgPoints.algebra X).app _ y) ((dgPoints.algebra U).app _ c),
              ∀ {F : fibreQCatAt hq _ ⟶ fibreQCatAt hq _}
                {G' : fibreQCatAt hq _ ⟶ fibreQCatAt hq _},
                IsAssociatedFunctor (moduleOneProj k) f F.hom → InfinityCat.Adjunction F G' →
                  AreNaturallyEquivalent
                    (G.hom ≫ underlyingEvaluation X y ≫ (moduleFibreIso _).inv)
                    ((underlyingEvaluation U c ≫ (moduleFibreIso _).inv) ≫ G'.hom) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (dgPoints X : SSet.{u + 1}) := quasicategory_dgPoints X
  have : Quasicategory (dgPoints U : SSet.{u + 1}) := quasicategory_dgPoints U
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have hv : leftFibrations (dgPoints.algebra X) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints X) X.2
  have : ∀ {W : SSet.{u + 1}} (w : W ⟶ DGAlgebra k),
      Quasicategory (sectionsQCat hq w).obj := fun w => (sectionsQCat hq w).property
  -- the pushforward of sections
  obtain ⟨G₁, adj₁, hfin⟩ := exists_adjunction_restriction hq
    (z := dgPointsMap j) (v := dgPoints.algebra X)
    (fun d y => by
      obtain ⟨c, hc⟩ := exists_initial_arrowTriples haff y
      obtain ⟨w, -, -, -, hw⟩ :=
        exists_isStronglyFinal_point (v := dgPoints.algebra X) d hq
          exists_cartesianEdge_moduleOneProj hc
      exact ⟨w, hw⟩)
    (fun d σ => exists_isPointwiseFinal_moduleOneProj hM d hv hj
      (exists_initial_arrowTriples haff) σ)
  have hcol : SSet.PreservesSmallColimits.{u} G₁.hom :=
    (preservesSmallColimits_iff _).2 fun L hL => preservesColimitsOfShape_extension hq adj₁ hj hfin
      (fun s => hasColimitsOfShape_moduleOne exists_isPresentable_moduleCategory s hL)
      (fun f => by
        obtain ⟨F, hF, hFc, -⟩ := exists_isAssociatedFunctor_moduleOne
          exists_isPresentable_moduleCategory hM
          (fun R => StableSheaves.isStableCategory_moduleCategory R)
          exists_adjunction_baseChange f
        exact ⟨F, hF, hFc L hL⟩)
      (fun f => by
        obtain ⟨F, G', hF, hadj, hG'⟩ := exists_adjunction_transport_moduleOne f
          (fibreQCatAt hq _).property (fibreQCatAt hq _).property
        exact ⟨F, G', hF, hadj, hG' L hL⟩)
      fun y => (exists_isStronglyInitial_pointFibreProduct_iff (dgPointsMap j) y).1 (haff y)
  -- sheaves are sections
  let eX := sectionsAlong hM X (rfl : dgPoints.algebra X = dgPoints.algebra X)
  let eU := sectionsAlong hM U (algebra_eq_dgPointsMap_comp j (rfl : dgPoints.algebra X = _))
  have : IsIso eX := isIso_sectionsAlong hM rfl
  have : IsIso eU :=
    isIso_sectionsAlong hM (algebra_eq_dgPointsMap_comp j (rfl : dgPoints.algebra X = _))
  have e : underlyingPullback j ≫ eU = eX ≫ restriction (moduleOneProj k) (dgPointsMap j) rfl :=
    (sectionsAlong_comp_restriction hM j rfl _ rfl).symm
  let D : SSet.QCat.{u + 1} := ⟨_, hU⟩
  let C : SSet.QCat.{u + 1} := ⟨_, hX⟩
  let G : D ⟶ C := ObjectProperty.homMk (eU ≫ G₁.hom ≫ inv eX)
  obtain ⟨G', ⟨adj'⟩, hG'⟩ := exists_rightAdjoint_square
    (ObjectProperty.homMk (underlyingPullback j) : C ⟶ D) adj₁
    (ΦC := ObjectProperty.homMk eX) (ΦD := ObjectProperty.homMk eU)
    (isEquivalence_of_isIso eX) (isEquivalence_of_isIso eU)
    (show AreNaturallyEquivalent (underlyingPullback j ≫ eU) _ from
      e ▸ areNaturallyEquivalent_refl _)
  have hGG' := hG'.comp_right (inv eX)
  simp only [Category.assoc] at hGG'
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent (f := G') (g := G)
    (by
      have h : G'.hom ≫ eX ≫ inv eX = G'.hom := by rw [IsIso.hom_inv_id, Category.comp_id]
      change AreNaturallyEquivalent G'.hom (eU ≫ G₁.hom ≫ inv eX)
      rw [← h]
      exact hGG')
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj'⟩
  obtain ⟨b⟩ := a.nonempty_of_isoRight i
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 ⟨b⟩
  refine ⟨G, adj, fun _ => adj.isInvertibleTransformation_counit_iff_fullyFaithful.2 ?_,
    fun d => ⟨_, hfin d⟩,
    (preservesSmallColimits_iff _).2 fun L hL =>
      ((preservesSmallColimits_iff _).1 hcol L hL).iso_comp_iso (asIso eU) (asIso eX).symm,
    fun _ _ y w hw => ?_⟩
  rotate_left
  · have hX' : eX ≫ valueIn (dgPoints.algebra X) (moduleOneProj k) y rfl =
        underlyingEvaluation X y ≫ (moduleFibreIso _).inv := by
      rw [← sectionsIso_inv_comp_valueIn hM X y]
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact restriction_comp_valueIn _ _ y rfl
    let c := (Limits.pullback.fst (dgPointsMap j) (altSlice.forget _)).app _ w
    have ht : (dgPointsMap j ≫ dgPoints.algebra X).app _ c = (dgPoints.algebra U).app _ c := by
      rw [dgPointsMap_algebra]
    obtain ⟨f, hf⟩ := exists_value_extension hq adj₁ hj hfin y hw
      (rfl : (dgPoints.algebra X).app _ y = _) ht
    refine ⟨f, fun {F G'} hF aF => ?_⟩
    have hU' : eU ≫ valueIn (dgPointsMap j ≫ dgPoints.algebra X) (moduleOneProj k) c ht =
        underlyingEvaluation U c ≫ (moduleFibreIso _).inv := by
      rw [← sectionsIso_inv_comp_valueIn hM U c]
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact restriction_comp_valueIn _ _ c ht
    have h := (hf hF aF).comp_left eU
    rw [← Category.assoc eU, ← Category.assoc eU, hU', ← hX'] at *
    change AreNaturallyEquivalent ((eU ≫ G₁.hom ≫ inv eX) ≫ eX ≫ _) _
    simp only [Category.assoc, IsIso.inv_hom_id_assoc] at h ⊢
    exact h
  obtain ⟨h₁⟩ := adj₁.isInvertibleTransformation_counit_iff_fullyFaithful.1
    (isInvertibleTransformation_counit_of_mono hq hj adj₁ hfin)
  have hf : ∀ {A B : SSet.{u + 1}} (φ : A ⟶ B) [IsIso φ],
      Nonempty (hoFunctor.map φ).toFunctor.FullyFaithful := fun φ _ =>
    ⟨(Cat.equivOfIso (hoFunctor.mapIso (asIso φ))).fullyFaithfulFunctor⟩
  obtain ⟨f₁⟩ := hf eU
  obtain ⟨f₂⟩ := hf (inv eX)
  have hcomp : HoCat.functor G = (hoFunctor.map eU).toFunctor ⋙
      (hoFunctor.map G₁.hom).toFunctor ⋙ (hoFunctor.map (inv eX)).toFunctor := by
    change (hoFunctor.map (eU ≫ G₁.hom ≫ inv eX)).toFunctor = _
    rw [Functor.map_comp, Functor.map_comp]
    rfl
  rw [hcomp]
  exact ⟨f₁.comp (Functor.FullyFaithful.comp (G := (hoFunctor.map (inv eX)).toFunctor) h₁ f₂)⟩

end DerivedGeometry.Prestack
