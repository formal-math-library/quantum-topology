import Canon.Lemmas.DerivedGeometry.FunctorPrestack
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineScheme
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.Filtered.StartInvariance
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.FunctorPrestackCriterion

/-!
# Filtered colimits of `0`-truncated algebras and the underlying scheme

The `0`-truncated animated algebras are the ordinary algebras.  So whether a prestack preserves
filtered colimits of these depends on its points on ordinary algebras alone, and a prestack with an
underlying scheme does so exactly when the functor of points of the scheme preserves filtered
colimits.  For the spectrum of an animated algebra `A` this says that `π₀ A` is of finite
presentation.

## Main results

* `SSet.Eventual.isWeakEquivalence_start_iff_of_isEquivalenceOver`: equivalent left fibrations.
* `DerivedGeometry.Prestack.preservesFilteredColimitsOfTruncated_zero_iff`: ordinary algebras.
* `DerivedGeometry.IsUnderlyingScheme.preservesFilteredColimitsOfTruncated_iff`: schemes.
* `DerivedGeometry.Prestack.preservesFilteredColimitsOfTruncated_spec_iff`: spectra.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  AlgebraicGeometry

noncomputable section

namespace SSet.Eventual

variable {S Y Y' L : SSet.{u}} {p : Y ⟶ S} {p' : Y' ⟶ S} {e : Y ⟶ Y'}

/-- A left fibration equivalent over the base to one that takes a cocone to a colimit does so. -/
theorem isWeakEquivalence_start_of_isEquivalenceOver (hp : leftFibrations p)
    (hp' : leftFibrations p') (he : InfinityCat.IsEquivalenceOver p p' e) (h₀ : L ⊗ Δ[1] ⟶ S)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p' h₀) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p h₀) ι₀) := by
  have : Quasicategory (Δ[0] : SSet.{u}) := InfinityCat.HomInitial.quasicategory_point
  have := hp.innerFibration
  have := hp'.innerFibration
  exact isWeakEquivalence_start_of_fibrewise hp hp' e he.1 (fun b =>
    (he.isEquivalence_baseChange (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      (pullbackFibreMap_fst e he.1 _) (pullbackFibreMap_snd e he.1 _)).isWeakEquivalence) hw

/-- **Of two left fibrations equivalent over the base both or neither take a cocone to a
colimit.** -/
theorem isWeakEquivalence_start_iff_of_isEquivalenceOver [Quasicategory S] (hp : leftFibrations p)
    (hp' : leftFibrations p') (he : InfinityCat.IsEquivalenceOver p p' e) (h₀ : L ⊗ Δ[1] ⟶ S) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p h₀) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p' h₀) ι₀) :=
  have ⟨_, hg, _⟩ := he.exists_inverse (leftFibrations.isCoCartesianFibration hp)
  ⟨isWeakEquivalence_start_of_isEquivalenceOver hp' hp hg h₀,
    isWeakEquivalence_start_of_isEquivalenceOver hp hp' he h₀⟩

end SSet.Eventual

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

open InfinityCat animatedAlgebras

/-- **A prestack preserves filtered colimits of `0`-truncated algebras exactly when its points on
ordinary algebras take filtered colimits to colimits.** -/
theorem Prestack.preservesFilteredColimitsOfTruncated_zero_iff (Y : Prestack k) :
    Y.PreservesFilteredColimitsOfTruncated 0 ↔ ∀ (J : Type u) [SmallCategory J] [IsFiltered J]
      (h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}))
      (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌), IsColimitCocone h x →
        HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (classicalPointsAlgebra Y.obj)
          (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ h)) ι₀) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨E, hE, hE'⟩ := FurtherNotions.DerivedAlgebras.exists_isEquivalence_truncated_zero k
  have key : ∀ {K : SSet.{u + 1}} (h : K ⊗ Δ[1] ⟶ (truncated (k := k) 0 : SSet.{u + 1}))
      (g : K ⊗ Δ[1] ⟶ animatedAlgebras k), h ≫ (truncated 0).ι = g →
      (HigherCat.IsWeakEquivalence
        (pullback.fst (pullback.snd Y.proj (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ g)) ι₀) ↔
          SSet.IsWeakEquivalence (Y.pointsAtStart (h ≫ (truncated 0).ι))) := by
    rintro K h _ rfl
    exact (Prestack.isWeakEquivalence_fst_iff_pointsAtStart Y _ rfl).trans
      (Ulift.isWeakEquivalence_iff_higherCat _).symm
  have base : ∀ {K : SSet.{u + 1}} (h : K ⊗ Δ[1] ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}))
      (g : K ⊗ Δ[1] ⟶ animatedAlgebras k), h ≫ ofAlgebraFunctor k = g →
      (HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (classicalPointsAlgebra Y.obj)
        (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h)) ι₀) ↔ HigherCat.IsWeakEquivalence
          (pullback.fst (pullback.snd Y.proj (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ g)) ι₀)) := by
    rintro K h _ rfl
    exact Eventual.isWeakEquivalence_start_comp_iff
      (isPullback_fibreProduct Y.proj (ofAlgebraFunctor k)) h
  refine ⟨fun hY J _ _ h x hx => ?_, fun hY J _ _ h x hx => ?_⟩
  · exact (base h _ rfl).2 ((key (h ≫ E) _ (by rw [Category.assoc, hE'])).2
      (hY J _ _ ((hE.isColimitCocone_comp_iff hx.1).2 hx)))
  · obtain ⟨hA, hB, Q, h₁, h₂⟩ := id hE
    have hQ : IsEquivalence Q := ⟨hB, hA, E, h₂.symm, h₁.symm⟩
    have he : AreNaturallyEquivalent (Q ≫ ofAlgebraFunctor k) (truncated 0).ι := by
      have := h₂.comp_right (truncated (k := k) 0).ι
      rwa [Category.assoc, hE', Category.id_comp] at this
    exact (key h _ rfl).1 ((Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent
      (W := Y.obj) Y.property he h).1 ((base (h ≫ Q) _ (Category.assoc _ _ _)).1
        (hY J _ _ ((hQ.isColimitCocone_comp_iff hx.1).2 hx))))

/-- **A prestack with an underlying scheme preserves filtered colimits of `0`-truncated algebras
exactly when the functor of points of the scheme preserves filtered colimits.** -/
theorem IsUnderlyingScheme.preservesFilteredColimitsOfTruncated_iff {Y : Prestack k}
    {X₀ : Over (Spec (CommRingCat.of k))} {e} (h : IsUnderlyingScheme Y.obj X₀ e) :
    Y.PreservesFilteredColimitsOfTruncated 0 ↔
      PreservesFilteredColimits ((Scheme.schemePoints (CommRingCat.of k)).obj X₀) := by
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj X₀
  have hF : (functorPrestack F).PreservesFilteredColimitsOfTruncated 0 ↔
      PreservesFilteredColimits F :=
    ⟨FurtherNotions.DerivedAlgebras.preservesFilteredColimits_of_functorPrestack, fun _ =>
      FurtherNotions.DerivedAlgebras.preservesFilteredColimitsOfTruncated_functorPrestack F 0⟩
  have key : ∀ {Z : Prestack k} {e'}, IsUnderlyingScheme Z.obj X₀ e' →
      ∀ {K : SSet.{u + 1}} (h : K ⊗ Δ[1] ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})),
      (HigherCat.IsWeakEquivalence
        (pullback.fst (pullback.snd (classicalPointsAlgebra Z.obj) h) ι₀) ↔
          HigherCat.IsWeakEquivalence
            (pullback.fst (pullback.snd (schemePointsProjection X₀) h) ι₀)) :=
    fun {Z _} h' _ g => by
      have hp := ClosedSupport.leftFibrations_classicalPointsAlgebra Z
      have hq := leftFibrations_nerveMap_π_small F
      exact Eventual.isWeakEquivalence_start_iff_of_isEquivalenceOver hp hq
        (h'.2.isEquivalenceOver (leftFibrations.isCoCartesianFibration hp)
          (leftFibrations.isCoCartesianFibration hq) h'.1) g
  rw [← hF, Prestack.preservesFilteredColimitsOfTruncated_zero_iff,
    Prestack.preservesFilteredColimitsOfTruncated_zero_iff]
  exact forall₃_congr fun J _ _ => forall₃_congr fun g x _ =>
    (key h _).trans (key (isUnderlyingScheme_functorPrestack (X₀ := X₀)) _).symm

/-- **The spectrum of an animated algebra preserves filtered colimits of `0`-truncated algebras
exactly when `π₀` of the algebra is of finite presentation.** -/
theorem Prestack.preservesFilteredColimitsOfTruncated_spec_iff (A : (animatedAlgebras k) _⦋0⦌) :
    (Prestack.Spec A).PreservesFilteredColimitsOfTruncated 0 ↔
      Algebra.FinitePresentation k ((piZeroChain A).obj (0 : Fin 1)) := by
  obtain ⟨e, he⟩ := exists_isUnderlyingScheme_spec A
  let R : CommAlgCat.{u} k := (piZeroChain A).obj (0 : Fin 1)
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op R))
  let i : coyoneda.obj (op R) ≅ F := (Functor.CorepresentableBy.toIso (F := F) (X := R)
    { homEquiv := Quiver.Hom.opEquiv.trans (algSpec.fullyFaithful (R := CommRingCat.of k)).homEquiv
      homEquiv_comp := fun g f => (algSpec (CommRingCat.of k)).map_comp g.op f.op })
  refine he.preservesFilteredColimitsOfTruncated_iff.trans ⟨fun _ => ?_, fun _ => ?_⟩
  · have : PreservesFilteredColimits (coyoneda.obj (op R)) :=
      ⟨fun J _ _ => preservesColimitsOfShape_of_natIso i.symm⟩
    exact FurtherNotions.DerivedAlgebras.finitePresentation_of_preservesFilteredColimits R
  · have := FurtherNotions.DerivedAlgebras.preservesFilteredColimits_coyoneda R
    exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso i⟩

end DerivedGeometry

end
