import Canon.Bridge.Proofs.InfinityCat.Dualisable.DualityClause
import Canon.Bridge.Proofs.InfinityCat.Dualisable.StableInputs
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndTransport
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightExactInclusion
import Canon.Lemmas.InfinityCat.Proofs.PointAdjunction
import Canon.Lemmas.InfinityCat.UnitConstraintExistence

/-!
# The pairing on Ind-completions of a small stable category

Ind-completions `A`, `A'` of a small stable `C` and of its opposite are presentable stable, and a
biexact `m : Cᵒᵖ × C ⟶ Sp` whose transpose exhibits the exact functors `C ⟶ Sp` as the
Ind-completion of `Cᵒᵖ` extends uniquely to a functor continuous in each variable, which is a
duality.  Of spectra only this is used: they are presentable and stable, and the sphere is compact
and free among presentable stable infinity-categories.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.3.2.

## Main results

* `InfinityCat.exists_isStableDuality_of_isIndCompletion`: extension, duality and uniqueness.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry)
open scoped Cardinal
open InfinityFoundations (spectra omegaInfinity)

namespace InfinityCat

/-- **The pairing of the Ind-completions of a small stable category and its opposite.** -/
theorem exists_isStableDuality_of_isIndCompletion [Quasicategory spectra.{w}]
    {S : spectra.{w} _⦋0⦌} (hUp : IsPresentable.{w} spectra.{w})
    (hUs : SSet.IsStableCategory spectra.{w}) (hS : SSet.IsCardinalCompact.{w} ℵ₀ S)
    (hSu : ∃ e : SSet.Edge SSet.kanComplexNerve.point.{w} (omegaInfinity.{w}.app _ S),
      IsUniversalArrow omegaInfinity.{w} e)
    (hev : ∀ (E : SSet.{w + 1}) (_ : E.Quasicategory), IsPresentable.{w} E →
      SSet.IsStableCategory E →
        IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} E).ι ≫ SSet.evalAt E S))
    {C A A' : SSet.{w + 1}} [∀ n, Small.{w} (C.obj n)] (hC : SSet.IsStableCategory C)
    {j : C ⟶ A} {j' : C.op ⟶ A'} (hj : IsIndCompletion.{w} j) (hj' : IsIndCompletion.{w} j')
    {m : C.op ⊗ C ⟶ spectra.{w}}
    (h₁ : ∀ y : C _⦋0⦌, SSet.IsRightExact (lift (𝟙 C.op) (SSet.const y) ≫ m))
    (h₂ : ∀ x : C.op _⦋0⦌, SSet.IsRightExact (lift (SSet.const x) (𝟙 C) ≫ m))
    (hm : ∃ f : C.op ⟶ rightExactFunctors C spectra.{w},
      f ≫ (rightExactFunctors C spectra.{w}).ι = curry ((β_ C C.op).hom ≫ m) ∧
        IsIndCompletion.{w} f) :
    (∃ e, IsBicocontinuousExtension.{w} j' j m e) ∧
      ∀ e, IsBicocontinuousExtension.{w} j' j m e → IsStableDuality.{w} S e ∧
        ∀ e', IsBicocontinuousExtension.{w} j' j m e' → SSet.NatEquiv e e' := by
  have := hC.quasicategory
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : ∀ n, Small.{w} (C.op.obj n) := fun n => inferInstanceAs (Small.{w} (C.obj _))
  have hCf := hasFiniteColimits_of_stable hC
  have hCf' := hasFiniteColimits_of_stable (isStableCategory_op hC)
  obtain ⟨_, hAp⟩ := IsIndCompletion.isPresentable.{w, w + 1} hj hCf
  obtain ⟨_, hA'p⟩ := IsIndCompletion.isPresentable.{w, w + 1} hj' hCf'
  have hAs := IsIndCompletion.isStableCategory.{w, w + 1} hj hC
  have hA's := IsIndCompletion.isStableCategory.{w, w + 1} hj' (isStableCategory_op hC)
  have hjr := hj.isRightExact fun N _ =>
    hasColimitsOfShape_of_isCocomplete hAp.1 fun _ => inferInstance
  have hjr' := hj'.isRightExact fun N _ =>
    hasColimitsOfShape_of_isCocomplete hA'p.1 fun _ => inferInstance
  have hR := hj.exists_isEquivalence_rightExact (E := spectra.{w}) hCf hjr
    (hasSmallFillers_of_locallySmall hAp.2.1) hUp
  have hR' := hj'.exists_isEquivalence_rightExact (E := spectra.{w}) hCf' hjr'
    (hasSmallFillers_of_locallySmall hA'p.2.1) hUp
  refine ⟨exists_isBicocontinuousExtension hj hj' hUp.1 hR hR' m h₁ h₂,
    fun e he => ⟨?_, fun e' he' =>
      areNaturallyEquivalent_iff_natEquiv.1 (he.areNaturallyEquivalent hR hR' he')⟩⟩
  obtain ⟨aA, ηA, haA, hηA⟩ := exists_isUnitConstraint hAp (hev A inferInstance hAp hAs)
  obtain ⟨aA', ηA', haA', hηA'⟩ := exists_isUnitConstraint hA'p (hev A' inferInstance hA'p hA's)
  obtain ⟨T, P, u, hP, ht⟩ := exists_hasTriangleIdentities_of_isBicocontinuousExtension hev hUp hUs
    (fun B D _ _ hB _ hD hDs => exists_isStableTensorProduct hB hD hDs)
    (fun B D _ _ hB _ hD hDs => isPresentable_and_isStableCategory_cocontinuousMaps hB hD hDs)
    (fun D F G _ hDs adj _ hFS K hK p c hfil hc => by
      have := D.property
      exact (mapsToColimit_iff_isColimitCocone G.hom c).2
        (adj.preservesColimitsOfShape_of_point hUp hUs hDs hS hev hFS K hfil _ _
          (isColimitCocone_of_sset hc)))
    hCf hj hj' hjr hAp hAs he hm haA ⟨ηA, hηA⟩ haA' ⟨ηA', hηA'⟩
  exact ⟨he.1, T, P, aA, ηA, aA', ηA', u, hP, ⟨haA, hηA, hSu, ⟨inferInstance, hAp⟩, hAs⟩,
    ⟨haA', hηA', hSu, ⟨inferInstance, hA'p⟩, hA's⟩, ht⟩

end InfinityCat
