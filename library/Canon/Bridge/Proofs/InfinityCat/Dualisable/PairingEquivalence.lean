import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.Lemmas.InfinityCat.Proofs.IndBicocontinuous

/-!
# The pairing of two Ind-completions is perfect

Let `j : X ⟶ A` and `j' : X' ⟶ A'` be Ind-completions and `m : X' × X ⟶ U` a functor whose
transpose exhibits the right exact functors `X ⟶ U` as the Ind-completion of `X'`, as the mapping
spectra of a small stable category do for `X' = Xᵒᵖ`.  If restriction along `j` identifies the
functors `A ⟶ U` that preserve colimits with the right exact ones on `X`, then the transpose of
an extension `e : A' × A ⟶ U` of `m` that preserves colimits in each variable is an equivalence
from `A'` to the functors `A ⟶ U` that preserve colimits: it extends a fully faithful functor with
compact values that generate.

See more: Gaitsgory–Rozenblyum, Chapter 1, proof of Proposition 7.3.2.

## Main result

* `InfinityCat.exists_isEquivalence_pairing`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry pre)

namespace InfinityCat

variable {X X' A A' U : SSet.{u}} [Quasicategory A]
  [Quasicategory A'] [Quasicategory U]

/-- The transpose of an extension of `m` is an equivalence from `A'` to the functors `A ⟶ U` that
preserve small colimits, if the transpose of `m` exhibits the right exact functors as an
Ind-completion. -/
theorem exists_isEquivalence_pairing {j : X ⟶ A} {j' : X' ⟶ A'}
    (hj' : IsIndCompletion.{w} j') (hU : IsCocomplete.{w} U)
    (hR : ∃ R : (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{u}) ⟶
        rightExactFunctors X U,
      R ≫ (rightExactFunctors X U).ι = (fullSubcomplex _ _).ι ≫ (pre j).app U ∧ IsEquivalence R)
    {m : X' ⊗ X ⟶ U} {e : A' ⊗ A ⟶ U} (he : IsBicocontinuousExtension.{w} j' j m e)
    (hm : ∃ f : X' ⟶ rightExactFunctors X U,
      f ≫ (rightExactFunctors X U).ι = curry ((β_ X X').hom ≫ m) ∧ IsIndCompletion.{w} f) :
    ∃ k : A' ⟶ (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{u}),
      k ≫ (fullSubcomplex _ _).ι = curry ((β_ A A').hom ≫ e) ∧ IsEquivalence k := by
  obtain ⟨R, hRi, hRe⟩ := hR
  obtain ⟨f, hfi, hf⟩ := hm
  have hcU : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K U :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hU hK
  let V : SSet.{u} := (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{u})
  let W : SSet.{u} := (rightExactFunctors X U : SSet.{u})
  have : Quasicategory V := inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  have : Quasicategory W := inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  have hmem : ∀ a', (curry ((β_ A A').hom ≫ e)).app _ a' ∈ cocontinuousMaps.{w} A U := fun a' => by
    change SSet.PreservesSmallColimits.{w} (homOfVertex _)
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry, ← Category.assoc, lift_braiding_hom]
    exact he.1.2 a'
  let k : A' ⟶ V := Subcomplex.lift (curry ((β_ A A').hom ≫ e))
    (range_le_fullSubcomplex (P := cocontinuousMaps.{w} A U) _ hmem)
  have hk : k ≫ (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι = curry ((β_ A A').hom ≫ e) :=
    Subcomplex.lift_ι _ _
  have hkc : SSet.PreservesSmallColimits.{w} k := by
    refine (preservesSmallColimits_fullSubcomplex_lift_iff
      (fun K hK => hasColimitsOfShape_functors (hcU K hK)) (cocontinuousMaps.{w} A U)
      (cocontinuousMaps_closed hcU) k).2 ?_
    rw [hk]
    refine (preservesSmallColimits_into_functors_iff hcU _).2 fun a => ?_
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, ← Category.assoc, lift_braiding_hom]
    exact he.1.1 a
  refine ⟨k, hk, IsEquivalence.of_comp_right (F' := R) hRe ?_⟩
  have hgc : SSet.PreservesSmallColimits.{w} (k ≫ R) :=
    PresentableObj.preservesSmallColimits_comp hkc (IsEquivalence.preservesSmallColimits hRe)
  have hext : IsFilteredExtension.{w} j' f (k ≫ R) := by
    refine ⟨fun K hK p c _ hc => hgc K hK p c hc, areNaturallyEquivalent_of_comp_ι ?_⟩
    rw [Category.assoc, Category.assoc, hRi, reassoc_of% hk, hfi]
    have e₁ : j' ≫ curry ((β_ A A').hom ≫ e) ≫ (pre j).app U =
        curry ((β_ X X').hom ≫ (j' ⊗ₘ j) ≫ e) := by
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre, whisker_exchange_assoc,
        MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
      ext n p
      rfl
    rw [e₁]
    have h := (areNaturallyEquivalent_iff_natEquiv.2 he.2).comp_left (β_ X X').hom
    simp only [MonoidalClosed.curry_eq]
    exact (h.ihom_map X).comp_left _
  obtain ⟨_, _, hcol', hff', hcpt', hgen'⟩ := hj'
  obtain ⟨_, _, -, hff, hcpt, hgen⟩ := hf
  refine (isEquivalence_iff_of_isFilteredExtension
    (fun K hK hfil p => hcol' K hK p hfil) (isFullyFaithful_iff.2 hff') hcpt'
    (fun P hP hc x => hgen' P
      (fun a => hP _ ⟨a, rfl⟩) hc x) hext).2
    ⟨(isFullyFaithful_iff.2 hff), hcpt, fun P hP hc x => hgen P (fun a => hP _ ⟨a, rfl⟩) hc x⟩

end InfinityCat
