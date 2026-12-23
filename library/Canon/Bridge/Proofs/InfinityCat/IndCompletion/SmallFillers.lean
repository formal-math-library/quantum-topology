import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FilteredExtensionExists
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndPresentable
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBase
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor

/-!
# Small fillers of Ind-completions

Small fillers pass back along fully faithful functors, the source being equivalent to a full
subcategory of the target.  An Ind-completion of an essentially small infinity-category is
equivalent to the Ind-category of a small one inside its presheaves, so it has small fillers.  So
the coCartesian sections of a fibrewise Ind-completion with essentially small fibres have small
fillers when restriction of sections to a small part of the base is fully faithful.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.11 and 5.4.2.11.

## Main results

* `InfinityCat.HasSmallFillers.of_isFullyFaithful`
* `InfinityCat.IsIndCompletion.hasSmallFillers`
* `InfinityCat.IsFibrewiseIndCompletion.hasSmallFillers_coCartesianSections`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Cardinal

namespace InfinityCat

/-- Small fillers pass back along fully faithful functors. -/
theorem HasSmallFillers.of_isFullyFaithful {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {F : X ⟶ Y} (hY : HasSmallFillers.{w} Y) (hF : IsFullyFaithful F) :
    HasSmallFillers.{w} X :=
  let ⟨_, _, hg⟩ := exists_isEquivalence_lift hF
  (hY.fullSubcomplex _).of_isEquivalence hg

/-- An Ind-completion of an essentially small infinity-category has small fillers. -/
theorem IsIndCompletion.hasSmallFillers {C D : SSet.{w + 1}} {j : C ⟶ D}
    (hj : IsIndCompletion.{w} j) {J : SSet.{w + 1}} [∀ n, Small.{w} (J.obj n)] {φ : J ⟶ C}
    (hφ : IsEquivalence φ) : HasSmallFillers.{w} D := by
  have : Quasicategory J := hφ.1
  have : Quasicategory D := hj.snd.fst
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory J.op := JoyalHorn.quasicategory_op
  obtain ⟨y, hy⟩ := InfinityFoundations.exists_isYonedaEmbedding J
  obtain ⟨yI, -, hI⟩ := exists_isIndCompletion_indCategory hy
  have := hI.snd.fst
  have hfull : HasSmallFillers.{w}
      (indCategory J ℵ₀ Cardinal.isRegular_aleph0 : SSet.{w + 1}) :=
    hasSmallFillers_presheaves.of_full_mono (indCategory J ℵ₀ Cardinal.isRegular_aleph0).ι
      fun d x hx => ⟨⟨x, fun v => by
        obtain ⟨z, hz⟩ := hx v
        exact hz ▸ by
          have h := z.2 (𝟙 _)
          rwa [op_id, Functor.map_id_apply] at h⟩, rfl⟩
  have hj' := hj.equivalence_comp hφ
  obtain ⟨_, _, hcol, hff, hcpt, hgen⟩ := id hj'
  obtain ⟨F, hF⟩ := hj'.exists_isFilteredExtension (φ := 𝟙 J) (isEquivalence_identity J)
    (fun K hK hfil p => hI.2.2.1 K hK p hfil) yI
  exact hfull.of_isEquivalence ((isEquivalence_iff_of_isFilteredExtension
    (fun K hK hfil p => hcol K hK p hfil) (isFullyFaithful_iff.2 hff) hcpt
    (fun P hP hcl => hgen P (fun a => hP _ ⟨a, rfl⟩) hcl) hF).2
      ⟨(isFullyFaithful_iff.2 hI.2.2.2.1), hI.2.2.2.2.1, fun P hP hcl =>
        hI.2.2.2.2.2 P (fun a => hP _ ⟨a, rfl⟩) hcl⟩)

/-- The coCartesian sections of a fibrewise Ind-completion of a family with essentially small
fibres have small fillers when restriction along a map from a small quasicategory is fully
faithful on them. -/
theorem IsFibrewiseIndCompletion.hasSmallFillers_coCartesianSections
    {S X Z K : SSet.{w + 1}} [Quasicategory K] {p : X ⟶ S} {q : Z ⟶ S} {i : X ⟶ Z}
    (hi : IsFibrewiseIndCompletion.{w} p q i)
    (hsmall : ∀ s : S _⦋0⦌, ∃ (J : SSet.{w + 1}) (_ : ∀ n, Small.{w} (J.obj n))
      (φ : J ⟶ (fibre p s : SSet.{w + 1})), IsEquivalence φ)
    {j : K ⟶ S} (hK : ∀ d, Small.{w} (K.obj d))
    (hff : IsFullyFaithful (coCartesianSectionsRestrict q (fst S Δ[0]) j)) :
    HasSmallFillers.{w} (coCartesianSections q (fst S Δ[0]) : SSet.{w + 1}) := by
  obtain ⟨-, hq, -, ⟨h, hind⟩, -⟩ := hi
  have := hq.1
  have := HomInitial.quasicategory_point.{w + 1}
  have := quasicategory_coCartesianSections_of_innerFibration q (fst S (Δ[0] : SSet.{w + 1}))
  have := quasicategory_coCartesianSections_of_innerFibration q
    (j ▷ (Δ[0] : SSet.{w + 1}) ≫ fst S (Δ[0] : SSet.{w + 1}))
  refine HasSmallFillers.of_isFullyFaithful ?_ hff
  have hbase := hasSmallFillers_coCartesianSections_of_small hq j hK fun k => by
    obtain ⟨J, _, φ, hφ⟩ := hsmall (j.app _ k)
    exact (hind _).hasSmallFillers hφ
  rwa [whiskerRight_fst]

end InfinityCat
