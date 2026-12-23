import Canon.Bridge.Proofs.InfinityCat.Presheaves.Presentable
import Canon.Bridge.Proofs.InfinityCat.Sifted.Filtered
import Canon.Bridge.Proofs.InfinityCat.Sifted.LocalPresheaves
import Canon.Bridge.Proofs.InfinityCat.Sifted.SpacesFiniteProducts
import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.LocalObjects.Colimits
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.LocalObjects.LocalSubcategory
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence

/-!
# The sifted cocompletion is presentable

The sifted cocompletion of a small infinity-category consists of the local objects of a small set
of edges of presheaves, so it is reflective and has small colimits.  It contains the representable
presheaves, which remain compact in it as it is closed under filtered colimits, and each of its
objects is a colimit in it of representable ones.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10 (1).

## Main results

* `InfinityCat.exists_isLeftAdjoint_siftedCocompletion`: the reflection.
* `InfinityCat.hasColimitsOfShape_siftedCocompletion`: small colimits.
* `InfinityCat.exists_isPresentable_siftedCocompletion`: presentability.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityFoundations (IsYonedaEmbedding)

namespace InfinityCat

variable {C : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)]

/-- The sifted cocompletion is reflective in the presheaves. -/
theorem exists_isLeftAdjoint_siftedCocompletion :
    ∃ L, IsLeftAdjoint L (siftedCocompletion C).ι := by
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  obtain ⟨S, _, hS, -⟩ := exists_localSubcategory_eq_siftedCocompletion inferInstance hj
  rw [hS]
  have : Small.{w} ((Δ[1] : SSet.{w + 1}) _⦋0⦌) := small_obj_stdSimplex 1 _
  obtain ⟨κ, hκ, -, hends⟩ := exists_cardinal_isCardinalCompact isPresentable_presheaves
    (fun i : S × (Δ[1] : SSet.{w + 1}) _⦋0⦌ =>
      (SSet.yonedaEquiv.symm i.1.1).app (op ⦋0⦌) i.2) Cardinal.aleph0.{w}
  exact exists_isLeftAdjoint_localSubcategory hκ
    (fun U hU => hasColimitsOfShape_of_hasSmallColimits (hasSmallColimits_presheaves C) hU)
    hasSmallFillers_presheaves (fun s hs j => hends (⟨s, hs⟩, j))

/-- The sifted cocompletion has small colimits. -/
theorem hasColimitsOfShape_siftedCocompletion {K : SSet.{w + 1}}
    (hK : ∀ n, Small.{w} (K.obj n)) :
    HasColimitsOfShape K (siftedCocompletion C : SSet.{w + 1}) := by
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_siftedCocompletion (C := C)
  exact hasColimitsOfShape_of_isLeftAdjoint_ι hL
    (hasColimitsOfShape_of_hasSmallColimits (hasSmallColimits_presheaves C) hK)

/-- A representable presheaf in the sifted cocompletion is compact there. -/
theorem isCardinalCompact_siftedCocompletion {j : C ⟶ presheaves.{w} C} (hj : IsYonedaEmbedding j)
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) (x : (siftedCocompletion C : SSet.{w + 1}) _⦋0⦌)
    (c : C _⦋0⦌)
    (hx : x.1 = j.app _ c) : SSet.IsCardinalCompact.{w} κ x := by
  have : Quasicategory (siftedCocompletion C : SSet.{w + 1}) := quasicategory_fullSubcomplex _
  refine isCardinalCompact_of_isUniversalArrow
    (isUniversalArrow_id_of_isHomotopyEquivalence (siftedCocompletion C).ι
      fun y => isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι _) x y)
    (show SSet.IsCardinalCompact.{w} κ x.1 from
      hx.symm ▸ isCardinalCompact_app_of_isYonedaEmbedding hj hκ.aleph0_le c)
    fun K hK p a hfil ha => ?_
  obtain ⟨d, hd⟩ := hasSmallColimits_presheaves C K hK (p ≫ (siftedCocompletion C).ι)
  have := hfil.1
  refine mapsToColimit_fullSubcomplex_ι hd ((vertex_mem_fullSubcomplex_iff _).1 ?_) ha
  exact isClosedUnderSiftedColimits_siftedCocompletion_of_isCocomplete
    hasSmallColimits_kanComplexNerve K hK (isSifted_of_isCardinalFiltered hκ hfil) p d hd

/-- **The sifted cocompletion of a small infinity-category is presentable.** -/
theorem exists_isPresentable_siftedCocompletion :
    ∃ _ : Quasicategory (siftedCocompletion C : SSet.{w + 1}),
      IsPresentable.{w} (siftedCocompletion C : SSet.{w + 1}) := by
  have hq : Quasicategory (siftedCocompletion C : SSet.{w + 1}) := quasicategory_fullSubcomplex _
  refine ⟨hq, ?_⟩
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  obtain ⟨j', hj'⟩ := exists_yonedaFactorization hj
  have hfill : HasSmallFillers.{w} (siftedCocompletion C : SSet.{w + 1}) :=
    hasSmallFillers_presheaves.fullSubcomplex _
  have hcoc : SSet.IsCocomplete.{w} (siftedCocompletion C : SSet.{w + 1}) :=
    hasSmallColimits_of_hasColimitsOfShape fun _ hK => hasColimitsOfShape_siftedCocompletion hK
  have : Small.{w} (Set.range (j'.app (op ⦋0⦌))) := small_range _
  have hcpt : ∀ g ∈ Set.range (j'.app (op ⦋0⦌)),
      SSet.IsCardinalCompact.{w} Cardinal.aleph0.{w} g := by
    rintro _ ⟨c, rfl⟩
    exact isCardinalCompact_siftedCocompletion hj Cardinal.isRegular_aleph0 _ c
      (congrArg (fun φ : C ⟶ presheaves.{w} C => φ.app (op ⦋0⦌) c) hj')
  have hdet : DetectsInvertible (Set.range (j'.app (op ⦋0⦌))) :=
    DetectsInvertible.of_generates fun X => by
      refine ⟨_, KanExtensions.commaCone j' X, (isExtendedAt_proj_iff j' X).1
        (isExtendedAt_proj_of_fullInclusion j' (isFullInclusion_infinityCat_fullSubcomplex _)
          (hj'.symm ▸ InfinityFoundations.isExtendedAt_proj_of_isYonedaEmbedding hj _)),
        fun k => ?_⟩
      rw [KanExtensions.ι₀_commaCone]
      exact ⟨_, rfl⟩
  obtain ⟨G, hGsmall, -, hG, -, hgen⟩ := exists_filteredGenerators hcoc hfill.locallySmall
    Cardinal.isRegular_aleph0 _ hcpt hdet
  refine ⟨hcoc, hfill.locallySmall, _, G, Cardinal.isRegular_aleph0, hGsmall, hG, fun x => ?_⟩
  obtain ⟨K, hK, h, hfil, hh, hk⟩ := hgen x
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨K, hK, ι₀ ≫ h, c, hfil, hk, hh.sset, ha⟩

end InfinityCat
