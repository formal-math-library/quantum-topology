import Canon.Bridge.Proofs.InfinityCat.IndCompletion.StableTarget
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.ExactLift
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.TransportNaturality

/-!
# Fibrewise Ind-completions of families of stable infinity-categories

For a family of essentially small stable infinity-categories with right exact transports, the
fibres of a fibrewise Ind-completion are stable and presentable and its transports preserve small
colimits.  So its coCartesian sections form a stable infinity-category with small colimits.

See more: Lurie, *Higher algebra*, Proposition 1.1.3.6; *Higher topos theory*, Propositions
5.1.2.2 and 5.3.5.10.

## Main results

* `InfinityCat.IsFibrewiseIndCompletion.isStableCategory_isPresentable_fibre`
* `InfinityCat.IsFibrewiseIndCompletion.preservesSmallColimits_transport`
* `InfinityCat.IsFibrewiseIndCompletion.isStableCategory_coCartesianSections`
* `InfinityCat.IsFibrewiseIndCompletion.hasColimitsOfShape_coCartesianSections`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace IsFibrewiseIndCompletion

variable {S X Z : SSet.{w + 1}} {p : X ⟶ S} {q : Z ⟶ S} {i : X ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{w} p q i)
  (hst : ∀ s, IsStableCategory (fibre p s : SSet.{w + 1}))
  (hsmall : ∀ s : S _⦋0⦌, ∃ (J : SSet.{w + 1}) (_ : ∀ n, Small.{w} (J.obj n))
    (φ : J ⟶ (fibre p s : SSet.{w + 1})), IsEquivalence φ)

include hi hst hsmall

/-- The fibres of a fibrewise Ind-completion of essentially small stable infinity-categories are
stable and presentable. -/
theorem isStableCategory_isPresentable_fibre (s : S _⦋0⦌) :
    IsStableCategory (fibre q s : SSet.{w + 1}) ∧
      ∃ _ : Quasicategory (fibre q s : SSet.{w + 1}),
        IsPresentable.{w} (fibre q s : SSet.{w + 1}) := by
  obtain ⟨-, -, -, ⟨h, hind⟩, -⟩ := hi
  obtain ⟨J, _, φ, hφ⟩ := hsmall s
  exact (hind s).isStableCategory_isPresentable hφ (hst s)

variable (hex : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F,
  IsAssociatedFunctor p f F ∧ SSet.IsRightExact F)

include hex

/-- The transports of a fibrewise Ind-completion of essentially small stable infinity-categories
with right exact transports preserve small colimits. -/
theorem preservesSmallColimits_transport {s t : S _⦋0⦌} {f : Edge s t}
    {G : (fibre q s : SSet.{w + 1}) ⟶ fibre q t} (hG : IsAssociatedFunctor q f G) :
    SSet.PreservesSmallColimits.{w} G := by
  obtain ⟨-, hq, hc, ⟨h, hind⟩, hfilt⟩ := hi
  obtain ⟨F, hF, hFx⟩ := hex f
  obtain ⟨J, _, φ, hφ⟩ := hsmall s
  obtain ⟨J', _, φ', hφ'⟩ := hsmall t
  exact (hind s).preservesSmallColimits_of_square hφ (hst s) (hind t) hφ' (hst t) hFx
    (hfilt s t f G hG) (hF.areNaturallyEquivalent_comp_fibreMap hq i h hc hG)

/-- Every edge has an associated functor of the fibrewise Ind-completion that preserves the
colimits of every small shape and zero objects. -/
theorem exists_transport_preservesColimitsOfShape {s t : S _⦋0⦌} (f : Edge s t) :
    ∃ G : (fibre q s : SSet.{w + 1}) ⟶ fibre q t, IsAssociatedFunctor q f G ∧
      (∀ L : SSet.{w + 1}, (∀ n, Small.{w} (L.obj n)) → PreservesColimitsOfShape L G) ∧
      ∀ v, IsZeroVertex (fibre q s : SSet.{w + 1}) v →
        IsZeroVertex (fibre q t : SSet.{w + 1}) (G.app _ v) := by
  obtain ⟨hs, _, -⟩ := hi.isStableCategory_isPresentable_fibre hst hsmall s
  obtain ⟨ht, _, -⟩ := hi.isStableCategory_isPresentable_fibre hst hsmall t
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hi.2.1 f
  have hGc := hi.preservesSmallColimits_transport hst hsmall hex hG
  exact ⟨G, hG, fun L hL => (preservesSmallColimits_iff G).1 hGc L hL,
    fun v hv => isZeroVertex_app_of_isRightExact hs ht
      (fun L _ d c hc => hGc L (fun _ => inferInstance) d c hc) hv⟩

variable [Quasicategory S] {K : SSet.{w + 1}} {M : K ⟶ S} {g : K ⊗ Δ[0] ⟶ S}
  (hg : g = fst _ _ ≫ M)

include hg

/-- The coCartesian sections of a fibrewise Ind-completion of essentially small stable
infinity-categories with right exact transports have small colimits. -/
theorem hasColimitsOfShape_coCartesianSections {L : SSet.{w + 1}}
    (hL : ∀ n, Small.{w} (L.obj n)) :
    HasColimitsOfShape L (InfinityCat.coCartesianSections q g : SSet.{w + 1}) := by
  refine InfinityCat.hasColimitsOfShape_coCartesianSections hi.2.1 hg (fun s => ?_) fun f => ?_
  · obtain ⟨-, _, hp⟩ := hi.isStableCategory_isPresentable_fibre hst hsmall s
    exact hp.hasColimitsOfShape hL
  · obtain ⟨G, hG, hGc, -⟩ := hi.exists_transport_preservesColimitsOfShape hst hsmall hex f
    exact ⟨G, hG, hGc L hL⟩

/-- **The coCartesian sections of a fibrewise Ind-completion of essentially small stable
infinity-categories with right exact transports form a stable infinity-category.** -/
theorem isStableCategory_coCartesianSections :
    IsStableCategory (InfinityCat.coCartesianSections q g : SSet.{w + 1}) := by
  have hhorn : ∀ (i : Fin 3) (n : SimplexCategoryᵒᵖ),
      Small.{w} ((Λ[2, i] : SSet.{w + 1}).obj n) := fun i n => by
    have : Finite ((Λ[2, i] : SSet.{w + 1}).obj n) := Subtype.finite
    exact Countable.toSmall _
  refine InfinityCat.isStableCategory_coCartesianSections hi.2.1 hg
    (fun s => (hi.isStableCategory_isPresentable_fibre hst hsmall s).1) (fun s d => ?_)
    (fun s => ?_) fun f => ?_
  · obtain ⟨-, _, hp⟩ := hi.isStableCategory_isPresentable_fibre hst hsmall s
    obtain ⟨c, hc⟩ := hp.hasSmallLimits _ (hhorn 2) d
    exact ⟨coneCylinder c, coneApex c, ι₁_coneCylinder c, ι₀_coneCylinder c,
      (isLimitCone_iff_isFinalCone c).1 hc⟩
  · obtain ⟨-, _, hp⟩ := hi.isStableCategory_isPresentable_fibre hst hsmall s
    exact hp.hasColimitsOfShape (hhorn 0)
  · obtain ⟨G, hG, hGc, hG₀⟩ := hi.exists_transport_preservesColimitsOfShape hst hsmall hex f
    exact ⟨G, hG, hGc _ (hhorn 0), hG₀⟩

end IsFibrewiseIndCompletion

end InfinityCat
