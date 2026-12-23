import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FunctorPresentable
import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Resolutions
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.SmallClosure

/-!
# Preimages of the fixed objects of a colimit preserving endomorphism

Let `Φ : A ⟶ B` be a colimit preserving map of presentable quasicategories and `Q` a set of
objects of `B` closed under small colimits.  Assume a colimit preserving `E : B ⟶ B` with values
in `Q` and a transformation from the identity to `E` that is invertible on `Q`.  A map from `b` to
an object of `Q` then factors through `E b`, and `E` carries a small set of objects to compact
objects for a large cardinal, so the objects of `A` with image in `Q` span a presentable full
subcategory.

See more: Lurie, *Higher topos theory*, Proposition 5.4.6.6.

## Main results

* `InfinityCat.isPresentable_preimage_of_transformation`: the presentability.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open MapEdge (component)

/-- **Presentability of the preimage of the objects fixed by a colimit preserving map.** -/
theorem isPresentable_preimage_of_transformation {A B : SSet.{u}} [Quasicategory A]
    [Quasicategory B] (hA : InfinityCat.IsPresentable.{w} A) (hB : InfinityCat.IsPresentable.{w} B)
    {Φ : A ⟶ B} (hΦ : PreservesSmallColimits.{w} Φ) {Q : Set (B _⦋0⦌)}
    (hQ : IsClosedUnderSmallColimits.{w} B Q) {E : B ⟶ B} (hE : PreservesSmallColimits.{w} E)
    (h : B ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ h = 𝟙 B) (h₁ : ι₁ ≫ h = E) (hEQ : ∀ b, E.app _ b ∈ Q)
    (hh : ∀ q ∈ Q, IsIso (HomotopyCategory.homMk (component h h₀ h₁ q).toTruncated)) :
    InfinityCat.IsPresentable.{w} (fullSubcomplex A (Φ.app (op ⦋0⦌) ⁻¹' Q) : SSet.{u}) := by
  obtain ⟨κ₀, G₀, hκ₀, hG₀, hG₀c, hdet⟩ := IsPresentable.exists_detecting hA.sset
  obtain ⟨τ, hτ, hle, hc⟩ := exists_cardinal_isCardinalCompact hB.sset
    (fun i : G₀ ⊕ G₀ => Sum.elim (fun g => Φ.app _ g.1) (fun g => E.app _ (Φ.app _ g.1)) i)
    (max κ₀ (Order.succ Cardinal.aleph0))
  have hω : Cardinal.aleph0 < τ :=
    lt_of_lt_of_le (Order.lt_succ _) ((le_max_right _ _).trans hle)
  have hcolim : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K A :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hA.1 hK
  have hfill : HasSmallFillers.{w} A := hasSmallFillers_of_locallySmall hA.2.1
  obtain ⟨G, hG, hG₀G, hGP, hclosed⟩ := exists_small_colimitClosed hτ hfill hcolim
    {g | IsCardinalCompact.{w} τ g ∧ IsCardinalCompact.{w} τ (Φ.app _ g) ∧
      IsCardinalCompact.{w} τ (E.app _ (Φ.app _ g))}
    (fun N hN c x hx hk => by
      have hNs := small_obj_of_hasCardinalLT hN
      have hxΦ := (preservesSmallColimits_iff Φ).1 hΦ N hNs _ _ hx
      refine ⟨hx.isCardinalCompact hτ hN fun k => (hk k).1,
        hxΦ.isCardinalCompact hτ hN fun k => ?_,
        ((preservesSmallColimits_iff E).1 hE N hNs _ _ hxΦ).isCardinalCompact hτ hN fun k => ?_⟩
      · exact (hk k).2.1
      · exact (hk k).2.2)
    G₀ fun g hg => ⟨isCardinalCompact_of_le ((le_max_left _ _).trans hle) (hG₀c g hg),
      hc (.inl ⟨g, hg⟩), hc (.inr ⟨g, hg⟩)⟩
  refine isPresentable_fullSubcomplex_preimage hA.1
    (hasColimitsOfShape_of_isCocomplete hB.1 small_natNerve) hA.2.1 hΦ hQ hτ
    (fun g hg => (hGP hg).1) (hasSequentialResolutions_of_detecting hτ hω hfill hcolim G
      (fun g hg => (hGP hg).1) hclosed fun a b e he => hdet e fun s hs => he s (hG₀G hs))
    (fun g hg => (hGP hg).2.1) fun g hg q hq f => ?_
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq f
  let i := @asIso _ _ _ _ _ (hh q hq)
  refine ⟨E.app _ (Φ.app _ g), hEQ _, (hGP hg).2.2,
    HomotopyCategory.homMk (component h h₀ h₁ (Φ.app _ g)).toTruncated,
    HomotopyCategory.homMk (e.map E).toTruncated ≫
      i.inv, ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (homMk_component_square h h₀ h₁ e)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) i.hom_inv_id).trans ?_)
  exact (Category.comp_id _).trans he

end InfinityCat
