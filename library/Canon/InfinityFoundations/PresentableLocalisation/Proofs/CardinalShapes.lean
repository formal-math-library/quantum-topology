import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.InfinityFoundations.CardinalColimits
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.CompactObjects.CompactColimits
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.SmallClosure
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.Transport.UliftCocone

/-!
# Colimits of small diagrams relative to a cardinal

Having colimits of diagrams with fewer than `κ` cells is transported along equivalences and
descends from a larger universe; the `κ`-compact objects of a cocomplete infinity-category are
closed under these colimits.

## Main results

* `InfinityCat.hasCardinalColimits_iff_hasColimitsOfShape`: the two forms of colimit cocones.
* `InfinityCat.IsEquivalence.hasCardinalColimits`: transport to the source of an equivalence.
* `InfinityCat.hasCardinalColimits_of_ulift`: descent from a larger universe.
* `InfinityCat.hasCardinalColimits_compact`: the compact objects.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y : SSet.{u}} {κ : Cardinal.{w}}

/-- The colimits in either form. -/
theorem hasCardinalColimits_iff_hasColimitsOfShape [Quasicategory X] :
    HasCardinalColimits.{w} κ X ↔
      ∀ N : SSet.{u}, HasCardinalLT (Σ n, N.nonDegenerate n) κ → HasColimitsOfShape N X := by
  refine ⟨fun h N hN p => ?_, fun h N hN p => ?_⟩
  · obtain ⟨c, hc⟩ := h N hN p
    exact ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c, isColimitCocone_of_sset hc⟩
  · obtain ⟨k, x, h₀, hk⟩ := h N hN p
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) k x h₀ hk.1
    rw [← hc, ← ha] at hk
    exact ⟨c, hk.sset⟩

/-- The source of an equivalence has these colimits if the target has. -/
theorem IsEquivalence.hasCardinalColimits {F : X ⟶ Y} (hF : IsEquivalence F)
    (hY : HasCardinalColimits.{w} κ Y) : HasCardinalColimits.{w} κ X := by
  obtain ⟨hX, hY', R, hFR, hRF⟩ := id hF
  have hR : IsEquivalence R := ⟨hY', hX, F, hRF.symm, hFR.symm⟩
  refine hasCardinalColimits_iff_hasColimitsOfShape.2 fun N hN p => ?_
  obtain ⟨h, x, h₀, hh⟩ := hasCardinalColimits_iff_hasColimitsOfShape.1 hY N hN (p ≫ F)
  have hne : AreNaturallyEquivalent (ι₀ ≫ h ≫ R) p := by
    have := (hFR.comp_left p).symm
    rw [Category.comp_id] at this
    rwa [reassoc_of% h₀]
  obtain ⟨h', h'₀, hh'⟩ := exists_isColimitCocone_of_areNaturallyEquivalent
    ((hR.isColimitCocone_comp_iff hh.1).2 hh) hne
  exact ⟨h', _, h'₀, hh'⟩

/-- A simplicial set has these colimits if its lift to a larger universe has. -/
theorem hasCardinalColimits_of_ulift [Quasicategory X]
    (h : HasCardinalColimits.{w} κ (SSet.uliftFunctor.{v}.obj X)) :
    HasCardinalColimits.{w} κ X := by
  intro K hK p
  obtain ⟨c', hc'⟩ := h _ ((hasCardinalLT_nonDegenerate_ulift_iff K κ).2 hK)
    (SSet.uliftFunctor.{v}.map p)
  obtain ⟨c, hc, hx⟩ := exists_cocone_of_ulift (Iso.refl _) (p := p) (Category.id_comp _) c'
  exact ⟨c, (isColimitCocone_sset_ulift_iff hc hx).1 hc'⟩

/-- **The `κ`-compact objects are closed under these colimits.** -/
theorem hasCardinalColimits_compact [Quasicategory X] (hκ : κ.IsRegular)
    (hX : HasSmallColimits.{w} X) :
    HasCardinalColimits.{w} κ
      (fullSubcomplex X {x | SSet.IsCardinalCompact.{w} κ x} : SSet.{u}) := by
  intro K hK p
  let P : Set (X _⦋0⦌) := {x | SSet.IsCardinalCompact.{w} κ x}
  obtain ⟨d, hd⟩ := hX K (small_obj_of_hasCardinalLT hK) (p ≫ (fullSubcomplex X P).ι)
  have hm : coconeApex d ∈ P := (isColimitCocone_of_sset hd).isCardinalCompact hκ hK fun k => by
    rw [ι₀_coconeCylinder]
    exact (vertex_mem_fullSubcomplex_iff _).1 (p.app _ k).2
  obtain ⟨c, -, -, hc⟩ := (isFullInclusion_infinityCat_fullSubcomplex P).exists_isColimitCocone p
    hd (x := ⟨coconeApex d, (vertex_mem_fullSubcomplex_iff _).2 hm⟩) rfl
  exact ⟨c, hc⟩

end InfinityCat
