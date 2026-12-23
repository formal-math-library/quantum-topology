/-
Resolving the crossings away from the circle at depth one.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.Crossingless
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Resolution

/-!
# Regular links with a returning arc

Resolving a crossing off the circle at depth one changes neither the ends nor the shadow on that
circle.  So a positively ordered link with regular shadow, without crossings on the circle and with
fewer points there than ends on the boundary circle, vanishes in the reduced algebra.

## Main results

* `Skein.MarkedBridge.toReduced_mk_eq_zero_of_isRegular`
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

/-- A change of heights keeps the shadow. -/
lemma surfaceShadow_heights {T : Tangle S.punctured} (hT : T.IsVertical) (H : T.Heights) :
    (H.tangle hT).surfaceShadow = T.surfaceShadow := by
  have h : ∀ T' : Tangle S.punctured,
      T'.surfaceShadow = range fun p => ((T'.pointAt p).proj.1 : S.carrier) := fun T' => by
    rw [Tangle.surfaceShadow, Tangle.image, image_image, ← Tangle.range_pointAt, ← range_comp]
    rfl
  rw [h, h]
  exact congrArg range (funext fun p => by rw [H.pointAt_tangle hT p]; rfl)

/-- **A regular link with a returning arc vanishes in the reduced algebra.** -/
theorem toReduced_mk_eq_zero_of_isRegular (hπ : IsBoundaryStrip S π) (hb : S.BoundaryMarked)
    (R : Type*) [CommRing R] (A : Rˣ) {α : StatedTangle S.punctured}
    (hr : α.toTangle.IsRegular) (hα : S.IsLink α) (hp : α.toTangle.IsPositivelyOrdered)
    (hoff : ∀ x ∈ α.toTangle.shadowCrossings, (x : S.carrier) ∉ innerCircle π)
    (hfin : (α.toTangle.surfaceShadow ∩ innerCircle π).Finite)
    (hcard : (α.toTangle.surfaceShadow ∩ innerCircle π).ncard <
      ((fun y : (S.punctured × ℝ) × ℤˣ => y.1) '' α.statedEnds ∩
        {y | (y.1 : S.carrier) ∈ outerCircle π}).ncard) :
    S.toReducedSkeinAlgebra R A (MarkedSurface.MarkedSkeinAlgebra.mk R A α hα) = 0 := by
  induction hn : α.toTangle.shadowCrossings.ncard using Nat.strong_induction_on generalizing α with
  | _ n ih =>
  rcases eq_empty_or_nonempty α.toTangle.shadowCrossings with h0 | ⟨x, hx⟩
  · exact toReduced_mk_eq_zero_of_crossingless R A hπ hb hα
      (Tangle.isEmbeddedDiagram_of_shadowCrossings_eq_empty hr.isVertical h0) hp hfin hcard
  obtain ⟨H, αA, αB, ht, hE, hrA, hrB, hcA, hcB, hEA, hEB, hsame⟩ :=
    exists_resolution_off S.puncturedOrientation hr hx
      (((hπ.isClosed_innerCircle.preimage continuous_subtype_val).isOpen_compl).mem_nhds
        (hoff x hx))
  have h' := hα.of_statedEnds_eq hE
  have hA : S.IsLink αA := hα.of_statedEnds_eq hEA
  have hB : S.IsLink αB := hα.of_statedEnds_eq hEB
  have hlt : (α.toTangle.shadowCrossings \ {x}).ncard < n :=
    hn ▸ ncard_sdiff_singleton_lt_of_mem hx hr.finite
  have key : ∀ γ : StatedTangle S.punctured, (∀ y : S.punctured × ℝ,
      (y.1 : S.carrier) ∈ innerCircle π →
        (y ∈ γ.image ↔ y ∈ (H.tangle hr.isVertical).image)) →
      γ.toTangle.surfaceShadow ∩ innerCircle π = α.toTangle.surfaceShadow ∩ innerCircle π := by
    intro γ hγ
    rw [← surfaceShadow_heights hr.isVertical H]
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨⟨y, hy, rfl⟩, hy1⟩ <;> refine ⟨⟨y, ?_, rfl⟩, hy1⟩
    exacts [(hγ y hy1).1 hy, (hγ y hy1).2 hy]
  have kA := key αA fun y hy => (hsame y fun h => h hy).1
  have kB := key αB fun y hy => (hsame y fun h => h hy).2
  rw [MarkedSurface.MarkedSkeinAlgebra.mk_eq_of_isIsotopic hα h' (H.isIsotopic α hr.isVertical),
    MarkedSurface.MarkedSkeinAlgebra.mk_kauffman ht h' hA hB, map_add, map_smul, map_smul,
    ih _ hlt hrA hA (MarkedSurface.isPositivelyOrdered_of_statedEnds_eq hp hEA)
      (fun y hy => hoff y (hcA ▸ hy).1) (kA ▸ hfin) (kA ▸ hEA ▸ hcard) (by rw [hcA]),
    ih _ hlt hrB hB (MarkedSurface.isPositivelyOrdered_of_statedEnds_eq hp hEB)
      (fun y hy => hoff y (hcB ▸ hy).1) (kB ▸ hfin) (kB ▸ hEB ▸ hcard) (by rw [hcB]),
    smul_zero, smul_zero, add_zero]

end Skein.MarkedBridge
