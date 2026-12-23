/-
Lemmas only: isotopic marked diagrams are partners of each other.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.PartnerMoves
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SmallFinger
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SmallTranslates
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.TranslateMaps
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.SmallMoves
import Canon.Lemmas.FloerAnalysis.ISO.FourMoves

/-!
# Isotopies and partners

A short step of the upper circles, in bands off the basepoints, the marks and a witness, is a chain
of small translates and small fingers, so it gives partners.  An isotopy between admissible diagrams
is a chain of short steps of one family each.  Hence isotopic admissible marked diagrams are
partners of each other.

## Main definition

* `ComparisonTheorems.HatHomology.ArePairPartners`: partners on one surface with given basepoints.

## Main results

* `ComparisonTheorems.HatHomology.isStepInvariant_areAdmissiblePartners`: short steps give partners.
* `ComparisonTheorems.HatHomology.areAdmissiblePartners_of_isIsotopic`: isotopic admissible diagrams.
* `ComparisonTheorems.HatHomology.arePartners_of_isIsotopic`: isotopic filtered diagrams.

This file contains lemmas and one auxiliary predicate.
-/

open Set Filter HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.Based FarFloer.Based.Isotopy FarFloer.Sutured.Nodes
open FarFloer.Signs (toBasedDiagram)
open FloerAnalysis.Isotopy (IsCircleWitness bandCurve disjoint_of_isotopy)
open scoped Topology ENNReal

noncomputable section

namespace ComparisonTheorems.HatHomology

section Pairs

variable {D : BasedDiagram} {z : Finset D.Surface}

/-- Two pairs of families of circles on the surface of `D`, off the basepoints and the marks `z`,
are admissible diagrams that have partners for each other. -/
def ArePairPartners (z : Finset D.Surface) (p q : CirclePair D) : Prop :=
  ∃ (hp : IsInnerPair D (range D.w ∪ z) p) (hq : IsInnerPair D (range D.w ∪ z) q),
    HasPartners ⟨withCircles hp.lower hp.upper hp.crosses, z⟩
        ⟨withCircles hq.lower hq.upper hq.crosses, z⟩ ∧
      HasPartners ⟨withCircles hq.lower hq.upper hq.crosses, z⟩
        ⟨withCircles hp.lower hp.upper hp.crosses, z⟩

/-- Partnership of pairs can be traced through moves of one family. -/
theorem isInnerMoveRelation_arePairPartners :
    IsInnerMoveRelation (range D.w ∪ (z : Set D.Surface)) (ArePairPartners z) where
  symm := fun ⟨hp, hq, h⟩ => ⟨hq, hp, h.symm⟩
  trans := fun ⟨hp, _, h⟩ ⟨_, hs, h'⟩ => ⟨hp, hs, h.1.trans h'.1, h'.2.trans h.2⟩
  range_eq := fun hp hq h₁ h₂ => ⟨hp, hq, hasPartners_of_range_eq h₁.symm h₂.symm hp.admissible
    hq.admissible fun _ hz hm => disjoint_left.1 hp.disjoint (Or.inr hz) hm⟩

/-- Small translates keep partnership of pairs. -/
theorem isInnerTranslateInvariant_arePairPartners :
    IsInnerTranslateInvariant (range D.w ∪ (z : Set D.Surface)) (ArePairPartners z) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro a Q G hp hQ hwit hG hoff
  have hmaps : HasHatTranslateMaps (withCircles hp.lower hp.upper hp.crosses) :=
    hasHatTranslateMaps_of_signedEnds hasHatSignedEnds fun _ Δ _ =>
      hasTamedTriangleBase_of_tamed FarFloer.Signs.hasTamedTriangleSystems Δ (by decide) (by decide)
        (by decide)
  filter_upwards [eventually_hasPartners_translate (z := z)
    (D := withCircles hp.lower hp.upper hp.crosses) hmaps
    (fun p hz hm => disjoint_left.1 hp.disjoint (Or.inr hz) (Or.inl hm))
    ⟨hp.upper.isSmoothEmbedding, hp.upper.disjoint, hp.upper.w_notMem, hp.upper.component⟩
    hp.crosses hQ hwit hG hoff] with c hc hq
  exact ⟨hp, hq, hc ⟨hq.upper.isSmoothEmbedding, hq.upper.disjoint, hq.upper.w_notMem,
    hq.upper.component⟩ hq.crosses⟩

/-- Small fingers keep partnership of pairs. -/
theorem isInnerFingerInvariant_arePairPartners :
    IsInnerFingerInvariant (range D.w ∪ (z : Set D.Surface)) (ArePairPartners z) := by
  intro a Q G s i₀ u₀ q ρ _ hc₀ hX hQ hwit hG W
  by_cases hex : ∃ c₁ : ℝ, IsInnerPair D (range D.w ∪ (z : Set D.Surface))
      (a, bandCurve G (-(c₁ * s), 0))
  · obtain ⟨c₁, h₁⟩ := hex
    filter_upwards [eventually_hasPartners_finger (z := z)
      (D := withCircles h₁.lower h₁.upper h₁.crosses)
      (fun p hz hm => disjoint_left.1 hX (Or.inr hz) (Or.inl hm))
      ⟨hc₀.isSmoothEmbedding, hc₀.disjoint, hc₀.w_notMem, hc₀.component⟩ hQ hwit hG W]
      with c hc hp hq
    exact ⟨hp, hq, hc ⟨hp.upper.isSmoothEmbedding, hp.upper.disjoint, hp.upper.w_notMem,
      hp.upper.component⟩ hp.crosses ⟨hq.upper.isSmoothEmbedding, hq.upper.disjoint,
      hq.upper.w_notMem, hq.upper.component⟩ hq.crosses⟩
  · exact Eventually.of_forall fun c h => absurd ⟨c, h⟩ hex

end Pairs

/-- **A short step gives partners**: it is a chain of small translates and small fingers. -/
theorem isStepInvariant_areAdmissiblePartners :
    FloerAnalysis.Isotopy.IsStepInvariant AreAdmissiblePartners := by
  intro D z Q c c' hc hc' hx hx' G hQ hwit hG h0 h1 _ hz
  have hv : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| < 1 := by norm_num
  have hiso : IsSmoothCircleIsotopy (range D.w ∪ ↑z ∪ Q) c c' := by
    obtain ⟨F, hF, e0, e1, ht⟩ := hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) hv
    refine ⟨F, hF, e0.trans (congrArg range (funext fun i => ?_)),
      e1.trans (congrArg range (funext fun i => ?_)), ht⟩
    · exact (hG.range_bandCurve_zero i).trans (h0 i).symm
    · refine (hG.range_bandCurve _ i).trans (Eq.trans ?_ (h1 i).symm)
      exact congrArg range (funext fun t => by simp [FloerAnalysis.Isotopy.wave])
  have hwz : Disjoint (range D.w ∪ (z : Set D.Surface)) (circleSet D.lower) :=
    disjoint_union_left.2 ⟨disjoint_left.2 fun _ ⟨k, hk⟩ h => D.w_notMem k (Or.inl (hk ▸ h)),
      disjoint_left.2 hz⟩
  have hp : IsInnerPair (toBasedDiagram D) (range D.w ∪ (z : Set D.Surface)) (D.lower, c) :=
    .of_witness (isDiagramFamily_lower (toBasedDiagram D))
      ⟨hc.isSmoothEmbedding, hc.disjoint, hc.w_notMem, hc.component⟩ hx hwz
      ((disjoint_of_isotopy (MOV.isSmoothCircleIsotopy_symm hiso)).mono_left subset_union_left) hwit
  have hp' : IsInnerPair (toBasedDiagram D) (range D.w ∪ (z : Set D.Surface)) (D.lower, c') :=
    .of_witness (isDiagramFamily_lower (toBasedDiagram D))
      ⟨hc'.isSmoothEmbedding, hc'.disjoint, hc'.w_notMem, hc'.component⟩ hx' hwz
      ((disjoint_of_isotopy hiso).mono_left subset_union_left)
      (hwit.move ((((finite_range D.w).union z.finite_toSet).union hQ).isClosed)
        (union_subset_union_left Q subset_union_left) hiso)
  obtain ⟨_, _, h⟩ := isInnerMoveRelation_arePairPartners.of_innerMove
    (isInnerTranslateInvariant_arePairPartners (D := toBasedDiagram D) (z := z))
    isInnerFingerInvariant_arePairPartners ((finite_range D.w).union z.finite_toSet).isClosed
    subset_union_left hp hp' ⟨Q, hQ, hwit, hiso⟩
  exact ⟨hp.admissible, hp'.admissible, fun p hp₀ hm => disjoint_left.1 hp.disjoint (Or.inr hp₀) hm,
    fun p hp₀ hm => disjoint_left.1 hp'.disjoint (Or.inr hp₀) hm, h⟩

/-- **Isotopic admissible diagrams with marks off their circles are partners of each other.** -/
theorem areAdmissiblePartners_of_isIsotopic {D D' : PointedDiagram} {z : Finset D.Surface}
    {z' : Finset D'.Surface} (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    AreAdmissiblePartners ⟨D, z⟩ ⟨D', z'⟩ :=
  isMoveRelation_areAdmissiblePartners.of_isIsotopic isStepInvariant_areAdmissiblePartners hz hD hD'
    h

/-- Isotopic filtered marked diagrams are partners of each other. -/
theorem arePartners_of_isIsotopic {P Q : BP.MarkedDiagram} (hP : BP.IsFiltered P)
    (hQ : BP.IsFiltered Q)
    (h : PointedDiagram.IsIsotopic P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    ArePartners P Q :=
  (areAdmissiblePartners_of_isIsotopic (fun _ hp i hm =>
    BP.notMem_circleSet_of_vanishesOnPeriodic hP.2 hp
      (hm.imp (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨i, h⟩)) hP.1 hQ.1 h).arePartners

end ComparisonTheorems.HatHomology

end
