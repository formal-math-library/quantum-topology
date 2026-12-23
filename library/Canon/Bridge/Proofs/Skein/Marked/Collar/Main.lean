/-
The collar lemma.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.EndPlacement
import Canon.Bridge.Proofs.Skein.Marked.Collar.Kinks
import Canon.Bridge.Proofs.Skein.Marked.Collar.Regular
import Canon.Bridge.Proofs.Skein.Marked.Collar.Zone
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper

/-!
# A link with an arc in a collar vanishes in the reduced algebra

A link with fewer points over the circle at depth one of a collar than ends on its boundary circle
is moved, keeping those points, to a positively ordered link with regular shadow, whose states all
have an arc parallel to the boundary.

## Main results

* `Skein.MarkedBridge.toReduced_mk_eq_zero_of_collar`
* `Skein.MarkedBridge.toReduced_mk_eq_zero_of_arc_in_collar`
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

/-- The set of end points on the boundary circle has as many elements as there are such ends. -/
lemma ncard_endPoints_outer (α : StatedTangle S.punctured) :
    ((fun y : (S.punctured × ℝ) × ℤˣ => y.1) '' α.statedEnds ∩
        {y | (y.1 : S.carrier) ∈ outerCircle π}).ncard =
      {p : α.End | ((α.endPoint p).proj.1 : S.carrier) ∈ outerCircle π}.ncard := by
  rw [← ncard_image_of_injective _
    (fun p q h => α.toTangle.endPoint_injective h : Injective fun p : α.End => (α.endPoint p).proj)]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨_, ⟨p, rfl⟩, rfl⟩, hy⟩
    exact ⟨p, hy, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨_, ⟨p, rfl⟩, rfl⟩, hp⟩

/-- A positively ordered link that passes the circle at depth one clearly, with ends at distinct
points, is isotopic to one with regular shadow with the same ends and the same points over the
circle. -/
theorem exists_isRegular_of_isClear (hπ : IsBoundaryStrip S π) (hmark : S.BoundaryMarked) {α :
    StatedTangle S.punctured}
    (hc : IsClear π α.toTangle) (hinj : Injective fun p : α.End => (α.endPoint p).proj.1) :
    ∃ β : StatedTangle S.punctured, α.IsIsotopic β ∧ β.toTangle.IsRegular ∧
      β.statedEnds = α.statedEnds ∧ overInner π β.toTangle = overInner π α.toTangle := by
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  set V : Set S.punctured := Subtype.val ⁻¹' innerCircle π
  have hVc : IsCompact V := by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset]
    · exact hπ.isCompact_image_prod isCompact_singleton
        (singleton_subset_iff.2 ⟨zero_le_one, one_lt_two⟩)
    · exact fun x hx => ⟨⟨x, fun hm => hπ.notMem_innerCircle (hmark hm) hx⟩, rfl⟩
  obtain ⟨W, hWo, hWends, hWloop, hWimm, hWinj⟩ := α.toTangle.exists_endZone hinj
  obtain ⟨N, hNo, hVN, hNloop, hNimm, hNinj⟩ := exists_shadowZone α.toTangle hVc hc.loop_notMem
    hc.immersed fun i j s hs t ht hs' e => by
      have h1 : (α.arc i s).proj ∈ overInner π α.toTangle :=
        ⟨⟨_, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hs⟩), rfl⟩, hs'⟩
      have h2 : (α.arc j t).proj ∈ overInner π α.toTangle :=
        ⟨⟨_, .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩), rfl⟩, show ((α.arc j t).proj.1 : _) ∈ V
          from e ▸ hs'⟩
      exact α.isTangleBand.injective i j s hs t ht (hc.injOn h1 h2 e)
  obtain ⟨b, hb, hbE, himm, hfin, htr, hbW⟩ := α.exists_isIsotopic_general_position_of_zone
    (W := W ∪ N) (hWo.union hNo) (fun p => .inl (hWends p))
    (fun l t h => by rw [closure_union] at h; exact h.elim (hWloop l t) (hNloop l t))
    (fun l t ht h => by rw [closure_union] at h; exact h.elim (hWimm l t ht) (hNimm l t ht))
    fun l m s hs t ht h e => by
      rw [closure_union] at h
      exact h.elim (fun h => hWinj l m s hs t ht h e) fun h => hNinj l m s hs t ht h e
  have hbV : overInner π b.toTangle = overInner π α.toTangle := by
    ext y
    constructor <;> rintro ⟨⟨z, hz, rfl⟩, hy⟩
    exacts [⟨⟨z, (hbW z (.inr (hVN hy))).1 hz, rfl⟩, hy⟩,
      ⟨⟨z, (hbW z (.inr (hVN hy))).2 hz, rfl⟩, hy⟩]
  have hbfin : (overInner π b.toTangle).Finite := hbV ▸ hc.finite
  obtain ⟨β, hβ, hreg, hβE, hβV⟩ := exists_isRegular_isIsotopic_avoiding himm
    S.puncturedOrientation hfin htr b.state (hπ.isClosed_innerCircle.preimage
        continuous_subtype_val)
    hbfin
  refine ⟨β, hb.trans _ _ _ hβ, hreg, hβE.trans hbE, ?_⟩
  rw [← hbV]
  ext y
  exact ⟨fun h => ⟨(hβV y h.2).1 h.1, h.2⟩, fun h => ⟨(hβV y h.2).2 h.1, h.2⟩⟩

/-- **The collar lemma.** When all marked points are on the boundary, a link with fewer points
over the circle at depth one of a collar than ends on the boundary circle of the collar, met only
by arcs with immersed shadow there, vanishes in the reduced skein algebra. -/
theorem toReduced_mk_eq_zero_of_collar (hπ : IsBoundaryStrip S π) (hb : S.BoundaryMarked)
    (R : Type*) [CommRing R] (A : Rˣ) {α : StatedTangle S.punctured} (hα : S.IsLink α)
    (hfin : {y ∈ α.image | (y.1 : S.carrier) ∈ innerCircle π}.Finite)
    (hcard : {y ∈ α.image | (y.1 : S.carrier) ∈ innerCircle π}.ncard <
      {p : α.End | ((α.endPoint p).proj.1 : S.carrier) ∈ outerCircle π}.ncard)
    (hloop : ∀ i t, ((α.loop i t).proj.1 : S.carrier) ∉ innerCircle π)
    (himm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((α.arc i t).proj.1 : S.carrier) ∈ innerCircle π →
      shadowVelocity (fun u => (α.arc i u).proj.1) t ≠ 0) :
    S.toReducedSkeinAlgebra R A (MarkedSurface.MarkedSkeinAlgebra.mk R A α hα) = 0 := by
  obtain ⟨β, hαβ, hβE, hβinj, hβfin, hβcard, hβloop, hβimm⟩ :=
    exists_isIsotopic_injective_innerCircle hπ hb α hfin hloop himm
  have hβ : S.IsLink β := hα.of_statedEnds_eq hβE
  have hc : IsClear π β.toTangle := ⟨hβfin, hβinj, hβloop, hβimm⟩
  obtain ⟨γ, hβγ, hγc, hγV, hγp, hγinj, hγn⟩ := exists_isIsotopic_positivelyOrdered hπ hβ hc
  obtain ⟨δ, hγδ, hreg, hδE, hδV⟩ := exists_isRegular_of_isClear hπ hb hγc hγinj
  have hγ : S.IsLink γ := hβ.of_isIsotopic hβγ
  have hδ : S.IsLink δ := hγ.of_statedEnds_eq hδE
  rw [MarkedSurface.MarkedSkeinAlgebra.mk_eq_of_isIsotopic hα hδ
    ((hαβ.trans _ _ _ hβγ).trans _ _ _ hγδ)]
  have hδfin : (overInner π δ.toTangle).Finite := hδV ▸ hγc.finite
  have hshadow : δ.toTangle.surfaceShadow ∩ innerCircle π ⊆
      (fun y : S.punctured × ℝ => (y.1 : S.carrier)) '' overInner π δ.toTangle := by
    rintro _ ⟨⟨y, hy, rfl⟩, hy'⟩
    exact ⟨y, ⟨hy, hy'⟩, rfl⟩
  refine toReduced_mk_eq_zero_of_isRegular hπ hb R A hreg hδ
    (MarkedSurface.isPositivelyOrdered_of_statedEnds_eq hγp hδE) ?_
    ((hδfin.image _).subset hshadow) ?_
  · rintro x ⟨y, hy, z, hz, hne, rfl, hzx⟩ hx
    have h1 : y ∈ overInner π γ.toTangle := hδV ▸ ⟨hy, hx⟩
    have h2 : z ∈ overInner π γ.toTangle := hδV ▸ ⟨hz, show (z.1 : S.carrier) ∈ _ by
      rw [hzx]; exact hx⟩
    exact hne (hγc.injOn h1 h2 hzx.symm)
  · calc _ ≤ (overInner π δ.toTangle).ncard :=
          (ncard_le_ncard hshadow (hδfin.image _)).trans (ncard_image_le hδfin)
      _ = {y ∈ β.image | (y.1 : S.carrier) ∈ innerCircle π}.ncard := by
          rw [hδV, hγV]; rfl
      _ < {p : α.End | ((α.endPoint p).proj.1 : S.carrier) ∈ outerCircle π}.ncard :=
          hβcard ▸ hcard
      _ = _ := by
          rw [hδE, ncard_endPoints_outer, hγn, ← ncard_endPoints_outer, ← ncard_endPoints_outer,
            hβE]

/-- **An arc in a collar.** If an arc of a link lies over a collar below depth one and the link has
over the circle at depth one at most one point for each other end on the boundary circle, on arcs
with immersed shadow, then it vanishes in the reduced skein algebra. -/
theorem toReduced_mk_eq_zero_of_arc_in_collar (hπ : IsBoundaryStrip S π) (hb : S.BoundaryMarked)
    (R : Type*) [CommRing R] (A : Rˣ) {α : StatedTangle S.punctured} (hα : S.IsLink α)
    {i : Fin α.numArcs}
    (hi : ∀ t ∈ Icc (0 : ℝ) 1,
      ((α.arc i t).proj.1 : S.carrier) ∈ π '' (univ ×ˢ Ico (0 : ℝ) 1))
    {w : α.End → S.punctured × ℝ}
    (hcover : ∀ y ∈ α.image, (y.1 : S.carrier) ∈ innerCircle π →
      ∃ p : α.End, p.1 ≠ i ∧ ((α.endPoint p).proj.1 : S.carrier) ∈ outerCircle π ∧ y = w p)
    (hloop : ∀ j t, ((α.loop j t).proj.1 : S.carrier) ∉ innerCircle π)
    (himm : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ((α.arc j t).proj.1 : S.carrier) ∈ innerCircle π →
      shadowVelocity (fun u => (α.arc j u).proj.1) t ≠ 0) :
    S.toReducedSkeinAlgebra R A (MarkedSurface.MarkedSkeinAlgebra.mk R A α hα) = 0 := by
  set E := {p : α.End | ((α.endPoint p).proj.1 : S.carrier) ∈ outerCircle π}
  have hsub : {y ∈ α.image | (y.1 : S.carrier) ∈ innerCircle π} ⊆ w '' {p ∈ E | p.1 ≠ i} :=
    fun y hy => let ⟨p, hp, hpE, e⟩ := hcover y hy.1 hy.2; ⟨p, ⟨hpE, hp⟩, e.symm⟩
  refine toReduced_mk_eq_zero_of_collar hπ hb R A hα ((toFinite _).subset hsub) ?_ hloop himm
  refine (ncard_le_ncard hsub (toFinite _)).trans_lt
    ((ncard_image_le (toFinite _)).trans_lt (ncard_lt_ncard
      ((ssubset_iff_of_subset fun p hp => hp.1).2 ⟨(i, false), ?_, fun h => h.2 rfl⟩) (toFinite _)))
  exact hπ.mem_outerCircle_iff.2 ⟨image_mono (prod_mono_right Ico_subset_Icc_self)
      (hi _ (endTime_mem false)), isBoundaryPoint_iff_mem_boundary.1 (α.isTangleBand.end_boundary i
          false)⟩

end Skein.MarkedBridge
