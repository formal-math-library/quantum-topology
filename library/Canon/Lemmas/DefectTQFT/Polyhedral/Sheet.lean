/-
Sheets of a finite-to-one map over a convex set on whose inner part it is a covering.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocalAtTarget

/-!
# Sheets over a convex set

Let `p` be a map of a compact space into a normed space that is finite-to-one, and a local
homeomorphism over a convex set `S`.  The closure of `S` is covered by sheets: closed sets that `p`
maps bijectively onto it.  Each point over `S` lies on exactly one of them.

## Main definitions

* `Canon.IsSheet p C D`: the closed set `D` is mapped bijectively onto `C`.

## Main results

* `Canon.exists_isSheet`, `Canon.IsSheet.eq_of_mem`
-/

open Set Filter Topology

namespace Canon

variable {B E : Type*} [TopologicalSpace B]

/-- A closed set that `p` maps bijectively onto `C`. -/
structure IsSheet (p : B → E) (C : Set E) (D : Set B) : Prop where
  /-- The sheet is closed. -/
  isClosed : IsClosed D
  /-- It has one point over each point. -/
  bijOn : BijOn p D C

variable [CompactSpace B] [T2Space B] [NormedAddCommGroup E] [NormedSpace ℝ E] {p : B → E}
  {S : Set E}

omit [NormedSpace ℝ E] in
/-- A finite-to-one local homeomorphism of a compact space is a covering. -/
theorem isCoveringMap_restrictPreimage (hp : Continuous p) (hfin : ∀ x ∈ S, (p ⁻¹' {x}).Finite)
    (hloc : IsLocalHomeomorph (S.restrictPreimage p)) : IsCoveringMap (S.restrictPreimage p) := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine (IsClosedMap.restrictPreimage hp.isClosedMap S).isCoveringMapOn_of_isLocalHomeomorphOn
    (fun x _ => ?_) fun x _ => hloc x
  refine Finite.of_finite_image ((hfin x x.2).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨y, hy, rfl⟩
  exact congrArg Subtype.val hy

/-- Each point over `S` lies on a sheet over its closure. -/
theorem exists_isSheet (hp : Continuous p) (hS : Convex ℝ S)
    (hfin : ∀ x ∈ closure S, (p ⁻¹' {x}).Finite)
    (hloc : IsLocalHomeomorph (S.restrictPreimage p)) {b : B} (hb : p b ∈ S) :
    ∃ D, IsSheet p (closure S) D ∧ b ∈ D := by
  have hcov := isCoveringMap_restrictPreimage hp (fun x hx => hfin x (subset_closure hx)) hloc
  have : ContractibleSpace S := hS.contractibleSpace ⟨_, hb⟩
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  obtain ⟨f, hfb, hf⟩ := (hcov.existsUnique_continuousMap_lifts (.id S) ⟨p b, hb⟩ ⟨b, hb⟩
    rfl).exists
  have hpf (x : S) : p (f x) = x := congrArg Subtype.val (congrFun hf x)
  set R : Set B := range fun x => (f x : B)
  have hcont : Continuous fun x => (f x : B) := continuous_subtype_val.comp f.continuous
  have hpR : p '' R = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact (hpf y).symm ▸ y.2
    · exact fun hx => ⟨_, ⟨⟨x, hx⟩, rfl⟩, hpf _⟩
  have himage : p '' closure R = closure S := by
    rw [← hpR]
    exact image_closure_of_isCompact isClosed_closure.isCompact hp.continuousOn
  refine ⟨closure R, ⟨isClosed_closure, ?_⟩, subset_closure ⟨_, congrArg Subtype.val hfb⟩⟩
  refine ⟨fun x hx => himage ▸ mem_image_of_mem p hx, fun d hd d' hd' hdd => ?_, himage.ge⟩
  by_contra hne
  -- neighbourhoods of one point and of the other points of its fibre
  have hF := (hfin (p d) (himage ▸ mem_image_of_mem p hd)).subset (sdiff_subset (t := {d}))
  obtain ⟨U, V, hU, hV, hdU, hFV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := d)) hF.isCompact disjoint_sdiff_right
  have hW : ∀ᶠ x in 𝓝 (p d), p ⁻¹' {x} ⊆ U ∪ V := by
    have h := hp.isClosedMap _ (hU.union hV).isClosed_compl
    refine mem_of_superset (h.isOpen_compl.mem_nhds ?_) fun x hx y hy =>
      not_not.1 fun hyn => hx ⟨y, hyn, hy⟩
    rintro ⟨y, hyn, hy⟩
    by_cases hyd : y = d
    · exact hyn (Or.inl (hyd ▸ hdU rfl))
    · exact hyn (Or.inr (hFV ⟨hy, hyd⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hW
  have hconn : IsPreconnected ((fun x => (f x : B)) '' (Subtype.val ⁻¹' Metric.ball (p d) ε)) := by
    refine IsPreconnected.image ?_ _ hcont.continuousOn
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
    exact (hS.inter (convex_ball _ _)).isPreconnected
  have hmeet {y : B} (hy : y ∈ closure R) (hyd : p y = p d) {N : Set B} (hN : N ∈ 𝓝 y) :
      ((fun x => (f x : B)) '' (Subtype.val ⁻¹' Metric.ball (p d) ε) ∩ N).Nonempty := by
    have h : p ⁻¹' Metric.ball (p d) ε ∈ 𝓝 y := hp.continuousAt.preimage_mem_nhds
      (hyd.symm ▸ Metric.ball_mem_nhds (p d) hε)
    obtain ⟨_, ⟨hz, hzN⟩, x, rfl⟩ := mem_closure_iff_nhds.1 hy _ (inter_mem h hN)
    exact ⟨_, ⟨x, mem_preimage.2 (mem_of_eq_of_mem (hpf x).symm hz), rfl⟩, hzN⟩
  obtain ⟨x, -, hx⟩ := hconn U V hU hV (by
    rintro _ ⟨x, hx, rfl⟩
    exact hball _ hx (hpf x)) (hmeet hd rfl (hU.mem_nhds (hdU rfl)))
    (hmeet hd' hdd.symm (hV.mem_nhds (hFV ⟨hdd.symm, fun h => hne h.symm⟩)))
  exact disjoint_left.1 hUV hx.1 hx.2

omit [T2Space B] [NormedSpace ℝ E] in
/-- The part of a sheet over `S` is dense in it. -/
theorem IsSheet.closure_inter_preimage {D : Set B} (hD : IsSheet p (closure S) D)
    (hp : Continuous p) : closure (D ∩ p ⁻¹' S) = D := by
  refine Subset.antisymm (closure_minimal inter_subset_left hD.isClosed) fun d hd => ?_
  have himage : p '' closure (D ∩ p ⁻¹' S) = closure S := by
    rw [image_closure_of_isCompact isClosed_closure.isCompact hp.continuousOn,
      image_inter_preimage, hD.bijOn.image_eq, inter_eq_right.2 subset_closure]
  obtain ⟨d', hd', h⟩ := himage.ge (hD.bijOn.mapsTo hd)
  exact hD.bijOn.injOn (closure_minimal inter_subset_left hD.isClosed hd') hd h ▸ hd'

/-- There is only one sheet through each point over `S`. -/
theorem IsSheet.eq_of_mem {D D' : Set B} (hD : IsSheet p (closure S) D)
    (hD' : IsSheet p (closure S) D') (hp : Continuous p) (hS : Convex ℝ S)
    (hfin : ∀ x ∈ S, (p ⁻¹' {x}).Finite) (hloc : IsLocalHomeomorph (S.restrictPreimage p)) {b : B}
    (hb : p b ∈ S) (hbD : b ∈ D) (hbD' : b ∈ D') : D = D' := by
  have hcov := isCoveringMap_restrictPreimage hp hfin hloc
  have hsec {D : Set B} (hD : IsSheet p (closure S) D) (hbD : b ∈ D) :
      ∃ f : S → p ⁻¹' S, Continuous f ∧ S.restrictPreimage p ∘ f = id ∧ f ⟨p b, hb⟩ = ⟨b, hb⟩ ∧
        D ∩ p ⁻¹' S = range fun x => (f x : B) := by
    have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isClosed.isCompact
    let e : D ≃ₜ closure S := Continuous.homeoOfEquivCompactToT2 (f := hD.bijOn.equiv)
      ((hp.comp continuous_subtype_val).subtype_mk _)
    have he (x : closure S) : p (e.symm x) = x := congrArg Subtype.val (e.apply_symm_apply x)
    have hes {d : B} (hd : d ∈ D) (hdS : p d ∈ S) :
        (e.symm ⟨p d, subset_closure hdS⟩ : B) = d :=
      congrArg Subtype.val (e.symm_apply_apply ⟨d, hd⟩)
    refine ⟨fun x => ⟨e.symm ⟨x, subset_closure x.2⟩, mem_preimage.2 (mem_of_eq_of_mem (he _) x.2)⟩,
      (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)))
        |>.subtype_mk _, funext fun x => Subtype.ext (he _), Subtype.ext (hes hbD hb), ?_⟩
    refine Subset.antisymm (fun d hd => ⟨⟨p d, hd.2⟩, hes hd.1 hd.2⟩) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(e.symm _).2, mem_preimage.2 (mem_of_eq_of_mem (he _) x.2)⟩
  obtain ⟨f, hf, hpf, hfb, hDf⟩ := hsec hD hbD
  obtain ⟨g, hg, hpg, hgb, hDg⟩ := hsec hD' hbD'
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS.isPreconnected
  rw [← hD.closure_inter_preimage hp, ← hD'.closure_inter_preimage hp, hDf, hDg,
    hcov.eq_of_comp_eq hf hg (hpf.trans hpg.symm) ⟨p b, hb⟩ (hfb.trans hgb.symm)]

end Canon
