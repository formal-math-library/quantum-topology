/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.OrientationDichotomy
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# The orientation that the cyclic order of the cusps determines

The cyclic order of the cusps of an ideal triangulation is counterclockwise for exactly one of two
opposite orientations of the surface.

## Main results

* `FareySet.InducesOrientation.neg`: the reverse order is counterclockwise for the opposite
  orientation.
* `FareySet.IdealTriangulation.inducesOrientation_neg_iff`
-/

open scoped Manifold Topology ComplexConjugate
open Filter Set

namespace FareySet

variable {S E C : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  [TopologicalSpace E] [CircularOrder C] {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {p : E → S}
  {cusp : C → Filter E}

/-- The reverse of a counterclockwise order of the cusps is counterclockwise for the opposite
orientation. -/
theorem InducesOrientation.neg (ho : InducesOrientation o p cusp) :
    InducesOrientation (-o) p fun c : Cᵒᵈ => cusp (OrderDual.ofDual c) := by
  obtain ⟨h, θ, hc, hi, hlt, hlim, hθ, hloc⟩ := ho
  refine ⟨fun e => conj (h e), fun c => -θ (OrderDual.ofDual c), Complex.continuous_conj.comp hc,
    fun a b hab => hi ((starRingEnd ℂ).injective hab),
    fun e => (RCLike.norm_conj _).trans_lt (hlt e), fun c => ?_, fun a b c => ?_, fun e => ?_⟩
  · rw [Real.Angle.toCircle_neg, Circle.coe_inv_eq_conj]
    exact (Complex.continuous_conj.tendsto _).comp (hlim _)
  · rw [sbtw_neg_angle]
    exact hθ _ _ _
  · obtain ⟨σ, a, hσa, hσ, hσo, hop⟩ := hloc e
    have ha : conj (conj a) = a := Complex.conj_conj a
    refine ⟨fun z => σ (conj z), conj a, (congrArg σ ha).trans hσa, ?_, ?_,
      hop.conj Complex.conjCLE⟩
    · refine ((Complex.continuous_conj.tendsto' (conj a) a ha).eventually hσ).mono fun z hz => ?_
      exact hz.comp Complex.continuous_conj.continuousAt
    · refine Manifold.Orientation.PreservesAt.comp (f := fun z : ℂ => conj z) (g := p ∘ σ) ?_
        (preservesAt_conj_neg_plane _) ?_
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.mdifferentiableAt
      · rw [ha]
        exact Manifold.Orientation.PreservesAt.neg_neg hσo
      · rw [ha]
        exact mdifferentiableAt_of_preservesAt_complex hσo

namespace IdealTriangulation

variable {G ι : Type*} [Group G] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]

/-- For one orientation the two cyclic orders of the cusps are not both counterclockwise. -/
theorem not_inducesOrientation_dual (T : IdealTriangulation G p cusp ι)
    (ho : InducesOrientation o p cusp) :
    ¬ InducesOrientation o p fun c : Cᵒᵈ => cusp (OrderDual.ofDual c) := by
  rintro ⟨h', θ', hc', hi', hlt', hlim', hθ', hloc'⟩
  obtain ⟨h, θ, hc, hi, hlt, hlim, hθ, hloc⟩ := ho
  have hp : IsLocalHomeomorph p := T.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph
  obtain ⟨a, b, c, hab, hbc, hac⟩ := T.exists_three
  have key := sbtw_angle_iff_of_localSign T hc hi hlt hlim hθ hc' hi' hlt' hlim'
    (angle_injective_of_sbtw_iff (C := Cᵒᵈ) hθ' ⟨a, b, c, hab, hbc, hac⟩)
    fun g D hD hg hgi w hw => ?_
  · have h2 (x y z : C) (hx : sbtw x y z) : False :=
      hx.not_sbtw ((hθ' (OrderDual.toDual x) (OrderDual.toDual y) (OrderDual.toDual z)).2
        ((key x y z).2 hx))
    exact (sbtw_or_sbtw hab hac hbc).elim (h2 _ _ _) (h2 _ _ _)
  -- both drawings read a positive parametrisation with local degree one
  obtain ⟨Q, z, hz, hQz, hpos⟩ := exists_positive_parametrisation o hp (g w)
  have hQc : ∀ᶠ u in 𝓝 z, ContinuousAt Q u :=
    (Q.open_source.eventually_mem hz).mono fun u hu => Q.continuousAt hu
  have hwQ : g w ∈ Q.target := hQz ▸ Q.map_source hz
  have hzw : Q.symm (g w) = z := by rw [← hQz, Q.left_inv hz]
  set U := D ∩ g ⁻¹' Q.target with hU
  have hUo : IsOpen U := hg.isOpen_inter_preimage hD Q.open_target
  have hsc : ContinuousOn (fun u => Q.symm (g u)) U :=
    Q.continuousOn_symm.comp (hg.mono inter_subset_left) fun u hu => hu.2
  have hsi : InjOn (fun u => Q.symm (g u)) U := fun u hu v hv e =>
    hgi hu.1 hv.1 (Q.symm.injOn hu.2 hv.2 e)
  have hread (k : E → ℂ) (hk : Continuous k) (hki : Function.Injective k)
      (hkl : IsOrientationPreservingAt (k ∘ Q) z) : Complex.localSign (fun u => k (g u)) w =
        Complex.localSign (fun u => Q.symm (g u)) w := by
    have e : (fun u => k (g u)) =ᶠ[𝓝 w] (k ∘ Q) ∘ fun u => Q.symm (g u) :=
      (hUo.eventually_mem ⟨hw, hwQ⟩).mono fun u hu => congrArg k (Q.right_inv hu.2).symm
    rw [Complex.localSign_congr e, Complex.localSign_comp hUo hsc hsi Q.open_source
      (hk.comp_continuousOn Q.continuousOn) (fun u hu v hv huv => Q.injOn hu hv (hki huv))
      ⟨hw, hwQ⟩ (hzw ▸ hz), hzw, Complex.localSign, if_pos hkl, one_mul]
  have ho := hpos.self_of_nhds
  exact (hread h' hc' hi' (isOrientationPreservingAt_drawing hp hc' hi' (hloc' _) hQc ho)).trans
    (hread h hc hi (isOrientationPreservingAt_drawing hp hc hi (hloc _) hQc ho)).symm

/-- **The cyclic order of the cusps determines the orientation of the surface**: for an ideal
triangulation it is counterclockwise for exactly one of two opposite orientations. -/
theorem inducesOrientation_neg_iff (T : IdealTriangulation G p cusp ι) :
    InducesOrientation (-o) p cusp ↔ ¬ InducesOrientation o p cusp := by
  refine ⟨fun h h' => T.not_inducesOrientation_dual h' (o.neg_neg ▸ h.neg), fun h => ?_⟩
  exact ((inducesOrientation_or_dual o T).resolve_left h).neg

end IdealTriangulation

end FareySet
