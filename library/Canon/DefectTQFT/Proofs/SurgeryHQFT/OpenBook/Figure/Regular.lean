/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementColumn
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Drawn
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Regularity of a drawn system

A system drawn by a map of space is regular when the map is a local diffeomorphism along the
spiders and the strands and has the signs of the tetrahedra at their centres.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsDrawn.isRegular`: regularity.
-/

open Set Filter Function RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

/-- The points of the piece of the model are preconnected. -/
theorem isPreconnected_piece :
    IsPreconnected (DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) := by
  have hsq : IsPreconnected (DualModel.square '' unitSquare) :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected.image _
      DualModel.contDiff_square.continuous.continuousOn
  refine IsPreconnected.subset_closure (isPreconnected_sUnion (DualModel.square (1/2, 1/2))
    (range fun j => DualModel.square '' unitSquare ∪ DualModel.leg j '' Ico (0 : ℝ) 1) ?_ ?_) ?_ ?_
  · rintro _ ⟨j, rfl⟩
    exact Or.inl ⟨_, ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, rfl⟩
  · rintro _ ⟨j, rfl⟩
    refine hsq.union (DualModel.leg j 0) ⟨_, ?_, (DualModel.leg_zero j).symm⟩
      ⟨0, ⟨le_rfl, one_pos⟩, rfl⟩
      ((convex_Ico 0 1).isPreconnected.image _ (DualModel.contDiff_leg j).continuous.continuousOn)
    fin_cases j <;>
      norm_num [DualModel.port, DualModel.side, DualModel.isUpper, RibbonGraphB.level, unitSquare]
  · rw [sUnion_range, union_iUnion]
  · exact subset_closure.trans' (by rw [sUnion_range, union_iUnion])

variable {n N : ℕ} {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
  {𝒯 : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {Ψ : ℝ × ℝ × ℝ → V.carrier} {c : ℝ → Fin n → ℂ} {l : List (Flip (Vertex n) N)}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {idx : Fin 𝒯.card ≃ Fin l.length}
  {τ : Fin 𝒯.card × Fin 4 → ℝ × ℝ × ℝ → ℝ} {L d : Fin 𝒯.card × Fin 4 → ℝ}

theorem abs_sense (f : Flip (Vertex n) N) (j : Fin 4) : |sense f j| = 1 :=
  DualModel.abs_outward _

/-- The change of the third coordinate to a time is a local diffeomorphism where the time moves. -/
theorem isLocalDiffeomorphAt_retime {θ : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hθ : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ θ q) (h : fderiv ℝ θ p (0, 0, 1) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, θ z)) p := by
  refine isLocalDiffeomorphAt_of_det3_ne_zero (hθ.mono fun q hq =>
    contDiffAt_fst.prodMk ((contDiffAt_fst.comp q contDiffAt_snd).prodMk hq)) ?_
  have hd := (hθ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hG : HasFDerivAt (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, θ z))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (fderiv ℝ θ p))) p :=
    hasFDerivAt_fst.prodMk (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.prodMk hd)
  rw [hG.fderiv]
  simpa [det3] using h

namespace IsDrawn

variable (hD : IsDrawn 𝒯 Ψ c l S idx τ L d)

include hD

theorem deriv_time_ne (a : Fin 𝒯.card × Fin 4) {s : ℝ} (hs : s ∈ Icc 0 (d a)) :
    fderiv ℝ (τ a) ((0 : ℝ), (0 : ℝ), s) (0, 0, 1) ≠ 0 :=
  right_ne_zero_of_mul (hD.deriv_time a s hs).ne'

theorem time_zero (a : Fin 𝒯.card × Fin 4) : τ a 0 = L a := by
  simpa using (hD.time_near a).self_of_nhds

/-- The time along a ray runs strictly from that of the face. -/
theorem strictMonoOn_time (a : Fin 𝒯.card × Fin 4) :
    StrictMonoOn (fun s => sense l[(idx a.1).1] a.2 * τ a (0, 0, s)) (Icc 0 (d a)) := by
  have hd : ∀ s ∈ Icc 0 (d a), HasDerivAt (fun s => sense l[(idx a.1).1] a.2 * τ a (0, 0, s))
      (sense l[(idx a.1).1] a.2 * fderiv ℝ (τ a) ((0 : ℝ), (0 : ℝ), s) (0, 0, 1)) s := fun s hs =>
    (((hD.contDiffAt_time a s hs).self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq s
      ((hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)))
      rfl).const_mul _
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (d a))
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [(hd s (interior_subset hs)).deriv]
  exact hD.deriv_time a s (interior_subset hs)

/-- Next to a face, inside, a tetrahedron is the coordinates about the strand at the time. -/
theorem eventually_face (a : Fin 𝒯.card × Fin 4) {s : ℝ} (hs : s ∈ Ioc 0 (d a)) :
    𝒯.chart a.1 ∘ TetraSystem.faceDiffeo a.2 =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ), s)]
      (Ψ ∘ laneMap c (faceCorners l[(idx a.1).1] a.2)) ∘ fun z => (z.1, z.2.1, τ a z) := by
  have hn : {z : ℝ × ℝ × ℝ | 0 ≤ z.2.2} ∈ 𝓝 ((0 : ℝ), (0 : ℝ), s) :=
    mem_of_superset ((isOpen_lt continuous_const
      (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z.2.2)).mem_nhds hs.1) fun z (hz : 0 < z.2.2) => hz.le
  have h := hD.face a s (Ioc_subset_Icc_self hs)
  rw [nhdsWithin_eq_nhds.2 hn] at h
  exact h

/-- Around a common face the two tetrahedra are one affine change of the time. -/
theorem eventually_sew {a b : Fin 𝒯.card × Fin 4} (hab : 𝒯.mate a = some b) :
    𝒯.sew a b =ᶠ[𝓝 0] (Ψ ∘ laneMap c (faceCorners l[(idx a.1).1] a.2)) ∘ fun z =>
      (z.1, z.2.1, L a + -(sense l[(idx a.1).1] a.2 * (MoveBall.rate / l.length)) * z.2.2) := by
  have hneg : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, -z.2.2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hscale : Tendsto (fun z : ℝ × ℝ × ℝ =>
      (z.1, z.2.1, sense l[(idx b.1).1] b.2 * (MoveBall.rate / l.length) * z.2.2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have ha := eventually_nhdsWithin_iff.1 (hD.face a 0 ⟨le_rfl, (hD.reach a).1.le⟩)
  have hb := eventually_nhdsWithin_iff.1 (hD.face b 0 ⟨le_rfl, (hD.reach b).1.le⟩)
  obtain ⟨hsense, hsew⟩ := hD.sew a b hab
  filter_upwards [hneg.eventually ha, hneg.eventually (hD.time_near a), hb, hD.time_near b,
    hscale.eventually hsew] with z hza hta hzb htb hzs
  rcases le_or_gt z.2.2 0 with h | h
  · rw [𝒯.sew_of_le a b h, TetraSystem.faceMap, TetraSystem.faceDiffeo_apply, hza (neg_nonneg.2 h)]
    simp only [comp_apply, hta]
    ring_nf
  · rw [𝒯.sew_of_lt a b h, TetraSystem.faceMap, TetraSystem.faceDiffeo_apply, hzb h.le, htb]
    simp only [comp_apply, hsense, neg_mul, neg_neg] at hzs ⊢
    rw [← hzs]

/-- **A drawn system is regular** when the drawing map is regular along the picture. -/
theorem isRegular (hfree : ∀ a, 𝒯.mate a ≠ none)
    (hspider : ∀ k, ∀ p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (Ψ ∘ spider
        (c (((idx k).1 + 1 / 2) / l.length)) l[(idx k).1] (S (idx k)) l.length (idx k).1) p)
    (hlane : ∀ a, ∀ s ∈ Icc 0 (d a),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (Ψ ∘ laneMap c (faceCorners l[(idx a.1).1] a.2)) ((0 : ℝ), (0 : ℝ), τ a (0, 0, s)))
    (hsign : ∀ k, (if l[(idx k).1].positive then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
          spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          V.orientation (Ψ ∘ spider (c (((idx k).1 + 1 / 2) / l.length)) l[(idx k).1] (S (idx k))
            l.length (idx k).1) (DualModel.square (1 / 2, 1 / 2))) :
    𝒯.IsRegular := by
  have hchart : ∀ k, ∀ p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (𝒯.chart k) p := by
    intro k p hp
    by_cases h : ∀ j, ∀ s ∈ Ioc 0 (d (k, j)), p ≠ TetraSystem.inward j 0 0 s
    · exact (hspider k p hp).congr_of_eventuallyEq (hD.middle k p hp h)
    push Not at h
    obtain ⟨j, s, hs, rfl⟩ := h
    have hθ := hD.contDiffAt_time (k, j) s (Ioc_subset_Icc_self hs)
    have hG := isLocalDiffeomorphAt_retime hθ (hD.deriv_time_ne (k, j) (Ioc_subset_Icc_self hs))
    have hface : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (𝒯.chart k ∘ TetraSystem.faceDiffeo j) ((0 : ℝ), (0 : ℝ), s) :=
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier hG
        (g := Ψ ∘ laneMap c (faceCorners l[(idx k).1] j))
        (hlane (k, j) s (Ioc_subset_Icc_self hs))).congr_of_eventuallyEq
          (hD.eventually_face (k, j) hs)
    have hinv := (TetraSystem.faceDiffeo j).symm.isLocalDiffeomorph (TetraSystem.faceDiffeo j ((0 : ℝ), (0 : ℝ), s))
    have h := IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier hinv
      (g := 𝒯.chart k ∘ TetraSystem.faceDiffeo j) (by rw [Diffeomorph.symm_apply_apply]; exact hface)
    rw [comp_assoc, show (TetraSystem.faceDiffeo j : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) ∘ (TetraSystem.faceDiffeo j).symm = id from
      funext (TetraSystem.faceDiffeo j).apply_symm_apply, comp_id] at h
    exact h
  refine ⟨fun k p hp => ⟨hchart k p hp, ?_⟩, fun a b hab => ?_, fun a ha => absurd ha (hfree a)⟩
  · have hc : DualModel.square (1 / 2, 1 / 2) ∈ DualModel.square '' unitSquare ∪
        ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1 :=
      Or.inl ⟨_, ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, rfl⟩
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) isPreconnected_piece (fun x hx => hchart k x hx) hc ?_ hp
    rw [hD.positive]
    refine (hsign k).congr_of_eventuallyEq (hD.middle k _ hc fun j s hs e => ?_).symm
    have hz := congrArg (fun q => DualModel.bary q j) e
    rw [← TetraSystem.faceDiffeo_apply j (0, 0, s), TetraSystem.bary_faceDiffeo_self] at hz
    have h4 : DualModel.bary (DualModel.square (1 / 2, 1 / 2)) j = 1 / 4 := by
      fin_cases j <;> norm_num [DualModel.square, DualModel.bary]
    linarith [hs.2, (hD.reach (k, j)).2, h4.symm.trans hz]
  · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq ?_ (hD.eventually_sew hab)
    refine IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier
      (isLocalDiffeomorphAt_retime (Eventually.of_forall fun q => ?_) ?_) ?_
    · fun_prop
    · have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 (idx a.1).pos
      have hrate : (0 : ℝ) < MoveBall.rate := by norm_num [MoveBall.rate]
      set m := -(sense l[(idx a.1).1] a.2 * (MoveBall.rate / l.length)) with hm
      have : HasFDerivAt (fun z : ℝ × ℝ × ℝ => L a + m * z.2.2)
          (m • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
          (0 : ℝ × ℝ × ℝ) :=
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_mul m).const_add _
      rw [this.fderiv]
      have : sense l[(idx a.1).1] a.2 ≠ 0 := fun e => by
        simpa [e] using abs_sense l[(idx a.1).1] a.2
      simp [hm, this, hF.ne', hrate.ne']
    · simpa [← hD.time_zero a, Prod.zero_eq_mk] using hlane a 0 ⟨le_rfl, (hD.reach a).1.le⟩

end IsDrawn

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
