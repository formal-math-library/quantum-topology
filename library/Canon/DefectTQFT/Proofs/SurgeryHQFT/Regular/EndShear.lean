/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.CollarTrack
import Canon.Lemmas.Bordism.StableInvariance.Puncture

/-!
# Ends sheared along families

A family of bijections of the incoming end which starts at the identity is run through the
collar: the homeomorphism so obtained is the last map of the family on that end, fixes the
outgoing end and keeps oriented systems oriented.

## Main results

* `DefectTQFT.exists_inEnd_shear`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval
open BordismB Manifold

noncomputable section

namespace DefectTQFT

variable {P Q : ClosedOrientedManifold 2}

/-- **The incoming end sheared along a family.** -/
theorem exists_inEnd_shear (V : BordismB P Q) {q : ℝ → P.carrier → P.carrier}
    (hq : Continuous fun z : ℝ × P.carrier => q z.1 z.2) (hbij : ∀ t, Bijective (q t))
    (h0 : ∀ t, t ≤ 1 / 3 → ∀ y, q t y = y) :
    ∃ (χ : V.carrier ≃ₜ V.carrier)
      (hB : χ '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      (∀ y, χ (V.inEnd y) = V.inEnd (q 1 y)) ∧ (∀ y, χ (V.outEnd y) = V.outEnd y) ∧
        ∀ T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier),
          T.IsOriented V.orientation → (T.map χ hB).IsOriented V.orientation := by
  classical
  set c := V.inCollar with hcdef
  have hc : IsOpenEmbedding c := V.isLocalDiffeomorph_inCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective V.injective_inCollar
  set K : Set V.carrier := c '' {p | halfLineCoord p.1 ≤ 1} with hKdef
  have hK : IsClosed K := by
    have hL : {p : EuclideanHalfSpace 1 × P.carrier | halfLineCoord p.1 ≤ 1} =
        (halfLineMk '' Icc 0 1) ×ˢ (univ : Set P.carrier) := by
      ext p
      constructor
      · exact fun hp => ⟨⟨_, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩, trivial⟩
      · rintro ⟨⟨s, hs, e'⟩, -⟩
        show halfLineCoord p.1 ≤ 1
        rw [← e', halfLineCoord_mk_of_nonneg hs.1]
        exact hs.2
    rw [hKdef, hL]
    exact (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
      hc.continuous).isClosed
  let sh : I × EuclideanHalfSpace 1 × P.carrier → EuclideanHalfSpace 1 × P.carrier :=
    fun z => (z.2.1, q ((z.1 : ℝ) * (1 - halfLineCoord z.2.1)) z.2.2)
  have hsh : Continuous sh := (continuous_fst.comp continuous_snd).prodMk
    (hq.comp (((continuous_subtype_val.comp continuous_fst).mul (continuous_const.sub
      (continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd)))
  let F : I × V.carrier → V.carrier := fun z =>
    if h : z.2 ∈ range c then c (sh (z.1, h.choose)) else z.2
  have hFc : ∀ τ p, F (τ, c p) = c (sh (τ, p)) := fun τ p => by
    have hmem : c p ∈ range c := ⟨p, rfl⟩
    simp only [F, dif_pos hmem]
    rw [hc.injective hmem.choose_spec]
  have hFK : ∀ τ w, w ∉ K → F (τ, w) = w := fun τ w hw => by
    by_cases hr : w ∈ range c
    · obtain ⟨p, rfl⟩ := hr
      have hp : 1 < halfLineCoord p.1 := not_le.1 fun h => hw ⟨p, h, rfl⟩
      rw [hFc]
      refine congrArg c (Prod.ext rfl (h0 _ ?_ _))
      have hle : (τ : ℝ) * (1 - halfLineCoord p.1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos τ.2.1 (by linarith)
      exact hle.trans (by norm_num)
    · simp only [F, dif_neg hr]
  have hFcont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun ⟨τ, w⟩ => ?_
    by_cases hw : w ∈ K
    · obtain ⟨p, -, rfl⟩ := hw
      have h := ((continuous_id (X := I)).prodMap hc.continuous)
      have hoe : IsOpenEmbedding (Prod.map (id : I → I) c) := IsOpenEmbedding.id.prodMap hc
      refine (hoe.continuousAt_iff (g := F) (x := (τ, p))).1 ?_
      exact ((hc.continuous.comp hsh).congr fun z => (hFc z.1 z.2).symm).continuousAt
    · refine continuousAt_snd.congr ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds hw] with z hz
      exact (hFK z.1 z.2 hz).symm
  have hFbij : ∀ τ, Bijective fun w => F (τ, w) := fun τ => by
    constructor
    · intro w w' e
      replace e : F (τ, w) = F (τ, w') := e
      have hr : ∀ v, v ∈ range c ↔ F (τ, v) ∈ range c := fun v =>
        ⟨fun ⟨p, hp⟩ => ⟨sh (τ, p), by rw [← hp, hFc]⟩, fun h => by
          by_contra hv
          simp only [F, dif_neg hv] at h
          exact hv h⟩
      by_cases hw : w ∈ range c
      · obtain ⟨p, rfl⟩ := hw
        obtain ⟨p', rfl⟩ := (hr w').2 (show F (τ, w') ∈ range c from e ▸ (hr _).1 ⟨p, rfl⟩)
        simp only [hFc] at e
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hc.injective e)
        change p.1 = p'.1 at e₁
        change q ((τ : ℝ) * (1 - halfLineCoord p.1)) p.2 =
          q ((τ : ℝ) * (1 - halfLineCoord p'.1)) p'.2 at e₂
        rw [← e₁] at e₂
        exact congrArg c (Prod.ext e₁ ((hbij _).1 e₂))
      · have hw' : w' ∉ range c := fun h => hw ((hr w).2 (e ▸ (hr w').1 h))
        simpa only [F, dif_neg hw, dif_neg hw'] using e
    · intro w
      by_cases hw : w ∈ range c
      · obtain ⟨p, rfl⟩ := hw
        obtain ⟨y, hy⟩ := (hbij ((τ : ℝ) * (1 - halfLineCoord p.1))).2 p.2
        exact ⟨c (p.1, y), (hFc _ _).trans (congrArg c (Prod.ext rfl hy))⟩
      · exact ⟨w, by simp only [F, dif_neg hw]⟩
  have hF1c : Continuous fun w => F (1, w) := hFcont.comp (Continuous.prodMk_right 1)
  have hE : Continuous (Equiv.ofBijective (fun w => F (1, w)) (hFbij 1)) := hF1c
  let χ : V.carrier ≃ₜ V.carrier := hE.homeoOfEquivCompactToT2
  have hend : ∀ τ y, F (τ, V.inEnd y) = V.inEnd (q τ y) := fun τ y => by
    refine (hFc τ (halfLineMk 0, y)).trans (congrArg c (Prod.ext rfl ?_))
    show q ((τ : ℝ) * (1 - halfLineCoord (halfLineMk 0))) y = q τ y
    rw [halfLineCoord_mk_of_nonneg le_rfl, sub_zero, mul_one]
  have hout : ∀ τ y, F (τ, V.outEnd y) = V.outEnd y := fun τ y => by
    have : V.outEnd y ∉ range c := fun h => disjoint_left.1 V.disjoint_range h ⟨_, rfl⟩
    simp only [F, dif_neg this]
  have hbd : ∀ τ w, w ∈ (𝓡∂ (2 + 1)).boundary V.carrier →
      F (τ, w) ∈ (𝓡∂ (2 + 1)).boundary V.carrier := fun τ w hw => by
    rcases (Set.ext_iff.1 V.boundary_eq w).1 hw with ⟨⟨u, y⟩, hu, rfl⟩ | ⟨⟨u, y⟩, hu, rfl⟩ <;>
      obtain rfl : u = halfLineMk 0 := (BordismB.halfLine_coord_eq_zero_iff u).1 hu
    · show F (τ, V.inEnd y) ∈ _
      rw [hend]
      exact BordismB.inEnd_mem_boundary V _
    · show F (τ, V.outEnd y) ∈ _
      rw [hout]
      exact BordismB.outEnd_mem_boundary V _
  have hB : χ '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier := by
    refine Subset.antisymm (fun _ ⟨w, hw, e⟩ => e ▸ hbd 1 w hw) fun w hw => ?_
    rcases (Set.ext_iff.1 V.boundary_eq w).1 hw with ⟨⟨u, y⟩, hu, rfl⟩ | ⟨⟨u, y⟩, hu, rfl⟩ <;>
      obtain rfl : u = halfLineMk 0 := (BordismB.halfLine_coord_eq_zero_iff u).1 hu
    · obtain ⟨z, hz⟩ := (hbij 1).2 y
      exact ⟨V.inEnd z, BordismB.inEnd_mem_boundary V _,
        (hend 1 z).trans (congrArg V.inEnd (by simpa using hz))⟩
    · exact ⟨V.outEnd y, BordismB.outEnd_mem_boundary V _, hout 1 y⟩
  let H : (ContinuousMap.id V.carrier).Homotopy (χ : C(V.carrier, V.carrier)) :=
    { toFun := F
      continuous_toFun := hFcont
      map_zero_left := fun w => by
        by_cases hw : w ∈ range c
        · obtain ⟨p, rfl⟩ := hw
          refine (hFc 0 p).trans (congrArg c (Prod.ext rfl ?_))
          exact h0 _ (by simp) _
        · simp only [F, dif_neg hw]
          rfl
      map_one_left := fun w => rfl }
  exact ⟨χ, hB, fun y => (hend 1 y).trans (by simp), fun y => hout 1 y,
    fun T hT => hT.map_of_homotopy χ hB H fun τ w hw => hbd τ w hw⟩

end DefectTQFT

end
