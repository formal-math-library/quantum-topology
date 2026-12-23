/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Casson.Heegaard
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# The punctured surface of an adapted chart generates

Let `ψ` be a chart adapted to a pair `(H₁, H₂)`. The punctured surface, which is the surface less
the open unit disc of the chart, is a retract of the surface less the centre of the disc, by the
radial push in the chart, and the retraction is homotopic to the inclusion in the surface
relative to the punctured surface. So a loop of the surface which avoids the centre of the disc
is homotopic to one in the punctured surface.

## Main results

* `Casson.exists_loop_puncturedSurface`: the push of a loop.
* `Casson.surjective_map_puncturedSurface`: when the fundamental group of the surface less the
  centre maps onto that of the surface, so does the group of the punctured surface.
-/

open scoped Manifold ContDiff unitInterval
open Set Topology
open Casson.IsCassonOrientation

namespace Casson

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The factor of the radial push of the plane at time `s`: one outside the unit disc. -/
noncomputable def pushFactor (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - s + s * max 1 ‖v‖⁻¹

/-- A loop of the surface at a point of the punctured surface which avoids the centre of the disc
is homotopic in the surface to a loop in the punctured surface. -/
theorem exists_loop_puncturedSurface (hψ : IsDiscChart o H₁ H₂ ψ) {x₀ : ↥(H₁ ∩ H₂)}
    (hx₀ : (x₀ : M) ∈ puncturedSurface H₁ H₂ ψ) (q : Path x₀ x₀)
    (hq : ∀ t, (q t : M) ≠ ψ 0) :
    ∃ q' : Path x₀ x₀, (∀ t, (q' t : M) ∈ puncturedSurface H₁ H₂ ψ) ∧ q.Homotopic q' := by
  classical
  obtain ⟨hemb, h₁, h₂, -⟩ := hψ
  set φ := hemb.toOpenPartialHomeomorph ψ with hφ
  have hφψ : ∀ v, φ.symm (ψ v) = v := fun v => hemb.toOpenPartialHomeomorph_left_inv ψ
  -- the push on the surface less the centre
  let P : ℝ × M → M := fun z => if z.2 ∈ range ψ then ψ (pushFactor z.1 (φ.symm z.2) • φ.symm z.2)
    else z.2
  -- outside the open unit disc the push does not move
  have hout : ∀ s x, x ∉ ψ '' {v | v 2 = 0 ∧ ‖v‖ < 1} → x ∈ H₁ ∩ H₂ → P (s, x) = x := by
    intro s x hx hS
    simp only [P]
    split_ifs with hr
    · obtain ⟨v, rfl⟩ := hr
      have hv2 : v 2 = 0 := le_antisymm ((h₁ v).1 hS.1) ((h₂ v).1 hS.2)
      have hv : 1 ≤ ‖v‖ := not_lt.1 fun h => hx ⟨v, ⟨hv2, h⟩, rfl⟩
      have hmax : max 1 ‖v‖⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ hv)
      simp [pushFactor, hφψ, hmax]
    · rfl
  have hmem : ∀ s x, x ∈ H₁ ∩ H₂ → P (s, x) ∈ H₁ ∩ H₂ := by
    intro s x hS
    simp only [P]
    split_ifs with hr
    · obtain ⟨v, rfl⟩ := hr
      have hv2 : v 2 = 0 := le_antisymm ((h₁ v).1 hS.1) ((h₂ v).1 hS.2)
      rw [hφψ]
      have h : (pushFactor s v • v) 2 = 0 := by simp [hv2]
      exact ⟨(h₁ _).2 h.le, (h₂ _).2 h.ge⟩
    · exact hS
  have hend : ∀ x, x ∈ H₁ ∩ H₂ → x ≠ ψ 0 → P (1, x) ∈ puncturedSurface H₁ H₂ ψ := by
    intro x hS hne
    refine ⟨hmem 1 x hS, ?_⟩
    by_cases hd : x ∈ ψ '' {v | v 2 = 0 ∧ ‖v‖ < 1}
    · obtain ⟨v, ⟨hv2, hv⟩, rfl⟩ := hd
      have hv0 : v ≠ 0 := fun h => hne (h ▸ rfl)
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hP : P (1, ψ v) = ψ (‖v‖⁻¹ • v) := by
        simp only [P, mem_range_self, if_true, hφψ, pushFactor]
        rw [max_eq_right ((one_le_inv₀ hn).2 hv.le)]
        simp
      rw [hP]
      rintro ⟨w, ⟨-, hw⟩, hwe⟩
      rw [hemb.injective hwe, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'] at hw
      exact lt_irrefl _ hw
    · rwa [hout 1 x hd hS]
  -- continuity on the surface less the centre
  have hcont : ContinuousOn P {z : ℝ × M | z.2 ∈ H₁ ∩ H₂ ∧ z.2 ≠ ψ 0} := by
    intro z hz
    by_cases hr : z.2 ∈ range ψ
    · refine ContinuousAt.continuousWithinAt ?_
      have hev : (fun z : ℝ × M => ψ (pushFactor z.1 (φ.symm z.2) • φ.symm z.2)) =ᶠ[𝓝 z] P := by
        filter_upwards [(hemb.isOpen_range.preimage continuous_snd).mem_nhds hr] with w hw
        exact (if_pos hw).symm
      refine ContinuousAt.congr ?_ hev
      have hsym : ContinuousAt φ.symm z.2 := by
        refine φ.continuousAt_symm ?_
        simpa [hφ] using hr
      have hv0 : φ.symm z.2 ≠ 0 := by
        obtain ⟨v, hv⟩ := hr
        rw [← hv, hφψ]
        intro h
        exact hz.2 (by rw [← hv, h])
      have hs : ContinuousAt (fun w : ℝ × M => φ.symm w.2) z := hsym.comp continuousAt_snd
      have hk : ContinuousAt (fun w : ℝ × M => pushFactor w.1 (φ.symm w.2) • φ.symm w.2) z := by
        refine ContinuousAt.smul (f := fun w : ℝ × M => pushFactor w.1 (φ.symm w.2)) ?_ hs
        unfold pushFactor
        exact ((continuousAt_const.sub continuousAt_fst).add (continuousAt_fst.mul
          (continuousAt_const.max (hs.norm.inv₀ (norm_ne_zero_iff.2 hv0)))))
      exact hemb.continuous.continuousAt.comp hk
    · have hc : IsClosed (ψ '' Metric.closedBall 0 1) :=
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image hemb.continuous).isClosed
      have hzn : z.2 ∉ ψ '' Metric.closedBall 0 1 := fun ⟨v, _, h⟩ => hr ⟨v, h⟩
      have hnhds : {w : ℝ × M | w.2 ∉ ψ '' Metric.closedBall 0 1} ∈ 𝓝 z :=
        (hc.isOpen_compl.preimage continuous_snd).mem_nhds hzn
      refine (continuous_snd.continuousWithinAt).congr_of_eventuallyEq ?_
        (hout z.1 z.2 (fun ⟨v, _, h⟩ => hr ⟨v, h⟩) hz.1)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnhds] with w hw hwn
      exact hout w.1 w.2 (fun ⟨v, hv, h⟩ => hwn ⟨v, mem_closedBall_zero_iff.2 hv.2.le, h⟩) hw.1
  -- the pushed loop and the homotopy
  have hH : Continuous fun p : I × I =>
      (⟨P ((p.1 : ℝ), (q p.2 : M)), hmem _ _ (q p.2).2⟩ : ↥(H₁ ∩ H₂)) := by
    refine Continuous.subtype_mk (hcont.comp_continuous ?_ fun p => ⟨(q p.2).2, hq p.2⟩) _
    fun_prop
  have hfix : ∀ s : I, (⟨P ((s : ℝ), (x₀ : M)), hmem _ _ x₀.2⟩ : ↥(H₁ ∩ H₂)) = x₀ := fun s =>
    Subtype.ext (hout _ _ hx₀.2 x₀.2)
  refine ⟨{ toFun := fun t => ⟨P (((1 : I) : ℝ), (q t : M)), hmem _ _ (q t).2⟩
            continuous_toFun := hH.comp (continuous_const.prodMk continuous_id)
            source' := by simpa only [q.source] using hfix 1
            target' := by simpa only [q.target] using hfix 1 },
    fun t => by simpa using hend _ (q t).2 (hq t), ⟨{
      toFun := fun p => ⟨P ((p.1 : ℝ), (q p.2 : M)), hmem _ _ (q p.2).2⟩
      continuous_toFun := hH
      map_zero_left := fun t => Subtype.ext ?_
      map_one_left := fun t => rfl
      prop' := ?_ }⟩⟩
  · show P (((0 : I) : ℝ), (q t : M)) = q t
    simp only [P]
    split_ifs with hr
    · obtain ⟨v, hv⟩ := hr
      rw [← hv, hφψ]
      simp [pushFactor]
    · rfl
  · rintro s t (rfl | rfl)
    · show (⟨P ((s : ℝ), (q 0 : M)), hmem _ _ (q 0).2⟩ : ↥(H₁ ∩ H₂)) = q 0
      simpa only [q.source] using hfix s
    · show (⟨P ((s : ℝ), (q 1 : M)), hmem _ _ (q 1).2⟩ : ↥(H₁ ∩ H₂)) = q 1
      simpa only [q.target] using hfix s

/-- When the fundamental group of the surface less the centre of the disc maps onto the group of
the surface, the group of the punctured surface maps onto it too. -/
theorem surjective_map_puncturedSurface (hψ : IsDiscChart o H₁ H₂ ψ) {x₀ : M}
    (hx₀ : x₀ ∈ H₁ ∩ H₂) (hP : x₀ ∈ puncturedSurface H₁ H₂ ψ)
    (hU : ∀ α : FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩, ∃ q : Path (X := ↥(H₁ ∩ H₂))
      ⟨x₀, hx₀⟩ ⟨x₀, hx₀⟩, (∀ t, (q t : M) ≠ ψ 0) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = α) :
    Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
        C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hP⟩) := by
  intro α
  obtain ⟨q, hq, rfl⟩ := hU α
  obtain ⟨q', hq', hh⟩ := exists_loop_puncturedSurface hψ hP q hq
  let r : Path (X := ↥(puncturedSurface H₁ H₂ ψ)) ⟨x₀, hP⟩ ⟨x₀, hP⟩ :=
    { toFun := fun t => ⟨(q' t : M), hq' t⟩
      continuous_toFun := (continuous_subtype_val.comp q'.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val q'.source :)
      target' := Subtype.ext (congrArg Subtype.val q'.target :) }
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r), ?_⟩
  refine Eq.trans ?_ (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hh.symm))
  rfl

end Casson
