/-
The clockwise order of two curves at a marked point is the sign of the frame of their velocities.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.SurfaceDiagram.SmoothArc
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Band
import Canon.Other.Proofs.Skein.Marked.Diagram
import Canon.Skein.Muller.QuantumBracelet
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Clockwise germs and positive frames

Two regular curves of a marked surface of the other part of the library leave a point with independent
velocities.  The first lies clockwise of the second, in the sense of the points at equal
distances from the point, exactly when the two velocities form a positive frame.

## Main results

* `Canon.MarkedSurface.isPositivePair_iff`: positive pairs are positive frames;
* `Canon.MarkedSurface.isClockwiseAt_endGerm_iff`: the criterion;
* `Canon.MarkedSurface.endPairExponent_endGerm`: the exponent of a pair of ends.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

open _root_.Skein.MullerSkein.IsQuantumBracelet

variable {S : MarkedSurface}

/-- A positive pair for the orientation of the surface is a positive frame. -/
theorem isPositivePair_iff (x : S.carrier) (a b : EuclideanSpace ℝ (Fin 2)) :
    IsPositivePair ((_root_.Manifold.Orientation.ofOther S.orientation).toFun x) a b ↔
      IsPositiveFrame x a b := by
  have key : ∀ (n : ℕ) (h : n = 2) (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin n)),
      IsPositivePair w a b ↔ Canon.IsPositiveFrame w fun i => ![a, b] (Fin.cast h i) := by
    rintro n rfl w
    constructor
    · rintro ⟨e, β, rfl, ha, hb⟩
      obtain rfl : e = OrderIso.refl (Fin 2) := Subsingleton.elim _ _
      convert isPositiveFrame_orientation_self β using 1
      funext i
      fin_cases i
      exacts [ha.symm, hb.symm]
    · intro hw
      have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![a, b] ≠ 0 := by
        obtain ⟨f, -, -, hf⟩ := hw
        intro h0
        rw [f.eq_smul_basis_det (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis] at hf
        simp [h0] at hf
      obtain ⟨hli, hspan⟩ :=
        (Module.Basis.is_basis_iff_det _).2 (isUnit_iff_ne_zero.2 hdet)
      refine ⟨OrderIso.refl _, Module.Basis.mk hli hspan.ge, ?_, ?_, ?_⟩
      · refine ((isPositiveFrame_basis_iff w _).1 ?_).symm
        rwa [Module.Basis.coe_mk]
      all_goals simp
  exact key _ finrank_euclideanSpace_fin _

/-- The determinant of two vectors of the plane. -/
abbrev planeDet (v w : EuclideanSpace ℝ (Fin 2)) : ℝ := v 0 * w 1 - w 0 * v 1

/-- Of two vectors with non-zero determinant, exactly one order is positive. -/
theorem isPositiveFrame_comm_iff {x : S.carrier} {v w : EuclideanSpace ℝ (Fin 2)}
    (hd : planeDet v w ≠ 0) : IsPositiveFrame x w v ↔ ¬IsPositiveFrame x v w := by
  obtain ⟨k, hk, hiff⟩ := exists_isPositiveFrame_iff x
  rw [hiff, hiff, show k * (w 0 * v 1 - v 0 * w 1) = -(k * planeDet v w) by ring, neg_pos,
    not_lt]
  exact ⟨le_of_lt, fun h => h.lt_of_ne (mul_ne_zero hk hd)⟩

section Germ

variable {γ : ℝ → S.carrier} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1))

/-- The germ at an end starts at the end. -/
lemma endGerm_zero (γ : ℝ → S.carrier) (b : Bool) : endGerm γ b 0 = γ (endParam b) := by
  cases b <;> simp [endGerm, endParam]

include hγ

/-- The velocity into the arc is the derivative of the germ in the chart at the end. -/
theorem hasDerivWithinAt_endGerm (b : Bool) :
    HasDerivWithinAt (fun s => extChartAt (𝓡∂ 2) (γ (endParam b)) (endGerm γ b s))
      (endVelocity S γ b) (Icc 0 1) 0 := by
  have hd := _root_.Skein.SurfaceDiagram.hasDerivWithinAt_extChartAt_comp (J := 𝓡∂ 2)
    ((hγ (endParam b) (by cases b <;> simp [endParam])).mdifferentiableWithinAt (by simp))
  cases b
  · simp only [endVelocity, endGerm, endParam, curveVelocityWithin, paramDomain, cond_false,
      cond_true, Bool.false_eq_true, if_false] at hd ⊢
    exact hd.congr_deriv (one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm
  · have ha : HasDerivWithinAt (fun s : ℝ => 1 - s) (-1) (Icc 0 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasDerivWithinAt
    have := hd.scomp_of_eq (0 : ℝ) ha (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (by simp [endParam])
    simp only [endVelocity, endGerm, endParam, curveVelocityWithin, paramDomain, cond_true,
      if_true, Function.comp_def] at this ⊢
    exact this

/-- The secants of the germ tend to the velocity into the arc. -/
theorem tendsto_secant_endGerm (b : Bool) :
    Tendsto (fun s => s⁻¹ • (extChartAt (𝓡∂ 2) (γ (endParam b)) (endGerm γ b s) -
        extChartAt (𝓡∂ 2) (γ (endParam b)) (γ (endParam b))))
      (𝓝[>] 0) (𝓝 (endVelocity S γ b)) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope.1 (hasDerivWithinAt_endGerm hγ b)).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1 \ {0}] 0 by
      rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one' ℝ)]
      exact nhdsWithin_mono _ fun s hs => ⟨⟨hs.1.le, hs.2⟩, hs.1.ne'⟩)
  refine h.congr fun s => ?_
  rw [slope_def_module, sub_zero, endGerm_zero]

/-- The germ is continuous in the chart at the end for small parameters. -/
theorem eventually_continuousOn_endGerm (b : Bool) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ContinuousOn
      (fun s => extChartAt (𝓡∂ 2) (γ (endParam b)) (endGerm γ b s)) (Icc 0 δ) := by
  have hc : ContinuousOn (endGerm γ b) (Icc 0 1) :=
    hγ.continuousOn.comp (by cases b <;> simp <;> fun_prop)
      fun s hs => by cases b <;> simp [hs.1, hs.2]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc 0 (by simp)).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I := 𝓡∂ 2) (endGerm γ b 0)))
  rw [endGerm_zero] at hball
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε zero_lt_one)] with δ hδ
  have hsub : Icc 0 δ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (hδ.2.le.trans (min_le_right _ _))
  refine (continuousOn_extChartAt _).comp (hc.mono hsub) fun s hs => hball ⟨?_, hsub hs⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  exact hs.2.trans_lt (hδ.2.trans_le (min_le_left _ _))

variable {γ' : ℝ → S.carrier}

/-- **Clockwise is positive.**  Of two ends at one point with independent velocities, the first
lies clockwise of the second exactly when the velocities form a positive frame. -/
theorem isClockwiseAt_endGerm_iff (hγ' : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ' (Icc 0 1))
    {b b' : Bool} (hp : γ' (endParam b') = γ (endParam b))
    (hd : planeDet (endVelocity S γ b) (endVelocity S γ' b') ≠ 0) :
    IsClockwiseAt (_root_.Manifold.Orientation.ofOther S.orientation) (γ (endParam b))
        (endGerm γ b) (endGerm γ' b') ↔
      IsPositiveFrame (γ (endParam b)) (endVelocity S γ b) (endVelocity S γ' b') := by
  obtain ⟨k, hk, hiff⟩ := exists_isPositiveFrame_iff (γ (endParam b))
  set φ := extChartAt (𝓡∂ 2) (γ (endParam b))
  set u : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => φ (endGerm γ b s) - φ (γ (endParam b))
  set u' : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => φ (endGerm γ' b' s) - φ (γ (endParam b))
  have hu : Tendsto (fun s => s⁻¹ • u s) (𝓝[>] 0) (𝓝 (endVelocity S γ b)) :=
    tendsto_secant_endGerm hγ b
  have hu' : Tendsto (fun s => s⁻¹ • u' s) (𝓝[>] 0) (𝓝 (endVelocity S γ' b')) := by
    simpa only [hp] using tendsto_secant_endGerm hγ' b'
  -- the sign of the frame of the secants is that of the velocities
  set D := k * planeDet (endVelocity S γ b) (endVelocity S γ' b')
  have hlim : Tendsto (fun p : ℝ × ℝ => k * planeDet (p.1⁻¹ • u p.1) (p.2⁻¹ • u' p.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 D) := by
    have h₁ := hu.comp (tendsto_fst (g := 𝓝[>] (0 : ℝ)))
    have h₂ := hu'.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
    have hi : ∀ i : Fin 2, Continuous fun v : EuclideanSpace ℝ (Fin 2) => v i := fun i =>
      PiLp.continuous_apply 2 _ i
    exact ((((hi 0).tendsto _).comp h₁).mul (((hi 1).tendsto _).comp h₂) |>.sub
      ((((hi 0).tendsto _).comp h₂).mul (((hi 1).tendsto _).comp h₁))).const_mul k
  have hscale : ∀ {s t : ℝ}, 0 < s → 0 < t →
      (0 < k * planeDet (u s) (u' t) ↔ 0 < k * planeDet (s⁻¹ • u s) (t⁻¹ • u' t)) := by
    intro s t hs ht
    rw [show k * planeDet (s⁻¹ • u s) (t⁻¹ • u' t) = s⁻¹ * t⁻¹ * (k * planeDet (u s) (u' t)) by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]; ring,
      mul_pos_iff_of_pos_left (mul_pos (inv_pos.2 hs) (inv_pos.2 ht))]
  have hpair : ∀ s t, IsPositivePair
      ((_root_.Manifold.Orientation.ofOther S.orientation).toFun (γ (endParam b))) (u s) (u' t) ↔
      0 < k * planeDet (u s) (u' t) := fun s t => (isPositivePair_iff _ _ _).trans (hiff _ _)
  rw [hiff]
  constructor
  · rintro ⟨ε, hε, hcl⟩
    by_contra hneg
    have hD : D < 0 := (not_lt.1 hneg).lt_of_ne (mul_ne_zero hk hd)
    obtain ⟨A, hA, B, hB, hAB⟩ :=
      Filter.eventually_prod_iff.1 (hlim.eventually (eventually_lt_nhds hD))
    have hne : ∀ {w : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)},
        Tendsto (fun s => s⁻¹ • w s) (𝓝[>] 0) (𝓝 v) → v ≠ 0 →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), w s ≠ 0 := fun {w v} h hv =>
      (h.eventually_ne hv).mono fun s hs h0 => hs (by simp [h0])
    have hv : endVelocity S γ b ≠ 0 := fun h => hd (by simp [planeDet, h])
    have hv' : endVelocity S γ' b' ≠ 0 := fun h => hd (by simp [planeDet, h])
    obtain ⟨δ₀, hδ₀, hB'⟩ :=
      (mem_nhdsGT_iff_exists_Ioo_subset.1 ((hB.and (Ioo_mem_nhdsGT hε)).and (hne hu' hv')))
    obtain ⟨δ, hδc, hδ⟩ :=
      ((eventually_continuousOn_endGerm hγ' b').and (Ioo_mem_nhdsGT hδ₀)).exists
    rw [hp] at hδc
    have hδc' : ContinuousOn (fun s => ‖u' s‖) (Icc 0 δ) := (hδc.sub continuousOn_const).norm
    have hpos : 0 < ‖u' δ‖ := norm_pos_iff.2 (hB' hδ).2
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))
        (s := Ioi 0)).smul hu
      rw [zero_smul] at h
      exact h.congr' (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => by
        simp [smul_smul, mul_inv_cancel₀ hs.ne'])
    obtain ⟨s, ⟨⟨hsA, hsε⟩, hs0⟩, hsδ⟩ := (((hA.and (Ioo_mem_nhdsGT hε)).and (hne hu hv)).and
      (hu0.norm.eventually (ge_mem_nhds (show ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < ‖u' δ‖ from
        norm_zero.trans_lt hpos)))).exists
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hδ.1.le hδc'
      (show ‖u s‖ ∈ Icc ‖u' 0‖ ‖u' δ‖ from ⟨by
        simp [u', endGerm_zero, hp], hsδ⟩)
    have ht0 : 0 < t := ht.1.lt_of_ne' fun h => norm_ne_zero_iff.2 hs0 (by
      rw [← hts, h]; simp [u', endGerm_zero, hp])
    obtain ⟨⟨htB, htε⟩, -⟩ := hB' ⟨ht0, ht.2.trans_lt hδ.2⟩
    have := (hscale hsε.1 ht0).1 ((hpair s t).1 (hcl s hsε t htε hts.symm))
    exact this.not_gt (hAB hsA htB)
  · intro hD
    obtain ⟨A, hA, B, hB, hAB⟩ :=
      Filter.eventually_prod_iff.1 (hlim.eventually (eventually_gt_nhds hD))
    obtain ⟨ε, hε, hε'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hA.and hB)
    exact ⟨ε, hε, fun s hs t ht _ =>
      (hpair s t).2 ((hscale hs.1 ht.1).2 (hAB (hε' hs).1 (hε' ht).2))⟩

/-- The exponent of a pair of ends with independent velocities. -/
theorem endPairExponent_endGerm (hγ' : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ' (Icc 0 1))
    {b b' : Bool} (hp : γ' (endParam b') = γ (endParam b))
    (hd : planeDet (endVelocity S γ b) (endVelocity S γ' b') ≠ 0)
    [Decidable (IsPositiveFrame (γ (endParam b)) (endVelocity S γ b) (endVelocity S γ' b'))] :
    endPairExponent (_root_.Manifold.Orientation.ofOther S.orientation) (γ (endParam b))
        (endGerm γ b) (endGerm γ' b') =
      if IsPositiveFrame (γ (endParam b)) (endVelocity S γ b) (endVelocity S γ' b') then -1
      else 1 := by
  have hd' : planeDet (endVelocity S γ' b') (endVelocity S γ b) ≠ 0 := by
    rw [show planeDet (endVelocity S γ' b') (endVelocity S γ b) =
      -planeDet (endVelocity S γ b) (endVelocity S γ' b') by ring]
    exact neg_ne_zero.2 hd
  have h1 := isClockwiseAt_endGerm_iff hγ hγ' hp hd
  have h2 := isClockwiseAt_endGerm_iff hγ' hγ hp.symm hd'
  rw [hp, isPositiveFrame_comm_iff hd] at h2
  rw [endPairExponent]
  by_cases h : IsPositiveFrame (γ (endParam b)) (endVelocity S γ b) (endVelocity S γ' b') <;>
    simp [h1, h2, h]

end Germ

end Canon.MarkedSurface

end
