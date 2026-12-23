/-
Traces on level zero of fields changed in a free region and of the model of a bend.
-/
import Canon.Bridge.Proofs.Sutured.Moves.BendModel
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Lemmas.Sutured.DiagramOfField.Circles

/-!
# Traces after a change in a free region

If a field and a height are changed only inside a closed region that the disc of a zero below
level zero does not meet, the trace of the disc on level zero stays.  In a chart in which the
field is `birthField` and the height a multiple of the model, the trace of the zero `(1, 0, 0)` is
the oval.

## Main results

* `Sutured.Moves.ascendingTrace_eq_of_avoid`;
* `Sutured.Moves.ascendingTrace_model`.
-/

open Set Metric Filter Function Canon Canon.BirthModel Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A height that does not fall along trajectories is monotone on a backward one. -/
theorem monotoneOn_height {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hmono : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t))))
    {c : ℝ → M} (hc : IsMIntegralCurveOn c w (Iic 0)) :
    MonotoneOn (fun t => f (c t)) (Iic 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
    (hf.continuous.comp_continuousOn hc.continuousOn) (f' := fun t =>
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t)))) ?_ ?_ <;>
    intro t ht <;> rw [interior_Iic] at ht
  · exact (Manifold.hasDerivAt_comp_of_hasMFDerivAt
      ((hf (c t)).mdifferentiableAt (by simp))
      (hc.isMIntegralCurveAt (Iic_mem_nhds ht)).hasMFDerivAt).hasDerivWithinAt
  · exact hmono c t (hc.isMIntegralCurveAt (Iic_mem_nhds ht))

/-- A backward trajectory cut at an earlier time and moved to time zero. -/
theorem isMIntegralCurveOn_shift {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {c : ℝ → M} {t : ℝ}
    (hc : IsMIntegralCurveOn c w (Iic t)) :
    IsMIntegralCurveOn (c ∘ (· + t)) w (Iic 0) :=
  (hc.comp_add t).mono fun s (hs : s ≤ 0) => show s + t ≤ t by linarith

variable {w₁ w₂ : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f₁ f₂ : M → ℝ}

/-- A change of field and height inside a closed region that the backward trajectories from below
level zero to `p` avoid keeps the trace of `p`. -/
theorem ascendingTrace_eq_of_avoid (hf₁ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f₁)
    (hf₂ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f₂)
    (hmono₁ : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w₁ t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f₁ (c t) (w₁ (c t))))
    (hmono₂ : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w₂ t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f₂ (c t) (w₂ (c t))))
    {R K : Set M} (hR : IsClosed R) (hKR : K ⊆ interior R) (hf : ∀ q ∉ K, f₂ q = f₁ q)
    (hw : ∀ q ∉ K, w₂ q = w₁ q) {p : M} (hp : p ∉ R)
    (hdisc : ∀ c : ℝ → M, IsMIntegralCurveOn c w₁ (Iic 0) → Tendsto c atBot (𝓝 p) →
      f₁ (c 0) ≤ 0 → c 0 ∉ R) :
    ascendingTrace w₂ f₂ p = ascendingTrace w₁ f₁ p := by
  have hKR' : K ⊆ R := hKR.trans interior_subset
  have hshift : ∀ {c : ℝ → M} (t : ℝ), Tendsto c atBot (𝓝 p) →
      Tendsto (c ∘ (· + t)) atBot (𝓝 p) := fun t h =>
    h.comp (tendsto_atBot_add_const_right _ t tendsto_id)
  ext q
  constructor
  · rintro ⟨hq, hq0, c, hc, rfl, hct⟩
    have hout : ∀ t ≤ 0, c t ∉ R := by
      by_contra! hB
      set B := Iic (0 : ℝ) ∩ c ⁻¹' R
      have hBne : B.Nonempty := let ⟨t, h1, h2⟩ := hB; ⟨t, h1, h2⟩
      have hBc : IsClosed B := hc.continuousOn.preimage_isClosed_of_isClosed isClosed_Iic hR
      obtain ⟨T, hT⟩ := eventually_atBot.1 (hct.eventually (hR.isOpen_compl.mem_nhds hp))
      have hBb : BddBelow B := ⟨T, fun t ht => le_of_not_ge fun hle => hT t hle ht.2⟩
      obtain ⟨hm0, hmR⟩ : sInf B ∈ B := hBc.csInf_mem hBne hBb
      set m := sInf B
      have hmint : c m ∉ interior R := fun hmi => by
        have h1 : ∀ᶠ t in 𝓝[Iio m] m, c t ∈ interior R :=
          ((hc.continuousOn m hm0).mono fun t (ht : t < m) => (ht.le.trans hm0 : t ≤ 0)).eventually
            (isOpen_interior.eventually_mem hmi)
        obtain ⟨t, ht, htm⟩ := (h1.and self_mem_nhdsWithin).exists
        exact (csInf_le hBb ⟨(le_of_lt htm).trans hm0,
          show c t ∈ R from interior_subset ht⟩).not_gt htm
      have hcK : ∀ t ≤ m, c t ∉ K := fun t ht htK => by
        rcases ht.lt_or_eq with hlt | rfl
        · exact (csInf_le hBb ⟨ht.trans hm0, hKR' htK⟩).not_gt hlt
        · exact hmint (hKR htK)
      have hc₁ : IsMIntegralCurveOn c w₁ (Iic m) := fun t (ht : t ≤ m) => by
        rw [← hw _ (hcK t ht)]
        exact (hc t (ht.trans hm0)).mono (Iic_subset_Iic.2 hm0)
      refine hdisc _ (isMIntegralCurveOn_shift hc₁) (hshift m hct) ?_ (by simpa using hmR)
      rw [comp_apply, zero_add, ← hf _ (hcK m le_rfl)]
      exact (monotoneOn_height hf₂ hmono₂ hc hm0 self_mem_Iic hm0).trans_eq hq0
    refine ⟨hq, (hf _ fun h => hout 0 le_rfl (hKR' h)).symm.trans hq0, c, fun t ht => ?_, rfl, hct⟩
    rw [← hw _ fun h => hout t ht (hKR' h)]
    exact hc t ht
  · rintro ⟨hq, hq0, c, hc, rfl, hct⟩
    have hout : ∀ t ≤ 0, c t ∉ K := fun t ht htK => by
      refine hdisc _ (isMIntegralCurveOn_shift (hc.mono (Iic_subset_Iic.2 ht))) (hshift t hct) ?_
        (by simpa using hKR' htK)
      simpa [hq0] using monotoneOn_height hf₁ hmono₁ hc ht self_mem_Iic ht
    refine ⟨hq, (hf _ (hout 0 le_rfl)).trans hq0, c, fun t ht => ?_, rfl, hct⟩
    rw [hw _ (hout t ht)]
    exact hc t ht

variable {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}

/-- In a chart that reads the field as that of the model and the height as a multiple of the
model, the trace of the zero `(1, 0, 0)` is the oval. -/
theorem ascendingTrace_model [T2Space M] (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hmono : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t))))
    {a : ℝ} (ha : 0 < a) (hball : closedBall (0 : Space) 32 ⊆ Φ.target)
    (hread : ∀ z : Space, ‖z‖ < 32 → flatRead Φ w z = birthField z)
    (hheight : ∀ z : Space, ‖z‖ < 32 → f (Φ.symm z) = a * height 1 (-1) 0 z) :
    ascendingTrace w f (Φ.symm (axisPoint 1)) = Φ.symm '' lowerOval := by
  have hmem : ∀ {z : Space}, ‖z‖ ≤ 32 → z ∈ Φ.target := fun hz =>
    hball (mem_closedBall_zero_iff.2 hz)
  have hax : ‖axisPoint 1‖ < 4 := by
    have h : ‖axisPoint 1‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum]
      simp [axisPoint]
    nlinarith [norm_nonneg (axisPoint 1)]
  ext q
  constructor
  · rintro ⟨-, hq0, c, hc, rfl, hct⟩
    set U : Set M := Φ.source ∩ Φ ⁻¹' ball 0 4
    have hU : IsOpen U :=
      Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source isOpen_ball
    have hpU : Φ.symm (axisPoint 1) ∈ U := by
      have h := hmem (hax.le.trans (by norm_num))
      refine ⟨Φ.map_target' h, ?_⟩
      rw [mem_preimage, show Φ (Φ.symm (axisPoint 1)) = axisPoint 1 from Φ.right_inv' h]
      exact mem_ball_zero_iff.2 hax
    have hgm := monotoneOn_height hf hmono hc
    -- the part of the orbit in the small ball stays in a smaller one
    have hgood : ∀ T ≤ 0, (∀ t < T, c t ∈ U) →
        ∀ t < T, Φ (c t) 2 = 0 ∧ 0 ≤ Φ (c t) 0 ∧ ‖Φ (c t)‖ < 3 := by
      intro T hT hin
      have hz : ∀ t < T, HasDerivAt (fun s => Φ (c s)) (birthField (Φ (c t))) t := fun t ht => by
        obtain ⟨hs, hb⟩ := hin t ht
        have h1 := (hc.isMIntegralCurveAt (Iic_mem_nhds (ht.trans_le hT))).hasMFDerivAt
        have h2 := HasMFDerivAt.comp t (Φ.mdifferentiableAt (by simp) hs).hasMFDerivAt h1
        have h3 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := Space)
          (hasMFDerivAt_iff_hasFDerivAt.1 h2)
        refine h3.congr_deriv ?_
        show mfderiv (𝓡∂ 3) (𝓡 3) Φ (c t) ((1 : ℝ) • w (c t)) = _
        rw [one_smul, ← flatRead_apply w hs]
        exact hread _ ((mem_ball_zero_iff.1 hb).trans (by norm_num))
      have hplane : ∀ t < T, Φ (c t) 2 = 0 := fun t ht =>
        apply_two_eq_zero_of_backward (C := 4) hz
          (fun s hs => (mem_ball_zero_iff.1 (hin s hs).2).le) ht
      have hle : ∀ t < T, Φ (c t) 0 ^ 3 / 3 - Φ (c t) 0 + Φ (c t) 1 ^ 2 ≤ 0 := fun t ht => by
        obtain ⟨hs, hb⟩ := hin t ht
        have hn : ‖Φ (c t)‖ < 32 := (mem_ball_zero_iff.1 hb).trans (by norm_num)
        have h1 := hgm (ht.le.trans hT) self_mem_Iic (ht.le.trans hT)
        have h2 := hheight _ hn
        rw [show Φ.symm (Φ (c t)) = c t from Φ.left_inv' hs, height_eq_of_norm_le hn.le,
          hplane t ht] at h2
        simp only [hq0, h2] at h1
        have h3 := nonpos_of_mul_nonpos_right h1 ha
        simpa using h3
      intro t ht
      have hu : -1 < Φ (c t) 0 := by
        by_contra! hu
        obtain ⟨t₁, ht₁⟩ := ((Φ.contMDiffOn.continuousOn.continuousAt
          (Φ.open_source.mem_nhds hpU.1)).tendsto.comp hct).eventually
          (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.continuousAt.eventually
            (eventually_gt_nhds (show (0 : ℝ) < (Φ (Φ.symm (axisPoint 1))) 0 by
              rw [show Φ (Φ.symm (axisPoint 1)) = axisPoint 1 from
                Φ.right_inv' (hmem (hax.le.trans (by norm_num)))]
              simp [axisPoint])))) |>.and (eventually_le_atBot t) |>.exists
        obtain ⟨hpos, ht₁t⟩ := ht₁
        have hcont : ContinuousOn (fun s => Φ (c s) 0) (Icc t₁ t) :=
          (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp_continuousOn
            fun s hs => (hz s (hs.2.trans_lt ht)).continuousAt.continuousWithinAt
        obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc' ht₁t hcont
          (show (-1 : ℝ) ∈ Icc (Φ (c t) 0) (Φ (c t₁) 0) from
            ⟨hu, le_trans (by norm_num) (le_of_lt hpos)⟩)
        have h := hle s (hs.2.trans_lt ht)
        simp only [hs1] at h
        nlinarith [sq_nonneg (Φ (c s) 1)]
      exact ⟨hplane t ht, norm_lt_of_planar (hplane t ht) hu (hle t ht)⟩
    -- a limit of such points is in the small ball
    have hclose : ∀ T ≤ 0, (∀ t < T, c t ∈ U) →
        c T ∈ U ∧ Φ (c T) 2 = 0 ∧ 0 ≤ Φ (c T) 0 := by
      intro T hT hin
      set S : Set Space := {z | ‖z‖ ≤ 3 ∧ z 2 = 0 ∧ 0 ≤ z 0}
      have hS : IsCompact S := (isCompact_closedBall (0 : Space) 3).of_isClosed_subset
        ((isClosed_le continuous_norm continuous_const).inter
          ((isClosed_eq ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous)
            continuous_const).inter (isClosed_le continuous_const
              ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous))))
        fun z hz => mem_closedBall_zero_iff.2 hz.1
      have hSt : S ⊆ Φ.target := fun z hz => hmem (hz.1.trans (by norm_num))
      have hcl : IsClosed (Φ.symm '' S) :=
        (hS.image_of_continuousOn (Φ.symm.contMDiffOn.continuousOn.mono hSt)).isClosed
      obtain ⟨z, hz, hzc⟩ : c T ∈ Φ.symm '' S :=
        hcl.mem_of_tendsto ((hc.continuousOn T hT).mono (s := Iio T) fun t ht =>
          (mem_Iio.1 ht).le.trans hT)
          (eventually_nhdsWithin_of_forall fun t (ht : t < T) => by
            obtain ⟨h2, h0, h3⟩ := hgood T hT hin t ht
            exact ⟨_, ⟨h3.le, h2, h0⟩, Φ.left_inv' (hin t ht).1⟩)
      have e : Φ (c T) = z := by rw [← hzc]; exact Φ.right_inv' (hSt hz)
      refine ⟨⟨hzc ▸ Φ.map_target' (hSt hz), ?_⟩, e ▸ hz.2.1, e ▸ hz.2.2⟩
      rw [mem_preimage, e]
      exact mem_ball_zero_iff.2 (hz.1.trans_lt (by norm_num))
    have hall : ∀ t ≤ 0, c t ∈ U := by
      by_contra! hB
      set B := Iic (0 : ℝ) ∩ c ⁻¹' Uᶜ
      have hBne : B.Nonempty := let ⟨t, h1, h2⟩ := hB; ⟨t, h1, h2⟩
      have hBc : IsClosed B :=
        hc.continuousOn.preimage_isClosed_of_isClosed isClosed_Iic hU.isClosed_compl
      obtain ⟨T, hT⟩ := eventually_atBot.1 (hct.eventually (hU.mem_nhds hpU))
      have hBb : BddBelow B := ⟨T, fun t ht => le_of_not_ge fun hle => ht.2 (hT t hle)⟩
      obtain ⟨hm0, hm⟩ := hBc.csInf_mem hBne hBb
      exact hm (hclose _ hm0 fun t ht => by_contra fun hn =>
        (csInf_le hBb ⟨ht.le.trans hm0, hn⟩).not_gt ht).1
    obtain ⟨⟨hs, hb⟩, h2, h0⟩ := hclose 0 le_rfl fun t ht => hall t ht.le
    refine ⟨Φ (c 0), ⟨h2, h0, ?_⟩, Φ.left_inv' hs⟩
    have hn : ‖Φ (c 0)‖ < 32 := (mem_ball_zero_iff.1 hb).trans (by norm_num)
    have h := hheight _ hn
    rw [show Φ.symm (Φ (c 0)) = c 0 from Φ.left_inv' hs, hq0, height_eq_of_norm_le hn.le, h2,
      zero_eq_mul] at h
    have h' := h.resolve_left ha.ne'
    linarith
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨z, hz0, hzc, hz, hzlim⟩ := exists_orbit_of_mem_lowerOval hp
    have hn : ‖p‖ < 32 := (norm_le_of_mem_lowerOval hp).trans_lt (by norm_num)
    refine ⟨isInteriorPoint_of_mem_flat_source (Φ.map_target' (hmem hn.le)),
      by rw [hheight p hn, height_of_mem_lowerOval hp, mul_zero], Φ.symm ∘ z, fun t ht => ?_,
      by rw [comp_apply, hz0], (Φ.symm.contMDiffOn.continuousOn.continuousAt
        (Φ.open_target.mem_nhds (hmem (hax.le.trans (by norm_num))))).tendsto.comp hzlim⟩
    obtain ⟨hd, hzn⟩ := hz t ht
    have hzt := hmem hzn.le
    have h1 := (Φ.symm.mdifferentiableAt (by simp) hzt).hasMFDerivAt.comp_hasMFDerivWithinAt t
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
        (hd.hasDerivWithinAt (s := Iic 0)).hasFDerivWithinAt)
    refine h1.congr_mfderiv ?_
    ext
    show mfderiv (𝓡 3) (𝓡∂ 3) Φ.symm (z t) ((1 : ℝ) • birthField (z t)) =
      (1 : ℝ) • w (Φ.symm (z t))
    rw [one_smul, one_smul, ← hread _ hzn]
    have h := mfderiv_symm_comp_flat (show Φ.symm (z t) ∈ Φ.source from Φ.map_target' hzt)
      (w (Φ.symm (z t)))
    rwa [show Φ (Φ.symm (z t)) = z t from Φ.right_inv' hzt] at h

end Sutured.Moves

end
