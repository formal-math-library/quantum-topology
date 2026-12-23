/-
One motion for the shapes of all crossings of a region.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingShape

/-!
# The screens of the crossings of a region

For a small width one motion near the centres gives every small enough turning of a crossing of
the region its shape.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_crossingScreens`: the motion.
-/

open Set Filter Function Topology Metric RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- **All screens of a region given the shape of a crossing by one motion**, for each small width
and then each small radius of the turnings. -/
theorem eventually_exists_crossingScreens (g : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ m : ℝ, 0 < m ∧ m ≤ w ∧
      ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ)),
        ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact S ∧
        S ⊆ ⋃ x : RegionIndex g, ball (crossingCentre x) w ∧
        (∀ y, G 0 y = y) ∧ (∀ t, ∀ y ∉ S, G t y = y) ∧ (∀ t, Injective (G t)) ∧
        (∀ t y, 0 < det3 (fderiv ℝ (G t) y (1, 0, 0)) (fderiv ℝ (G t) y (0, 1, 0))
          (fderiv ℝ (G t) y (0, 0, 1))) ∧
        (∀ t y, ‖G t y - y‖ ≤ 1 / 32) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (x : RegionIndex g) (lam : ℝ) (R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
          IsUprightTwist (regionAbove x) x.isLeft K r lam R →
            IsCrossingShape x K w m lam (G 1) R := by
  have hlim : ∀ a b : ℝ, 0 < b → ∀ᶠ u in 𝓝[>] (0 : ℝ), a * u < b := fun a b hb =>
    ((continuous_const.mul continuous_id).continuousAt.eventually
      (eventually_lt_nhds (by simpa using hb))).filter_mono nhdsWithin_le_nhds
  have hβ : ∀ x : RegionIndex g, 0 < |raySlope x| := fun x => abs_pos.2 fun h0 => by
    simpa [h0] using (raySlope_pos x).1
  have hseen : ∀ (x : RegionIndex g) (j : Fin 4), ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∀ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, ‖L - crossingLinear x‖ ≤ e →
        IsSeen (L (layerScreen (regionAbove x) (rayDir j)))
          (L (layerScreen (regionAbove x) (faceFraming j))) := fun x j => by
    set v := layerScreen (regionAbove x) (rayDir j)
    set ν := layerScreen (regionAbove x) (faceFraming j)
    have h0 : IsSeen (crossingLinear x v) (crossingLinear x ν) := by
      refine IsSeen.map (IsSeen.of_poleChart (i := x.isLeft) (K := K) ?_) (crossingLinear x)
        (κ := 1 / 16) (by norm_num) (by simp [crossingLinear_apply]) fun u hu => ?_
      · rw [isSeen_iff]
        obtain ⟨h₁, h₂⟩ := ray_toViewer (regionAbove x) x.isLeft (K := K) j
        exact ⟨h₁, fun c hc => h₂ c hc⟩
      · simp only [crossingLinear_apply, Prod.mk_eq_zero, mul_eq_zero] at hu
        exact Prod.ext (hu.1.resolve_left (abs_pos.1 (hβ x))) hu.2
    have hc : Continuous fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => (L v, L ν) :=
      (continuous_id.clm_apply continuous_const).prodMk (continuous_id.clm_apply continuous_const)
    obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      ((isOpen_setOf_isSeen.preimage hc).mem_nhds (x := crossingLinear x) h0)
    filter_upwards [hlim 1 δ hδ] with e he L hL
    exact hsub (mem_closedBall_iff_norm.2 (hL.trans (by linarith)))
  have hsmall : ∀ x : RegionIndex g, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      e * (1 + |staggerSlope x K|) ≤ 1 / 32 ∧
        32 * (K + 1) * (e * (1 + |staggerSlope x K|)) ≤ |raySlope x| := fun x => by
    filter_upwards [hlim (1 + |staggerSlope x K|) (1 / 32) (by norm_num),
      hlim (32 * (K + 1) * (1 + |staggerSlope x K|)) _ (hβ x)] with e h₁ h₂
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  obtain ⟨e, ⟨hse, hsm, he32⟩, he⟩ := (((eventually_all.2 fun x : RegionIndex g =>
    eventually_all.2 (hseen x)).and ((eventually_all.2 hsmall).and
      (hlim 1 (1 / 32) (by norm_num)))).and
      self_mem_nhdsWithin).exists
  obtain ⟨R₁, hR₁, hR30, hG⟩ := exists_crossingLinearised g (mem_Ioi.1 he)
  obtain ⟨C₀, hC₀, hchart⟩ := exists_bound_poleChart K
  obtain ⟨C, hC, htw⟩ := exists_twistRadius hK
  set B := 1 + ∑ x : RegionIndex g, |raySlope x|
  have hB : ∀ x : RegionIndex g, |raySlope x| ≤ B ∧ 1 ≤ B := fun x => by
    have h₁ := Finset.single_le_sum (fun z _ => abs_nonneg (raySlope z)) (Finset.mem_univ x)
    have h₂ : 0 ≤ ∑ z : RegionIndex g, |raySlope z| := Finset.sum_nonneg fun z _ => abs_nonneg _
    exact ⟨by simp only [B]; linarith, by simp only [B]; linarith⟩
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => abs_nonneg _)
  filter_upwards [hlim 200 1 one_pos, hlim 4 R₁ hR₁,
    eventually_all.2 fun x : RegionIndex g => (hlim 96 _ (hβ x)).and
      (hlim 8 _ (mul_pos (hβ x) hR₁)), self_mem_nhdsWithin]
    with w h200 h4 hwx (hw : 0 < w)
  have hm : 0 < w / (4 * B) := by positivity
  obtain ⟨ρ, ⟨⟨G, S, hGs, hSc, hSw, hz, hid, hi, hdet, hmove, haff, hnear⟩, hρR⟩, hρ⟩ :=
    (((hG w hw).and (hlim 1 R₁ hR₁)).and self_mem_nhdsWithin).exists
  refine ⟨w / (4 * B), hm, div_le_self hw.le (by linarith), G, S, hGs, hSc, hSw, hz, hid, hi, hdet,
    fun t y => (hmove t y).trans (by linarith [he32]), ?_⟩
  set D := C + 6 * C₀ ^ 2 + 3 * C₀ + 1
  have hD : 0 < D := by positivity
  filter_upwards [eventually_all.2 fun x : RegionIndex g =>
      (hlim (8 * (K + 1) * (1 + |raySlope x|) * D) _ hm).and
        (hlim (8 * (1 + |raySlope x|) * D) w hw),
    hlim (64 * (K + 1) * D) ρ hρ, self_mem_nhdsWithin] with r hrx hrρ (hr : 0 < r) x lam R hR
  have hchart' := hchart (regionAbove x) x.isLeft
  have hF : IsCrossingFit x K e R₁ w (w / (4 * B)) ρ (G 1) :=
    { one_le_K := hK
      e_pos := he
      small := hsm x
      isSeen := fun j => hse x j
      width := ⟨hw, h200.le, (hwx x).1.le, h4, (hwx x).2⟩
      bound := ⟨hm, by
        rw [div_eq_mul_inv, show 4 * (w * (4 * B)⁻¹) * |raySlope x| = w * (|raySlope x| / B) by
          field_simp]
        exact mul_le_of_le_one_right hw.le ((div_le_one (by linarith)).2 (hB x).1)⟩
      ball := ⟨hρ, by linarith [hρR], hR30⟩
      smooth := hGs.comp (contDiff_const.prodMk contDiff_id)
      affine := haff x
      near := hnear x
      outside := fun y hy => by
        refine eventually_of_mem (hSc.isClosed.isOpen_compl.mem_nhds fun hyS => ?_)
          fun z hz => hid 1 z hz
        obtain ⟨x', hx'⟩ := mem_iUnion.1 (hSw hyS)
        have h := ((norm_snd_le _).trans (norm_snd_le _)).trans_lt (mem_ball_iff_norm.1 hx')
        simp only [Prod.snd_sub, crossingCentre, sub_zero, Real.norm_eq_abs] at h
        exact (hy.trans h).false }
  have hD₁ : C * r ≤ D * r := mul_le_mul_of_nonneg_right (by simp only [D]; nlinarith) hr.le
  refine hF.isCrossingShape hR (s := D * r) ?_ (fun p hp => ?_) ?_ fun j t ht => ?_
  · exact ⟨by linarith only [(hrx x).1], by linarith only [(hrx x).2], by linarith only [hrρ]⟩
  · exact (norm_le_of_coupon hR.toIsCrossingTwist hK hchart' hC₀.le hp).trans
      (mul_le_mul_of_nonneg_right (by simp only [D]; linarith) hr.le)
  · exact (lam_le hR.toIsCrossingTwist hK (fun q => (hchart' q).2) hC₀.le).trans
      (mul_le_mul_of_nonneg_right (by simp only [D]; nlinarith) hr.le)
  · exact ((htw hR.toIsCrossingTwist hr).2 j t ht).imp (fun h => h.trans hD₁) id

end FurtherProofs.Orbifold

end
