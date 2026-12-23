/-
An isotopy of the boundary of a cone laid out in a collar outside it.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Ends

/-!
# The collar of a cone

In the coordinates along its finger a cone is the unit ball of a gauge about a point just above
its bottom.  Spread below the bottom, the verticals under the bottom become rays from that point,
so an isotopy of the boundary laid out along the rays is a motion of space that keeps the cone and
moves a vertical under the bottom only along the heights at which it is, in the bottom.

## Main definitions

* `Canon.CraneYetter.coneGauge`: the gauge;
* `Canon.CraneYetter.coneSpread`: the spreading below the bottom;
* `Canon.CraneYetter.collarTime`: the time of the isotopy at a gauge.

## Main results

* `Canon.CraneYetter.exists_collarMove`: the motion.
-/

open Set Filter Topology

noncomputable section

namespace Canon.CraneYetter

/-- The middle of the gauge of a cone. -/
def coneMiddle : ℂ × ℝ := (0, -(7 / 8))

/-- The gauge about its middle whose unit ball is the cone. -/
def coneGauge (v : ℂ × ℝ) : ℝ := max (-(8 * v.2)) (8 / 3 * (‖v.1‖ + v.2))

/-- The time of an isotopy at a gauge: one up to the cone, none from half as far again. -/
def collarTime (r : ℝ) : ℝ := unitClamp (3 - 2 * r)

theorem coneGauge_smul {t : ℝ} (ht : 0 ≤ t) (v : ℂ × ℝ) :
    coneGauge (t • v) = t * coneGauge v := by
  simp only [coneGauge, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg ht]
  rw [mul_max_of_nonneg _ _ ht]
  congr 1 <;> ring

theorem coneGauge_nonneg (v : ℂ × ℝ) : 0 ≤ coneGauge v := by
  rcases le_total v.2 0 with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith [norm_nonneg v.1])

theorem coneGauge_eq_zero {v : ℂ × ℝ} (h : coneGauge v = 0) : v = 0 := by
  have h1 := (le_max_left (-(8 * v.2)) (8 / 3 * (‖v.1‖ + v.2))).trans h.le
  have h2 := (le_max_right (-(8 * v.2)) (8 / 3 * (‖v.1‖ + v.2))).trans h.le
  have h3 := norm_nonneg v.1
  exact Prod.ext (norm_eq_zero.1 (by linarith)) (show v.2 = 0 by linarith)

theorem continuous_coneGauge : Continuous coneGauge := by unfold coneGauge; fun_prop

/-- The gauge on the cone and on its boundary. -/
theorem coneGauge_iff (x : ℂ × ℝ) :
    (x ∈ openConeModel false ↔ coneGauge (x - coneMiddle) < 1) ∧
      (x ∈ coneBoundaryModel false ↔ coneGauge (x - coneMiddle) = 1) := by
  simp only [openConeModel, coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq, coneGauge,
    coneMiddle, Prod.fst_sub, Prod.snd_sub, sub_zero, max_lt_iff, neg_mul, one_mul]
  refine ⟨⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩,
    ⟨fun ⟨a, b, c⟩ => ?_, fun h => ⟨?_, ?_, ?_⟩⟩⟩
  · refine le_antisymm (max_le (by linarith) (by linarith)) ?_
    rcases c with c | c
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  · linarith [(le_max_right (-(8 * (x.2 - -(7 / 8)))) (8 / 3 * (‖x.1‖ + (x.2 - -(7 / 8))))).trans
      h.le]
  · linarith [(le_max_left (-(8 * (x.2 - -(7 / 8)))) (8 / 3 * (‖x.1‖ + (x.2 - -(7 / 8))))).trans
      h.le]
  · rcases max_choice (-(8 * (x.2 - -(7 / 8)))) (8 / 3 * (‖x.1‖ + (x.2 - -(7 / 8)))) with c | c <;>
      rw [c] at h
    · exact .inr (by linarith)
    · exact .inl (by linarith)

/-- Spreading below the bottom of the cone. -/
def coneSpread : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun x := ((1 + 8 * max 0 (-1 - x.2)) • x.1, x.2)
  invFun x := ((1 + 8 * max 0 (-1 - x.2))⁻¹ • x.1, x.2)
  left_inv x := Prod.ext (inv_smul_smul₀ (by positivity) _) rfl
  right_inv x := Prod.ext (smul_inv_smul₀ (by positivity) _) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := ((((continuous_const.add (continuous_const.mul (continuous_const.max
    (continuous_const.sub continuous_snd)))).inv₀ fun (x : ℂ × ℝ) =>
      (by positivity : (1 + 8 * max 0 (-1 - x.2) : ℝ) ≠ 0)).smul
      continuous_fst).prodMk continuous_snd)

theorem coneSpread_of_le {x : ℂ × ℝ} (h : -1 ≤ x.2) : coneSpread x = x := by
  show ((1 + 8 * max 0 (-1 - x.2)) • x.1, x.2) = x
  rw [max_eq_left (by linarith), mul_zero, add_zero, one_smul]

/-- The point of the boundary on the ray of a point. -/
private def coneRay (x : ℂ × ℝ) : ℂ × ℝ :=
  coneMiddle + (coneGauge (x - coneMiddle))⁻¹ • (x - coneMiddle)

/-- An isotopy laid out along the rays. -/
private def rayMove (H : ℝ → ℂ × ℝ → ℂ × ℝ) (x : ℂ × ℝ) : ℂ × ℝ :=
  coneMiddle + coneGauge (x - coneMiddle) •
    (H (collarTime (coneGauge (x - coneMiddle))) (coneRay x) - coneMiddle)

private theorem coneRay_mem {x : ℂ × ℝ} (h : coneGauge (x - coneMiddle) ≠ 0) :
    coneRay x ∈ coneBoundaryModel false := by
  rw [(coneGauge_iff _).2, coneRay, add_sub_cancel_left,
    coneGauge_smul (inv_nonneg.2 (coneGauge_nonneg _)), inv_mul_cancel₀ h]

private theorem gauge_rayMove {H : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hH : ∀ t, MapsTo (H t) (coneBoundaryModel false) (coneBoundaryModel false)) (x : ℂ × ℝ) :
    coneGauge (rayMove H x - coneMiddle) = coneGauge (x - coneMiddle) := by
  rw [rayMove, add_sub_cancel_left, coneGauge_smul (coneGauge_nonneg _)]
  rcases eq_or_ne (coneGauge (x - coneMiddle)) 0 with h | h
  · rw [h, zero_mul]
  · rw [(coneGauge_iff _).2.1 (hH _ (coneRay_mem h)), mul_one]

private theorem rayMove_rayMove {H H' : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hH : ∀ t, MapsTo (H t) (coneBoundaryModel false) (coneBoundaryModel false))
    (hinv : ∀ t, LeftInvOn (H' t) (H t) (coneBoundaryModel false)) (x : ℂ × ℝ) :
    rayMove H' (rayMove H x) = x := by
  rcases eq_or_ne (coneGauge (x - coneMiddle)) 0 with h | h
  · rw [sub_eq_zero.1 (coneGauge_eq_zero h)]
    simp [rayMove, coneGauge]
  have e : coneRay (rayMove H x) = H (collarTime (coneGauge (x - coneMiddle))) (coneRay x) := by
    rw [coneRay, gauge_rayMove hH, rayMove, add_sub_cancel_left, inv_smul_smul₀ h,
      add_sub_cancel]
  conv_lhs => rw [rayMove, gauge_rayMove hH, e, hinv _ (coneRay_mem h)]
  rw [coneRay, add_sub_cancel_left, smul_inv_smul₀ h, add_sub_cancel]

private theorem continuous_rayMove {H : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hH : ∀ t, MapsTo (H t) (coneBoundaryModel false) (coneBoundaryModel false))
    (hc : ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false)) :
    Continuous (rayMove H) := by
  have hg : Continuous fun x : ℂ × ℝ => coneGauge (x - coneMiddle) :=
    continuous_coneGauge.comp (continuous_id.sub continuous_const)
  refine continuous_iff_continuousAt.2 fun a => ?_
  rcases eq_or_ne (coneGauge (a - coneMiddle)) 0 with h | h
  · have ha : rayMove H a = coneMiddle := by simp [rayMove, h]
    rw [ContinuousAt, ha]
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h0 : Tendsto (fun x : ℂ × ℝ => coneGauge (x - coneMiddle)) (𝓝 a) (𝓝 0) := by
      simpa [h] using hg.continuousAt.tendsto (x := a)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h0
    rw [rayMove, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (coneGauge_nonneg _)]
    rcases eq_or_ne (coneGauge (x - coneMiddle)) 0 with hx | hx
    · rw [hx, zero_mul]
    refine mul_le_of_le_one_right (coneGauge_nonneg _) ?_
    obtain ⟨h1, h2, -⟩ := hH (collarTime (coneGauge (x - coneMiddle))) (coneRay_mem hx)
    simp only [sideSign, cond_false, neg_mul, one_mul] at h1 h2
    generalize H (collarTime (coneGauge (x - coneMiddle))) (coneRay x) = w at h1 h2 ⊢
    have := norm_nonneg w.1
    rw [Prod.norm_def, max_le_iff]
    simp only [coneMiddle, Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hU : IsOpen {x : ℂ × ℝ | coneGauge (x - coneMiddle) ≠ 0} :=
      isOpen_ne_fun hg continuous_const
    have hray : ContinuousOn coneRay {x : ℂ × ℝ | coneGauge (x - coneMiddle) ≠ 0} :=
      continuousOn_const.add ((hg.continuousOn.inv₀ fun _ hx => hx).smul
        (continuous_id.sub continuous_const).continuousOn)
    have ht : Continuous fun x : ℂ × ℝ => collarTime (coneGauge (x - coneMiddle)) := by
      simp only [collarTime]; exact continuous_unitClamp.comp (by fun_prop)
    exact (continuousOn_const.add (hg.continuousOn.smul ((hc.comp (ht.continuousOn.prodMk hray)
      fun x hx => ⟨mem_univ _, coneRay_mem hx⟩).sub continuousOn_const))).continuousAt
        (hU.mem_nhds h)

/-- **The motion in the collar.**  An isotopy of the boundary of a cone from the identity gives a
motion that keeps the cone, is the end of the isotopy on its boundary, moves a point under the
bottom as the isotopy at its depth moves the point of the bottom above it, and nothing outside a
small neighbourhood. -/
theorem exists_collarMove {H H' : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hH : ∀ t, MapsTo (H t) (coneBoundaryModel false) (coneBoundaryModel false))
    (hH' : ∀ t, MapsTo (H' t) (coneBoundaryModel false) (coneBoundaryModel false))
    (hleft : ∀ t, LeftInvOn (H' t) (H t) (coneBoundaryModel false))
    (hright : ∀ t, LeftInvOn (H t) (H' t) (coneBoundaryModel false))
    (hc : ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false))
    (hc' : ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false))
    (h0 : ∀ x ∈ coneBoundaryModel false, H 0 x = x) :
    ∃ Φ : ℂ × ℝ ≃ₜ ℂ × ℝ,
      (Φ '' openConeModel false = openConeModel false ∧
        Φ '' coneBoundaryModel false = coneBoundaryModel false) ∧
      (∀ x ∈ coneBoundaryModel false, Φ x = H 1 x) ∧
      (∀ x : ℂ × ℝ, 3 / 4 ≤ ‖x.1‖ ∨ -(5 / 16) ≤ x.2 ∨ x.2 ≤ -(17 / 16) → Φ x = x) ∧
      ∀ (z z' : ℂ) (h : ℝ), ‖z‖ ≤ 1 / 2 → h ≤ -1 →
        H (collarTime (-(8 * h) - 7)) (z, -1) = (z', -1) → Φ (z, h) = (z', h) := by
  let T : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := rayMove H
      invFun := rayMove H'
      left_inv := rayMove_rayMove hH hleft
      right_inv := rayMove_rayMove hH' hright
      continuous_toFun := continuous_rayMove hH hc
      continuous_invFun := continuous_rayMove hH' hc' }
  set Φ := (coneSpread.trans T).trans coneSpread.symm
  have hΦ : ∀ x, Φ x = coneSpread.symm (rayMove H (coneSpread x)) := fun _ => rfl
  have hfix : ∀ x, 3 / 2 ≤ coneGauge (coneSpread x - coneMiddle) → Φ x = x := fun x h => by
    have hne : coneGauge (coneSpread x - coneMiddle) ≠ 0 := by linarith
    rw [hΦ, rayMove, collarTime, show unitClamp (3 - 2 * coneGauge (coneSpread x - coneMiddle)) = 0
      from max_eq_left ((min_le_right _ _).trans (by linarith)), h0 _ (coneRay_mem hne), coneRay,
      add_sub_cancel_left, smul_inv_smul₀ hne, add_sub_cancel, Homeomorph.symm_apply_apply]
  have hlow : ∀ y : ℂ × ℝ, coneGauge (y - coneMiddle) ≤ 1 → coneSpread y = y := fun y h =>
    coneSpread_of_le (by
      have := (le_max_left (-(8 * (y - coneMiddle).2)) _).trans h
      simp [coneMiddle] at this
      linarith)
  have hsame : ∀ x : ℂ × ℝ, coneGauge (coneSpread x - coneMiddle) ≤ 1 →
      Φ x = rayMove H x ∧ coneSpread x = x := fun x h => by
    have hx : coneSpread x = x := by
      refine coneSpread_of_le ?_
      have := (le_max_left (-(8 * (coneSpread x - coneMiddle).2)) _).trans h
      simp [coneMiddle, coneSpread] at this
      linarith
    refine ⟨?_, hx⟩
    rw [hΦ, hx, Homeomorph.symm_apply_eq, hlow _ (by rw [gauge_rayMove hH, ← hx]; exact h)]
  have hcone : ∀ s : Set ℝ, s ⊆ Iic 1 →
      Φ '' {x | coneGauge (x - coneMiddle) ∈ s} = {x | coneGauge (x - coneMiddle) ∈ s} := by
    intro s hs
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
    · obtain ⟨e, -⟩ := hsame x (by rw [hlow x (hs hx)]; exact hs hx)
      simpa [e, gauge_rayMove hH] using hx
    · refine ⟨rayMove H' y, by simpa [gauge_rayMove hH'] using hy, ?_⟩
      obtain ⟨e, -⟩ := hsame (rayMove H' y) (by
        rw [hlow _ (by rw [gauge_rayMove hH']; exact hs hy), gauge_rayMove hH']; exact hs hy)
      rw [e, rayMove_rayMove hH' hright]
  refine ⟨Φ, ⟨?_, ?_⟩, fun x hx => ?_, fun x hx => hfix x ?_, fun z z' h hz hh e => ?_⟩
  · simpa only [← (coneGauge_iff _).1, Iio, mem_ofPred_eq, ofPred_mem_eq] using
      hcone (Iio 1) Iio_subset_Iic_self
  · simpa only [← (coneGauge_iff _).2, mem_singleton_iff, ofPred_mem_eq] using
      hcone {1} (singleton_subset_iff.2 self_mem_Iic)
  · have h1 := (coneGauge_iff x).2.1 hx
    obtain ⟨e, -⟩ := hsame x (by rw [hlow x h1.le, h1])
    rw [e, rayMove, h1, one_smul, add_sub_cancel, coneRay, h1, inv_one, one_smul, add_sub_cancel,
      collarTime, show unitClamp (3 - 2 * 1) = 1 by norm_num [unitClamp]]
  · have hs : ‖x.1‖ ≤ ‖(coneSpread x).1‖ := by
      show _ ≤ ‖(1 + 8 * max 0 (-1 - x.2)) • x.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [le_max_left 0 (-1 - x.2)])
    have e2 : (coneSpread x).2 = x.2 := rfl
    have l := le_max_left (-(8 * ((coneSpread x).2 + 7 / 8)))
      (8 / 3 * (‖(coneSpread x).1‖ + ((coneSpread x).2 + 7 / 8)))
    have r := le_max_right (-(8 * ((coneSpread x).2 + 7 / 8)))
      (8 / 3 * (‖(coneSpread x).1‖ + ((coneSpread x).2 + 7 / 8)))
    have eg : coneGauge (coneSpread x - coneMiddle) = max (-(8 * ((coneSpread x).2 + 7 / 8)))
        (8 / 3 * (‖(coneSpread x).1‖ + ((coneSpread x).2 + 7 / 8))) := by
      simp [coneGauge, coneMiddle]
    have := norm_nonneg x.1
    rw [eg]
    by_contra! hlt
    rw [max_lt_iff, e2] at hlt
    rcases hx with h | h | h <;> linarith
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = -(8 * h) - 7 := ⟨_, rfl⟩
    have hrpos : 0 < r := by rw [hr]; linarith
    have hspread : ∀ u : ℂ, coneSpread (u, h) = (r • u, h) := fun u => by
      show ((1 + 8 * max 0 (-1 - h)) • u, h) = _
      rw [max_eq_right (by linarith), hr]
      ring_nf
    have hg : coneGauge ((r • z, h) - coneMiddle) = r := by
      simp only [coneGauge, coneMiddle, Prod.fst_sub, Prod.snd_sub, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_of_pos hrpos]
      rw [max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left hz hrpos.le]), hr]
      ring
    have hray : coneRay (r • z, h) = (z, -1) := by
      rw [coneRay, hg]
      refine Prod.ext (by
        simp [coneMiddle, hrpos.ne']) ?_
      simp [coneMiddle]
      field_simp
      linarith
    rw [hΦ, Homeomorph.symm_apply_eq, hspread, hspread, rayMove, hg, hray, hr, e, ← hr]
    refine Prod.ext (by simp [coneMiddle]) ?_
    simp [coneMiddle]
    linarith

end Canon.CraneYetter

end
