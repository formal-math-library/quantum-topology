import Canon.Bridge.Proofs.Skein.Ribbon.HeightMaps
import Canon.Bridge.Proofs.Skein.Ribbon.TurningGraph

/-!
# The two arms at a turning point

Near a turning point a strand is the image of a smooth graph over the horizontal coordinate, on
either side of which the height is monotone. A translation of the horizontal coordinate near the
turning point and a change of height further away fit together to a monotone map of the heights
along each arm.

## Main definitions

* `RibbonSkein.OtherBridge.IsTurn`: two arms as one graph over the horizontal coordinate.

## Main results

* `RibbonSkein.OtherBridge.exists_arm_map`: the map of heights along an arm.
* `RibbonSkein.OtherBridge.IsTurn.exists_arm_changes`: the changes of height of both arms.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace RibbonSkein.OtherBridge

/-- **Heights along an arm.** A reparametrisation from the turning value up to a point and a
change of height from before this point on give one increasing bijection of the heights of the
arm onto those of its image. -/
theorem exists_arm_map {σ m m' f ε₀ ε : ℝ} {h k g₀ : ℝ → ℝ} (hσ : σ ≠ 0) (h0ε : 0 ≤ ε₀)
    (hεε : ε₀ ≤ ε)
    (hh : ContinuousOn h (Icc 0 ε)) (hk : ContinuousOn k (Icc 0 ε))
    (hh' : StrictMonoOn (fun t => σ * h t) (Icc 0 ε))
    (hk' : StrictMonoOn (fun t => σ * k t) (Icc 0 ε)) (hh0 : h 0 = m) (hk0 : k 0 = m')
    (hg : Continuous g₀) (hg' : ∀ u v, σ * u < σ * v → σ * g₀ u < σ * g₀ v)
    (hagree : ∀ t ∈ Icc ε₀ ε, g₀ (h t) = k t) (hfar : σ * h ε₀ ≤ σ * f) :
    ∃ G : ℝ → ℝ, (∀ t ∈ Icc 0 ε, G (h t) = k t) ∧
      (∀ u, σ * h ε₀ ≤ σ * u → G u = g₀ u) ∧
      (∀ u v, σ * m ≤ σ * u → σ * u < σ * v → σ * G u < σ * G v) ∧
      ∀ w, σ * m' ≤ σ * w → σ * w ≤ σ * g₀ f →
        ∃ u, σ * m ≤ σ * u ∧ σ * u ≤ σ * f ∧ G u = w := by
  classical
  set inv : ℝ → ℝ := invFunOn h (Icc 0 ε)
  set G : ℝ → ℝ := fun u => if σ * u < σ * h ε₀ then k (inv u) else g₀ u
  have hI0 : ε₀ ∈ Icc (0 : ℝ) ε := ⟨h0ε, hεε⟩
  have hhinj : InjOn h (Icc 0 ε) := fun s hs t ht e => hh'.injOn hs ht (congrArg (σ * ·) e)
  have hz0 : (0 : ℝ) ∈ Icc (0 : ℝ) ε := left_mem_Icc.2 (h0ε.trans hεε)
  have hlow : ∀ u, σ * m ≤ σ * u → σ * u < σ * h ε₀ → ∃ t ∈ Ico 0 ε₀, h t = u := by
    intro u hu hu'
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc h0ε
      (continuousOn_const.mul (hh.mono (Icc_subset_Icc le_rfl hεε)))
      (show σ * u ∈ Icc (σ * h 0) (σ * h ε₀) from ⟨by rwa [hh0], hu'.le⟩)
    have hu'' : h t = u := mul_left_cancel₀ hσ hte
    refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, hu''⟩
    rintro rfl
    exact hu'.ne (by rw [hu''])
  have hGh : ∀ t ∈ Icc 0 ε, G (h t) = k t := by
    intro t ht
    simp only [G]
    split_ifs with hc
    · rw [show inv (h t) = t from hhinj.leftInvOn_invFunOn ht]
    · exact hagree t ⟨(hh'.le_iff_le hI0 ht).1 (not_lt.1 hc), ht.2⟩
  have hGfar : ∀ u, σ * h ε₀ ≤ σ * u → G u = g₀ u := fun u hu => if_neg hu.not_gt
  refine ⟨G, hGh, hGfar, fun u v hu huv => ?_, fun w hw hw' => ?_⟩
  · rcases lt_or_ge (σ * u) (σ * h ε₀) with hu₁ | hu₁
    · obtain ⟨s, hs, rfl⟩ := hlow u hu hu₁
      have hsI : s ∈ Icc (0 : ℝ) ε := ⟨hs.1, hs.2.le.trans hεε⟩
      rw [hGh s hsI]
      rcases lt_or_ge (σ * v) (σ * h ε₀) with hv₁ | hv₁
      · obtain ⟨t, ht, rfl⟩ := hlow v (hu.trans huv.le) hv₁
        have htI : t ∈ Icc (0 : ℝ) ε := ⟨ht.1, ht.2.le.trans hεε⟩
        rw [hGh t htI]
        exact hk' hsI htI ((hh'.lt_iff_lt hsI htI).1 huv)
      · rw [hGfar v hv₁]
        have h1 : σ * k s < σ * k ε₀ := hk' hsI hI0 hs.2
        rw [← hagree ε₀ (left_mem_Icc.2 hεε)] at h1
        rcases hv₁.eq_or_lt with e | e
        · rwa [mul_left_cancel₀ hσ e] at h1
        · exact h1.trans (hg' _ _ e)
    · rw [hGfar u hu₁, hGfar v (hu₁.trans huv.le)]
      exact hg' u v huv
  · rcases lt_or_ge (σ * w) (σ * k ε₀) with hc | hc
    · obtain ⟨t, ht, hte⟩ := intermediate_value_Icc h0ε
        (continuousOn_const.mul (hk.mono (Icc_subset_Icc le_rfl hεε)))
        (show σ * w ∈ Icc (σ * k 0) (σ * k ε₀) from ⟨by rwa [hk0], hc.le⟩)
      have htI : t ∈ Icc (0 : ℝ) ε := ⟨ht.1, ht.2.trans hεε⟩
      refine ⟨h t, hh0 ▸ hh'.monotoneOn hz0 htI ht.1,
        (hh'.monotoneOn htI hI0 ht.2).trans hfar, ?_⟩
      rw [hGh t htI]
      exact mul_left_cancel₀ hσ hte
    · rw [← hagree ε₀ (left_mem_Icc.2 hεε)] at hc
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hfar
        (f := fun y => σ * g₀ (y / σ)) (by fun_prop)
        (show σ * w ∈ Icc (σ * g₀ (σ * h ε₀ / σ)) (σ * g₀ (σ * f / σ)) from
          ⟨by rwa [mul_div_cancel_left₀ _ hσ], by rwa [mul_div_cancel_left₀ _ hσ]⟩)
      have he : σ * (u / σ) = u := mul_div_cancel₀ u hσ
      refine ⟨u / σ, ?_, he.le.trans hu.2, ?_⟩
      · rw [he]
        exact (hh0 ▸ hh'.monotoneOn hz0 hI0 h0ε).trans hu.1
      · rw [hGfar _ (hu.1.trans he.ge)]
        exact mul_left_cancel₀ hσ hue

/-- The side of an arm: `-1` for the left one and `1` for the right one. -/
def armSign : Fin 2 → ℝ := ![-1, 1]

/-- The curve over the horizontal coordinate with the height `H` and the depth `Z`. -/
def turnPath (H Z : ℝ → ℝ) (x : ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  x • ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) + H x •
      ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) + Z x •
          ((EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3))))

/-- The curve in coordinates. -/
theorem turnPath_eq (H Z : ℝ → ℝ) (x : ℝ) : turnPath H Z x = !₂[x, H x, Z x] := by
  ext i
  fin_cases i <;> simp [turnPath]

/-- The velocity of the curve. -/
theorem hasDerivAt_turnPath {H Z : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hZ : ContDiff ℝ ∞ Z) (x : ℝ) :
    HasDerivAt (turnPath H Z) (((EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin
        3)))) + deriv H x • ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin
            3)))) + deriv Z x • ((EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ
                (Fin 3))))) x := by
  have h := (((hasDerivAt_id x).smul_const ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :
      (EuclideanSpace ℝ (Fin 3))))).add
    ((hH.differentiable (by simp) x).hasDerivAt.smul_const
        ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))))).add
    ((hZ.differentiable (by simp) x).hasDerivAt.smul_const
        ((EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))))
  rw [one_smul] at h
  exact h

/-- Two curves over the heights from a common point are, near it, one graph over the horizontal
coordinate, whose height grows in the sense `σ` away from it. -/
structure IsTurn (γ : Fin 2 → ℝ → (EuclideanSpace ℝ (Fin 3))) (σ m x₀ ε : ℝ) (H Z : ℝ → ℝ) : Prop
    where
  smooth_height : ContDiff ℝ ∞ H
  smooth_depth : ContDiff ℝ ∞ Z
  pos : 0 < ε
  height_top : H x₀ = m
  slope : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), x ≠ x₀ → 0 < σ * (x - x₀) * deriv H x
  graph : ∀ j, ∀ t ∈ Icc 0 ε, γ j (H (x₀ + armSign j * t)) = turnPath H Z (x₀ + armSign j * t)

namespace IsTurn

variable {γ δ : Fin 2 → ℝ → (EuclideanSpace ℝ (Fin 3))} {σ m m' x₀ xs ε ε' : ℝ} {H Z Hs Zs : ℝ → ℝ}

/-- The height does not change at the turning point. -/
theorem deriv_top (h : IsTurn γ σ m x₀ ε H Z) : σ * deriv H x₀ = 0 := by
  have hc : Continuous fun x => σ * deriv H x :=
    continuous_const.mul (h.smooth_height.continuous_deriv (by simp))
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto ((hc.tendsto x₀).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] x₀) _) ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x₀ h.pos)] with x hx
    have hs := h.slope x ⟨hx.1.le, by linarith [hx.2, h.pos]⟩ hx.2.ne
    rw [mul_right_comm] at hs
    exact (neg_of_mul_pos_left hs (by linarith [hx.2])).le
  · refine ge_of_tendsto ((hc.tendsto x₀).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] x₀) _) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right x₀ h.pos)] with x hx
    have hs := h.slope x ⟨by linarith [hx.1, h.pos], hx.2.le⟩ hx.1.ne'
    rw [mul_right_comm] at hs
    exact (pos_of_mul_pos_left hs (by linarith [hx.1])).le

/-- A point of an arm lies in the interval of the horizontal coordinate. -/
theorem mem_interval {j : Fin 2} {t : ℝ} (ht : t ∈ Icc 0 ε) :
    x₀ + armSign j * t ∈ Icc (x₀ - ε) (x₀ + ε) := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases j <;> simp [armSign] <;> constructor <;> linarith

/-- The height grows along an arm in the sense `σ`. -/
theorem strictMonoOn (h : IsTurn γ σ m x₀ ε H Z) (j : Fin 2) :
    StrictMonoOn (fun t => σ * H (x₀ + armSign j * t)) (Icc 0 ε) := by
  have hd : ∀ t, HasDerivAt (fun t => σ * H (x₀ + armSign j * t))
      (σ * (deriv H (x₀ + armSign j * t) * (armSign j * 1))) t := fun t =>
    (((h.smooth_height.differentiable (by simp)) _).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul (armSign j)).const_add x₀)).const_mul σ
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 ε)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  have hs := h.slope _ (mem_interval (j := j) (Ioo_subset_Icc_self ht)) (fun e => by
    fin_cases j <;> simp [armSign, ht.1.ne'] at e)
  rw [(hd t).deriv]
  refine pos_of_mul_pos_right ?_ ht.1.le
  rw [show x₀ + armSign j * t - x₀ = armSign j * t by ring] at hs
  linarith

/-- A height between the turning value and the end of an arm is taken on the arm. -/
theorem exists_param (h : IsTurn γ σ m x₀ ε H Z) (hσ : σ ≠ 0) (j : Fin 2) {u : ℝ}
    (hu : σ * m ≤ σ * u) (hu' : σ * u ≤ σ * H (x₀ + armSign j * ε)) :
    ∃ t ∈ Icc 0 ε, H (x₀ + armSign j * t) = u := by
  have hH := h.smooth_height.continuous
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc h.pos.le
    (f := fun t => σ * H (x₀ + armSign j * t)) (by fun_prop)
    (show σ * u ∈ Icc _ _ from ⟨by simpa [h.height_top] using hu, hu'⟩)
  exact ⟨t, ht, mul_left_cancel₀ hσ hte⟩

/-- **Changes of height of the arms.** A change of height beyond a band at the turning value is
continued on each arm so that a part of it goes to the translated part of the image. -/
theorem exists_arm_changes (h : IsTurn γ σ m x₀ ε H Z) (h' : IsTurn δ σ m' xs ε' Hs Zs)
    (hσ : σ = 1 ∨ σ = -1) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    (hgm : g m = m') {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ ∈ Ioc 0 (min ε ε'), ∀ j, σ * (H (x₀ + armSign j * ε₁) - m) < η ∧
      ∃ g₀ : ℝ → ℝ, ContDiff ℝ ∞ g₀ ∧ (∀ t, 0 < deriv g₀ t) ∧
        (∀ t ∈ Icc (ε₁ / 8) ε₁, g₀ (H (x₀ + armSign j * t)) = Hs (xs + armSign j * t)) ∧
        ∀ u, η ≤ σ * (u - m) → g₀ u = g u := by
  have hms : Hs xs = g m := by rw [h'.height_top, hgm]
  have hε : 0 < min ε ε' := lt_min h.pos h'.pos
  have hslope : ∀ {γ : Fin 2 → ℝ → (EuclideanSpace ℝ (Fin 3))} {m x₁ e : ℝ} {H Z : ℝ → ℝ}, IsTurn γ
      σ m x₁ e H Z →
      min ε ε' ≤ e → ∀ x ∈ Icc (x₁ - min ε ε') (x₁ + min ε ε'), x ≠ x₁ →
        0 < σ * deriv H x * (x - x₁) := fun hT he x hx hne => by
    have := hT.slope x ⟨by linarith [hx.1], by linarith [hx.2]⟩ hne
    linarith
  obtain ⟨εl, hεl, hlη, hl⟩ := exists_arm_height hg hg' h.smooth_height h'.smooth_height hσ hε hη
    h.height_top hms
    (fun x hx => neg_of_mul_pos_left
      (hslope h (min_le_left _ _) x ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne) (by linarith [hx.2]))
    (fun x hx => neg_of_mul_pos_left
      (hslope h' (min_le_right _ _) _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (fun e => hx.2.ne (by linarith))) (by linarith [hx.2]))
  obtain ⟨εr, hεr, hrη, hr⟩ := exists_arm_height' hg hg' h.smooth_height h'.smooth_height hσ hε hη
    h.height_top hms
    (fun x hx => pos_of_mul_pos_left
      (hslope h (min_le_left _ _) x ⟨by linarith [hx.1], hx.2⟩ hx.1.ne') (by linarith [hx.1]))
    (fun x hx => pos_of_mul_pos_left
      (hslope h' (min_le_right _ _) _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (fun e => hx.1.ne (by linarith))) (by linarith [hx.1]))
  set ε₁ := min εl εr
  have h1 : 0 < ε₁ := lt_min hεl.1 hεr.1
  have hl1 : ε₁ ≤ εl := min_le_left _ _
  have hr1 : ε₁ ≤ εr := min_le_right _ _
  have hmem : ∀ t ∈ Icc 0 (min ε ε'), t ∈ Icc 0 ε := fun t ht =>
    ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  refine ⟨ε₁, ⟨h1, hl1.trans hεl.2⟩, fun j => ?_⟩
  fin_cases j
  · obtain ⟨g₀, hg₀, hg₀', hz, hfar⟩ := hl (ε₁ / 8) ⟨by linarith, by linarith⟩
    refine ⟨?_, g₀, hg₀, hg₀', fun t ht => ?_, hfar⟩
    · have := (h.strictMonoOn 0).monotoneOn (hmem _ ⟨h1.le, hl1.trans hεl.2⟩)
        (hmem _ ⟨hεl.1.le, hεl.2⟩) hl1
      simp only [armSign, Matrix.cons_val_zero, neg_one_mul, ← sub_eq_add_neg] at this
      simp [armSign, ← sub_eq_add_neg]
      linarith
    · have := hz (x₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [show x₀ - t + (xs - x₀) = xs - t by ring] at this
      simpa [armSign, ← sub_eq_add_neg] using this
  · obtain ⟨g₀, hg₀, hg₀', hz, hfar⟩ := hr (ε₁ / 8) ⟨by linarith, by linarith⟩
    refine ⟨?_, g₀, hg₀, hg₀', fun t ht => ?_, hfar⟩
    · have := (h.strictMonoOn 1).monotoneOn (hmem _ ⟨h1.le, hl1.trans hεl.2⟩)
        (hmem _ ⟨hεr.1.le, hεr.2⟩) hr1
      simp only [armSign, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at this
      simp [armSign]
      linarith
    · have := hz (x₀ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [show x₀ + t + (xs - x₀) = xs + t by ring] at this
      simpa [armSign] using this

end IsTurn

end RibbonSkein.OtherBridge
