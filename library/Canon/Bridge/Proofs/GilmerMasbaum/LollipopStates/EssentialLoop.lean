/-
Simple loops round a point of the plane are homotopic off the point.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.LoopDisc
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.AnnulusMotion
import Canon.Lemmas.ContinuousLog.Basic

/-!
# Loops round one point

A simple smooth loop of the plane on which `z - p` has no continuous logarithm is carried onto
the round circle about `p` by a motion that fixes `p`.  So two such loops are homotopic in the
plane less `p`, by a homotopy that ends injectively.

## Main results

* `Canon.PlaneCurves.IsLoop.exists_homotopy_of_not_hasLogOn`.
-/

noncomputable section

open Set Function Metric Complex
open scoped Manifold ContDiff Real

namespace Canon.PlaneCurves

open ContinuousLog (HasLogOn)

/-- A loop without a logarithm off the origin is the image of the unit circle under a motion
that fixes the origin. -/
theorem IsLoop.exists_motion_of_not_hasLogOn {c : ℝ → ℂ} (h : IsLoop c) (h0 : ∀ t, c t ≠ 0)
    (hlog : ¬ HasLogOn id (range c)) :
    ∃ T : LinkMotion 𝓘(ℝ, ℂ) ℂ, (∀ τ, T.toFun τ 0 = 0) ∧
      T.toFun 1 '' sphere 0 1 = range c := by
  have hcc : Continuous c := h.contDiff.continuous
  have hK : IsCompact (range c) := h.periodic.compact_of_continuous one_ne_zero hcc
  obtain ⟨zm, hzm, hmin⟩ := hK.exists_isMinOn (range_nonempty c) continuous_norm.continuousOn
  obtain ⟨zM, -, hmax⟩ := hK.exists_isMaxOn (range_nonempty c) continuous_norm.continuousOn
  have hpos : 0 < ‖zm‖ := by
    obtain ⟨t, rfl⟩ := hzm
    exact norm_pos_iff.2 (h0 t)
  set a := min (1 / 2) (‖zm‖ / 2)
  have ha : 0 < a := lt_min (by norm_num) (half_pos hpos)
  have hess : ¬ ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, F z ≠ 0) ∧ ∀ t, F (circleMap 0 1 (2 * π * t)) = c t := by
    rintro ⟨F, hF, hF0, hFc⟩
    obtain ⟨D, hD⟩ := Standardisation.exists_disc_param h
    refine hlog (((ContinuousLog.hasLogOn_of_isCompact_convex (isCompact_closedBall (0 : ℂ) 1)
      (convex_closedBall _ _) hF hF0).comp (g := D.symm) D.symm.continuous.continuousOn ?_).congr
        ?_)
    · rintro _ ⟨t, rfl⟩
      rw [← hD t, D.symm_apply_apply]
      simp
    · rintro _ ⟨t, rfl⟩
      rw [id, ← hD t, D.symm_apply_apply, hFc, hD]
  obtain ⟨T, ⟨K, -, hKs, hfix⟩, hT⟩ := h.exists_motion_annulus ha
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    (lt_of_lt_of_le one_lt_two (le_max_left (2 : ℝ) (‖zM‖ + 1))) (fun t => by
      have h1 := hmin (mem_range_self t)
      have h2 := hmax (mem_range_self t)
      simp only [mem_setOf_eq] at h1 h2
      refine ⟨?_, ?_⟩
      · calc a ≤ ‖zm‖ / 2 := min_le_right _ _
          _ < ‖c t‖ := by linarith
      · calc ‖c t‖ < ‖zM‖ + 1 := by linarith
          _ ≤ _ := le_max_right _ _) hess
  refine ⟨T, fun τ => hfix τ 0 fun h0K => ?_, hT⟩
  have := (hKs h0K).1
  simp at this
  linarith

/-- **Two loops round one point are homotopic off it**, by a homotopy that ends injectively. -/
theorem IsLoop.exists_homotopy_of_not_hasLogOn {c c' : ℝ → ℂ} (h : IsLoop c) (h' : IsLoop c')
    {p : ℂ} (hc : ∀ t, c t ≠ p) (hc' : ∀ t, c' t ≠ p)
    (hl : ¬ HasLogOn (fun z => z - p) (range c)) (hl' : ¬ HasLogOn (fun z => z - p) (range c')) :
    ∃ H : ℝ × ℂ → ℂ, Continuous H ∧ (∀ z ∈ range c, H (0, z) = z) ∧
      (∀ u, ∀ z ∈ range c, H (u, z) ≠ p) ∧ InjOn (fun z => H (1, z)) (range c) ∧
      (fun z => H (1, z)) '' range c = range c' := by
  have hshift : ∀ {d : ℝ → ℂ}, IsLoop d → IsLoop fun t => d t - p := fun {d} hd =>
    ⟨hd.contDiff.sub contDiff_const, fun t => by simp only [hd.periodic t],
      fun s t e => hd.inj s t (sub_left_injective e), fun t => by
        rw [deriv_sub_const]
        exact hd.deriv_ne t⟩
  have hnolog : ∀ {d : ℝ → ℂ}, ¬ HasLogOn (fun z => z - p) (range d) →
      ¬ HasLogOn id (range fun t => d t - p) := fun {d} hd hlog =>
    hd ((hlog.comp (g := fun z => z - p) (by fun_prop) (by
      rintro _ ⟨t, rfl⟩
      exact mem_range_self t)).congr fun z _ => rfl)
  obtain ⟨T, hT0, hT⟩ := (hshift h).exists_motion_of_not_hasLogOn
    (fun t => sub_ne_zero.2 (hc t)) (hnolog hl)
  obtain ⟨T', hT'0, hT'⟩ := (hshift h').exists_motion_of_not_hasLogOn
    (fun t => sub_ne_zero.2 (hc' t)) (hnolog hl')
  have cont : ∀ (S : LinkMotion 𝓘(ℝ, ℂ) ℂ), Continuous fun q : ℝ × ℂ => S.toFun q.1 q.2 :=
    fun S => S.contMDiff_toFun.continuous
  have mem : ∀ z ∈ range c, T.invFun 1 (z - p) ∈ sphere (0 : ℂ) 1 := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨w, hw, e⟩ := hT.symm.subset (mem_range_self t)
    rwa [← e, T.left_inv]
  refine ⟨fun q => T'.toFun q.1 (T.toFun (1 - q.1) (T.invFun 1 (q.2 - p))) + p, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Continuous fun z => T.invFun 1 z :=
      T.contMDiff_invFun.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((cont T').comp (continuous_fst.prodMk ((cont T).comp
      ((continuous_const.sub continuous_fst).prodMk
        (h1.comp (continuous_snd.sub continuous_const)))))).add continuous_const
  · intro z _
    simp [T'.zero, T.right_inv]
  · intro u z hz e
    have e0 : T'.toFun u (T.toFun (1 - u) (T.invFun 1 (z - p))) = T'.toFun u 0 := by
      rw [hT'0]
      simpa using e
    have e1 : T.invFun 1 (z - p) = 0 := LeftInverse.injective (T.left_inv _)
      ((LeftInverse.injective (T'.left_inv u) e0).trans (hT0 _).symm)
    simpa [e1] using mem z hz
  · intro z _ w _ e
    simp only [sub_self, T.zero, add_left_inj] at e
    have := LeftInverse.injective (T'.left_inv 1) e
    exact sub_left_injective (RightInverse.injective (T.right_inv 1) this)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, ht⟩ := hT'.subset (mem_image_of_mem (T'.toFun 1) (mem z hz))
      exact ⟨t, by simp [T.zero, ← ht]⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨w, hw, e⟩ := hT'.symm.subset (mem_range_self t)
      obtain ⟨s, hs⟩ := hT.subset (mem_image_of_mem (T.toFun 1) hw)
      refine ⟨c s, mem_range_self s, ?_⟩
      simp only at hs e ⊢
      rw [sub_self, T.zero, hs, T.left_inv, e]
      ring

end Canon.PlaneCurves

end
