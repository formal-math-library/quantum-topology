import Canon.Bridge.Proofs.BHMV.ConformalBlocks.RimCoords
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Push
import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Ending a disc by a vertical annulus

A smooth disc below a level of the collar that crosses the level transversally along a curve
becomes a meridian disc of the handlebody when, near its rim, it is slid onto the vertical annulus
over the curve and its heights are stretched up to the boundary.

## Main results

* `Canon.exists_heightStretch`
* `Canon.exists_meridianDisc_of_transversal`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A stretching of the heights below `T` up to `1` that fixes those up to `T'`. -/
theorem exists_heightStretch {T' T : ℝ} (h : T' < T) (hT : T < 1) :
    ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ (∀ r, deriv L r ≠ 0) ∧ StrictMono L ∧
      (∀ r ≤ T', L r = r) ∧ (∀ r, r ≤ L r) ∧ (∀ r < T, L r < 1) ∧ L T = 1 := by
  let S : ℝ → ℝ := fun r => Real.smoothTransition ((r - T') / (T - T'))
  have hd : 0 < T - T' := sub_pos.2 h
  have hS : ContDiff ℝ ∞ S :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hmono : Monotone fun r => (1 - T) * S r := fun a b hab =>
    mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hd.le)) (by linarith)
  refine ⟨fun r => r + (1 - T) * S r, contDiff_id.add (contDiff_const.mul hS), fun r => ?_,
    strictMono_id.add_monotone hmono, fun r hr => ?_, fun r => ?_, fun r hr => ?_, ?_⟩
  · have h1 : deriv (fun r => r + (1 - T) * S r) r = 1 + deriv (fun r => (1 - T) * S r) r :=
      ((hasDerivAt_id' r).add
        ((contDiff_const.mul hS).differentiable (by simp) r).hasDerivAt).deriv
    rw [h1]
    linarith [hmono.deriv_nonneg (x := r)]
  · simp [S, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) hd.le)]
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
  · show r + (1 - T) * S r < 1
    have := Real.smoothTransition.lt_one_of_lt_one (x := (r - T') / (T - T'))
      ((div_lt_one hd).2 (by linarith))
    nlinarith
  · show T + (1 - T) * S T = 1
    rw [show S T = 1 from Real.smoothTransition.one_of_one_le (le_of_eq (div_self hd.ne').symm)]
    ring

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}

/-- A disc below the level `T` of the collar crossing it transversally along a curve, inside an
open set that holds the vertical annulus over the curve above `a₁`, gives a meridian disc of the
curve inside the open set. -/
theorem exists_meridianDisc_of_transversal (hc : IsBoundaryCollar oP oU c)
    {γ : SimpleClosedCurve (𝓡 2) F} {b : ℂ → F} {Θ : ℂ × ℝ → U} {Ξ : U → ℂ × ℝ}
    (hb : b '' sphere 0 1 = γ.range) (hΘc : ∀ z (t : openUnitInterval), Θ (z, t) = c (b z, t))
    (hΘ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Θ {q | q.1 ≠ 0 ∧ q.2 ∈ Ioo 0 1})
    (hΞ : ∀ q ∈ {q : ℂ × ℝ | q.1 ≠ 0 ∧ q.2 ∈ Ioo 0 1}, Ξ (Θ q) = q ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Θ q) ∧
      map Θ (𝓝 q) = 𝓝 (Θ q) ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Ξ (Θ q))
    {h : U → ℝ} {a₁ : ℝ} {T : openUnitInterval} (ha₁0 : 0 < a₁) (ha₁ : a₁ < T)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h)
    (hhi : ∀ p (r : openUnitInterval), a₁ ≤ r → h (c (p, r)) = T - r)
    {N : Set U} (hN : IsOpen N)
    (hγN : ∀ p ∈ γ.range, ∀ r : openUnitInterval, a₁ ≤ r → c (p, r) ∈ N)
    {f : ℂ → U} {O : Set ℂ} (hO : IsOpen O) (hOs : closedBall (0 : ℂ) 1 ⊆ O)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f O)
    (hfi : ∀ w ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f w))
    (hfinj : InjOn f (closedBall 0 1)) (hfN : MapsTo f (closedBall 0 1) N)
    (hside : ∀ w ∈ O, 0 < h (f w) ↔ ‖w‖ < 1)
    (hrim : f '' sphere 0 1 = (fun z => Θ (z, (T : ℝ))) '' sphere 0 1)
    (htrans : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ (fun y => h (f y)) w w ≠ 0) :
    ∃ d : openUnitDisc → U, IsMeridianDisc hc γ d ∧ range d ⊆ N := by
  classical
  set D : Set (ℂ × ℝ) := {q | q.1 ≠ 0 ∧ q.2 ∈ Ioo 0 1}
  have hDo : IsOpen D :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)
  -- a box round the rim inside the open set
  have hGo : IsOpen (D ∩ Θ ⁻¹' N) := hΘ.continuousOn.isOpen_inter_preimage hDo hN
  have hG : sphere (0 : ℂ) 1 ×ˢ {(T : ℝ)} ⊆ D ∩ Θ ⁻¹' N := by
    rintro ⟨z, r⟩ ⟨hz, rfl : r = T⟩
    refine ⟨⟨fun h => by simp [show z = 0 from h] at hz, T.2⟩, ?_⟩
    show Θ (z, (T : ℝ)) ∈ N
    rw [hΘc]
    exact hγN _ (hb ▸ mem_image_of_mem b hz) _ ha₁.le
  obtain ⟨β₀, hβ₀, hβ₀G⟩ := ((isCompact_sphere (0 : ℂ) 1).prod
    (isCompact_singleton (x := (T : ℝ)))).exists_thickening_subset_open hGo hG
  set β := min (min β₀ (T - a₁)) 1
  have hβ : 0 < β := lt_min (lt_min hβ₀ (sub_pos.2 ha₁)) one_pos
  have hbox : ∀ (z : ℂ) (r : ℝ), |‖z‖ - 1| < β → |r - T| < β → (z, r) ∈ D ∩ Θ ⁻¹' N := by
    intro z r hz hr
    have hz0 : z ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hz
      norm_num at hz
      linarith [min_le_right (min β₀ (T - a₁)) (1 : ℝ)]
    refine hβ₀G (mem_thickening_iff.2 ⟨(‖z‖⁻¹ • z, (T : ℝ)),
      ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hz0), rfl⟩, ?_⟩)
    have hb' : β ≤ β₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hn : ‖z - ‖z‖⁻¹ • z‖ = |‖z‖ - 1| := by
      rw [show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, ← abs_norm z, ← abs_mul, abs_norm]
      congr 1
      field_simp [norm_ne_zero_iff.2 hz0]
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, hn]
    exact ⟨hz.trans_le hb', by rw [Real.norm_eq_abs]; exact hr.trans_le hb'⟩
  have hlev : ∀ (z : ℂ) (r : ℝ), |r - T| < β → r ∈ Ioo (0 : ℝ) 1 → h (Θ (z, r)) = T - r := by
    intro z r hr hr1
    rw [hΘc z ⟨r, hr1⟩]
    refine hhi _ _ (show a₁ ≤ r from ?_)
    linarith [(abs_lt.1 hr).1,
      (min_le_left (min β₀ (T - a₁)) (1 : ℝ)).trans (min_le_right β₀ (T - a₁))]
  obtain ⟨V, v, t, η, hη, hV, hSV, hVO, hVp, hqinj, hqd, hsurj⟩ := exists_rimCoords hΘ hΞ hO
    (sphere_subset_closedBall.trans hOs) hf (fun w hw => hfi w (sphere_subset_closedBall hw))
    (hfinj.mono sphere_subset_closedBall) hβ (fun z r hz hr => (hbox z r hz hr).1)
    (fun z r hz hr => hlev z r hr (hbox z r hz hr).1.2) hrim htrans
  have hhf : ∀ w ∈ V, h (f w) = T - t w := fun w hw => by
    obtain ⟨-, -, h1, h2, hfw⟩ := hVp w hw
    rw [hfw, hlev _ _ h2 (hbox _ _ h1 h2).1.2]
  have hcf : ContinuousOn (fun w => h (f w)) O := hh.continuous.comp_continuousOn hf.continuousOn
  -- the disc is well below the level off the rim
  obtain ⟨m, hm, hmle⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).diff hV).exists_forall_le' (a := (0 : ℝ))
      (hcf.mono (sdiff_subset.trans hOs)) fun w hw =>
        (hside w (hOs hw.1)).2 ((mem_closedBall_zero_iff.1 hw.1).lt_of_ne fun h1 =>
          hw.2 (hSV (mem_sphere_zero_iff_norm.2 h1)))
  set σ := min (min m η) (β / 2)
  have hσ : 0 < σ := lt_min (lt_min hm hη) (half_pos hβ)
  have hσm : σ ≤ m := (min_le_left _ _).trans (min_le_left _ _)
  have hση : σ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hσβ : σ < β := (min_le_right _ _).trans_lt (half_lt_self hβ)
  have hσa : σ < T - a₁ := hσβ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  set t₁ : ℝ := T - σ / 2
  set t₂ : ℝ := T - σ / 4
  have ht12 : t₁ < t₂ := by simp only [t₁, t₂]; linarith
  have ht2T : t₂ < T := by simp only [t₂]; linarith
  have hZ : ∀ w ∈ closedBall (0 : ℂ) 1, h (f w) < σ → w ∈ V := fun w hw hlt => by
    by_contra hwV
    linarith [hmle w ⟨hw, hwV⟩]
  obtain ⟨L, hL, hLd, hLm, hLid, hLge, hLlt, hLT⟩ := exists_heightStretch ht2T T.2.2
  let χ : ℝ → ℝ := fun r => Real.smoothTransition ((t₂ - r) / (t₂ - t₁))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχ1 : ∀ r ≤ t₁, χ r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 ht12)).2 (by linarith))
  have hχ0 : ∀ r, t₂ ≤ r → χ r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 ht12).le)
  let u : ℂ → ℂ := fun w => ‖v w‖⁻¹ • v w
  let q : ℂ → ℂ := fun w => Real.exp (t w - T) • u w
  let Φ : ℂ → ℂ × ℝ := fun w => ((1 + χ (t w) * (‖v w‖ - 1)) • u w, L (t w))
  let d₀ : ℂ → U := fun w => if h (f w) < σ then Θ (Φ w) else f w
  have hu : ∀ w ∈ V, ContDiffAt ℝ ∞ u w ∧ ‖u w‖ = 1 := fun w hw => by
    obtain ⟨hv, -, h1, h2, -⟩ := hVp w hw
    have hv0 : v w ≠ 0 := (hbox _ _ h1 h2).1.1
    exact ⟨((hv.norm ℝ hv0).inv (norm_ne_zero_iff.2 hv0)).smul hv, norm_smul_inv_norm hv0⟩
  have hscale : ∀ w ∈ V, 0 < 1 + χ (t w) * (‖v w‖ - 1) ∧
      |(1 + χ (t w) * (‖v w‖ - 1)) - 1| < β := fun w hw => by
    obtain ⟨-, -, h1, -, -⟩ := hVp w hw
    have h3 : |χ (t w) * (‖v w‖ - 1)| < β := by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt h1
    exact ⟨by linarith [(abs_lt.1 h3).1, min_le_right (min β₀ (T - a₁)) (1 : ℝ)],
      by rwa [add_sub_cancel_left]⟩
  have hpol : ∀ w ∈ V, ‖(1 + χ (t w) * (‖v w‖ - 1)) • u w‖ = 1 + χ (t w) * (‖v w‖ - 1) :=
    fun w hw => by
      rw [norm_smul, (hu w hw).2, mul_one, Real.norm_eq_abs, abs_of_pos (hscale w hw).1]
  -- the facts about the points near the rim
  have hband : ∀ w ∈ ball (0 : ℂ) 1, h (f w) < σ →
      w ∈ V ∧ (T : ℝ) - σ < t w ∧ t w < T ∧ Φ w ∈ D ∧ Θ (Φ w) ∈ N := by
    intro w hw hlt
    have hwV := hZ w (ball_subset_closedBall hw) hlt
    obtain ⟨-, -, h1, h2, -⟩ := hVp w hwV
    have hpos : 0 < h (f w) :=
      (hside w (hVO hwV)).2 (mem_ball_zero_iff.1 hw)
    rw [hhf w hwV] at hlt hpos
    refine ⟨hwV, by linarith, by linarith, ?_⟩
    have hz0 : (1 + χ (t w) * (‖v w‖ - 1)) • u w ≠ 0 :=
      smul_ne_zero (hscale w hwV).1.ne' fun h0 => by simpa [h0] using (hu w hwV).2
    have hL1 : L (t w) ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hbox _ _ h1 h2).1.2.1.trans_le (hLge _), hLlt _ (by linarith)⟩
    refine ⟨⟨hz0, hL1⟩, ?_⟩
    rcases le_or_gt (t w) t₂ with hle | hgt
    · refine (hbox _ _ ?_ ?_).2
      · show |‖(1 + χ (t w) * (‖v w‖ - 1)) • u w‖ - 1| < β
        rw [hpol w hwV]
        exact (hscale w hwV).2
      · show |L (t w) - T| < β
        rwa [hLid _ hle]
    · show Θ ((1 + χ (t w) * (‖v w‖ - 1)) • u w, L (t w)) ∈ N
      rw [hχ0 _ hgt.le, zero_mul, add_zero, one_smul, hΘc (u w) ⟨L (t w), hL1⟩]
      refine hγN _ (hb ▸ mem_image_of_mem b (mem_sphere_zero_iff_norm.2 (hu w hwV).2)) _
        (show a₁ ≤ L (t w) from le_trans ?_ (hLge _))
      linarith
  have hagree : ∀ w ∈ V, t w ≤ t₁ → Θ (Φ w) = f w := fun w hw hle => by
    obtain ⟨-, -, h1, h2, hfw⟩ := hVp w hw
    have hv0 : v w ≠ 0 := (hbox _ _ h1 h2).1.1
    rw [hfw]
    refine congrArg Θ (Prod.ext ?_ (hLid _ (hle.trans ht12.le)))
    show (1 + χ (t w) * (‖v w‖ - 1)) • u w = v w
    rw [hχ1 _ hle, one_mul, add_sub_cancel]
    exact smul_inv_smul₀ (norm_ne_zero_iff.2 hv0) (v w)
  have hΦs : ∀ w ∈ V, ContDiffAt ℝ ∞ Φ w := fun w hw => by
    obtain ⟨hv, ht, h1, h2, -⟩ := hVp w hw
    exact ((contDiffAt_const.add ((hχ.contDiffAt.comp w ht).mul
      ((hv.norm ℝ (hbox _ _ h1 h2).1.1).sub contDiffAt_const))).smul (hu w hw).1).prodMk
      (hL.contDiffAt.comp w ht)
  -- the disc is smooth and immersed
  have hsmooth : ∀ w ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ d₀ w ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d₀ w) := fun w hw => by
    have hwO := hOs (ball_subset_closedBall hw)
    have hcont := hcf.continuousAt (hO.mem_nhds hwO)
    by_cases hlt : h (f w) < σ
    · obtain ⟨hwV, -, -, hΦD, -⟩ := hband w hw hlt
      have hev : d₀ =ᶠ[𝓝 w] Θ ∘ Φ := (hcont.eventually_lt_const hlt).mono fun y hy => if_pos hy
      have hΘΦ := hΘ.contMDiffAt (hDo.mem_nhds hΦD)
      refine ⟨(hΘΦ.comp w (hΦs w hwV).contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq, mfderiv_comp w (hΘΦ.mdifferentiableAt (by simp))
        ((hΦs w hwV).differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
      refine (hΞ _ hΦD).2.1.1.comp ?_
      refine (injective_iff_map_eq_zero (fderiv ℝ Φ w)).2 fun X hX => ?_
      have hΦd := (hΦs w hwV).differentiableAt (by simp)
      have huX : fderiv ℝ u w X = 0 := by
        have hev' : u =ᶠ[𝓝 w] (fun p : ℂ × ℝ => ‖p.1‖⁻¹ • p.1) ∘ Φ := by
          filter_upwards [hV.eventually_mem hwV] with y hy
          show u y = ‖(1 + χ (t y) * (‖v y‖ - 1)) • u y‖⁻¹ • (1 + χ (t y) * (‖v y‖ - 1)) • u y
          rw [hpol y hy, inv_smul_smul₀ (hscale y hy).1.ne']
        have hn : DifferentiableAt ℝ (fun p : ℂ × ℝ => ‖p.1‖⁻¹ • p.1) (Φ w) :=
          (((contDiffAt_fst.norm ℝ hΦD.1).inv (norm_ne_zero_iff.2 hΦD.1)).smul
            contDiffAt_fst).differentiableAt (n := 1) (by simp)
        rw [hev'.fderiv_eq, fderiv_comp w hn hΦd, ContinuousLinearMap.comp_apply, hX, map_zero]
      have htX : fderiv ℝ t w X = 0 := by
        have htd := (hVp w hwV).2.1.differentiableAt (n := ∞) (by simp)
        have h1 : HasFDerivAt (fun y => L (t y)) (deriv L (t w) • fderiv ℝ t w) w :=
          ((hL.differentiable (by simp) (t w)).hasDerivAt).comp_hasFDerivAt w htd.hasFDerivAt
        have h2 : deriv L (t w) • fderiv ℝ t w X = 0 := by
          have := DFunLike.congr_fun (h1.unique hΦd.hasFDerivAt.snd) X
          rw [ContinuousLinearMap.comp_apply, hX] at this
          exact this
        exact (smul_eq_zero.1 h2).resolve_left (hLd _)
      refine hqd w hwV ?_
      rw [map_zero, show fderiv ℝ (fun y => Real.exp (t y - (T : ℝ)) • u y) w = _ from
        ((((hVp w hwV).2.1.differentiableAt (n := ∞) (by simp)).hasFDerivAt.sub_const
        (T : ℝ)).exp.smul ((hu w hwV).1.differentiableAt (by simp)).hasFDerivAt).fderiv]
      simp [htX, huX]
    · have hev : d₀ =ᶠ[𝓝 w] f := by
        filter_upwards [hcont.eventually_const_lt (show σ / 2 < h (f w) by linarith),
          isOpen_ball.eventually_mem hw] with y hy hyb
        by_cases hlty : h (f y) < σ
        · have hyV := hZ y (ball_subset_closedBall hyb) hlty
          rw [hhf y hyV] at hy
          exact (if_pos hlty : d₀ y = Θ (Φ y)).trans
            (hagree y hyV (by simp only [t₁]; linarith))
        · exact if_neg hlty
      refine ⟨(hf.contMDiffAt (hO.mem_nhds hwO)).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq]
      exact hfi w (ball_subset_closedBall hw)
  have hd₀N : ∀ w ∈ ball (0 : ℂ) 1, d₀ w ∈ N := fun w hw => by
    by_cases hlt : h (f w) < σ
    · simp only [d₀, hlt, if_true]
      exact (hband w hw hlt).2.2.2.2
    · simp only [d₀, hlt, if_false]
      exact hfN (ball_subset_closedBall hw)
  have hlow : ∀ w ∈ ball (0 : ℂ) 1, h (f w) < σ → h (Θ (Φ w)) < σ := fun w hw hlt => by
    obtain ⟨hwV, h1, h2, hΦD, -⟩ := hband w hw hlt
    show h (Θ (_, L (t w))) < σ
    rw [hΘc _ ⟨L (t w), hΦD.2⟩, hhi _ _ (show a₁ ≤ L (t w) by linarith [hLge (t w)])]
    show (T : ℝ) - L (t w) < σ
    linarith [hLge (t w)]
  have hinj : InjOn d₀ (ball 0 1) := by
    intro w hw w' hw' he
    by_cases hlt : h (f w) < σ <;> by_cases hlt' : h (f w') < σ
    · obtain ⟨hwV, -, -, hΦD, -⟩ := hband w hw hlt
      obtain ⟨hwV', -, -, hΦD', -⟩ := hband w' hw' hlt'
      simp only [d₀, hlt, hlt', if_true] at he
      have hΦe : Φ w = Φ w' := by rw [← (hΞ _ hΦD).1, he, (hΞ _ hΦD').1]
      obtain ⟨h1, h2⟩ := Prod.mk.inj hΦe
      have ht : t w = t w' := hLm.injective h2
      have hue : u w = u w' := by
        have hn := congrArg norm h1
        rw [hpol w hwV, hpol w' hwV'] at hn
        rw [hn] at h1
        exact smul_right_injective ℂ (hscale w' hwV').1.ne' h1
      exact hqinj hwV hwV' (show Real.exp (t w - T) • u w = Real.exp (t w' - T) • u w' by
        rw [ht, hue])
    · simp only [d₀, hlt, hlt', if_true, if_false] at he
      exact absurd (he ▸ hlow w hw hlt) hlt'
    · simp only [d₀, hlt, hlt', if_true, if_false] at he
      exact absurd (he.symm ▸ hlow w' hw' hlt') hlt
    · simp only [d₀, hlt, hlt', if_false] at he
      exact hfinj (ball_subset_closedBall hw) (ball_subset_closedBall hw') he
  -- properness
  have hpre : ∀ K : Set U, IsCompact K → ∃ ε > 0, ∀ w ∈ ball (0 : ℂ) 1, d₀ w ∈ K → ε ≤ h (f w) := by
    intro K hK
    obtain ⟨tK, htK⟩ := hc.exists_disjoint K hK
    obtain ⟨r, hr, hLr⟩ := intermediate_value_Icc ht2T.le hL.continuous.continuousOn
      (show max (tK : ℝ) t₂ ∈ Icc (L t₂) (L T) by
        rw [hLid _ le_rfl, hLT]
        exact ⟨le_max_right _ _, max_le tK.2.2.le (ht2T.trans T.2.2).le⟩)
    have hrT : r < T := lt_of_le_of_ne hr.2 fun h => (max_lt tK.2.2 (ht2T.trans T.2.2)).ne
      (by rw [← hLr, h, hLT])
    refine ⟨min ((T : ℝ) - r) σ, lt_min (sub_pos.2 hrT) hσ, fun w hw hwK => ?_⟩
    by_contra hlt
    rw [not_le, lt_min_iff] at hlt
    obtain ⟨hwV, -, -, hΦD, -⟩ := hband w hw hlt.2
    rw [hhf w hwV] at hlt
    refine disjoint_left.1 htK ((if_pos (by rw [hhf w hwV]; exact hlt.2) : d₀ w = Θ (Φ w)) ▸ hwK)
      ⟨(b (Φ w).1, ⟨L (t w), hΦD.2⟩), ⟨trivial, ?_⟩, (hΘc _ ⟨L (t w), hΦD.2⟩).symm⟩
    show (tK : ℝ) < L (t w)
    exact ((le_max_left _ _).trans hLr.ge).trans_lt (hLm (by linarith [hlt.1]))
  -- on the open unit disc
  let ι : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hι : ∀ x : openUnitDisc, ι x.1 ∈ ball (0 : ℂ) 1 := fun x => by
    rw [mem_ball_zero_iff, ι.norm_map]
    exact mem_ball_zero_iff.1 x.2
  let d : openUnitDisc → U := fun x => d₀ (ι x.1)
  have hιd : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : openUnitDisc => ι x.1 :=
    ι.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_subtype_val
  have hds : ContMDiff (𝓡 2) (𝓡 3) ∞ d := fun x => (hsmooth _ (hι x)).1.comp x (hιd x)
  have hdimm : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) d x) := fun x => by
    show Injective (mfderiv (𝓡 2) (𝓡 3) (d₀ ∘ fun x : openUnitDisc => ι x.1) x)
    rw [mfderiv_comp x ((hsmooth _ (hι x)).1.mdifferentiableAt (by simp))
      ((hιd x).mdifferentiableAt (by simp))]
    refine (hsmooth _ (hι x)).2.comp ?_
    show Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (⇑ι.toContinuousLinearEquiv ∘ Subtype.val) x)
    rw [mfderiv_comp x (ι.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)), mfderiv_opens_val,
      mfderiv_eq_fderiv]
    show Injective ((fderiv ℝ ι.toContinuousLinearEquiv x.1).comp (ContinuousLinearMap.id ℝ _))
    rw [ι.toContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_id]
    exact ι.toContinuousLinearEquiv.injective
  have hdinj : Injective d := fun x y he => Subtype.ext (ι.injective (hinj (hι x) (hι y) he))
  have hdcl : IsClosedEmbedding d := by
    have := U.isOpen.locallyCompactSpace
    refine .of_continuous_injective_isClosedMap hds.continuous hdinj
      (isProperMap_iff_isCompact_preimage.2 ⟨hds.continuous, fun K hK => ?_⟩).isClosedMap
    obtain ⟨ε, hε, hεK⟩ := hpre K hK
    have hC : IsCompact (ι.symm '' (closedBall 0 1 ∩ {w | ε ≤ h (f w)})) :=
      (((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        ((hcf.mono hOs).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici)
        inter_subset_left)).image ι.symm.continuous
    have hCsub : IsCompact ((Subtype.val : openUnitDisc → _) ⁻¹'
        (ι.symm '' (closedBall 0 1 ∩ {w | ε ≤ h (f w)}))) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hC
      · rintro _ ⟨w, ⟨hw, hwε⟩, rfl⟩
        rw [Subtype.range_coe]
        show ι.symm w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
        rw [mem_ball_zero_iff, ι.symm.norm_map]
        exact (hside w (hOs hw)).1 (hε.trans_le hwε)
    exact hCsub.of_isClosed_subset (hK.isClosed.preimage hds.continuous) fun x hx =>
      ⟨ι x.1, ⟨ball_subset_closedBall (hι x), hεK _ (hι x) hx⟩, ι.symm_apply_apply _⟩
  refine ⟨d, ⟨hds, hdimm, hdcl, ⟨t₂, by simp only [t₂]; linarith, ht2T.trans T.2.2⟩, ?_⟩,
    fun _ ⟨x, e⟩ => e ▸ hd₀N _ (hι x)⟩
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨p, r⟩, ⟨-, hr⟩, he⟩
    have hr' : t₂ < (r : ℝ) := hr
    have hra : a₁ ≤ (r : ℝ) := by simp only [t₂] at hr'; linarith
    by_cases hlt : h (f (ι x.1)) < σ
    · obtain ⟨hwV, -, -, hΦD, -⟩ := hband _ (hι x) hlt
      have hdx : d x = c (b (Φ (ι x.1)).1, ⟨L (t (ι x.1)), hΦD.2⟩) :=
        (if_pos hlt).trans (hΘc (Φ (ι x.1)).1 ⟨L (t (ι x.1)), hΦD.2⟩)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hc.injective (he.trans hdx))
      have ht : t₂ < t (ι x.1) := by
        by_contra hle
        rw [not_lt] at hle
        have : t₂ < L (t (ι x.1)) := hr'
        linarith [hLid _ hle]
      refine ⟨(_, ⟨L (t (ι x.1)), hΦD.2⟩), ⟨?_, hr⟩, he⟩
      show b ((1 + χ (t (ι x.1)) * (‖v (ι x.1)‖ - 1)) • u (ι x.1)) ∈ γ.range
      rw [hχ0 _ ht.le, zero_mul, add_zero, one_smul]
      exact hb ▸ mem_image_of_mem b (mem_sphere_zero_iff_norm.2 (hu _ hwV).2)
    · refine absurd ?_ hlt
      have hdx : d x = f (ι x.1) := if_neg hlt
      rw [← hdx, ← he, hhi p r hra]
      simp only [t₂] at hr'
      linarith
  · rintro ⟨⟨p, r⟩, ⟨hp, hr⟩, rfl⟩
    have hr' : t₂ < (r : ℝ) := hr
    refine ⟨?_, ⟨(p, r), ⟨trivial, hr⟩, rfl⟩⟩
    obtain ⟨z, hz, rfl⟩ := hb ▸ hp
    obtain ⟨s, hs, hLs⟩ := intermediate_value_Icc ht2T.le hL.continuous.continuousOn
      (show (r : ℝ) ∈ Icc (L t₂) (L T) by
        rw [hLid _ le_rfl, hLT]
        exact ⟨hr'.le, r.2.2.le⟩)
    have hs2 : t₂ < s := lt_of_le_of_ne hs.1 fun h => hr'.ne (by rw [← hLs, ← h, hLid _ le_rfl])
    have hsT : s < T := lt_of_le_of_ne hs.2 fun h => r.2.2.ne (by rw [← hLs, h, hLT])
    obtain ⟨w, hwV, htw, huw⟩ := hsurj z hz s (by
      rw [abs_lt]; simp only [t₂] at hs2; constructor <;> linarith)
    have hhw : h (f w) = T - s := by rw [hhf w hwV, htw]
    have hlt : h (f w) < σ := by rw [hhw]; simp only [t₂] at hs2; linarith
    have hwb : w ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 ((hside w (hVO hwV)).1 (by rw [hhw]; linarith))
    refine ⟨⟨ι.symm w, show ι.symm w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 by
      rw [mem_ball_zero_iff, ι.symm.norm_map]; exact mem_ball_zero_iff.1 hwb⟩, ?_⟩
    show d₀ (ι (ι.symm w)) = c (b z, r)
    rw [ι.apply_symm_apply, show d₀ w = Θ (Φ w) from if_pos hlt, ← hΘc z r]
    refine congrArg Θ (Prod.ext ?_ (by show L (t w) = r; rw [htw, hLs]))
    show (1 + χ (t w) * (‖v w‖ - 1)) • u w = z
    rw [htw, hχ0 _ hs2.le, zero_mul, add_zero, one_smul]
    exact huw

end Canon

end
