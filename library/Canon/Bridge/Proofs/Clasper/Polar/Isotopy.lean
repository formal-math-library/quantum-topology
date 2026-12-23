/-
The isotopy from the standard cores at a constituent to other polar graphs.
-/
import Canon.Bridge.Proofs.Clasper.Polar.Motion
import Canon.Bridge.Proofs.Clasper.Polar.Signs
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph

/-!
# The polar isotopy of the cores at a constituent

A polar graph with heights, equal to the standard core near the band and lying inside it, is
carried to by an ambient isotopy from the standard core, and at a node simultaneously at the three
slots, provided its differences have the signs of `Clasper.Polar.auxHeight`.  The path has three
straight stages: first the heights become the auxiliary ones, then the radii change, then the
heights.  Near the core the isotopy carries the real annulus of the standard solid torus into the
given family of surfaces.

## Main results

* `Clasper.Polar.exists_polarIsotopy`
-/

open Set Function Real Filter Metric
open scoped ContDiff Topology Manifold

noncomputable section

namespace Clasper.Polar

/-- A convex combination of values in an interval lies in it. -/
theorem combo_mem {s : Set ℝ} (hs : Convex ℝ s) {v a b : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ s) (hb : b ∈ s) : (1 - v) * a + v * b ∈ s :=
  hs ha hb (sub_nonneg.2 hv.2) hv.1 (sub_add_cancel 1 v)

/-- **The polar isotopy.**  Let `R₁` and `H₁` be a radius and a family of heights, periodic, equal
to those of the standard core near the band and with `1 / 2 < R₁ ≤ radiusBound`, `|H₁ · 0| < 1`; if
more than one slot is used, let the differences have the signs of the auxiliary height.  In any
open set around the moving region there is the support of an orientation preserving isotopy which
carries the cores at the slots in `K` onto the turned graphs and, near them, their real annuli
into the surfaces of `H₁`. -/
theorem exists_polarIsotopy {K : Set (Fin 3)} {R₁ : ℝ → ℝ} {H₁ : ℝ → ℝ → ℝ}
    (hR : ContDiff ℝ ∞ R₁) (hRp : Periodic R₁ (2 * π)) (hH : ContDiff ℝ ∞ (uncurry H₁))
    (hHp : ∀ a, Periodic (fun φ => H₁ φ a) (2 * π))
    (hband : ∀ φ, 9 / 10 ≤ cos φ → R₁ φ = coreRadius φ ∧ H₁ φ 0 = coreHeight φ)
    (hin : ∀ φ, 1 / 2 < R₁ φ ∧ R₁ φ ≤ radiusBound φ ∧ |H₁ φ 0| < 1)
    (hsep : K.Subsingleton ∨ ∀ φ,
      (auxHeight φ = auxHeight (φ - 2 * π / 3) → R₁ φ < R₁ (φ - 2 * π / 3)) ∧
        (R₁ φ = R₁ (φ - 2 * π / 3) →
          0 < (auxHeight φ - auxHeight (φ - 2 * π / 3)) * (H₁ φ 0 - H₁ (φ - 2 * π / 3) 0)))
    {V : Set (ℝ × ℂ)} (hV : IsOpen V) (hKV : movingRegion K ⊆ V) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), ψ.support ⊆ V ∧
      (∀ o : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), o.Preserves o (ψ.diffeo 1)) ∧
      (∀ k ∈ K, ∀ φ, ψ.toFun 1 (slotRot k (polarPoint φ (coreRadius φ) (coreHeight φ))) =
        slotRot k (polarPoint φ (R₁ φ) (H₁ φ 0))) ∧
      ∃ ε > 0, ∀ k ∈ K, ∀ t a : ℝ, |a| < ε →
        let ζ := (stdTube (t, (a : ℂ))).2
        let d := ‖ζ‖ - coreRadius ζ.arg
        ψ.toFun 1 (slotRot k (stdTube (t, (a : ℂ)))) =
          slotRot k (polarPoint ζ.arg (R₁ ζ.arg + d) (H₁ ζ.arg d)) := by
  classical
  have hθ : ∀ {f : ℝ → ℝ}, Periodic f (2 * π) → ∀ φ,
      f ((coreRadius φ : ℂ) * Complex.exp (φ * Complex.I)).arg = f φ := fun hf φ =>
    periodic_eq hf (exp_arg_polarPoint (coreRadius_pos φ))
  have hn : ∀ φ, ‖(coreRadius φ : ℂ) * Complex.exp (φ * Complex.I)‖ = coreRadius φ := fun φ => by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (coreRadius_pos φ).le]
  have hs : ∀ v ζ, ζ ≠ 1 → ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => coreSurface x.2) (v, ζ) :=
    fun v ζ h => (contDiffAt_coreSurface h).comp (v, ζ) contDiffAt_snd
  have ha : ∀ v ζ, ζ ≠ 0 → ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => auxHeight x.2.arg) (v, ζ) :=
    fun v ζ h => (contDiffAt_comp_arg contDiff_auxHeight periodic_auxHeight h).comp (v, ζ)
      contDiffAt_snd
  have hh : ∀ v ζ, ζ ≠ 0 → ContDiffAt ℝ ∞
      (fun x : ℝ × ℂ => H₁ x.2.arg (‖x.2‖ - coreRadius x.2.arg)) (v, ζ) := by
    intro v ζ h
    have h1 : ContDiffAt ℝ ∞ (fun η : ℂ => H₁ η.arg (‖η‖ - coreRadius η.arg)) ζ := by
      obtain ⟨θ, hθ', he⟩ := exists_argBranch h
      refine ((hH.contDiffAt).comp ζ (hθ'.prodMk ((contDiffAt_id.norm ℝ h).sub
        (contDiff_coreRadius.contDiffAt.comp ζ hθ')))).congr_of_eventuallyEq ?_
      filter_upwards [he] with η hη
      simp only [comp_apply, uncurry]
      rw [periodic_eq periodic_coreRadius hη.symm, periodic_eq (hHp _) hη.symm]
      rfl
    exact h1.comp (v, ζ) contDiffAt_snd
  -- the three stages
  obtain ⟨ψ₁, hψ₁, N₁, hN₁, h₁⟩ := exists_stage (K := K) (R := fun _ => coreRadius)
    (contDiff_coreRadius.comp contDiff_snd) (fun _ => periodic_coreRadius)
    (η := fun v ζ => v * (auxHeight ζ.arg - coreSurface ζ))
    (fun v ζ h0 h1 => contDiffAt_fst.mul ((ha v ζ h0).sub (hs v ζ h1)))
    (H := fun v φ => (1 - v) * coreHeight φ + v * auxHeight φ)
    (fun v φ => by rw [hθ periodic_auxHeight, ← coreHeight]; ring)
    (fun v hv φ hc => ⟨rfl, by rw [auxHeight_eq_coreHeight hc]; ring⟩)
    (fun v hv φ => ⟨by linarith [one_le_coreRadius φ], coreRadius_le_radiusBound φ, abs_lt.2
        (combo_mem
      (convex_Ioo _ _) hv (abs_lt.1 ((abs_coreHeight_le φ).trans_lt (by norm_num)))
      (abs_lt.1 (abs_auxHeight_lt φ)))⟩)
    (hsep.imp_right fun _ v hv φ he h => by
      obtain ⟨e1, e2⟩ := core_sign he
      have := combo_mem (convex_Ioi 0) hv e1 e2
      rw [mem_Ioi] at this
      linarith)
    hV hKV
  obtain ⟨ψ₂, hψ₂, N₂, hN₂, h₂⟩ := exists_stage (K := K)
    (R := fun v φ => (1 - v) * coreRadius φ + v * R₁ φ)
    (((contDiff_const.sub contDiff_fst).mul (contDiff_coreRadius.comp contDiff_snd)).add
      (contDiff_fst.mul (hR.comp contDiff_snd)))
    (fun v φ => by simp only [periodic_coreRadius φ, hRp φ])
    (η := fun _ ζ => auxHeight ζ.arg - coreSurface ζ)
    (fun v ζ h0 h1 => (ha v ζ h0).sub (hs v ζ h1))
    (H := fun _ φ => auxHeight φ)
    (fun v φ => by rw [hθ periodic_auxHeight, ← coreHeight]; ring)
    (fun v hv φ hc => ⟨by rw [(hband φ hc).1]; ring, auxHeight_eq_coreHeight hc⟩)
    (fun v hv φ => ⟨mem_Ioi.1 (combo_mem (convex_Ioi (1 / 2)) hv
      (show coreRadius φ ∈ Ioi (1 / 2) by rw [mem_Ioi]; linarith [one_le_coreRadius φ])
      (hin φ).1), mem_Iic.1 (combo_mem (convex_Iic (radiusBound φ)) hv
      (mem_Iic.2 (coreRadius_le_radiusBound φ))
      (hin φ).2.1), abs_auxHeight_lt φ⟩)
    (hsep.imp_right fun hs' v hv φ he h => by
      have := combo_mem (convex_Ioi 0) hv
        (sub_pos.2 (coreRadius_lt_of_aux_eq h)) (sub_pos.2 ((hs' φ).1 h))
      rw [mem_Ioi] at this
      linarith)
    hV hKV
  obtain ⟨ψ₃, hψ₃, N₃, hN₃, h₃⟩ := exists_stage (K := K) (R := fun _ => R₁)
    (hR.comp contDiff_snd) (fun _ => hRp)
    (η := fun v ζ => (1 - v) * auxHeight ζ.arg + v * H₁ ζ.arg (‖ζ‖ - coreRadius ζ.arg) -
      coreSurface ζ)
    (fun v ζ h0 h1 => (((contDiffAt_const.sub contDiffAt_fst).mul (ha v ζ h0)).add
      (contDiffAt_fst.mul (hh v ζ h0))).sub (hs v ζ h1))
    (H := fun v φ => (1 - v) * auxHeight φ + v * H₁ φ 0)
    (fun v φ => by
      rw [hθ periodic_auxHeight, hn, hθ periodic_coreRadius, sub_self, hθ (hHp 0), ← coreHeight]
      ring)
    (fun v hv φ hc => ⟨(hband φ hc).1, by rw [auxHeight_eq_coreHeight hc, (hband φ hc).2]; ring⟩)
    (fun v hv φ => ⟨(hin φ).1, (hin φ).2.1, abs_lt.2 (combo_mem (convex_Ioo _ _) hv
      (abs_lt.1 (abs_auxHeight_lt φ)) (abs_lt.1 (hin φ).2.2))⟩)
    (hsep.imp_right fun hs' v hv φ he h => by
      have hp := (hs' φ).2 he
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have := combo_mem (convex_Ioi 0) hv e1 e2
        rw [mem_Ioi] at this
        linarith
      · have := combo_mem (convex_Iio 0) hv e1 e2
        rw [mem_Iio] at this
        linarith)
    hV hKV
  refine ⟨(ψ₁.trans ψ₂).trans ψ₃, union_subset (union_subset hψ₁ hψ₂) hψ₃, fun o => ?_, ?_⟩
  · set Φ := (ψ₁.trans ψ₂).trans ψ₃
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ Φ.support :=
      (ne_univ_iff_exists_notMem _).1 Φ.isCompact_support.ne_univ
    exact o.preserves_diffeomorph_of_eq_off (by simp) (Φ.diffeo 1) isPreconnected_univ
      Φ.isCompact_support.isClosed (subset_univ _) (fun x hx => Φ.fixed 1 x hx) (mem_univ x₀)
      hx₀
  -- the composite near the cores
  have main : ∀ k ∈ K, ∀ q, slotRot k q ∈ N₁ ∩ N₂ ∩ N₃ ∩ coreZone k →
      ((ψ₁.trans ψ₂).trans ψ₃).toFun 1 (slotRot k q) = slotRot k (polarPoint q.2.arg
        (‖q.2‖ + (R₁ q.2.arg - coreRadius q.2.arg))
        (q.1 + (H₁ q.2.arg (‖q.2‖ - coreRadius q.2.arg) - coreSurface q.2))) := by
    rintro k hk q ⟨⟨⟨hq₁, hq₂⟩, hq₃⟩, hqk⟩
    have e₁ := (h₁ k hk).2 q ⟨hq₁, hqk⟩
    have e₂ := (h₂ k hk).2 q ⟨hq₂, hqk⟩
    have e₃ := (h₃ k hk).2 q ⟨hq₃, hqk⟩
    simp only [zero_mul, sub_self, one_mul, sub_zero, zero_add, add_zero,
      shiftMap_zero] at e₁ e₂ e₃
    simp only [SupportedIsotopy.trans_toFun, e₁, e₂, e₃]
    rfl
  have hN : IsOpen (N₁ ∩ N₂ ∩ N₃) := (hN₁.inter hN₂).inter hN₃
  have hsub : ∀ k ∈ K, slotCore k ⊆ N₁ ∩ N₂ ∩ N₃ ∩ coreZone k := fun k hk p hp =>
    ⟨⟨⟨(h₁ k hk).1 hp, (h₂ k hk).1 hp⟩, (h₃ k hk).1 hp⟩, slotCore_subset_coreZone k hp⟩
  refine ⟨fun k hk φ => ?_, ?_⟩
  · have hq := hsub k hk (mem_slotCore.2 ⟨φ, rfl⟩)
    rw [main k hk _ hq]
    simp only [polarPoint, hn, hθ periodic_coreRadius, sub_self, hθ hRp, hθ (hHp 0),
      exp_arg_polarPoint (coreRadius_pos φ)]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp only [coreHeight]; ring
    · simp
  -- a uniform width
  have hthick : ∀ k ∈ K, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t a : ℝ, |a| < ε →
      slotRot k (stdTube (t, (a : ℂ))) ∈ N₁ ∩ N₂ ∩ N₃ ∩ coreZone k := by
    intro k hk
    have hc : Continuous fun x : ℝ × ℝ => slotRot k (stdTube (x.1, (x.2 : ℂ))) :=
      (contDiff_slotRot k).continuous.comp (contDiff_stdTube.continuous.comp
        (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)))
    have hev : Filter.Eventually (fun a : ℝ => ∀ t ∈ Icc (0 : ℝ) (2 * π),
        slotRot k (stdTube (t, (a : ℂ))) ∈ N₁ ∩ N₂ ∩ N₃ ∩ coreZone k) (𝓝 0) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      refine (hc.comp continuous_swap).continuousAt.eventually
        ((hN.inter (isOpen_coreZone k)).eventually_mem ?_)
      exact hsub k hk ⟨_, ⟨t, by simp⟩, rfl⟩
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε t a ha
    have h := hδ' (y := a) (by rw [Real.dist_eq, sub_zero]; exact ha.trans hε.2)
      (toIcoMod two_pi_pos 0 t) (Ico_subset_Icc_self (by
        simpa using toIcoMod_mem_Ico two_pi_pos 0 t))
    have hp : Periodic (fun t : ℝ => slotRot k (stdTube (t, (a : ℂ)))) (2 * π) := fun t => by
      refine congrArg _ (Prod.ext ?_ ?_)
      · simp only [stdTube]
        rw [show 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) by push_cast; ring,
          sin_add_nat_mul_two_pi]
      · simp only [stdTube]
        push_cast
        rw [add_mul (t : ℂ), Complex.exp_periodic]
    rwa [show slotRot k (stdTube (toIcoMod two_pi_pos 0 t, (a : ℂ))) =
      slotRot k (stdTube (t, (a : ℂ))) from hp.sub_zsmul_eq _] at h
  obtain ⟨ε, hε, hε40, hε0⟩ := ((Filter.eventually_all_finite (toFinite K)).2 hthick |>.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0 : ℝ) < 40 by norm_num))).and
      self_mem_nhdsWithin)).exists
  refine ⟨ε, hε0, fun k hk t a ha => ?_⟩
  simp only
  rw [main k hk _ (hε k hk t a ha)]
  have h1 := stdTube_real t (a := a) (by linarith [(abs_lt.1 ha).1])
  have h2 : (stdTube (t, (a : ℂ))).1 = coreSurface (stdTube (t, (a : ℂ))).2 := congrArg Prod.fst h1
  rw [h2, add_sub_cancel, add_sub_left_comm]

end Clasper.Polar
