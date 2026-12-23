/-
Hyperbolic structures on a cusp that are not complete near the end.
-/
import Canon.Hyperbolic.Completion
import Canon.Lemmas.Checks.HyperbolicPathDistance
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.CuspDeformationIncomplete
import Canon.Lemmas.Hyperbolic.CuspDeformationPath
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.HoroballNest

/-!
# Cauchy sequences that leave a cusp

Let the group of a complete hyperbolic structure `S` on `X` keep the heights of the points of `H³`,
and let `P` be a second hyperbolic structure on `X` whose developing map sends a vertical line to a
curve of finite length. Then the images in `X` of the points `(0, n)` are a Cauchy sequence for the
path metric of `P` without a limit in `X`. There are two examples: the model deformation of a cusp,
where the vertical lines are sent to rays that end on a geodesic, and the collar of a cusp or of its
model deformation, which is the part below some height.

* `ComparisonTheorems.CompleteEnd.exists_cauchy_forall_not_tendsto_of_dist_le`: the criterion.
* `ComparisonTheorems.CompleteEnd.exists_cauchy_forall_not_tendsto`: the model deformation.
* `ComparisonTheorems.CompleteEnd.exists_cauchy_forall_not_tendsto_cuspCollar`: the collar.
-/

open Filter Hyperbolic Set Topology

noncomputable section

namespace ComparisonTheorems.CompleteEnd

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- A set between two horoballs that a horizontal translation maps onto itself contains all points
of large height. -/
theorem exists_setOf_lt_t_subset {τ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {c : ℂ} (hc : c ≠ 0) (hτ : ∀ p, τ p = Hyperbolic.UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
    {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ} {N : Set Hyperbolic.UpperHalfSpace}
    (h2 : horoball g₂ ⊆ N) (h1 : N ⊆ horoball g₁) (hN : τ '' N = N) :
    ∃ T : ℝ, {p | T < p.t} ⊆ N := by
  obtain ⟨T, -, hT⟩ := exists_forall_lt_t_smul_mem_horoball (g₀ := 1) hc
    (fun p => by rw [one_smul, one_smul]; exact hτ p) h2 h1 hN
  exact ⟨T, fun p hp => h2 (by simpa using hT p hp)⟩

/-- If the developing map of `P` moves the points of a vertical line at the heights `t ≤ t'` to
points at distance at most `G t' - G t`, then the images in `X` of these points are at distance at
most `G t' - G t` for the path metric of `P`. -/
theorem hyperbolicEDist_mk_mk_le {P : DevelopingPair S.homeomorph} {G : ℝ → ℝ} {z : ℂ}
    (h : ∀ (t t' : ℝ) (ht : 0 < t) (htt : t ≤ t'),
      dist (P.dev (Hyperbolic.UpperHalfSpace.mk z t ht))
        (P.dev (Hyperbolic.UpperHalfSpace.mk z t' (ht.trans_le htt))) ≤ G t' - G t)
    {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') :
    P.hyperbolicEDist (S.proj (Hyperbolic.UpperHalfSpace.mk z t ht))
        (S.proj (Hyperbolic.UpperHalfSpace.mk z t' (ht.trans_le htt))) ≤
      ENNReal.ofReal (G t' - G t) := by
  have hpos : ∀ s : unitInterval, 0 < t + s * (t' - t) := fun s =>
    add_pos_of_pos_of_nonneg ht (mul_nonneg s.2.1 (sub_nonneg.2 htt))
  have hmono : ∀ s r : unitInterval, s ≤ r → t + s * (t' - t) ≤ t + r * (t' - t) := fun s r hsr =>
    add_le_add_right (mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.2 hsr) (sub_nonneg.2 htt)) t
  have hG : ∀ s r : unitInterval, s ≤ r → G (t + s * (t' - t)) ≤ G (t + r * (t' - t)) :=
    fun s r hsr => sub_nonneg.1 (dist_nonneg.trans (h _ _ (hpos s) (hmono s r hsr)))
  let a : C(unitInterval, Hyperbolic.UpperHalfSpace) :=
    ⟨fun s => Hyperbolic.UpperHalfSpace.mk z (t + s * (t' - t)) (hpos s), by
      rw [Hyperbolic.UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
      show Continuous fun s : unitInterval => ((z, t + s * (t' - t)) : ℂ × ℝ)
      fun_prop⟩
  have h0 : a 0 = Hyperbolic.UpperHalfSpace.mk z t ht :=
    Hyperbolic.UpperHalfSpace.ext rfl (by simp [a])
  have h1 : a 1 = Hyperbolic.UpperHalfSpace.mk z t' (ht.trans_le htt) :=
    Hyperbolic.UpperHalfSpace.ext rfl (by simp [a])
  refine iInf_le_of_le a
    (iInf_le_of_le (congrArg S.proj h0) (iInf_le_of_le (congrArg S.proj h1) ?_))
  refine (eVariationOn_le_of_forall_edist_le (G := fun s : unitInterval => G (t + s * (t' - t)))
    (a := 0) (b := 1) (fun s _ r _ hsr => hG s r hsr) (fun s _ r _ hsr => ?_)
    (fun s _ => hG 0 s unitInterval.nonneg') fun s _ => hG s 1 unitInterval.le_one').trans_eq
    (by simp)
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (h _ _ (hpos s) (hmono s r hsr))

/-- **An incomplete end.** Let the group of `S` keep the heights of points. If the developing map of
`P` moves the points of the vertical line over `0` at the heights `t ≤ t'` to points at distance at
most `G t' - G t`, where `G` converges at infinity, then the image in `X` of every horoball about
infinity contains a Cauchy sequence for the path metric of `P` without a limit in `X`. -/
theorem exists_cauchy_forall_not_tendsto_of_dist_le
    (hΓ : ∀ γ ∈ S.Γ, ∀ p : Hyperbolic.UpperHalfSpace, (γ p).t = p.t)
    {P : DevelopingPair S.homeomorph} {G : ℝ → ℝ} {L : ℝ} (hG : Tendsto G atTop (𝓝 L))
    (h : ∀ (t t' : ℝ) (ht : 0 < t) (htt : t ≤ t'),
      dist (P.dev (Hyperbolic.UpperHalfSpace.mk 0 t ht))
        (P.dev (Hyperbolic.UpperHalfSpace.mk 0 t' (ht.trans_le htt))) ≤ G t' - G t) (T : ℝ) :
    ∃ u : ℕ → X, (∀ n, u n ∈ S.proj '' {p | T < p.t}) ∧
      (∀ ε > 0, ∃ k, ∀ i ≥ k, ∀ j ≥ k, P.hyperbolicEDist (u i) (u j) < ε) ∧
      ∀ x, ¬ Tendsto u atTop (𝓝 x) := by
  have hpos : ∀ n : ℕ, 0 < |T| + 1 + n := fun n => by positivity
  have hsymm : ∀ x y, P.hyperbolicEDist x y = P.hyperbolicEDist y x := fun x y => by
    obtain ⟨m, -, hm, -⟩ := Checks.HyperbolicPathDistance.exists_metricSpace P
    rw [← hm, ← hm, edist_comm]
  refine ⟨fun n => S.proj (Hyperbolic.UpperHalfSpace.mk 0 (|T| + 1 + n) (hpos n)), fun n => ?_,
    fun ε hε => ?_, fun x hx => ?_⟩
  · exact ⟨_, show T < |T| + 1 + n by linarith [le_abs_self T, n.cast_nonneg (α := ℝ)], rfl⟩
  · have hc : CauchySeq fun n : ℕ => G (|T| + 1 + n) :=
      (hG.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)).cauchySeq
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨r, ENNReal.ofReal_pos.1 hrε.1, hrε.2⟩
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.1 hc δ hδ
    have key : ∀ i ≥ k, ∀ j ≥ i, P.hyperbolicEDist
        (S.proj (Hyperbolic.UpperHalfSpace.mk 0 (|T| + 1 + i) (hpos i)))
        (S.proj (Hyperbolic.UpperHalfSpace.mk 0 (|T| + 1 + j) (hpos j))) < ε := fun i hi j hj =>
      ((hyperbolicEDist_mk_mk_le h (hpos i) (add_le_add_right (Nat.cast_le.2 hj) _)).trans
        (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
          (hk j (hi.trans hj) i hi).le))).trans_lt hδε
    refine ⟨k, fun i hi j hj => ?_⟩
    rcases le_total i j with hij | hij
    · exact key i hi j hij
    · rw [hsymm]
      exact key j hj i hij
  · obtain ⟨q, rfl⟩ := S.proj_surj x
    have hopen : IsOpen {p : Hyperbolic.UpperHalfSpace | p.t ∈ Iio (q.t + 1)} :=
      isOpen_lt (continuous_snd.comp Hyperbolic.UpperHalfSpace.continuous_coords) continuous_const
    obtain ⟨k, hk⟩ := eventually_atTop.1
      (hx.eventually ((S.proj_isOpenMap _ hopen).mem_nhds ⟨q, lt_add_one q.t, rfl⟩))
    obtain ⟨n, hn⟩ := exists_nat_gt (q.t + 1)
    have h1 := (S.proj_mem_image_setOf_t_mem_iff hΓ _ _).1 (hk (max k n) (le_max_left _ _))
    rw [Hyperbolic.UpperHalfSpace.mk_t, mem_Iio] at h1
    have h2 : (n : ℝ) ≤ (max k n : ℕ) := Nat.cast_le.2 (le_max_right _ _)
    linarith [abs_nonneg T]

variable (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : Hyperbolic.UpperHalfSpace,
  γ p = Hyperbolic.UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

include hΓ in
/-- Horizontal translations keep the heights of points. -/
theorem t_apply_of_forall_mem (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (hγ : γ ∈ S.Γ) (p : Hyperbolic.UpperHalfSpace) : (γ p).t = p.t := by
  obtain ⟨c, hc⟩ := hΓ γ hγ
  rw [hc, Hyperbolic.UpperHalfSpace.mk_t]

/-- In the model deformation of a cusp with parameter `w ≠ 0` the image of every horoball about
infinity contains a Cauchy sequence without a limit. -/
theorem exists_cauchy_forall_not_tendsto {w : ℂ} (hw : w ≠ 0) (T : ℝ) :
    ∃ u : ℕ → X, (∀ n, u n ∈ S.proj '' {p | T < p.t}) ∧
      (∀ ε > 0, ∃ k, ∀ i ≥ k, ∀ j ≥ k,
        (DevelopingPair.cuspDeformation hΓ w).hyperbolicEDist (u i) (u j) < ε) ∧
      ∀ x, ¬ Tendsto u atTop (𝓝 x) := by
  have hw' := norm_pos_iff.2 hw
  refine exists_cauchy_forall_not_tendsto_of_dist_le (t_apply_of_forall_mem hΓ)
    (G := fun t => -Real.arsinh (1 / (‖w‖ * t))) (L := -Real.arsinh 0) ?_
    (fun t t' ht htt => ?_) T
  · simp only [one_div]
    exact ((Real.continuous_arsinh.tendsto 0).comp (tendsto_inv_atTop_zero.comp
      (Tendsto.const_mul_atTop hw' tendsto_id))).neg
  · have h : Real.arsinh (1 / (‖w‖ * t')) ≤ Real.arsinh (1 / (‖w‖ * t)) :=
      Real.arsinh_le_arsinh.2 (one_div_le_one_div_of_le (mul_pos hw' ht)
        (mul_le_mul_of_nonneg_left htt hw'.le))
    refine (dist_cuspDev_mk_mk hw 0 ht (ht.trans_le htt)).le.trans (le_of_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    ring

/-- In the collar of a cusp, and in that of its model deformation with parameter `w`, the image of
every horoball about infinity contains a Cauchy sequence without a limit. -/
theorem exists_cauchy_forall_not_tendsto_cuspCollar {w : ℂ} {σ : ℝ} (hσ : σ ≠ 0) (T : ℝ) :
    ∃ u : ℕ → X, (∀ n, u n ∈ S.proj '' {p | T < p.t}) ∧
      (∀ ε > 0, ∃ k, ∀ i ≥ k, ∀ j ≥ k,
        (DevelopingPair.cuspCollar hΓ w σ).hyperbolicEDist (u i) (u j) < ε) ∧
      ∀ x, ¬ Tendsto u atTop (𝓝 x) := by
  have hσ' := abs_pos.2 hσ
  have h0 : ∀ s : ℝ, 0 < s → 0 < s / (1 + |σ| * s) := fun s hs => by positivity
  rcases eq_or_ne w 0 with rfl | hw
  · refine exists_cauchy_forall_not_tendsto_of_dist_le (t_apply_of_forall_mem hΓ)
      (G := fun t => -Real.log (t⁻¹ + |σ|)) (L := -Real.log (0 + |σ|)) ?_ (fun t t' ht htt => ?_) T
    · exact ((tendsto_inv_atTop_zero.add_const |σ|).log (by simpa using hσ)).neg
    · have ht' := ht.trans_le htt
      have e : ∀ s : ℝ, 0 < s → Real.log (s / (1 + |σ| * s)) = -Real.log (s⁻¹ + |σ|) :=
        fun s hs => by
          have : 0 < 1 + |σ| * s := by positivity
          rw [← Real.log_inv]
          congr 1
          field_simp
      have h1 : Real.log (t'⁻¹ + |σ|) ≤ Real.log (t⁻¹ + |σ|) :=
        Real.log_le_log (by positivity) (add_le_add_left (inv_anti₀ ht htt) _)
      show dist (cuspDev 0 (UpperHalfSpace.squeeze σ _))
        (cuspDev 0 (UpperHalfSpace.squeeze σ _)) ≤ _
      rw [cuspDev_zero, cuspDev_zero]
      refine (dist_mk_mk_of_z_eq 0 (h0 t ht) (h0 t' ht')).le.trans (le_of_eq ?_)
      rw [Real.log_div (h0 t' ht').ne' (h0 t ht).ne', e t ht, e t' ht', abs_of_nonneg (by linarith)]
  · have hw' := norm_pos_iff.2 hw
    refine exists_cauchy_forall_not_tendsto_of_dist_le (t_apply_of_forall_mem hΓ)
      (G := fun t => -Real.arsinh ((t⁻¹ + |σ|) / ‖w‖)) (L := -Real.arsinh ((0 + |σ|) / ‖w‖)) ?_
      (fun t t' ht htt => ?_) T
    · exact ((Real.continuous_arsinh.tendsto _).comp
        ((tendsto_inv_atTop_zero.add_const |σ|).div_const ‖w‖)).neg
    · have ht' := ht.trans_le htt
      have e : ∀ s : ℝ, 0 < s → 1 / (‖w‖ * (s / (1 + |σ| * s))) = (s⁻¹ + |σ|) / ‖w‖ :=
        fun s hs => by
          have : 0 < 1 + |σ| * s := by positivity
          field_simp
      have h1 : Real.arsinh ((t'⁻¹ + |σ|) / ‖w‖) ≤ Real.arsinh ((t⁻¹ + |σ|) / ‖w‖) :=
        Real.arsinh_le_arsinh.2 (div_le_div_of_nonneg_right (add_le_add_left (inv_anti₀ ht htt) _)
          hw'.le)
      refine (dist_cuspDev_mk_mk hw 0 (h0 t ht) (h0 t' ht')).le.trans (le_of_eq ?_)
      rw [e t ht, e t' ht', abs_of_nonneg (sub_nonneg.2 h1)]
      ring

end ComparisonTheorems.CompleteEnd

end
