/-
Thin columns over the saddles of index two standing on the hollow ball.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Exit

/-!
# Columns over the saddles of index two

Extended boxes whose sides leave the hollow ball off the holes have thin columns on it: on such a
column the exit time is negative near the cocore, positive far out, smooth, and increasing along
the rays of the first coordinate, and the column stays below the upper level.

## Main definitions

* `Kirby.sideTime`, `Kirby.IsColumns`.

## Main results

* `Kirby.IsBoxSystem.exists_columns`.
-/

open Set Filter Metric Topology Function Canon Canon.FlowHandle
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {f : W → ℝ} {φ : ℝ → W → W} {a b : ℝ} {X : W → E4} {k m : ℕ} {c : Fin k → ℂ} {ε δ ρ : ℝ}
  {Φ : E4 → W} {B : Fin m → ℂ × ℂ → W}

/-- The exit time from the hollow ball of the point of an extended box. -/
def sideTime (φ : ℝ → W → W) (Φ : E4 → W) (c : Fin k → ℂ) (ε : ℝ) (B : ℂ × ℂ → W) (q : ℂ × ℂ) :
    ℝ :=
  exitTime φ (Φ '' squeezedHollow c ε 1) (boxExtend φ B q)

/-- Columns of radius `δ` and height `ρ` on the hollow ball. -/
structure IsColumns (f : W → ℝ) (φ : ℝ → W → W) (b : ℝ) (Φ : E4 → W) (c : Fin k → ℂ) (ε : ℝ)
    (B : Fin m → ℂ × ℂ → W) (δ ρ : ℝ) : Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < δ
  /-- The height is at least one. -/
  one_le : 1 ≤ ρ
  /-- The columns are thin. -/
  thin : ρ * δ < 1
  /-- They are below the upper level. -/
  below : ∀ j q, ‖q.1‖ ≤ ρ → ‖q.2‖ ≤ δ → f (boxExtend φ (B j) q) < b
  /-- Beyond the height the exit time is positive. -/
  pos_of_le : ∀ j q, ρ ≤ ‖q.1‖ → ‖q.1‖ * ‖q.2‖ ≤ ρ * δ → 0 < sideTime φ Φ c ε (B j) q
  /-- Near the cocore it is negative. -/
  neg_of_le : ∀ j q, q.1 ≠ 0 → ‖q.1‖ ≤ ρ⁻¹ → ‖q.2‖ ≤ δ → sideTime φ Φ c ε (B j) q < 0
  /-- It is smooth. -/
  smooth : ∀ j q, q.1 ≠ 0 → ‖q.1‖ ≤ ρ → ‖q.2‖ ≤ δ →
    ContDiffAt ℝ ∞ (sideTime φ Φ c ε (B j)) q
  /-- It increases along the rays. -/
  radial : ∀ j q, q.1 ≠ 0 → ‖q.1‖ ≤ ρ → ‖q.2‖ ≤ δ →
    0 < fderiv ℝ (sideTime φ Φ c ε (B j)) q (q.1, 0)
  /-- The columns leave the hollow ball off the holes. -/
  offHoles : ∀ j q, q.1 ≠ 0 → ‖q.1‖ ≤ ρ → ‖q.2‖ ≤ δ → ∀ p ∈ squeezedHollow c ε 1,
    Φ p = boxExtend φ (B j) q → ∀ i, ε < ‖secondCoord p - c i‖

namespace IsColumns

variable (hC : IsColumns f φ b Φ c ε B δ ρ)
include hC

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
/-- The points of the columns lie in the domain of the extended boxes. -/
theorem mem_boxOrbits {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ ρ) (h2 : ‖q.2‖ ≤ δ) :
    q ∈ boxOrbits ∧ ‖q.2‖ < 2 := by
  refine ⟨(mul_le_mul h1 h2 (norm_nonneg _) (zero_le_one.trans hC.one_le)).trans_lt hC.thin, ?_⟩
  nlinarith [hC.one_le, hC.thin, hC.radius_pos]

end IsColumns

variable [T2Space W] [CompactSpace W] {o : Manifold.Orientation (𝓡 4) W} {U : Set E4}

namespace IsBoxSystem

variable (hB : IsBoxSystem f X φ a B) (h : IsHandleOrder f X φ a b)
  (hR : IsLowRegion o f φ a c ε Φ U)

include hB h

omit [T2Space W] [CompactSpace W] in
/-- A point off the cocore reaches the level. -/
theorem mem_levelReach (j : Fin m) {q : ℂ × ℂ} (hq : q ∈ boxOrbits) (hu : q.1 ≠ 0) :
    boxExtend φ (B j) q ∈ levelReach f φ a := by
  obtain ⟨h1, h2, h3⟩ := hB.flow_log_boxExtend h j hq hu
  rw [← h.isFlow.flow_mem_levelReach_iff (Real.log ‖q.1‖), h1]
  exact hB.side j _ _ h2 (h3.trans one_lt_two).le

omit [CompactSpace W] in
include hR in
/-- The exit time of an extended box read on its side. -/
theorem sideTime_eq (j : Fin m) {q : ℂ × ℂ} (hq : q ∈ boxOrbits) (hu : q.1 ≠ 0) :
    sideTime φ Φ c ε (B j) q = Real.log ‖q.1‖ +
      exitTime φ (Φ '' squeezedHollow c ε 1) (B j (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2)) := by
  rw [← (hB.flow_log_boxExtend h j hq hu).1,
    hR.exitTime_flow h (hB.mem_levelReach h j hq hu)]
  simp [sideTime]

omit [CompactSpace W] in
include hR in
/-- Extended boxes whose sides leave the hollow ball off the holes have thin columns. -/
theorem exists_columns (havoid : ∀ j u w t, ‖u‖ = 1 → ‖w‖ ≤ 1 →
      ∀ p ∈ squeezedHollow c ε 1, Φ p = φ t (B j (u, w)) → ∀ i, ε < ‖secondCoord p - c i‖) :
    ∃ δ ρ, IsColumns f φ b Φ c ε B δ ρ := by
  set T := exitTime φ (Φ '' squeezedHollow c ε 1)
  set S : Set (ℂ × ℂ) := sphere 0 1 ×ˢ closedBall 0 1
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  -- the exit time is smooth at the sides
  have hTx : ∀ j u w t, ‖u‖ = 1 → ‖w‖ ≤ 1 →
      ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ T (φ t (B j (u, w))) := by
    intro j u w t hu hw
    have hx : φ t (B j (u, w)) ∈ levelReach f φ a :=
      (h.isFlow.flow_mem_levelReach_iff t).2 (hB.side j u w hu (hw.trans one_le_two))
    obtain ⟨p, hp, -, hpe⟩ := hR.exists_exit h hx
    exact hR.contMDiffAt_exitTime h hx hp hpe
      (havoid j u w _ hu hw p hp (hpe.trans (h.isFlow.map_add _ _ _).symm))
  have hTB : ∀ j, ∀ q ∈ S, ContDiffAt ℝ ∞ (fun q => T (B j q)) q := by
    rintro j ⟨u, w⟩ hq
    have hu := mem_sphere_zero_iff_norm.1 hq.1
    have hw := mem_closedBall_zero_iff.1 hq.2
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := T) (u, w) ?_
      ((hB.box j).isLocalDiffeomorphAt (u, w)
        ⟨hu.trans_lt one_lt_two, hw.trans_lt one_lt_two⟩).contMDiffAt)
    simpa [h.isFlow.map_zero] using hTx j u w 0 hu hw
  obtain ⟨M, hM⟩ : ∃ M, ∀ j, ∀ q ∈ S, |T (B j q)| ≤ M := by
    choose M hM using fun j => hS.exists_bound_of_continuousOn
      (f := fun q => T (B j q)) fun q hq => (hTB j q hq).continuousAt.continuousWithinAt
    obtain ⟨M', hM'⟩ := (finite_range M).bddAbove
    exact ⟨M', fun j q hq => (hM j q hq).trans (hM' ⟨j, rfl⟩)⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ j, ∀ q ∈ S, ‖fderiv ℝ (fun q => T (B j q)) q‖ ≤ C := by
    choose C hC using fun j => hS.exists_bound_of_continuousOn
      (f := fun q => fderiv ℝ (fun q => T (B j q)) q) fun q hq =>
        ((hTB j q hq).continuousAt_fderiv (by simp)).continuousWithinAt
    obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
    exact ⟨C', fun j q hq => (hC j q hq).trans (hC' ⟨j, rfl⟩)⟩
  set ρ := Real.exp (|M| + 1)
  have hρ1 : 1 ≤ ρ := Real.one_le_exp (by positivity)
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ1
  -- small columns are below the upper level
  have hlow : ∀ j, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ q : ℂ × ℂ, ‖q.1‖ ≤ ρ → ‖q.2‖ ≤ d →
      f (boxExtend φ (B j) q) < b := by
    intro j
    have hcont : ∀ q ∈ (boxOrbits : Set (ℂ × ℂ)), ContinuousAt (boxExtend φ (B j)) q := fun q hq =>
      ((hB.box j).isLocalDiffeomorphAt_boxExtend h.isFlow hq).contMDiffAt.continuousAt
    have hzero : ∀ u : ℂ, ((u, 0) : ℂ × ℂ) ∈ boxOrbits := fun u => by simp [boxOrbits]
    have haxis : ∀ u : ℂ, f (boxExtend φ (B j) (u, 0)) < b := by
      intro u
      have hlim : Tendsto (fun t => f (φ t (boxExtend φ (B j) (u, 0)))) atTop (𝓝 (f (B j 0))) := by
        have h1 : Tendsto (fun t : ℝ => boxFlow t (u, (0 : ℂ))) atTop (𝓝 0) := by
          simp only [boxFlow_apply, smul_zero]
          exact Tendsto.prodMk_nhds
            (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const u) tendsto_const_nhds
        have h2 := (hcont 0 (hzero 0)).tendsto.comp h1
        rw [(hB.box j).boxExtend_of_mem h.isFlow (show (0 : ℂ × ℂ) ∈ boxOrbits from hzero 0)
          (by simp [boxDomain])] at h2
        simp_rw [(hB.box j).flow_boxExtend h.isFlow (hzero u)]
        exact (h.isMorse.1.continuous.tendsto _).comp h2
      refine lt_of_le_of_lt ?_ (h.index_middle _ ((hB.centre _).2 ⟨j, rfl⟩)).2
      simpa [h.isFlow.map_zero] using
        (h.isGradientLike.monotone_height h.isFlow h.isMorse.1 _).ge_of_tendsto hlim 0
    set O : Set (ℂ × ℂ) := {q | q ∈ boxOrbits ∧ f (boxExtend φ (B j) q) < b}
    have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun q hq => inter_mem
      (isOpen_boxOrbits.mem_nhds hq.1)
      (((h.isMorse.1.continuous.continuousAt).comp (hcont q hq.1)).eventually
        (eventually_lt_nhds hq.2))
    obtain ⟨V₁, V₂, -, hV₂, h1, h2, hsub⟩ := generalized_tube_lemma
      (isCompact_closedBall (0 : ℂ) ρ) (isCompact_singleton (x := (0 : ℂ))) hO
      (fun q hq => by
        obtain ⟨u, w⟩ := q
        obtain rfl : w = 0 := hq.2
        exact ⟨hzero u, haxis u⟩)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV₂ 0 (h2 rfl)
    filter_upwards [Ioo_mem_nhdsGT hr] with d hd q hq1 hq2
    exact (hsub (mk_mem_prod (h1 (mem_closedBall_zero_iff.2 hq1))
      (hball (mem_ball_zero_iff.2 (hq2.trans_lt hd.2))))).2
  obtain ⟨δ, hδb, hδ0, hδ1⟩ := ((eventually_all.2 hlow).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (ρ * (|C| + 2)) by positivity))).exists
  rw [lt_div_iff₀ (by positivity)] at hδ1
  have hCδ : |C| * (ρ * δ) < 1 ∧ ρ * δ < 1 :=
    ⟨by nlinarith [abs_nonneg C], by nlinarith [abs_nonneg C]⟩
  -- the sides of the points of the columns
  have hside : ∀ q : ℂ × ℂ, q.1 ≠ 0 → ‖q.1‖ * ‖q.2‖ ≤ ρ * δ →
      q ∈ boxOrbits ∧ (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2) ∈ S ∧ ‖‖q.1‖ • q.2‖ ≤ ρ * δ := by
    intro q hu hq
    have hn : ‖‖q.1‖ • q.2‖ = ‖q.1‖ * ‖q.2‖ := by rw [norm_smul, norm_norm]
    exact ⟨hq.trans_lt hCδ.2, ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu),
      mem_closedBall_zero_iff.2 (hn.trans_le (hq.trans hCδ.2.le))⟩, hn.trans_le hq⟩
  have hle : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ ρ → ‖q.2‖ ≤ δ → ‖q.1‖ * ‖q.2‖ ≤ ρ * δ := fun q h1 h2 =>
    mul_le_mul h1 h2 (norm_nonneg _) hρ.le
  have hflow : ∀ j q, q ∈ (boxOrbits : Set (ℂ × ℂ)) → q.1 ≠ 0 → boxExtend φ (B j) q =
      φ (-Real.log ‖q.1‖) (B j (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2)) := fun j q hq hu => by
    rw [← (hB.flow_log_boxExtend h j hq hu).1, ← h.isFlow.map_add, neg_add_cancel,
      h.isFlow.map_zero]
  refine ⟨δ, ρ, ⟨hδ0, hρ1, hCδ.2, hδb, fun j q h1 h2 => ?_, fun j q hu h1 h2 => ?_,
    fun j q hu h1 h2 => ?_, fun j q hu h1 h2 => ?_, fun j q hu h1 h2 p hp hpe => ?_⟩⟩
  · have hu : q.1 ≠ 0 := norm_pos_iff.1 (hρ.trans_le h1)
    obtain ⟨hqo, hqS, -⟩ := hside q hu h2
    rw [hB.sideTime_eq h hR j hqo hu]
    have h3 := Real.log_le_log hρ h1
    rw [Real.log_exp] at h3
    linarith [neg_le_of_abs_le (hM j _ hqS), le_abs_self M]
  · obtain ⟨hqo, hqS, -⟩ := hside q hu
      (hle q (h1.trans ((inv_le_one_of_one_le₀ hρ1).trans hρ1)) h2)
    rw [hB.sideTime_eq h hR j hqo hu]
    have h3 := Real.log_le_log (norm_pos_iff.2 hu) h1
    rw [Real.log_inv, Real.log_exp] at h3
    linarith [le_of_abs_le (hM j _ hqS), le_abs_self M]
  · obtain ⟨hqo, hqS, -⟩ := hside q hu (hle q h1 h2)
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := T) q ?_
      ((hB.box j).isLocalDiffeomorphAt_boxExtend h.isFlow hqo).contMDiffAt)
    rw [hflow j q hqo hu]
    exact hTx j _ _ _ (mem_sphere_zero_iff_norm.1 hqS.1) (mem_closedBall_zero_iff.1 hqS.2)
  · obtain ⟨hqo, hqS, hn⟩ := hside q hu (hle q h1 h2)
    have hK : DifferentiableAt ℝ (sideTime φ Φ c ε (B j)) q := by
      refine (ContDiffAt.differentiableAt (n := ∞) ?_ (by simp))
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := T) q ?_
        ((hB.box j).isLocalDiffeomorphAt_boxExtend h.isFlow hqo).contMDiffAt)
      rw [hflow j q hqo hu]
      exact hTx j _ _ _ (mem_sphere_zero_iff_norm.1 hqS.1) (mem_closedBall_zero_iff.1 hqS.2)
    set v : ℂ := ‖q.1‖⁻¹ • q.1
    have hd1 : HasDerivAt (fun s : ℝ => sideTime φ Φ c ε (B j) (s • q.1, q.2))
        (fderiv ℝ (sideTime φ Φ c ε (B j)) q (q.1, 0)) 1 := by
      refine HasFDerivAt.comp_hasDerivAt (x := (1 : ℝ)) (f := fun s : ℝ => (s • q.1, q.2))
        (by simpa using hK.hasFDerivAt) (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const q.1
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (s * ‖q.1‖) + T (B j (v, (s * ‖q.1‖) • q.2)))
        (1 + fderiv ℝ (fun q => T (B j q)) (v, ‖q.1‖ • q.2) (0, ‖q.1‖ • q.2)) 1 := by
      have hl : HasDerivAt (fun s : ℝ => s * ‖q.1‖) ‖q.1‖ 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖q.1‖
      refine HasDerivAt.add ?_ (HasFDerivAt.comp_hasDerivAt (x := (1 : ℝ))
        (l := fun q => T (B j q)) (f := fun s : ℝ => (v, (s * ‖q.1‖) • q.2))
        (by simpa using ((hTB j _ hqS).differentiableAt (by simp)).hasFDerivAt)
        ((hasDerivAt_const _ _).prodMk (hl.smul_const q.2)))
      simpa [div_self (norm_ne_zero_iff.2 hu)] using
        hl.log (by simpa using hu)
    have hev : (fun s : ℝ => sideTime φ Φ c ε (B j) (s • q.1, q.2)) =ᶠ[𝓝 1]
        fun s : ℝ => Real.log (s * ‖q.1‖) + T (B j (v, (s * ‖q.1‖) • q.2)) := by
      have hc : ∀ᶠ s in 𝓝 (1 : ℝ), ((s • q.1, q.2) : ℂ × ℂ) ∈ boxOrbits :=
        ((continuous_id.smul continuous_const).prodMk continuous_const).tendsto' 1 q (by simp)
          |>.eventually (isOpen_boxOrbits.mem_nhds hqo)
      filter_upwards [hc, eventually_gt_nhds one_pos] with s hs hs0
      rw [hB.sideTime_eq h hR j hs (smul_ne_zero hs0.ne' hu)]
      simp only [norm_smul, Real.norm_of_nonneg hs0.le, mul_inv, smul_smul, v]
      rw [mul_right_comm s⁻¹, inv_mul_cancel₀ hs0.ne', one_mul]
    rw [hd1.unique (hd2.congr_of_eventuallyEq hev)]
    have hz : ‖((0, ‖q.1‖ • q.2) : ℂ × ℂ)‖ ≤ ρ * δ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact hn
    have h3 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun q => T (B j q)) (v, ‖q.1‖ • q.2))
      (0, ‖q.1‖ • q.2)).trans (mul_le_mul ((hC j _ hqS).trans (le_abs_self C)) hz (norm_nonneg _)
        (abs_nonneg C))
    rw [Real.norm_eq_abs] at h3
    linarith [neg_le_of_abs_le h3, hCδ.1]
  · obtain ⟨hqo, hqS, -⟩ := hside q hu (hle q h1 h2)
    exact havoid j _ _ _ (mem_sphere_zero_iff_norm.1 hqS.1) (mem_closedBall_zero_iff.1 hqS.2) p hp
      (hpe.trans (hflow j q hqo hu))

end IsBoxSystem

end Kirby

end
