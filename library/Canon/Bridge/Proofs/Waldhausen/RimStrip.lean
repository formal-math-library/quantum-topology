/-
Bands of a surface about the rims of a disc system.
-/
import Canon.Bridge.Proofs.Waldhausen.BandMoves
import Canon.Bridge.Proofs.Waldhausen.BandSum.Coordinates
import Canon.Bridge.Proofs.Waldhausen.Returns

/-!
# Strips about rims

Where `k = 0` is the surface `h = 0` near a rim, the cylinder of the chart of the disc is a band
of `k = 0` with the rim as core, and the height tells its two halves apart.  So the two ends of a
return to the rim lie in one half, and a move that keeps `k = 0` and fixes the rims carries a
return to a return.

## Main results

* `WaldhausenSphere.DiscSystem.IsRimStrip`, `WaldhausenSphere.DiscSystem.exists_rimStrip`.
* `WaldhausenSphere.DiscSystem.Return.side_rimStrip`: the ends of a return are in one half.
* `WaldhausenSphere.DiscSystem.Return.exists_map`: returns are moved to returns.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k : N → ℝ}

/-- The middle of the strip is the core by the angle `2π` times the parameter. -/
theorem Band.strip_zero_eq_curve (a : Band k) (v : ℝ) :
    a.strip (0, v) = a.curve (2 * π * v) := by
  simp [Band.strip, Band.curve, stripCoord]

/-- A moved band has the moved core curve. -/
theorem Band.curve_map (a : Band k) {k' : N → ℝ} (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hΦ : ∀ x, k x = 0 → k' (Φ x) = 0) (t : ℝ) : (a.map Φ hΦ).curve t = Φ (a.curve t) := rfl

namespace DiscSystem

variable (D : DiscSystem h)

/-- A band of `k = 0` whose core is the rim of the `j`th disc, whose annulus fills the surface
near the rim and whose radius rises with the height in the chart. -/
structure IsRimStrip (j : Fin D.card) (r : Band k) : Prop where
  eq_rim : ∀ z : ℂ, ‖z‖ = 1 → r.toFun z = D.chart j (z, 0)
  core_eq : r.core = D.rim j
  mem_target : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → r.toFun z ∈ (D.chart j).target
  height_pos_iff : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 →
    (0 < ((D.chart j).symm (r.toFun z)).2 ↔ 1 < ‖z‖)
  height_neg_iff : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 →
    (((D.chart j).symm (r.toFun z)).2 < 0 ↔ ‖z‖ < 1)
  eventually_mem : ∀ x ∈ D.rim j, ∀ᶠ y in 𝓝 x, k y = 0 →
    y ∈ r.toFun '' {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}

variable {D}

/-- Where the zeros of `k` are those of `h`, a point at height zero of a chart is on the rim. -/
theorem mem_rim_of_height_eq_zero {j : Fin D.card} {y : N} (hy : y ∈ (D.chart j).target)
    (hh : h y = 0) (h0 : ((D.chart j).symm y).2 = 0) : y ∈ D.rim j := by
  have hp := (D.chart j).map_target hy
  refine ⟨((D.chart j).symm y).1, mem_sphere_zero_iff_norm.2
    (((D.isMeridianChart j).eq_zero_iff _ hp).1 ?_), ?_⟩
  · rw [(D.chart j).right_inv hy, hh]
  · show D.chart j (((D.chart j).symm y).1, 0) = y
    rw [← h0]
    exact (D.chart j).right_inv hy

variable (D)

/-- A rim near which `k` has the zeros of `h` has a strip, as near to it as desired. -/
theorem exists_rimStrip
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0))
    (j : Fin D.card) {W : Set N} (hW : IsOpen W) (hrW : D.rim j ⊆ W) :
    ∃ r : Band k, D.IsRimStrip j r ∧
      r.toFun '' {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} ⊆ W ∩ (D.chart j).target := by
  set e := D.chart j
  set G := interior {y | k y = 0 ↔ h y = 0}
  set U := e.source ∩ e ⁻¹' (W ∩ G)
  have hU : IsOpen U := e.isOpen_inter_preimage (hW.inter isOpen_interior)
  have hrimU : ∀ z : ℂ, ‖z‖ = 1 → ((z, (0 : ℝ)) : ℂ × ℝ) ∈ U := fun z hz => by
    have hm : e (z, 0) ∈ D.rim j := mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)
    exact ⟨D.disc_subset_source hz.le, hrW hm, mem_interior_iff_mem_nhds.2
      ((hkh _ (mem_iUnion.2 ⟨j, hm⟩)).mono fun y hy => hy.2)⟩
  have hev : ∀ᶠ c : ℝ in 𝓝 0, ∀ q ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, (q.1, c * q.2) ∈ U := by
    refine ((isCompact_sphere _ _).prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun q hq => ?_
    exact ((by fun_prop : Continuous fun r : ℝ × ℂ × ℝ => (r.2.1, r.1 * r.2.2)).tendsto' (0, q)
      (q.1, 0) (by simp)).eventually_mem
        (hU.mem_nhds (hrimU q.1 (mem_sphere_zero_iff_norm.1 hq.1)))
  obtain ⟨c, hcU, hc⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  replace hc : 0 < c := hc
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos (x := (2 : ℝ))]
  set q : ℂ → ℂ × ℝ := fun z => (‖z‖⁻¹ • z, c * Real.log ‖z‖)
  have habs : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → 0 < ‖z‖ ∧ |Real.log ‖z‖| < Real.log 2 :=
    fun z hz => by
      have h0 : 0 < ‖z‖ := lt_trans (by norm_num) hz.1
      refine ⟨h0, abs_lt.2 ⟨?_, Real.log_lt_log h0 hz.2⟩⟩
      have h1 := Real.log_lt_log (by norm_num) hz.1
      rwa [one_div, Real.log_inv] at h1
  have hq : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → q z ∈ U ∧ ‖(q z).1‖ = 1 := fun z hz => by
    obtain ⟨h0, h1⟩ := habs z hz
    have hn : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    exact ⟨hcU (‖z‖⁻¹ • z, Real.log ‖z‖)
      ⟨mem_sphere_zero_iff_norm.2 hn, abs_le.1 (h1.le.trans hl1)⟩, hn⟩
  have hL : ContDiff ℝ ∞ fun p : ℂ × ℝ => Real.exp (p.2 / c) • p.1 :=
    (Real.contDiff_exp.comp (contDiff_snd.div_const c)).smul contDiff_fst
  have hPr : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 →
      Real.exp ((e.symm (e (q z))).2 / c) • (e.symm (e (q z))).1 = z := fun z hz => by
    rw [e.left_inv (hq z hz).1.1]
    show Real.exp (c * Real.log ‖z‖ / c) • ‖z‖⁻¹ • z = z
    rw [mul_div_cancel_left₀ _ hc.ne', Real.exp_log (habs z hz).1, smul_inv_smul₀ (habs z hz).1.ne']
  have hopen : IsOpen {z : ℂ | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} := isOpen_Ioo.preimage continuous_norm
  let r : Band k :=
    { toFun := fun z => e (q z)
      contMDiffOn := by
        have hqs : ContDiffOn ℝ ∞ q {z : ℂ | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} := fun z hz => by
          have h0 : z ≠ 0 := norm_pos_iff.1 (habs z hz).1
          exact ((((contDiffAt_norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul contDiffAt_id).prodMk
            (contDiffAt_const.mul ((contDiffAt_norm ℝ h0).log
              (norm_ne_zero_iff.2 h0)))).contDiffWithinAt
        exact (D.isMeridianChart j).contMDiffOn.comp hqs.contMDiffOn fun z hz => (hq z hz).1.1
      injOn := fun v hv w hw hvw => by
        replace hvw : e (q v) = e (q w) := hvw
        rw [← hPr v hv, hvw, hPr w hw]
      exists_leftInverse := fun z hz =>
        ⟨fun x => Real.exp ((e.symm x).2 / c) • (e.symm x).1,
          hL.contMDiff.contMDiffAt.comp _ ((D.isMeridianChart j).contMDiffOn_symm.contMDiffAt
            (e.open_target.mem_nhds (e.map_source (hq z hz).1.1))),
          by filter_upwards [hopen.mem_nhds hz] with v hv using hPr v hv⟩
      map_eq_zero := fun z hz => by
        obtain ⟨hm, hn⟩ := hq z hz
        have hG : k (e (q z)) = 0 ↔ h (e (q z)) = 0 :=
          interior_subset (s := {y | k y = 0 ↔ h y = 0}) hm.2.2
        exact hG.2 (((D.isMeridianChart j).eq_zero_iff _ hm.1).2 hn) }
  have heq : ∀ z : ℂ, ‖z‖ = 1 → r.toFun z = e (z, 0) := fun z hz => by
    show e (‖z‖⁻¹ • z, c * Real.log ‖z‖) = e (z, 0)
    rw [hz, inv_one, one_smul, Real.log_one, mul_zero]
  have hheight : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 →
      (e.symm (r.toFun z)).2 = c * Real.log ‖z‖ := fun z hz => by
    show (e.symm (e (q z))).2 = _
    rw [e.left_inv (hq z hz).1.1]
  refine ⟨r, ⟨heq, ?_, fun z hz => e.map_source (hq z hz).1.1, fun z hz => ?_, fun z hz => ?_,
    ?_⟩, ?_⟩
  · exact image_congr fun z hz => heq z (mem_sphere_zero_iff_norm.1 hz)
  · rw [hheight z hz, mul_pos_iff_of_pos_left hc, Real.log_pos_iff (habs z hz).1.le]
  · rw [hheight z hz, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hc, neg_pos,
      Real.log_neg_iff (habs z hz).1]
  · rintro x ⟨z, hz, rfl⟩
    have hzU := hrimU z (mem_sphere_zero_iff_norm.1 hz)
    have hp0 : ∀ᶠ p : ℂ × ℝ in 𝓝 (z, 0), |p.2| < c * Real.log 2 ∧ p ∈ U :=
      ((continuous_snd.abs.tendsto (z, (0 : ℝ))).eventually_lt_const
        (show |(0 : ℝ)| < c * Real.log 2 by rw [abs_zero]; positivity)).and (hU.mem_nhds hzU)
    have hev' : ∀ᶠ y in 𝓝 (e (z, 0)), y ∈ e.target ∧ |(e.symm y).2| < c * Real.log 2 ∧
        e.symm y ∈ U :=
      (e.open_target.eventually_mem (e.map_source hzU.1)).and
        ((e.tendsto_symm hzU.1).eventually hp0)
    filter_upwards [hev'] with y hy hky
    obtain ⟨hyt, hlt, hyU⟩ := hy
    have hh : h y = 0 := by
      have hG : k (e (e.symm y)) = 0 ↔ h (e (e.symm y)) = 0 :=
        interior_subset (s := {y | k y = 0 ↔ h y = 0}) hyU.2.2
      rw [e.right_inv hyt] at hG
      exact hG.1 hky
    have hn : ‖(e.symm y).1‖ = 1 := ((D.isMeridianChart j).eq_zero_iff _ hyU.1).1 (by
      rw [e.right_inv hyt, hh])
    set w := Real.exp ((e.symm y).2 / c) • (e.symm y).1
    have hwn : ‖w‖ = Real.exp ((e.symm y).2 / c) := by
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · rw [hwn, ← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num), Real.exp_lt_exp, one_div,
        Real.log_inv, lt_div_iff₀ hc]
      linarith
    · rw [hwn, ← Real.exp_log two_pos, Real.exp_lt_exp, div_lt_iff₀ hc]
      linarith
    · show e (‖w‖⁻¹ • w, c * Real.log ‖w‖) = y
      rw [hwn, Real.log_exp, inv_smul_smul₀ (Real.exp_ne_zero _), mul_div_cancel₀ _ hc.ne']
      exact e.right_inv hyt
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hq z hz).1.2.1, e.map_source (hq z hz).1.1⟩

namespace Return

variable {D} {a : Band k} (R : D.Return a)

/-- The rim strip near an end of a return holds the arc in the half of the side of the return. -/
theorem eventually_mem_half {r : Band k} (hr : D.IsRimStrip R.index r) {t₀ : ℝ} {l : Filter ℝ}
    (hl : l ≤ 𝓝 t₀) (ht₀ : a.curve t₀ ∈ D.rim R.index)
    (hside : ∀ᶠ t in l, 0 < R.side * D.heightAlong a R.index t) :
    ∀ᶠ t in l, a.curve t ∈ r.toFun ''
      {z | ‖z‖ ∈ if 0 < R.side then Ioo (1 : ℝ) 2 else Ioo (1 / 2) 1} := by
  filter_upwards [hside, hl ((a.continuous_curve.tendsto t₀).eventually
    (hr.eventually_mem _ ht₀))] with t ht hmem
  obtain ⟨z, hz, hzt⟩ := hmem (a.curve_eq_zero t)
  refine ⟨z, ?_, hzt⟩
  rw [heightAlong, ← hzt] at ht
  show ‖z‖ ∈ (if 0 < R.side then Ioo (1 : ℝ) 2 else Ioo (1 / 2) 1)
  split_ifs with hs
  · exact ⟨(hr.height_pos_iff z hz).1 ((mul_pos_iff_of_pos_left hs).1 ht), hz.2⟩
  · refine ⟨hz.1, (hr.height_neg_iff z hz).1 ?_⟩
    nlinarith [(not_lt.1 hs).lt_of_ne R.side_ne_zero]

/-- The two ends of a return lie in one half of the rim strip. -/
theorem side_rimStrip {r : Band k} (hr : D.IsRimStrip R.index r) :
    ((∀ᶠ v in 𝓝[>] (R.first / (2 * π)), a.strip (0, v) ∈ r.toFun '' {z | ‖z‖ ∈ Ioo 1 2}) ∧
        ∀ᶠ v in 𝓝[<] (R.last / (2 * π)), a.strip (0, v) ∈ r.toFun '' {z | ‖z‖ ∈ Ioo 1 2}) ∨
      ((∀ᶠ v in 𝓝[>] (R.first / (2 * π)),
          a.strip (0, v) ∈ r.toFun '' {z | ‖z‖ ∈ Ioo (1 / 2) 1}) ∧
        ∀ᶠ v in 𝓝[<] (R.last / (2 * π)),
          a.strip (0, v) ∈ r.toFun '' {z | ‖z‖ ∈ Ioo (1 / 2) 1}) := by
  have hπ : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have key : ∀ t : ℝ, Tendsto (fun v : ℝ => 2 * π * v) (𝓝[>] (t / (2 * π))) (𝓝[>] t) ∧
      Tendsto (fun v : ℝ => 2 * π * v) (𝓝[<] (t / (2 * π))) (𝓝[<] t) := fun t => by
    have ht : Tendsto (fun v : ℝ => 2 * π * v) (𝓝 (t / (2 * π))) (𝓝 t) :=
      (continuous_const.mul continuous_id).tendsto' _ _ (mul_div_cancel₀ _ hπ.ne')
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht.mono_left nhdsWithin_le_nhds) ?_,
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht.mono_left nhdsWithin_le_nhds)
        ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with v (hv : t / (2 * π) < v)
      exact (div_lt_iff₀' hπ).1 hv
    · filter_upwards [self_mem_nhdsWithin] with v (hv : v < t / (2 * π))
      exact (lt_div_iff₀' hπ).1 hv
  have h₀ := (key R.first).1.eventually
    (R.eventually_mem_half hr nhdsWithin_le_nhds R.first_mem R.eventually_first)
  have h₁ := (key R.last).2.eventually
    (R.eventually_mem_half hr nhdsWithin_le_nhds R.last_mem R.eventually_last)
  simp only [← a.strip_zero_eq_curve] at h₀ h₁
  by_cases hs : 0 < R.side
  · simp only [hs, if_true] at h₀ h₁
    exact Or.inl ⟨h₀, h₁⟩
  · simp only [hs, if_false] at h₀ h₁
    exact Or.inr ⟨h₀, h₁⟩

/-- A diffeomorphism that keeps the zeros of `k` and fixes the rims carries a return to a return. -/
theorem exists_map
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0))
    (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : ∀ x, k x = 0 → k (Φ x) = 0) (hfix : ∀ x ∈ D.rims, Φ x = x) :
    ∃ R' : D.Return (a.map Φ hΦ), R'.index = R.index ∧ R'.first = R.first ∧ R'.last = R.last := by
  set j := R.index
  set e := D.chart j
  have hrim : ∀ x ∈ D.rim j, x ∈ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)
  -- a strip so thin that its image stays where the surfaces agree
  set W := Φ ⁻¹' (e.target ∩ interior {y | k y = 0 ↔ h y = 0})
  have hrW : D.rim j ⊆ W := fun x hx => by
    have hx' : x ∈ D.rims := mem_iUnion.2 ⟨j, hx⟩
    show Φ x ∈ e.target ∩ interior {y | k y = 0 ↔ h y = 0}
    rw [hfix x hx']
    exact ⟨hrim x hx, mem_interior_iff_mem_nhds.2 ((hkh x hx').mono fun y hy => hy.2)⟩
  obtain ⟨r, hr, hrimg⟩ := D.exists_rimStrip hkh j
    ((e.open_target.inter isOpen_interior).preimage Φ.continuous) hrW
  set I := if 0 < R.side then Ioo (1 : ℝ) 2 else Ioo (1 / 2) 1
  have hI : ∀ ρ ∈ I, ρ ∈ Ioo (1 / 2 : ℝ) 2 ∧ ρ ≠ 1 ∧ 0 < ρ := by
    intro ρ hρ
    simp only [I] at hρ
    split_ifs at hρ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hρ.1, hρ.2]
  -- the height of the moved point has one sign on a half of the strip
  set F : ℝ × ℝ → ℝ := fun p =>
    (e.symm (Φ (r.toFun (p.1 • Complex.exp (p.2 * Complex.I))))).2
  have hnorm : ∀ p : ℝ × ℝ, p.1 ∈ I → ‖p.1 • Complex.exp (p.2 * Complex.I)‖ = p.1 := fun p hp => by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (hI _ hp).2.2.le]
  have hFc : ContinuousOn F (I ×ˢ univ) := by
    refine continuous_snd.comp_continuousOn (e.continuousOn_symm.comp
      (Φ.continuous.comp_continuousOn
      (r.contMDiffOn.continuousOn.comp (by fun_prop) fun p hp => ?_)) fun p hp => ?_)
    · rw [mem_ofPred_eq, hnorm p hp.1]
      exact (hI _ hp.1).1
    · exact (hrimg (mem_image_of_mem _ (by
        rw [mem_ofPred_eq, hnorm p hp.1]
        exact (hI _ hp.1).1))).1.1
  have hF0 : ∀ p ∈ I ×ˢ (univ : Set ℝ), F p ≠ 0 := fun p hp h0 => by
    have hz : ‖p.1 • Complex.exp (p.2 * Complex.I)‖ ∈ Ioo (1 / 2 : ℝ) 2 := by
      rw [hnorm p hp.1]
      exact (hI _ hp.1).1
    set y := r.toFun (p.1 • Complex.exp (p.2 * Complex.I))
    obtain ⟨hyt, hyG⟩ := (hrimg (mem_image_of_mem _ hz)).1
    have hm : Φ y ∈ D.rim j := mem_rim_of_height_eq_zero hyt
      ((interior_subset (s := {y | k y = 0 ↔ h y = 0}) hyG).1 (hΦ _ (r.map_eq_zero _ hz))) h0
    have hfy : Φ y = y := Φ.injective (hfix _ (mem_iUnion.2 ⟨j, hm⟩))
    rw [hfy] at hm
    have hyr : y ∈ D.rim j := hm
    rw [← hr.core_eq] at hyr
    obtain ⟨w, hw, hwy⟩ := hyr
    have h1 := congrArg norm (r.injOn (Band.norm_mem (mem_sphere_zero_iff_norm.1 hw)) hz hwy)
    rw [mem_sphere_zero_iff_norm.1 hw, hnorm p hp.1] at h1
    exact (hI _ hp.1).2.1 h1.symm
  have hne : (I ×ˢ (univ : Set ℝ)).Nonempty := by
    simp only [I]
    split_ifs
    · exact ⟨(3 / 2, 0), by norm_num⟩
    · exact ⟨(3 / 4, 0), by norm_num⟩
  have hconn : IsPreconnected (I ×ˢ (univ : Set ℝ)) := by
    refine (Convex.prod ?_ convex_univ).isPreconnected
    simp only [I]
    split_ifs <;> exact convex_Ioo _ _
  obtain ⟨p₀, hp₀⟩ := hne
  have hsign : ∀ p ∈ I ×ˢ (univ : Set ℝ), 0 < F p₀ * F p := fun p hp => by
    rcases (hF0 p₀ hp₀).lt_or_gt with h1 | h1 <;> rcases (hF0 p hp).lt_or_gt with h2 | h2
    · exact mul_pos_of_neg_of_neg h1 h2
    · obtain ⟨q, hq, hq0⟩ := hconn.intermediate_value hp₀ hp hFc ⟨h1.le, h2.le⟩
      exact absurd hq0 (hF0 q hq)
    · obtain ⟨q, hq, hq0⟩ := hconn.intermediate_value hp hp₀ hFc ⟨h2.le, h1.le⟩
      exact absurd hq0 (hF0 q hq)
    · exact mul_pos h1 h2
  have hend : ∀ {t₀ : ℝ} {l : Filter ℝ}, l ≤ 𝓝 t₀ → a.curve t₀ ∈ D.rim j →
      (∀ᶠ t in l, 0 < R.side * D.heightAlong a j t) →
      ∀ᶠ t in l, 0 < F p₀ * D.heightAlong (a.map Φ hΦ) j t := fun hl ht₀ hs => by
    filter_upwards [R.eventually_mem_half hr hl ht₀ hs] with t ⟨z, (hz : ‖z‖ ∈ I), hzt⟩
    have := hsign (‖z‖, z.arg) ⟨hz, mem_univ _⟩
    simp only [F, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I, hzt] at this
    simpa [F, heightAlong, Band.curve_map, e] using this
  have hmem : ∀ {t : ℝ}, a.curve t ∈ D.rims → (a.map Φ hΦ).curve t = a.curve t := fun ht => by
    rw [Band.curve_map, hfix _ ht]
  refine ⟨{ index := j
            first := R.first
            last := R.last
            side := F p₀
            first_lt_last := R.first_lt_last
            last_lt := R.last_lt
            side_ne_zero := hF0 p₀ hp₀
            first_mem := by
              rw [hmem (mem_iUnion.2 ⟨j, R.first_mem⟩)]
              exact R.first_mem
            last_mem := by
              rw [hmem (mem_iUnion.2 ⟨j, R.last_mem⟩)]
              exact R.last_mem
            notMem_rims := fun t ht hm => R.notMem_rims t ht (by
              rw [Band.curve_map] at hm
              have hfy : Φ (a.curve t) = a.curve t := Φ.injective (hfix _ hm)
              rwa [hfy] at hm)
            eventually_first := hend nhdsWithin_le_nhds R.first_mem R.eventually_first
            eventually_last := hend nhdsWithin_le_nhds R.last_mem R.eventually_last },
    rfl, rfl, rfl⟩

end Return

end DiscSystem

end WaldhausenSphere
