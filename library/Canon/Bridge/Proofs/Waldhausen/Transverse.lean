import Canon.Bridge.Proofs.Waldhausen.BandCircle
import Canon.Bridge.Proofs.Waldhausen.BandSum.Coordinates
import Canon.Bridge.Proofs.Waldhausen.GeneralPosition
import Canon.Bridge.Proofs.Waldhausen.LevelPush
import Canon.Bridge.Proofs.Waldhausen.NullBands
import Canon.Bridge.Proofs.Waldhausen.Returns

/-!
# Curves transverse to the rims of a system

Where the surface `k = 0` agrees with `h = 0` near the rims, a band crosses the rims of a disc
system transversely exactly when its velocity is independent of that of any band along a rim.
So transversality survives level moves fixed on the rims, and it is attained by small level
moves along the annuli.

## Main results

* `WaldhausenSphere.DiscSystem.IsTransverse.finite_core_inter_rims`: the crossings are finitely
  many.
* `WaldhausenSphere.DiscSystem.IsTransverse.map`: transversality under level moves.
* `WaldhausenSphere.DiscSystem.exists_transverse_family`: disjoint bands made transverse by one
  level move.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k : N → ℝ}

/-- Every point of the core is on the curve at an angle of the first period. -/
theorem Band.exists_curve_eq (a : Band k) {x : N} (hx : x ∈ a.core) :
    ∃ t ∈ Icc 0 (2 * π), a.curve t = x := by
  have hper : Function.Periodic a.curve (2 * π) := a.curve_add_two_pi
  obtain ⟨z, hz, rfl⟩ := hx
  have hz' := Complex.norm_mul_exp_arg_mul_I z
  rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at hz'
  obtain ⟨t, ht, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos z.arg
  exact ⟨t, Ico_subset_Icc_self ht, he.symm.trans (congrArg a.toFun hz')⟩

/-- About the core of a band the nearby radial parallels are its images under level moves in a
given open set. -/
theorem Band.exists_levelMove_radius [T2Space N] [IsManifold (𝓡 3) ∞ N] (a : Band k)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) {O : Set N} (hO : IsOpen O)
    (haO : a.core ⊆ O) :
    ∃ W, IsOpen W ∧ a.core ⊆ W ∧ ∀ r ∈ Ioo (1 / 2 : ℝ) 2, a.toFun (r • (1 : ℂ)) ∈ W →
      ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove k O Φ ∧
        ∀ z : ℂ, ‖z‖ = 1 → Φ (a.toFun z) = a.toFun (r • z) := by
  obtain ⟨T⟩ := Band.exists_tube hk hreg a
  set e := T.chart
  have hmem : ∀ z : ℂ, ‖z‖ = 1 →
      (z, (0 : ℝ)) ∈ e.source ∧ e (z, 0) = a.toFun z := fun z hz => by
    have h1 : ‖z‖ ∈ Ioo (Real.exp (-T.width)) (Real.exp T.width) :=
      hz ▸ ⟨Real.exp_lt_one_iff.2 (neg_neg_of_pos T.width_pos), Real.one_lt_exp_iff.2 T.width_pos⟩
    exact ⟨T.source_eq ▸ ⟨h1, by simpa using T.height_pos⟩, T.chart_zero z h1⟩
  obtain ⟨δ, hδ, hδU⟩ := ((isCompact_sphere (0 : ℂ) 1).prod
      (isCompact_singleton (x := (0 : ℝ)))).exists_cthickening_subset_open
    (e.isOpen_inter_preimage hO) (by
      rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
      have hz' := mem_sphere_zero_iff_norm.1 hz
      exact ⟨(hmem z hz').1, show e (z, 0) ∈ O from (hmem z hz').2 ▸ haO (mem_image_of_mem _ hz)⟩)
  set ε := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  set C : Set ℂ := {z | |‖z‖ ^ 2 - 1| ≤ ε}
  have hC : IsCompact C := by
    refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    nlinarith [(abs_le.1 (show |‖z‖ ^ 2 - 1| ≤ ε from hz)).2, min_le_right δ (1 / 2), norm_nonneg z]
  have hCU : C ×ˢ Icc (-ε) ε ⊆ e.source ∩ e ⁻¹' O := by
    rintro ⟨z, t⟩ ⟨hz : |‖z‖ ^ 2 - 1| ≤ ε, ht⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num at hz
      linarith [min_le_right δ (1 / 2)]
    refine hδU (mem_cthickening_of_dist_le (z, t) (‖z‖⁻¹ • z, 0) δ _
      ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hz0), rfl⟩ ?_)
    refine max_le ?_ ?_
    · have h0 := norm_nonneg z
      have h1 : dist z (‖z‖⁻¹ • z) = |‖z‖ - 1| := by
        rw [dist_eq_norm, ← one_smul ℝ z, smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs,
          one_smul, mul_one]
        conv_lhs => arg 2; rw [← abs_of_nonneg h0]
        rw [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
      show dist z (‖z‖⁻¹ • z) ≤ δ
      rw [h1]
      refine le_trans ?_ (hz.trans (min_le_left _ _))
      rw [show ‖z‖ ^ 2 - 1 = (‖z‖ - 1) * (‖z‖ + 1) by ring, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ ‖z‖ + 1 by linarith)]
      nlinarith [abs_nonneg (‖z‖ - 1)]
    · simpa using (abs_le.2 ⟨ht.1, ht.2⟩).trans (min_le_left _ _)
  refine ⟨e '' (e.source ∩ {p | |‖p.1‖ ^ 2 - 1| < ε / 2}),
    e.isOpen_image_source_inter (isOpen_lt (by fun_prop) continuous_const), ?_, fun r hr hrW => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz' := mem_sphere_zero_iff_norm.1 hz
    exact ⟨(z, 0), ⟨(hmem z hz').1, by simp [hz', hε]⟩, (hmem z hz').2⟩
  have hr0 : 0 < r := by linarith [hr.1]
  have hnr : ‖r • (1 : ℂ)‖ = r := by
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hr0.le]
  have hrA' : ‖r • (1 : ℂ)‖ ∈ Ioo (1 / 2 : ℝ) 2 := by rw [hnr]; exact hr
  have hr2 : |r ^ 2 - 1| < ε / 2 := by
    obtain ⟨p, ⟨hps, hp : |‖p.1‖ ^ 2 - 1| < ε / 2⟩, hpe⟩ := hrW
    have hp2 : p.2 = 0 := by
      rw [← T.height_eq p hps, hpe, a.map_eq_zero _ hrA']
    have hp1 : ‖p.1‖ ∈ Ioo (Real.exp (-T.width)) (Real.exp T.width) := (T.source_eq ▸ hps).1
    rw [show p = (p.1, 0) from Prod.ext rfl hp2, T.chart_zero _ hp1] at hpe
    have hpA : ‖p.1‖ ∈ Ioo (1 / 2 : ℝ) 2 := by
      have h1 := Real.exp_lt_exp.2 T.width_lt
      rw [Real.exp_log two_pos] at h1
      refine ⟨lt_of_le_of_lt ?_ hp1.1, hp1.2.trans h1⟩
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) h1.le
    rwa [a.injOn hpA hrA' hpe, hnr] at hp
  let χ : ContDiffBump (1 : ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  set L := Real.log r
  obtain ⟨ψ, hψ, hψ0, hψl, hψfix, hψγ⟩ := exists_planeFlow
    (V := fun z => (L * χ (‖z‖ ^ 2)) • z)
    ((contDiff_const.mul (χ.contDiff.comp (contDiff_norm_sq ℝ))).smul contDiff_id) hC
    fun z hz => by
      rw [χ.zero_of_le_dist (by rw [Real.dist_eq]; exact (not_le.1 hz).le), mul_zero, zero_smul]
  obtain ⟨Φ, hΦ, hΦe, -⟩ := exists_levelMove_of_chart (h := k) (O := O) e T.contMDiffOn_chart
    T.contMDiffOn_symm hC hε (fun p hp => (hCU hp).1) (fun p hp => T.height_eq p (hCU hp).1)
    (fun _ ⟨p, hp, hpe⟩ => hpe ▸ (hCU hp).2) (ψ := ψ) (ψ' := fun t => ψ (-t)) hψ
    (hψ.comp ((contDiff_fst.neg).prodMk contDiff_snd)) hψ0 hψl
    (fun t z => by simpa using hψl (-t) z) hψfix
  refine ⟨Φ, hΦ, fun z hz => ?_⟩
  obtain ⟨hzs, hze⟩ := hmem z hz
  rw [← hze, hΦe z hzs]
  have hflow := hψγ (fun s => Real.exp (s * L) • z) 1 zero_le_one fun s hs => by
    refine ((hasDerivAt_mul_const L).exp.smul_const z).congr_deriv ?_
    have h1 : ‖Real.exp (s * L) • z‖ ^ 2 = Real.exp (s * (2 * L)) := by
      rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
      ring_nf
    have h2 : |Real.exp (s * (2 * L)) - 1| ≤ |r ^ 2 - 1| := by
      have h3 : r ^ 2 = Real.exp (2 * L) := by rw [two_mul, Real.exp_add, Real.exp_log hr0, sq]
      rw [h3]
      rcases le_total 0 L with hL | hL
      · have h4 : Real.exp (s * (2 * L)) ≤ Real.exp (2 * L) :=
          Real.exp_le_exp.2 (by nlinarith [hs.2])
        have h5 : 1 ≤ Real.exp (s * (2 * L)) := Real.one_le_exp (by nlinarith [hs.1])
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · have h4 : Real.exp (2 * L) ≤ Real.exp (s * (2 * L)) :=
          Real.exp_le_exp.2 (by nlinarith [hs.2])
        have h5 : Real.exp (s * (2 * L)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    rw [χ.one_of_mem_closedBall (mem_closedBall.2 (by
      rw [Real.dist_eq, h1]
      show _ ≤ ε / 2
      linarith)), mul_one,
      smul_smul, mul_comm]
  have hrA : ‖r • z‖ ∈ Ioo (Real.exp (-T.width)) (Real.exp T.width) := by
    have h1 : ((r • z, (0 : ℝ)) : ℂ × ℝ) ∈ e.source := (hCU ⟨by
      show |‖r • z‖ ^ 2 - 1| ≤ ε
      rw [norm_smul, hz, mul_one, Real.norm_of_nonneg hr0.le]
      linarith, ⟨by linarith, hε.le⟩⟩).1
    exact (T.source_eq ▸ h1).1
  simp only [zero_mul, Real.exp_zero, one_smul, one_mul, L, Real.exp_log hr0] at hflow
  rw [hflow, T.chart_zero _ hrA]

namespace DiscSystem

variable {D : DiscSystem h} {a : Band k}

/-- A transverse band meets the rims in finitely many points. -/
theorem IsTransverse.finite_core_inter_rims (ha : D.IsTransverse a) :
    (a.core ∩ D.rims).Finite := by
  refine (ha.finite.image a.curve).subset ?_
  rintro x ⟨hx, hxr⟩
  obtain ⟨t, ht, rfl⟩ := a.exists_curve_eq hx
  exact ⟨t, ⟨ht, hxr⟩, rfl⟩

/-- Each rim is the core of a band of `k`. -/
theorem exists_band_rim (D : DiscSystem h)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0) (j : Fin D.card) :
    ∃ r : Band k, r.core = D.rim j := by
  obtain ⟨b, -, hb, -⟩ := D.exists_rimBand j
  obtain ⟨r, hr, -⟩ := b.exists_of_isOpen (h' := k)
    (O := interior {y | h y = 0 → k y = 0}) isOpen_interior
    (hb ▸ fun x hx => mem_interior_iff_mem_nhds.2
      ((hkh x (mem_iUnion.2 ⟨j, hx⟩)).mono fun y hy => hy.2))
    fun x hx => interior_subset hx
  exact ⟨r, (r.core_congr b hr).trans hb⟩

/-- The coordinates along a core at a crossing: the tangent is the velocity read in the chart,
normal to the radius of the cylinder, and zero with the velocity alone. -/
theorem exists_hasDerivAt_coord [IsManifold (𝓡 3) ∞ N] (D : DiscSystem h)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0) (a : Band k) {t : ℝ} {j : Fin D.card}
    {x : N} (hx : a.curve t = x) (hxj : x ∈ D.rim j) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ,
      L = mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) (D.chart j).symm x ∧ Injective L ∧
      HasDerivAt (fun s => (D.chart j).symm (a.curve s))
        (L (a.velocity (Complex.exp (t * Complex.I)))) t ∧
      inner ℝ ((D.chart j).symm x).1 (L (a.velocity (Complex.exp (t * Complex.I)))).1 = 0 := by
  subst hx
  set e := D.chart j
  set v : ℂ := Complex.exp (t * Complex.I)
  have hv : ‖v‖ ∈ Ioo (1 / 2 : ℝ) 2 := Band.norm_mem (Complex.norm_exp_ofReal_mul_I t)
  obtain ⟨z, hz, hzv⟩ := hxj
  have hxt : a.curve t ∈ e.target :=
    hzv ▸ e.map_source (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)
  have hsymm : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm (a.curve t) :=
    (D.isMeridianChart j).contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hxt)
  have he : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e (e.symm (a.curve t)) :=
    (D.isMeridianChart j).contMDiffOn.contMDiffAt (e.open_source.mem_nhds (e.map_target hxt))
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (a.curve t)
  have hinj : Injective L := by
    have h2 := mfderiv_comp (a.curve t) (he.mdifferentiableAt (by simp))
      (hsymm.mdifferentiableAt (by simp))
    rw [(show (e ∘ e.symm) =ᶠ[𝓝 (a.curve t)] id from
      eventually_of_mem (e.open_target.mem_nhds hxt) fun y hy => e.right_inv hy).mfderiv_eq,
      mfderiv_id] at h2
    exact LeftInverse.injective
      (g := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (e.symm (a.curve t)))
      fun u => (DFunLike.congr_fun h2 u).symm
  set κ : ℂ → ℂ × ℝ := e.symm ∘ a.toFun
  have hκ : ContDiffAt ℝ ∞ κ v :=
    contMDiffAt_iff_contDiffAt.1 (hsymm.comp v (a.contMDiffAt hv))
  have hc : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I)) (Complex.I * v) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I
    exact h1.cexp.congr_deriv (mul_comm _ _)
  have hd : HasDerivAt (fun s => e.symm (a.curve s)) (L (a.velocity v)) t := by
    have h3 : fderiv ℝ κ v (Complex.I * v) = L (a.velocity v) := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp v (hsymm.mdifferentiableAt (by simp))
        ((a.contMDiffAt hv).mdifferentiableAt (by simp))]
      rfl
    exact ((hκ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hc).congr_deriv h3
  refine ⟨L, rfl, hinj, hd, ?_⟩
  -- near the crossing the curve runs on the cylinder
  have hcyl : (fun s => ‖(e.symm (a.curve s)).1‖ ^ 2) =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [a.continuous_curve.continuousAt.eventually_mem (e.open_target.mem_nhds hxt),
      a.continuous_curve.continuousAt.eventually
        (hkh (a.curve t) (mem_iUnion.2 ⟨j, z, hz, hzv⟩))] with s hs hs'
    have h1 := hs'.1 (a.curve_eq_zero s)
    rw [← e.right_inv hs] at h1
    rw [((D.isMeridianChart j).eq_zero_iff _ (e.map_target hs)).1 h1, one_pow]
  have h4 := (((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hd).norm_sq).unique
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hcyl)
  simpa using h4

/-- A rim has height zero in its chart. -/
theorem height_eq_zero (D : DiscSystem h) {j : Fin D.card} {x : N} (hx : x ∈ D.rim j) :
    ((D.chart j).symm x).2 = 0 := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [(D.chart j).left_inv (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)]

/-- A band along a rim is crossed transversely by every band transverse to the system. -/
theorem IsTransverse.band [IsManifold (𝓡 3) ∞ N] (ha : D.IsTransverse a)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0) {j : Fin D.card} {r : Band k}
    (hr : r.core = D.rim j) : a.IsTransverse r := by
  intro z w hz hw heq
  obtain ⟨t, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
  obtain ⟨s, rfl⟩ := (Complex.norm_eq_one_iff w).1 hw
  have hxj : r.curve s ∈ D.rim j := hr ▸ r.curve_mem_core s
  obtain ⟨L, hL, hinj, hpa, -⟩ := D.exists_hasDerivAt_coord hkh a
    (show a.curve t = r.curve s from heq) hxj
  obtain ⟨L', hL', -, hpr, -⟩ := D.exists_hasDerivAt_coord hkh r rfl hxj
  obtain rfl : L = L' := hL.trans hL'.symm
  obtain ⟨d, hd, hdd⟩ := ha.exists_deriv t j
    ((show a.curve t = r.curve s from heq) ▸ hxj)
  have h1 := ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hpa).unique hdd
  have h2 := ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s hpr).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => D.height_eq_zero (hr ▸ r.curve_mem_core u)))
  rw [LinearIndependent.pair_iff]
  intro α β hαβ
  have h3 := congrArg L hαβ
  rw [map_add, map_smul, map_smul, map_zero] at h3
  obtain rfl : α = 0 := by
    have h4 := congrArg Prod.snd h3
    simp only [ContinuousLinearMap.coe_snd'] at h1 h2
    simp [h1, h2, hd] at h4
    exact h4
  rw [zero_smul, zero_add] at hαβ
  exact ⟨rfl, (smul_eq_zero.1 hαβ).resolve_right (r.velocity_ne_zero hw)⟩

/-- Where a band crosses one along a rim transversely, the height along it has a derivative other
than zero. -/
theorem exists_deriv_of_band [IsManifold (𝓡 3) ∞ N] (D : DiscSystem h)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0) {j : Fin D.card} {r : Band k}
    (hr : r.core = D.rim j) (har : a.IsTransverse r) {t : ℝ} (htj : a.curve t ∈ D.rim j) :
    ∃ d ≠ 0, HasDerivAt (D.heightAlong a j) d t := by
  obtain ⟨s, -, hs⟩ := r.exists_curve_eq (hr.symm ▸ htj)
  obtain ⟨L, hL, hinj, hpa, hoa⟩ := D.exists_hasDerivAt_coord hkh a rfl htj
  obtain ⟨L', hL', -, hpr, hor⟩ := D.exists_hasDerivAt_coord hkh r hs htj
  obtain rfl : L = L' := hL.trans hL'.symm
  refine ⟨_, fun hd => ?_, (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hpa⟩
  have h2 := ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s hpr).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => D.height_eq_zero (hr ▸ r.curve_mem_core u)))
  simp only [ContinuousLinearMap.coe_snd'] at hd h2
  have hli := har _ _ (Complex.norm_exp_ofReal_mul_I t) (Complex.norm_exp_ofReal_mul_I s) hs.symm
  set p := L (a.velocity (Complex.exp (t * Complex.I)))
  set q := L (r.velocity (Complex.exp (s * Complex.I)))
  set c := ((D.chart j).symm (a.curve t)).1
  have hc : c ≠ 0 := by
    obtain ⟨z, hz, hzt⟩ := htj
    simp only [c, ← hzt, (D.chart j).left_inv
      (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)]
    exact fun h0 => by simp [h0] at hz
  have key : ∀ u : ℂ, inner ℝ c u = 0 → u = (u / c).im • (Complex.I * c) := fun u hu => by
    have hre : (u / c).re = 0 := by
      rw [Complex.inner] at hu
      simp [Complex.div_re] at hu ⊢
      rw [← add_div, hu, zero_div]
    rw [Complex.real_smul]
    conv_lhs => rw [← div_mul_cancel₀ u hc, ← Complex.re_add_im (u / c), hre]
    push_cast
    ring
  have hp := key p.1 hoa
  have hq := key q.1 hor
  generalize (p.1 / c).im = α at hp
  generalize (q.1 / c).im = β at hq
  have h0 : L (β • a.velocity (Complex.exp (t * Complex.I)) +
      (-α) • r.velocity (Complex.exp (s * Complex.I))) = 0 := by
    rw [map_add, map_smul, map_smul]
    refine Prod.ext ?_ (by simp [p, q, hd, h2])
    show β • p.1 + (-α) • q.1 = 0
    rw [hp, hq, smul_smul, smul_smul, ← add_smul, neg_mul, mul_comm β, add_neg_cancel, zero_smul]
  obtain ⟨-, h1⟩ := LinearIndependent.pair_iff.1 hli _ _ (hinj (h0.trans (map_zero L).symm))
  refine hli.ne_zero 0 (hinj ?_)
  rw [map_zero]
  show p = 0
  exact Prod.ext (by rw [hp, neg_eq_zero.1 h1, zero_smul]; rfl) hd

/-- Derivatives other than zero at the crossings leave finitely many crossings in a period. -/
theorem isTransverse_of_deriv [T2Space N] (D : DiscSystem h) (a : Band k)
    (hd : ∀ t : ℝ, ∀ j, a.curve t ∈ D.rim j → ∃ d ≠ 0, HasDerivAt (D.heightAlong a j) d t) :
    D.IsTransverse a := by
  refine ⟨?_, hd⟩
  refine ((finite_iUnion fun j : Fin D.card => ?_).subset
    (s := ⋃ j, Icc 0 (2 * π) ∩ a.curve ⁻¹' D.rim j) ?_)
  · have hrim : IsClosed (D.rim j) := ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      ((D.chart j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz => D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)).isClosed
    refine (isCompact_Icc.inter_right (hrim.preimage a.continuous_curve)).finite ⟨?_⟩
    rw [discreteTopology_subtype_iff]
    intro t ht
    obtain ⟨d, hd0, hdd⟩ := hd t j ht.2
    rw [inf_principal_eq_bot]
    filter_upwards [hdd.eventually_ne hd0 (c := 0)] with s hs hs'
    exact hs (D.height_eq_zero hs'.2)
  · rintro t ⟨ht, hm⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨j, ht, hj⟩

/-- A diffeomorphism that keeps the surface and fixes the rims keeps transversality. -/
theorem IsTransverse.map_of_fixed [T2Space N] [IsManifold (𝓡 3) ∞ N] (ha : D.IsTransverse a)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hΦk : ∀ x, k x = 0 → k (Φ x) = 0) (hfix : ∀ x ∈ D.rims, Φ x = x) :
    D.IsTransverse (a.map Φ hΦk) := by
  refine D.isTransverse_of_deriv _ fun t j htj => ?_
  obtain ⟨r, hr⟩ := D.exists_band_rim hkh j
  have hr' : (r.map Φ hΦk).core = D.rim j := by
    rw [Band.core_map, hr]
    refine (image_congr fun x hx => ?_).trans (image_id _)
    exact hfix x (mem_iUnion.2 ⟨j, hx⟩)
  refine D.exists_deriv_of_band hkh hr' (fun z w hz hw heq => ?_) htj
  exact Band.linearIndependent_velocity_map a r Φ hΦk hz hw (Φ.injective heq)
    (ha.band hkh hr z w hz hw (Φ.injective heq))

/-- A diffeomorphism that fixes the rims keeps the crossings. -/
theorem core_map_inter_rims (D : DiscSystem h) (a : Band k) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hΦk : ∀ x, k x = 0 → k (Φ x) = 0) (hfix : ∀ x ∈ D.rims, Φ x = x) :
    (a.map Φ hΦk).core ∩ D.rims = a.core ∩ D.rims := by
  rw [Band.core_map]
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    have h1 : Φ y = y := Φ.injective (hfix _ hx)
    exact ⟨by rwa [h1], hx⟩
  · rintro ⟨hx, hxr⟩
    exact ⟨⟨x, hx, hfix x hxr⟩, hxr⟩

/-- A level move off the rims keeps transversality and the crossings. -/
theorem IsTransverse.map [T2Space N] [IsManifold (𝓡 3) ∞ N] (ha : D.IsTransverse a)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0) {O : Set N} {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hΦ : IsLevelMove k O Φ) (hO : Disjoint O D.rims) (hΦk : ∀ x, k x = 0 → k (Φ x) = 0) :
    D.IsTransverse (a.map Φ hΦk) ∧ (a.map Φ hΦk).core ∩ D.rims = a.core ∩ D.rims :=
  have hfix : ∀ x ∈ D.rims, Φ x = x := fun _ hx => hΦ.eq_self fun h => disjoint_left.1 hO h hx
  ⟨ha.map_of_fixed hkh Φ hΦk hfix, D.core_map_inter_rims a Φ hΦk hfix⟩

/-- Velocities independent of those of one band along each rim make a band transverse. -/
theorem isTransverse_of_bands [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0)
    (hab : ∀ j, ∃ r : Band k, r.core = D.rim j ∧ a.IsTransverse r) : D.IsTransverse a :=
  D.isTransverse_of_deriv a fun _ j htj =>
    let ⟨_, hr, har⟩ := hab j
    D.exists_deriv_of_band hkh hr har htj

/-- Bands with disjoint cores are made transverse to a system by a level move in any open set
about the cores. -/
theorem exists_transverse_family [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) (hS : IsCompact {x | k x = 0})
    (D : DiscSystem h) (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0) {n : ℕ}
    (b : Fin n → Band k) (hb : Pairwise (Disjoint on fun i => (b i).core))
    {O : Set N} (hO : IsOpen O) (hbO : ∀ i, (b i).core ⊆ O) :
    ∃ (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : IsLevelMove k O Φ),
      ∀ i, D.IsTransverse ((b i).map Φ fun x hx => (hΦ.apply_eq x).trans hx) := by
  classical
  have hsep : ∀ i, SeparatedNhds (b i).core (⋃ j ∈ ({i}ᶜ : Set (Fin n)), (b j).core) := fun i =>
    SeparatedNhds.of_isCompact_isCompact (b i).isCompact_core
      ((toFinite _).isCompact_biUnion fun j _ => (b j).isCompact_core)
      (disjoint_iUnion₂_right.2 fun j hj => hb (Ne.symm hj))
  choose U V hU hV hbU hbV hUV using hsep
  set P : Fin n → Set N := fun i => O ∩ (U i ∩ ⋂ j ∈ ({i}ᶜ : Set (Fin n)), V j)
  have hP : ∀ i, IsOpen (P i) := fun i =>
    hO.inter ((hU i).inter ((toFinite _).isOpen_biInter fun j _ => hV j))
  have hbP : ∀ i, (b i).core ⊆ P i := fun i => subset_inter (hbO i)
    (subset_inter (hbU i) (subset_iInter₂ fun j hj =>
      (subset_iUnion₂ (s := fun l _ => (b l).core) i (Ne.symm hj : i ≠ j)).trans (hbV j)))
  have hPP : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := fun i j hij x hi hj =>
    disjoint_left.1 (hUV i) hi.2.1 (mem_iInter₂.1 hj.2.2 i hij)
  have hex : ∀ i, ∃ (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (b' : Band k), IsLevelMove k (P i) Φ ∧
      D.IsTransverse b' ∧ ∀ z : ℂ, ‖z‖ = 1 → Φ ((b i).toFun z) = b'.toFun z := fun i => by
    obtain ⟨W, hW, hbW, hmove⟩ := (b i).exists_levelMove_radius hk hreg (hP i) (hbP i)
    obtain ⟨r, hr, b', hb', -, hsub, -, -, hd⟩ :=
      (b i).exists_pushed_transverse hk hreg hS D hkh hW hbW
    obtain ⟨Φ, hΦ, hΦb⟩ := hmove r hr (by
      rw [← hb' 1 norm_one]
      exact hsub (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 norm_one)))
    exact ⟨Φ, b', hΦ, D.isTransverse_of_deriv b' hd, fun z hz => by rw [hΦb z hz, hb' z hz]⟩
  choose Φ b' hΦ ht hΦb using hex
  have key : ∀ s : Finset (Fin n), ∃ Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      IsLevelMove k (⋃ i ∈ s, P i) Ψ ∧ ∀ i ∈ s, ∀ x ∈ (b i).core, Ψ x = Φ i x := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨_, IsLevelMove.refl k _, by simp⟩
    | insert i s his ih =>
      obtain ⟨Ψ, hΨ, hΨb⟩ := ih
      rw [Finset.set_biUnion_insert]
      refine ⟨Ψ.trans (Φ i), (hΨ.mono subset_union_right).trans ((hΦ i).mono subset_union_left),
        fun j hj x hx => ?_⟩
      rw [Diffeomorph.coe_trans, comp_apply]
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · rw [hΨ.eq_self fun hm => ?_]
        obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hm
        exact hPP j l (ne_of_mem_of_not_mem hl his).symm x (hbP j hx) hxl
      · rw [hΨb j hj' x hx]
        exact (hΦ i).eq_self
          (hPP j i (ne_of_mem_of_not_mem hj' his) _ ((hΦ j).mem (hbP j hx)))
  obtain ⟨Ψ, hΨ, hΨb⟩ := key Finset.univ
  refine ⟨Ψ, hΨ.mono (iUnion₂_subset fun i _ => inter_subset_left), fun i =>
    D.isTransverse_of_deriv _ ?_⟩
  have hc : ((b i).map Ψ fun x hx => (hΨ.apply_eq x).trans hx).curve = (b' i).curve :=
    funext fun t => (hΨb i (Finset.mem_univ i) _ ((b i).curve_mem_core t)).trans
      (hΦb i _ (Complex.norm_exp_ofReal_mul_I t))
  unfold DiscSystem.heightAlong
  rw [hc]
  exact (ht i).exists_deriv

end DiscSystem

end WaldhausenSphere
