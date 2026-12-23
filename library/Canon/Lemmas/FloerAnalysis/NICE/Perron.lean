/-
Perron's method on a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.NICE.SurfaceHarmonic

/-!
# Perron's method

The supremum of a family of functions that lie below harmonic ones is harmonic, when the family
is locally bounded above and closed under maxima and under changes on compact subsets.
-/

open Complex InnerProductSpace Metric Topology Filter Set

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {O : Set S} {u v : S → ℝ}

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- The larger of two functions below harmonic functions is one. -/
theorem BelowHarmonic.max (hu : BelowHarmonic O u) (hv : BelowHarmonic O v) :
    BelowHarmonic O fun x => max (u x) (v x) :=
  ⟨ContinuousOn.sup hu.1 hv.1, fun V h hV hVc hVO hhc hh hfr y hy => max_le
    (hu.2 V h hV hVc hVO hhc hh (fun z hz => (le_max_left _ _).trans (hfr z hz)) y hy)
    (hv.2 V h hV hVc hVO hhc hh (fun z hz => (le_max_right _ _).trans (hfr z hz)) y hy)⟩

/-- Replacing a function below harmonic functions by the Poisson integral on a disk of a chart
gives a larger one. -/
theorem BelowHarmonic.exists_modification (hv : BelowHarmonic O v) (hOne : O ≠ univ) {y : S}
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall c R ⊆ (chartAt ℂ y).target ∩ (chartAt ℂ y).symm ⁻¹' O) :
    ∃ w : S → ℝ, BelowHarmonic O w ∧ (∀ x ∈ O, v x ≤ w x) ∧
      EqOn w v ((chartAt ℂ y).symm '' closedBall c R)ᶜ ∧
      HarmonicInCharts w ((chartAt ℂ y).symm '' ball c R) := by
  classical
  have hsubt : closedBall c R ⊆ (chartAt ℂ y).target := fun z hz => (hsub hz).1
  obtain ⟨ho, hcl, hcpt, hfr⟩ := chartDisk hR hsubt
  set D := (chartAt ℂ y).symm '' ball c R
  set E := (chartAt ℂ y).symm '' closedBall c R
  have hEO : E ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩; exact (hsub hz).2
  obtain ⟨k, hkc, hkh, hke⟩ := exists_harmonicInCharts_chartDisk hR hsubt
    (hv.1.mono ((image_mono sphere_subset_closedBall).trans hEO))
  set w : S → ℝ := E.piecewise k v with hw
  have hwE : EqOn w k E := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hwD : EqOn w v Dᶜ := by
    intro x hx
    by_cases hxE : x ∈ E
    · rw [hwE hxE]
      obtain ⟨z, hz, rfl⟩ := hxE
      rcases eq_or_lt_of_le (mem_closedBall.1 hz) with h | h
      · exact hke ⟨z, h, rfl⟩
      · exact absurd ⟨z, h, rfl⟩ hx
    · exact piecewise_eq_of_notMem _ _ _ hxE
  have hwc : ContinuousOn w O := by
    have h1 : ContinuousOn w E := hkc.congr hwE
    have h2 : ContinuousOn w (O ∩ Dᶜ) :=
      (hv.1.mono inter_subset_left).congr fun x hx => hwD hx.2
    intro x hx
    have hE : ContinuousWithinAt w E x := by
      by_cases hxE : x ∈ E
      · exact h1 x hxE
      · exact continuousWithinAt_of_notMem_closure (by rwa [hcpt.isClosed.closure_eq])
    have hC : ContinuousWithinAt w (O ∩ Dᶜ) x := by
      by_cases hxD : x ∈ D
      · refine continuousWithinAt_of_notMem_closure fun h => ?_
        have := closure_mono (inter_subset_right : O ∩ Dᶜ ⊆ Dᶜ) h
        rw [ho.isClosed_compl.closure_eq] at this
        exact this hxD
      · exact h2 x ⟨hx, hxD⟩
    refine (hE.union hC).mono fun z hz => ?_
    by_cases hzD : z ∈ D
    · exact Or.inl (image_mono ball_subset_closedBall hzD)
    · exact Or.inr ⟨hz, hzD⟩
  have hvw : ∀ x ∈ O, v x ≤ w x := by
    intro x hx
    by_cases hxD : x ∈ D
    · rw [hwE (image_mono ball_subset_closedBall hxD)]
      exact hv.2 D k ho (hcl ▸ hcpt) (hcl ▸ hEO) (hcl ▸ hkc) hkh
        (fun z hz => (hke (hfr hz)).ge) x hxD
    · exact (hwD hxD).ge
  have hwh : HarmonicInCharts w D := hkh.congr fun x hx =>
    hwE.eventuallyEq_of_mem (Filter.mem_of_superset (ho.mem_nhds hx)
      (image_mono ball_subset_closedBall))
  refine ⟨w, ⟨hwc, fun V h hV hVc hVO hhc hh hfrV x hx => ?_⟩, hvw,
    fun x hx => piecewise_eq_of_notMem _ _ _ hx, hwh⟩
  have hvh : ∀ z ∈ V, v z ≤ h z := hv.2 V h hV hVc hVO hhc hh
    fun z hz => (hvw z (hVO (frontier_subset_closure hz))).trans (hfrV z hz)
  by_cases hxD : x ∈ D
  · have hcW : closure (V ∩ D) ⊆ closure V := closure_mono inter_subset_left
    refine sub_nonpos.1 ((hwh.mono inter_subset_right).sub (hh.mono inter_subset_left)
      |>.nonpos_of_frontier (hV.inter ho) (hVc.of_isClosed_subset isClosed_closure hcW)
      (fun e => hOne (univ_subset_iff.1 (e ▸ hcW.trans hVO)))
      ((hwc.mono (hcW.trans hVO)).sub (hhc.mono hcW)) (fun z hz => sub_nonpos.2 ?_) x ⟨hx, hxD⟩)
    rcases em (z ∈ V) with hzV | hzV
    · have hzD : z ∉ D := fun h => ((hV.inter ho).frontier_eq ▸ hz).2 ⟨hzV, h⟩
      rw [hwD hzD]; exact hvh z hzV
    · exact hfrV z (hV.frontier_eq ▸ ⟨hcW (frontier_subset_closure hz), hzV⟩)
  · rw [hwD hxD]; exact hvh x hx

/-- **Perron's theorem**: the supremum of the family is harmonic. -/
theorem harmonicInCharts_sSup (hO : IsOpen O) (hOne : O ≠ univ) {P : (S → ℝ) → Prop}
    (hP : ∀ v, P v → BelowHarmonic O v) (hne : ∃ v, P v)
    (hmax : ∀ u v, P u → P v → P fun x => Max.max (u x) (v x))
    (hmod : ∀ v w, P v → BelowHarmonic O w → ∀ K : Set S, IsCompact K → K ⊆ O → EqOn w v Kᶜ →
      P w)
    (hbdd : ∀ x ∈ O, ∃ N ∈ 𝓝 x, ∃ M : ℝ, ∀ v, P v → ∀ y ∈ N, v y ≤ M) :
    HarmonicInCharts (fun x => sSup {t | ∃ v, P v ∧ v x = t}) O := by
  classical
  set g := fun x => sSup {t | ∃ v, P v ∧ v x = t} with hg
  intro x₀ hx₀
  obtain ⟨N, hN, M, hM⟩ := hbdd x₀ hx₀
  obtain ⟨N', hN', hNo, hxN⟩ := mem_nhds_iff.1 hN
  obtain ⟨R, hR, hsub⟩ := exists_closedBall_subset (hO.inter hNo) ⟨hx₀, hxN⟩
  set φ := chartAt ℂ x₀
  have hsubO : closedBall (φ x₀) R ⊆ φ.target ∩ φ.symm ⁻¹' O := fun z hz =>
    ⟨(hsub hz).1, (hsub hz).2.1⟩
  set D := φ.symm '' ball (φ x₀) R
  have hDN : ∀ z ∈ D, z ∈ O ∧ z ∈ N := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hsub (ball_subset_closedBall hz)).2.1, hN' (hsub (ball_subset_closedBall hz)).2.2⟩
  have hbd : ∀ z ∈ D, BddAbove {t | ∃ v, P v ∧ v z = t} := fun z hz => ⟨M, by
    rintro _ ⟨v, hv, rfl⟩; exact hM v hv z (hDN z hz).2⟩
  have hle : ∀ v, P v → ∀ z ∈ D, v z ≤ g z := fun v hv z hz =>
    le_csSup (hbd z hz) ⟨v, hv, rfl⟩
  have hnes : ∀ z, {t | ∃ v, P v ∧ v z = t}.Nonempty := fun z =>
    let ⟨v, hv⟩ := hne; ⟨v z, v, hv, rfl⟩
  -- a choice of harmonic replacements on the disk
  have hrep : ∀ v, P v → ∃ w, P w ∧ (∀ z ∈ O, v z ≤ w z) ∧ HarmonicInCharts w D := by
    intro v hv
    obtain ⟨w, hw, hvw, hwe, hwh⟩ := (hP v hv).exists_modification hOne hR hsubO
    exact ⟨w, hmod v w hv hw _ (chartDisk hR fun z hz => (hsub hz).1).2.2.1
      (by rintro _ ⟨z, hz, rfl⟩; exact (hsubO hz).2) hwe, hvw, hwh⟩
  choose! r hrP hrle hrh using hrep
  -- the limit of an increasing sequence of replacements of maxima
  have key : ∀ s : ℕ → S → ℝ, (∀ n, P (s n)) → ∃ (H : S → ℝ) (m : ℕ → S → ℝ),
      (∀ n, P (m n)) ∧ HarmonicInCharts H D ∧ (∀ z ∈ D, H z ≤ g z) ∧
      (∀ n, ∀ z ∈ D, s n z ≤ H z) ∧ ∀ z ∈ D, ∀ B, (∀ n, m n z ≤ B) → H z ≤ B := by
    intro s hs
    let m : ℕ → S → ℝ := fun n => Nat.rec (r (s 0))
      (fun n a => r fun z => Max.max (a z) (s (n + 1) z)) n
    have hm : ∀ n, P (m n) ∧ HarmonicInCharts (m n) D := by
      intro n
      induction n with
      | zero => exact ⟨hrP _ (hs 0), hrh _ (hs 0)⟩
      | succ n ih => exact ⟨hrP _ (hmax _ _ ih.1 (hs _)), hrh _ (hmax _ _ ih.1 (hs _))⟩
    have hstep : ∀ n, ∀ z ∈ D, m n z ≤ m (n + 1) z ∧ s (n + 1) z ≤ m (n + 1) z := fun n z hz =>
      have h := hrle _ (hmax _ _ (hm n).1 (hs (n + 1))) z (hDN z hz).1
      ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
    have hmono : ∀ z ∈ D, Monotone fun n => m n z := fun z hz =>
      monotone_nat_of_le_succ fun n => (hstep n z hz).1
    have hbd' : ∀ z ∈ D, BddAbove (range fun n => m n z) := fun z hz => ⟨g z, by
      rintro _ ⟨n, rfl⟩; exact hle _ (hm n).1 z hz⟩
    refine ⟨fun z => ⨆ n, m n z, m, fun n => (hm n).1, ?_,
      fun z hz => ciSup_le fun n => hle _ (hm n).1 z hz,
      fun n z hz => le_trans ?_ (le_ciSup (hbd' z hz) n), fun z _ B hB => ciSup_le hB⟩
    · have h1 : HarmonicOnNhd (fun w => ⨆ n, m n (φ.symm w)) (ball (φ x₀) R) := by
        refine harmonicOnNhd_of_monotone_tendsto (h := fun n w => m n (φ.symm w)) (M := M)
          (fun n w hw => (hm n).2.harmonicAt x₀ (hsub (ball_subset_closedBall hw)).1 ⟨w, hw, rfl⟩)
          (fun w hw => hmono _ ⟨w, hw, rfl⟩)
          (fun w hw => ciSup_le fun n => hM _ (hm n).1 _ (hDN _ ⟨w, hw, rfl⟩).2)
          (fun w hw => tendsto_atTop_ciSup (hmono _ ⟨w, hw, rfl⟩) (hbd' _ ⟨w, hw, rfl⟩))
      refine HarmonicInCharts.of_chart (y := x₀) ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩; exact φ.map_target (hsub (ball_subset_closedBall hw)).1
      · rintro _ ⟨w, hw, rfl⟩
        rw [φ.right_inv (hsub (ball_subset_closedBall hw)).1]
        exact h1 w hw
    · cases n with
      | zero => exact hrle _ (hs 0) z (hDN z hz).1
      | succ n => exact (hstep n z hz).2
  have hseq : ∀ z ∈ D, ∃ s : ℕ → S → ℝ, (∀ n, P (s n)) ∧
      Tendsto (fun n => s n z) atTop (𝓝 (g z)) := by
    intro z hz
    obtain ⟨a, -, -, hat, ha⟩ :=
      (isLUB_csSup (hnes z) (hbd z hz)).exists_seq_monotone_tendsto (hnes z)
    choose s hs hsa using ha
    exact ⟨s, hs, hat.congr fun n => (hsa n).symm⟩
  have hx₀D : x₀ ∈ D :=
    ⟨φ x₀, mem_ball_self hR, φ.left_inv (mem_chart_source ℂ x₀)⟩
  obtain ⟨s, hs, hst⟩ := hseq x₀ hx₀D
  obtain ⟨H, m, hmP, hHh, hHg, hsH, hHle⟩ := key s hs
  have hH0 : H x₀ = g x₀ := (hHg x₀ hx₀D).antisymm
    (le_of_tendsto' hst fun n => hsH n x₀ hx₀D)
  have hDo : IsOpen D := (chartDisk hR fun z hz => (hsub hz).1).1
  have hDc : IsPreconnected D := (convex_ball _ R).isPreconnected.image _
    (φ.continuousOn_symm.mono fun z hz => (hsub (ball_subset_closedBall hz)).1)
  have hgH : EqOn g H D := by
    intro z hz
    obtain ⟨t, ht, htt⟩ := hseq z hz
    obtain ⟨H', -, -, hH'h, hH'g, htH, -⟩ := key (fun n w => Max.max (t n w) (m n w))
      fun n => hmax _ _ (ht n) (hmP n)
    have hHH' : ∀ w ∈ D, H w ≤ H' w := fun w hw =>
      hHle w hw _ fun n => (le_max_right _ _).trans (htH n w hw)
    have hH'z : H' z = g z := (hH'g z hz).antisymm
      (le_of_tendsto' htt fun n => (le_max_left _ _).trans (htH n z hz))
    set d := fun w => H w - H' w
    have hd : HarmonicInCharts d D := hHh.sub hH'h
    have hdc : ContinuousOn d D := fun w hw => (hd.continuousAt hw).continuousWithinAt
    have hd0 : d x₀ = 0 := le_antisymm (sub_nonpos.2 (hHH' x₀ hx₀D))
      (sub_nonneg.2 (hH0 ▸ hH'g x₀ hx₀D))
    have hAo : IsOpen {w ∈ D | d w = 0} := by
      refine isOpen_iff_mem_nhds.2 fun w hw => ?_
      have hloc : IsLocalMax d w := by
        filter_upwards [hDo.mem_nhds hw.1] with w' hw'
        rw [hw.2]; exact sub_nonpos.2 (hHH' w' hw')
      filter_upwards [hd.eventuallyEq_of_isLocalMax hw.1 hloc, hDo.mem_nhds hw.1] with w' h1 h2
      exact ⟨h2, h1.trans hw.2⟩
    have hBo : IsOpen {w ∈ D | d w ≠ 0} :=
      hdc.isOpen_inter_preimage hDo isOpen_compl_singleton
    have hz0 : d z = 0 := by
      by_contra hne
      obtain ⟨w, hw, hwA, hwB⟩ := hDc _ _ hAo hBo
        (fun w hw => (em (d w = 0)).imp (fun h => ⟨hw, h⟩) (fun h => ⟨hw, h⟩))
        ⟨x₀, hx₀D, hx₀D, hd0⟩ ⟨z, hz, hz, hne⟩
      exact hwB.2 hwA.2
    simp only [d] at hz0
    linarith
  exact (HarmonicInCharts.congr hHh fun w hw => hgH.eventuallyEq_of_mem (hDo.mem_nhds hw)) x₀ hx₀D

end FloerAnalysis
