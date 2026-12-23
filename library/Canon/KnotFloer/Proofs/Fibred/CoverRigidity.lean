/-
Rigidity of cocycles modulo two on the cover when the connection determinant is a unit.
-/
import Canon.KnotFloer.Proofs.Fibred.JumpRelation
import Canon.KnotFloer.Proofs.Fibred.UnitDet

/-!
# Rigidity on the cyclic cover

If the connection determinant weighted by the turns of a side flow is a unit, the backward
potential of a cocycle modulo two trivial over the entering part has no jump, so it extends over
the lifted discs out of the zeros of index one and then over the lifted lines out of those of
index two, near each of which the other points are connected.  So the cocycle is trivial on all
paths of the cover with ends over the entering part, and every point of the cover is joined to
that part.

## Main results

* `FarFloer.FibredDetection.exists_axisBox`
* `FarFloer.FibredDetection.joinedIn_entering`, `eq_one_of_isUnit_det`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured
open VanKampen (IsCocycleOn)
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {h s : N → ℝ} (F : SideFlow o h s) {φ : ℝ → N → N} {ψ : N → ℂ} {U : Set N}
  (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
  (hφ : IsFlowOf φ F.field) (hU : IsOpen U) (hedge : ∀ y, h y = 0 → s y < 0 → y ∈ U)
  (hψ : ContinuousOn ψ {x | 0 < h x}) (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1)

include hh hs hφ in
/-- **A box about a zero of index one**: off its axis no orbit runs into a zero of index one. -/
theorem exists_axisBox (i : Fin F.size) :
    ∃ (χ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) (r : ℝ),
      IsLinearChart F.field (F.low i) 1 χ ∧ 0 < r ∧
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r, y ∈ χ.target ∧ 0 < h (χ.symm y) ∧
        (y 1 ≠ 0 ∨ y 2 ≠ 0 → ∀ k, χ.symm y ∉ stableIn h F.field (F.low k)) := by
  obtain ⟨χ, r, hχ, hr, hrt, hbox⟩ := exists_linearBox F hh hs hφ i
  set d : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun a u =>
    a • EuclideanSpace.single 0 1 + discPoint r u
  have hd : Continuous fun p : ℝ × ℝ => d p.1 p.2 :=
    (continuous_fst.smul continuous_const).add ((continuous_discPoint r).comp continuous_snd)
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ u ∈ Icc (-Real.pi) Real.pi,
      ∀ k, χ.symm (d a u) ∉ stableIn h F.field (F.low k) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    have h0 : d 0 u = discPoint r u := by simp [d]
    have hc : ContinuousAt (fun p : ℝ × ℝ => χ.symm (d p.1 p.2)) (0, u) :=
      ContinuousAt.comp (g := χ.symm)
        (by simpa [h0] using χ.continuousAt_symm (hrt (discPoint_mem_coordBox hr.le u)))
        hd.continuousAt
    exact hc.eventually (p := fun y => ∀ k, y ∉ stableIn h F.field (F.low k)) (by
      simpa [h0] using (F.eventually_notMem_stableIn_low hh hs hφ
        (discPoint_mem_unstableIn F hr hbox u) (discPoint_ne_low F hχ hr hrt u)).1)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨χ, min r δ, hχ, lt_min hr hδ, fun y hy => ?_⟩
  have hyn : ∀ l, |y l| < min r δ := fun l =>
    ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le y l)).trans_lt (mem_ball_zero_iff.1 hy)
  have hyb : y ∈ coordBox r := fun l => (hyn l).le.trans (min_le_left _ _)
  refine ⟨hrt hyb, (hbox y hyb).1, fun hne k hk => ?_⟩
  set w : ℂ := ⟨y 1, y 2⟩ with hw
  have hw0 : w ≠ 0 := fun e => by
    rcases hne with h1 | h2
    · exact h1 (by simpa [w] using congrArg Complex.re e)
    · exact h2 (by simpa [w] using congrArg Complex.im e)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hwr : ‖w‖ < r := by
    refine lt_of_le_of_lt ?_ ((mem_ball_zero_iff.1 hy).trans_le (min_le_left _ _))
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_sqrt ?_
    simp only [Real.norm_eq_abs, sq_abs, w]
    nlinarith [sq_nonneg (y 0)]
  set t := Real.log (r / ‖w‖) with ht
  have hexp : Real.exp t = r / ‖w‖ := Real.exp_log (div_pos hr hwn)
  have ht0 : 0 ≤ t := Real.log_nonneg (by rw [le_div_iff₀ hwn, one_mul]; exact hwr.le)
  set a := Real.exp (-t) * y 0 with ha
  have hlin : linFlow 1 t y = d a w.arg := by
    ext l
    fin_cases l
    · simp [d, a, morseSign]
    · simp [d, morseSign, hexp, Complex.cos_arg hw0, w]
      ring
    · simp [d, morseSign, hexp, Complex.sin_arg, w]
      ring
  have hale : |a| ≤ |y 0| := by
    rw [ha, abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 ht0))
  have hzb : linFlow 1 t y ∈ coordBox r := by
    rw [hlin]
    intro l
    fin_cases l
    · simpa [d] using hale.trans ((hyn 0).le.trans (min_le_left _ _))
    · simpa [d] using discPoint_mem_coordBox hr.le w.arg 1
    · simpa [d] using discPoint_mem_coordBox hr.le w.arg 2
  have hseg : ∀ v ∈ uIcc 0 t, 0 < h (φ v (χ.symm y)) := fun v hv => by
    have := linFlow_mem_coordBox hyb hzb hv
    rw [hχ.flow_symm hφ F.contMDiff_field hrt hyb this]
    exact (hbox _ this).1
  refine hball (y := a) ?_ w.arg ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩ k ?_
  · rw [Real.dist_eq, sub_zero]
    exact hale.trans_lt ((hyn 0).trans_le (min_le_right _ _))
  · rw [← hlin, ← hχ.flow_symm hφ F.contMDiff_field hrt hyb hzb]
    exact (F.flow_mem_stableIn_iff hφ hseg).2 hk

include hh hs hφ in
/-- Near a point of the line out of a zero of index two the lines out of zeros of index two lie on
a coordinate axis. -/
theorem exists_lineChart {j : Fin F.size} {x : N}
    (hx : x ∈ unstableIn h F.field (F.high j)) :
    ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), x ∈ e.source ∧
      e x 1 = 0 ∧ e x 2 = 0 ∧ ∀ᶠ y in 𝓝 x, 0 < h y ∧
        (e y 1 ≠ 0 ∨ e y 2 ≠ 0 → ∀ k, y ∉ unstableIn h F.field (F.high k)) := by
  have hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s := hs.mdifferentiable (by simp)
  set R := F.reverse hsd
  have hRs : ∀ {y k}, y ∈ stableIn h R.field (R.low k) ↔ y ∈ unstableIn h F.field (F.high k) :=
    fun {y k} => by simp only [R, SideFlow.reverse, stableIn_neg]
  obtain ⟨χ, r, hχ, hr, hbox⟩ := exists_axisBox R hh hs.neg hφ.reverse j
  have hx' : x ∈ stableIn h R.field (R.low j) := hRs.2 hx
  obtain ⟨hpos, hlim⟩ := (mem_stableIn_iff R.contMDiff_field hφ.reverse).1 hx'
  obtain ⟨T, hT, hTs, hTb⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually
    ((χ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      (show R.low j ∈ χ.source ∩ χ ⁻¹' Metric.ball 0 r from
        ⟨hχ.mem_source, by simp [hχ.map_center, hr]⟩)))).exists
  have hct : ∀ t, Continuous fun y => φ t y := fun t =>
    hφ.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  let Φ : N ≃ₜ N :=
    { toFun := φ (-T)
      invFun := φ T
      left_inv := fun y => by rw [← hφ.map_add, add_neg_cancel, hφ.map_zero]
      right_inv := fun y => by rw [← hφ.map_add, neg_add_cancel, hφ.map_zero]
      continuous_toFun := hct (-T)
      continuous_invFun := hct T }
  have hseg : ∀ u ∈ uIcc 0 T, 0 < h (φ (-u) x) := fun u hu =>
    hpos u (by rw [uIcc_of_le hT] at hu; exact hu.1)
  have hoff : ¬(χ (φ (-T) x) 1 ≠ 0 ∨ χ (φ (-T) x) 2 ≠ 0) := fun hne => by
    have := (hbox _ hTb).2.2 hne j
    rw [χ.left_inv hTs] at this
    exact this ((R.flow_mem_stableIn_iff hφ.reverse hseg).2 hx')
  push Not at hoff
  refine ⟨Φ.toOpenPartialHomeomorph.trans χ, ⟨trivial, hTs⟩, hoff.1, hoff.2, ?_⟩
  filter_upwards [(hct (-T)).continuousAt.preimage_mem_nhds
    ((χ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨hTs, hTb⟩),
    R.eventually_segment_pos hh.contMDiff.continuous hφ.reverse hseg] with y hy hys
  refine ⟨by simpa [hφ.map_zero] using hys 0 left_mem_uIcc, fun hne k hk => ?_⟩
  have := (hbox _ hy.2).2.2 hne k
  rw [χ.left_inv hy.1] at this
  exact this ((R.flow_mem_stableIn_iff hφ.reverse hys).2 (hRs.2 hk))

variable {Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- Potentials of a path connected part and of a box differ by a constant near the box. -/
theorem isPotentialFlat_of_punctured {A : Set (N × ℝ)} {G : N × ℝ → ZMod 2}
    (hs' : IsLocallyPathConnectedOn (sideCover h ψ)) (hA : A ⊆ sideCover h ψ)
    (hAo : ∀ a ∈ A, A ∈ 𝓝[sideCover h ψ] a) (hG : IsPotentialOn Φ A G) {D P : Set (N × ℝ)}
    {q : N × ℝ} (hD : D ∈ 𝓝[sideCover h ψ] q) (hDs : D ⊆ sideCover h ψ) {H : N × ℝ → ZMod 2}
    (hH : IsPotentialOn Φ D H) (hDo : ∀ a ∈ D, D ∈ 𝓝[sideCover h ψ] a) (hP : IsPathConnected P)
    (hPA : P ⊆ A ∩ D) (hdense : D ⊆ closure P) :
    IsPotentialFlat Φ (sideCover h ψ) A G q := by
  obtain ⟨p₀, hp₀⟩ := hP.nonempty
  refine ⟨D, hD, hDs, fun x => H x + (G p₀ - H p₀), hH.add_const _, fun a ha => ?_⟩
  obtain ⟨E, hE, hEn, hEp⟩ := hs' a (hA ha.1) (A ∩ D) (inter_mem (hAo a ha.1) (hDo a ha.2))
  obtain ⟨V, hV, hVE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hEn
  obtain ⟨b, hbV, hbP⟩ := mem_closure_iff_nhds.1 (hdense ha.2) V hV
  have hbE : b ∈ E := hVE ⟨hbV, hA (hPA hbP).1⟩
  have hj : JoinedIn (A ∩ D) a p₀ :=
    ((hEp.joinedIn a (mem_of_mem_nhdsWithin (hA ha.1) hEn) b hbE).mono hE).trans
      ((hP.joinedIn b hbP p₀ hp₀).mono hPA)
  linear_combination (hG.mono inter_subset_left).sub_eq (hH.mono inter_subset_right) hj

variable {a b : Fin F.size → ℝ} {δ : Fin F.size → Fin F.size → ℤ}

omit [T2Space N] [CompactSpace N] in
/-- With a unit determinant every zero of index one has a connection. -/
theorem exists_connection_of_isUnit_det (hdet : IsUnit (connectionMatrix F δ).det)
    (i : Fin F.size) : ∃ j, (F.connection i j).Nonempty := by
  by_contra hno
  push Not at hno
  refine hdet.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_)
  simp [connectionMatrix, connectionOrbits, hno j]

include hh hψ hφ in
omit [CompactSpace N] in
/-- With a unit determinant the angle of every zero of index one is that of a point of the
cover over it. -/
theorem low_mem_sideCover (hdet : IsUnit (connectionMatrix F δ).det)
    (hturn : IsTurn F φ ψ a b δ) (i : Fin F.size) (m : ℤ) :
    (F.low i, a i + m) ∈ sideCover h ψ := by
  obtain ⟨j, p, hp⟩ := exists_connection_of_isUnit_det F hdet i
  obtain ⟨θ, hθ, hθc, hθb, -⟩ := hturn i j p hp
  refine add_int_mem_sideCover ⟨(F.low_zero i).1, tendsto_nhds_unique
    ((hψ.continuousAt ((isOpen_lt continuous_const hh.contMDiff.continuous).mem_nhds
      (F.low_zero i).1)).tendsto.comp ((mem_unstableIn_iff F.contMDiff_field hφ).1 hp.1).2) ?_⟩ m
  have hc : Continuous fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  exact ((hc.tendsto _).comp hθb).congr' (Eventually.of_forall fun u => (hθc u).2.symm)

include hh hψ hn hφ in
omit [CompactSpace N] in
/-- A lifted backward orbit out of a zero of index one tends to a lift of the zero. -/
theorem exists_lift_tendsto_low {i : Fin F.size} {α : ℝ}
    (hα : (F.low i, α) ∈ sideCover h ψ) {x : N} {τ : ℝ} (hx : (x, τ) ∈ sideCover h ψ)
    (hxi : x ∈ unstableIn h F.field (F.low i)) :
    ∃ (θ : ℝ → ℝ) (k : ℤ), ContinuousOn θ (Iic 0) ∧ (∀ u ≤ 0, (φ u x, θ u) ∈ sideCover h ψ) ∧
      θ 0 = τ ∧ Tendsto θ atBot (𝓝 (α + k)) := by
  obtain ⟨hpos, hlim⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hxi
  have hc : Continuous fun u => φ u x :=
    hφ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨g, hg0, hg⟩ := exists_sideCover_lift hψ hn
    (⟨fun u => φ (min u 0) x, hc.comp (continuous_id.min continuous_const)⟩ : C(ℝ, N))
    (fun u => hpos _ (min_le_right u 0)) 0 (t₀ := τ) (by simpa [hφ.map_zero] using hx)
  have hg1 : ∀ u ≤ 0, (g u).1 = φ u x := fun u hu => by rw [(hg u).2]; simp [min_eq_left hu]
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) (F.low i)
  have hqs : F.low i ∈ e.source := mem_chart_source _ _
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    ((e.isOpen_inter_preimage_symm (isOpen_lt continuous_const hh.contMDiff.continuous)).mem_nhds
      (⟨e.map_source hqs, by simpa [e.left_inv hqs] using (F.low_zero i).1⟩ :
        e (F.low i) ∈ e.target ∩ e.symm ⁻¹' {y | 0 < h y}))
  obtain ⟨f, hfc, hf0, hf, -, -⟩ := exists_coverBox hψ hn (e := e) (convex_ball (e (F.low i)) ε)
    Metric.isOpen_ball (fun z hz => (hsub hz).1) (fun z hz => (hsub hz).2)
    (Metric.mem_ball_self hε) (t₀ := α) (by rw [e.left_inv hqs]; exact hα)
  rw [e.left_inv hqs] at hf0
  obtain ⟨u₀, hu₀⟩ := eventually_atBot.1 ((eventually_le_atBot (0 : ℝ)).and (hlim.eventually
    ((e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      (show F.low i ∈ e.source ∩ e ⁻¹' Metric.ball (e (F.low i)) ε from
        ⟨hqs, Metric.mem_ball_self hε⟩))))
  have hfe : ∀ u ≤ u₀, f (e (φ u x)) ∈ sideCover h ψ ∧ (f (e (φ u x))).1 = φ u x := fun u hu => by
    obtain ⟨h1, h2⟩ := hf _ (hu₀ u hu).2.2
    rw [e.left_inv (hu₀ u hu).2.1] at h2
    exact ⟨h1, h2⟩
  have hu00 : u₀ ≤ 0 := (hu₀ u₀ le_rfl).1
  have hfe' : ∀ u ≤ u₀, (φ u x, (f (e (φ u x))).2) ∈ sideCover h ψ := fun u hu => by
    rw [show (φ u x, (f (e (φ u x))).2) = f (e (φ u x)) from Prod.ext (hfe u hu).2.symm rfl]
    exact (hfe u hu).1
  obtain ⟨k, hk⟩ := exists_int_of_sideCover (x := φ u₀ x) (t := (f (e (φ u₀ x))).2)
    (t' := (g u₀).2) (hfe' u₀ le_rfl)
    (by rw [← hg1 u₀ hu00]; exact (hg u₀).1)
  have hEq : EqOn (fun u => (φ u x, (f (e (φ u x))).2 + k)) g (Iic u₀) :=
    eq_of_sideCover_lift isPreconnected_Iic
      (hc.continuousOn.prodMk ((continuous_snd.comp_continuousOn (hfc.comp
        (e.continuousOn.comp hc.continuousOn fun u hu => (hu₀ u hu).2.1)
        fun u hu => (hu₀ u hu).2.2)).add continuousOn_const))
      g.continuous.continuousOn
      (fun u hu => add_int_mem_sideCover (hfe' u hu) k)
      (fun u _ => (hg u).1) (fun u hu => (hg1 u ((mem_Iic.1 hu).trans hu00)).symm)
      (mem_Iic.2 le_rfl) (Prod.ext (hg1 u₀ hu00).symm hk.symm)
  refine ⟨fun u => (g u).2, k, (continuous_snd.comp g.continuous).continuousOn,
    fun u hu => ?_, by simp [hg0], ?_⟩
  · rw [← hg1 u hu]; exact (hg u).1
  · have hce : Tendsto (fun u => e (φ u x)) atBot (𝓝 (e (F.low i))) :=
      (e.continuousAt hqs).tendsto.comp hlim
    have hcf := (hfc _ (Metric.mem_ball_self hε)).continuousAt (Metric.ball_mem_nhds _ hε)
    have := (((continuous_snd.tendsto _).comp (hcf.tendsto.comp hce))).add_const (k : ℝ)
    rw [hf0] at this
    exact this.congr' ((eventually_le_atBot u₀).mono fun u hu => congrArg Prod.snd (hEq hu))

variable {G : N × ℝ → ZMod 2}

include hh hs hφ hU hedge hψ hn in
/-- Every point of the cover off the lifted lines out of zeros of index two is next to points with
an entering time. -/
theorem mem_closure_entrySet {q : N × ℝ} (hq : q ∈ sideCover h ψ)
    (hline : ∀ j, q.1 ∉ unstableIn h F.field (F.high j)) : q ∈ closure (entrySet h ψ φ U) := by
  by_cases hlow : ∀ k, q.1 ∉ unstableIn h F.field (F.low k)
  · exact subset_closure ((mem_entrySet F hh hs hφ hU hedge).2 ⟨hq, hlow, hline⟩)
  push Not at hlow
  obtain ⟨i, hi⟩ := hlow
  obtain ⟨e, hqs, he0, hev⟩ := F.exists_disc_chart hh hs hφ hi
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (e.open_target.mem_nhds (e.map_source hqs))
    ((e.continuousAt_symm (e.map_source hqs)).preimage_mem_nhds
      (by rw [e.left_inv hqs]; exact hev)))
  obtain ⟨f, hfc, hf0, hf, -, -⟩ := exists_coverBox hψ hn (e := e) (convex_ball (e q.1) ε)
    Metric.isOpen_ball (fun z hz => (hsub hz).1) (fun z hz => (hsub hz).2.1)
    (Metric.mem_ball_self hε) (t₀ := q.2) (by rw [e.left_inv hqs]; exact hq)
  rw [e.left_inv hqs] at hf0
  rw [mem_closure_iff_nhds]
  intro V hV
  have hct : ContinuousAt f (e q.1) :=
    (hfc _ (Metric.mem_ball_self hε)).continuousAt (Metric.ball_mem_nhds _ hε)
  have hlin : ContinuousAt (fun t : ℝ => e q.1 + t • EuclideanSpace.single 0 (1 : ℝ)) 0 := by
    fun_prop
  obtain ⟨t, ⟨hVt, hbt⟩, ht⟩ := (((hlin.eventually (p := fun z => f z ∈ V)
    (by simpa using hct.eventually (p := fun y => y ∈ V) (by rw [hf0]; exact hV))).and
    (hlin.eventually (p := fun z => z ∈ Metric.ball (e q.1) ε)
      (by beta_reduce; rw [zero_smul, add_zero]
          exact Metric.ball_mem_nhds (e q.1) hε))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))).and (self_mem_nhdsWithin (a := (0 : ℝ))) |>.exists
  refine ⟨_, hVt,
    (mem_entrySet F hh hs hφ hU hedge).2 ⟨(hf _ hbt).1, fun k hk => ?_, fun j hj => ?_⟩⟩
  · rw [(hf _ hbt).2] at hk
    obtain ⟨-, hiff, huni⟩ := (hsub hbt).2
    have := hiff.2 (huni _ hk ▸ hk)
    rw [e.right_inv (hsub hbt).1] at this
    simp [he0, ne_of_gt (show (0 : ℝ) < t from ht)] at this
  · rw [(hf _ hbt).2] at hj
    simpa using F.injective (a₁ := Sum.inr j) (a₂ := Sum.inl i) ((hsub hbt).2.2.2 _ hj)

include hh hs hφ hψ hn in
/-- **A punctured box on a lifted line out of a zero of index two.** -/
theorem exists_puncturedBox {q : N × ℝ} (hq : q ∈ sideCover h ψ) {j : Fin F.size}
    (hqj : q.1 ∈ unstableIn h F.field (F.high j)) :
    ∃ D P : Set (N × ℝ), D ∈ 𝓝[sideCover h ψ] q ∧ D ⊆ sideCover h ψ ∧ SimplyConnectedSpace D ∧
      (∀ x ∈ D, D ∈ 𝓝[sideCover h ψ] x) ∧ IsPathConnected P ∧
      P ⊆ {y ∈ sideCover h ψ | ∀ k, y.1 ∉ unstableIn h F.field (F.high k)} ∩ D ∧
      D ⊆ closure P := by
  obtain ⟨e, hqs, he1, he2, hev⟩ := exists_lineChart F hh hs hφ hqj
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (e.open_target.mem_nhds (e.map_source hqs))
    ((e.continuousAt_symm (e.map_source hqs)).preimage_mem_nhds
      (by rw [e.left_inv hqs]; exact hev)))
  obtain ⟨f, hfc, hf0, hf, hsc, hnb⟩ := exists_coverBox hψ hn (e := e) (convex_ball (e q.1) ε)
    Metric.isOpen_ball (fun z hz => (hsub hz).1) (fun z hz => (hsub hz).2.1)
    (Metric.mem_ball_self hε) (t₀ := q.2) (by rw [e.left_inv hqs]; exact hq)
  rw [e.left_inv hqs] at hf0
  set C := Metric.ball (e q.1) ε
  let half : Fin 3 → ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun l σ => C ∩ {z | 0 < σ * z l}
  set S := half 1 1 ∪ half 2 1 ∪ half 1 (-1) ∪ half 2 (-1) with hS
  have hpt : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → ∀ c ∈ C, ∀ η > (0 : ℝ),
      3 * η + dist c (e q.1) < ε →
      c + η • (u • EuclideanSpace.single 1 1 + v • EuclideanSpace.single 2 1) ∈ C := by
    intro u v hu hv c _ η hη hlt
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt (dist_triangle _ c _) (lt_of_le_of_lt (add_le_add ?_ le_rfl) hlt)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hη.le) ?_
    simp [norm_smul]
    nlinarith
  have hhalf : ∀ l σ, Convex ℝ (half l σ) := fun l σ => (convex_ball _ _).inter
    (convex_halfSpace_gt (f := fun z : EuclideanSpace ℝ (Fin 3) => σ * z l)
      ⟨fun u v => by simp [mul_add], fun r u => by simp; ring⟩ 0)
  have hw : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      e q.1 + (ε / 4) • (u • EuclideanSpace.single 1 1 + v • EuclideanSpace.single 2 1) ∈ C :=
    fun u v hu hv => hpt u v hu hv _ (Metric.mem_ball_self hε) _ (by positivity)
      (by simp; linarith)
  have hmem : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      (∀ σ, 0 < σ * u → e q.1 + (ε / 4) • (u • EuclideanSpace.single 1 1 +
        v • EuclideanSpace.single 2 1) ∈ half 1 σ) ∧
      ∀ σ, 0 < σ * v → e q.1 + (ε / 4) • (u • EuclideanSpace.single 1 1 +
        v • EuclideanSpace.single 2 1) ∈ half 2 σ := fun u v hu hv => by
    refine ⟨fun σ hσ => ⟨hw u v hu hv, ?_⟩, fun σ hσ => ⟨hw u v hu hv, ?_⟩⟩ <;>
      simp [he1, he2] <;> nlinarith
  have hpc : ∀ l σ, (half l σ).Nonempty → IsPathConnected (half l σ) := fun l σ h' =>
    (hhalf l σ).isPathConnected h'
  have m1 := hmem 1 1 (by simp) (by simp)
  have m2 := hmem (-1) 1 (by simp) (by simp)
  have m3 := hmem (-1) (-1) (by simp) (by simp)
  have hSp : IsPathConnected S :=
    (((hpc 1 1 ⟨_, m1.1 1 (by norm_num)⟩).union (hpc 2 1 ⟨_, m1.2 1 (by norm_num)⟩)
      ⟨_, m1.1 1 (by norm_num), m1.2 1 (by norm_num)⟩).union
        (hpc 1 (-1) ⟨_, m2.1 (-1) (by norm_num)⟩)
        ⟨_, Or.inr (m2.2 1 (by norm_num)), m2.1 (-1) (by norm_num)⟩).union
      (hpc 2 (-1) ⟨_, m3.2 (-1) (by norm_num)⟩)
      ⟨_, Or.inr (m3.1 (-1) (by norm_num)), m3.2 (-1) (by norm_num)⟩
  have hSC : S ⊆ C := by
    rintro z (((hz | hz) | hz) | hz) <;> exact hz.1
  have hSne : ∀ z ∈ S, z 1 ≠ 0 ∨ z 2 ≠ 0 := by
    rintro z (((hz | hz) | hz) | hz)
    all_goals
      first
        | exact Or.inl fun h0 => by simpa [h0] using hz.2
        | exact Or.inr fun h0 => by simpa [h0] using hz.2
  refine ⟨f '' C, f '' S, ?_, image_subset_iff.2 fun z hz => (hf z hz).1, hsc, ?_,
    hSp.image' (hfc.mono hSC), ?_, ?_⟩
  · have := hnb C subset_rfl Metric.isOpen_ball _ (Metric.mem_ball_self hε)
    rwa [hf0] at this
  · rintro _ ⟨z, hz, rfl⟩
    exact hnb C subset_rfl Metric.isOpen_ball z hz
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨(hf z (hSC hz)).1, fun k => ?_⟩, mem_image_of_mem _ (hSC hz)⟩
    rw [(hf z (hSC hz)).2]
    refine (hsub (hSC hz)).2.2 ?_ k
    rw [e.right_inv (hsub (hSC hz)).1]
    exact hSne z hz
  · rintro _ ⟨z, hz, rfl⟩
    refine mem_closure_image ((hfc.continuousAt (Metric.isOpen_ball.mem_nhds hz))) ?_
    by_cases hz' : z 1 ≠ 0 ∨ z 2 ≠ 0
    · refine subset_closure ?_
      rcases hz' with h1 | h1 <;> rcases lt_or_gt_of_ne h1 with hl | hg
      · exact Or.inl (Or.inr ⟨hz, by simpa using hl⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hz, by simpa using hg⟩))
      · exact Or.inr ⟨hz, by simpa using hl⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hz, by simpa using hg⟩))
    · push Not at hz'
      rw [Metric.mem_closure_iff]
      intro ρ hρ
      set η := min (ρ / 2) ((ε - dist z (e q.1)) / 4) with hη
      have hdist : dist z (e q.1) < ε := hz
      have hη0 : 0 < η := lt_min (half_pos hρ) (by linarith)
      refine ⟨z + η • ((1 : ℝ) • EuclideanSpace.single 1 1 + (0 : ℝ) • EuclideanSpace.single 2 1),
        Or.inl (Or.inl (Or.inl ⟨hpt 1 0 (by simp) (by simp) z hz η hη0 (by
          linarith [min_le_right (ρ / 2) ((ε - dist z (e q.1)) / 4)]), by simp [hz'.1, hη0]⟩)), ?_⟩
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
      simp
      linarith [min_le_left (ρ / 2) ((ε - dist z (e q.1)) / 4)]

include hh hs hφ hU hedge hψ hn in
/-- Every point of the cover is joined to one over the entering part. -/
theorem joinedIn_entering {q : N × ℝ} (hq : q ∈ sideCover h ψ) :
    ∃ q' ∈ sideCover h ψ, q'.1 ∈ U ∧ JoinedIn (sideCover h ψ) q q' := by
  have hs' := isLocallyPathConnectedOn_sideCover hh.contMDiff.continuous hψ hn
  set A : Set (N × ℝ) := {y ∈ sideCover h ψ | ∀ k, y.1 ∉ unstableIn h F.field (F.high k)}
  have hcl : q ∈ closure (entrySet h ψ φ U) := by
    by_cases hqA : q ∈ A
    · exact mem_closure_entrySet F hh hs hφ hU hedge hψ hn hq hqA.2
    · obtain ⟨j, hj⟩ : ∃ j, q.1 ∈ unstableIn h F.field (F.high j) := by
        by_contra hno
        push Not at hno
        exact hqA ⟨hq, hno⟩
      obtain ⟨D, P, hD, -, -, -, -, hPA, hDP⟩ := exists_puncturedBox F hh hs hφ hψ hn hq hj
      have hPcl : P ⊆ closure (entrySet h ψ φ U) := fun y hy =>
        mem_closure_entrySet F hh hs hφ hU hedge hψ hn (hPA hy).1.1 (hPA hy).1.2
      exact closure_minimal hPcl isClosed_closure (hDP (mem_of_mem_nhdsWithin hq hD))
  obtain ⟨E, hEs, hEn, hEp⟩ := hs' q hq _ self_mem_nhdsWithin
  obtain ⟨V, hV, hVE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hEn
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff_nhds.1 hcl V hV
  have hone : IsCocycleOn (sideCover h ψ)
      (fun _ _ _ => 1 : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2)) :=
    ⟨fun _ _ _ _ => (mul_one 1).symm, fun _ _ _ _ _ => rfl⟩
  obtain ⟨q', hq'U, hj⟩ := ((exists_backwardPotential F hh hφ hone (fun _ _ _ _ => rfl) hψ hn hU).1
    y hy).2
  exact ⟨q', hj.target_mem, hq'U,
    ((hEp.joinedIn q (mem_of_mem_nhdsWithin hq hEn) y (hVE ⟨hyV, hy.1⟩)).mono hEs).trans hj⟩

include hh hs hφ hU hedge hψ hn in
/-- **Rigidity.** With a unit determinant a cocycle modulo two on the cover that is trivial on
the paths over the entering part is trivial on all paths with ends over it. -/
theorem eq_one_of_isUnit_det (hdet : IsUnit (connectionMatrix F δ).det)
    (hturn : IsTurn F φ ψ a b δ)
    (hjoin : ∀ q ∈ sideCover h ψ, q.1 ∈ U → ∃ q', IsEntryTime h φ U q'.1 0 ∧
      JoinedIn {y | y ∈ sideCover h ψ ∧ y.1 ∈ U} q q')
    (hΦ : IsCocycleOn (sideCover h ψ) Φ)
    (hΦU : ∀ (c d : N × ℝ) (p : Path c d), (∀ u, p u ∈ sideCover h ψ ∧ (p u).1 ∈ U) → Φ c d p = 1)
    {c d : N × ℝ} (hc : c.1 ∈ U) (hd : d.1 ∈ U) (p : Path c d)
    (hp : ∀ u, p u ∈ sideCover h ψ) : Φ c d p = 1 := by
  classical
  have hs' := isLocallyPathConnectedOn_sideCover hh.contMDiff.continuous hψ hn
  obtain ⟨hopen, G, hG, hG0⟩ := exists_backwardPotential F hh hφ hΦ hΦU hψ hn hU
  have hjump : (fun i m => jumpAt Φ (entrySet h ψ φ U) G ψ F a i m) = 0 :=
    eq_zero_of_isUnit_det F δ hdet _ fun j m =>
      sum_jumpAt_eq_zero F hh hs hφ hU hedge hψ hn hΦ hG hturn j m
  have hflat : ∀ i (m : ℤ),
      IsPotentialFlat Φ (sideCover h ψ) (entrySet h ψ φ U) G (F.low i, a i + m) := fun i m => by
    by_contra hno
    exact one_ne_zero (α := ZMod 2) <| by
      simpa [jumpAt, hno] using congrFun (congrFun hjump i) m
  set A : Set (N × ℝ) := {y ∈ sideCover h ψ | ∀ k, y.1 ∉ unstableIn h F.field (F.high k)}
  obtain ⟨G₁, hG₁, hGG₁⟩ := exists_extension hΦ hs' (fun y hy => hy.1) (fun y hy => (hopen y hy).1)
    hG (B := A) (fun y hy => hy.1)
    (fun y hy => ⟨hy.1, ((mem_entrySet F hh hs hφ hU hedge).1 hy).2.2⟩) (fun q hq => by
      refine ⟨mem_closure_entrySet F hh hs hφ hU hedge hψ hn hq.1 hq.2, ?_⟩
      by_cases hlow : ∀ k, q.1 ∉ unstableIn h F.field (F.low k)
      · have hqB := (mem_entrySet F hh hs hφ hU hedge).2 ⟨hq.1, hlow, hq.2⟩
        exact ⟨_, (hopen q hqB).1, fun y hy => hy.1, G, hG, fun _ _ => rfl⟩
      push Not at hlow
      obtain ⟨i, hi⟩ := hlow
      obtain ⟨θ, k, hθ, hθc, hθ0, hlim⟩ := exists_lift_tendsto_low F hh hφ hψ hn
        (low_mem_sideCover F hh hφ hψ hdet hturn i 0) (x := q.1) (τ := q.2) hq.1 hi
      rw [Int.cast_zero, add_zero] at hlim
      have := (isPotentialFlat_iff_low F hh hs hφ hU hedge hψ hn hΦ hG hi hθ hθc hlim).2 (hflat i k)
      rwa [hθ0] at this)
  have hAo : ∀ y ∈ A, A ∈ 𝓝[sideCover h ψ] y := fun y hy => by
    filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually
      (F.eventually_unstableIn_only hh hs hφ hy.1.1 (P := fun _ => True) hy.2
        fun _ _ => trivial)), self_mem_nhdsWithin] with z hz hzs
    exact ⟨hzs, hz.1⟩
  obtain ⟨G₂, hG₂, hG₁G₂⟩ := exists_extension hΦ hs' (fun y hy => hy.1) hAo hG₁
    (B := sideCover h ψ) subset_rfl (fun y hy => hy.1) (fun q hq => by
      by_cases hqA : q ∈ A
      · exact ⟨subset_closure hqA, _, hAo q hqA, fun y hy => hy.1, G₁, hG₁, fun _ _ => rfl⟩
      obtain ⟨j, hj⟩ : ∃ j, q.1 ∈ unstableIn h F.field (F.high j) := by
        by_contra hno
        push Not at hno
        exact hqA ⟨hq, hno⟩
      obtain ⟨D, P, hD, hDs, hsc, hDo, hP, hPA, hDP⟩ := exists_puncturedBox F hh hs hφ hψ hn hq hj
      obtain ⟨H, hH⟩ := exists_isPotentialOn hΦ hDs
      exact ⟨closure_mono (hPA.trans inter_subset_left) (hDP (mem_of_mem_nhdsWithin hq hD)),
        isPotentialFlat_of_punctured hs' (fun y hy => hy.1) hAo hG₁ hD hDs hH hDo hP hPA hDP⟩)
  have hzero : ∀ y ∈ sideCover h ψ, y.1 ∈ U → G₂ y = 0 := fun y hy hyU => by
    obtain ⟨y', hy', hj⟩ := hjoin y hy hyU
    have hy's : y' ∈ sideCover h ψ := hj.target_mem.1
    have hB : y' ∈ entrySet h ψ φ U := ⟨hy's, 0, hy'⟩
    have h1 := hG₂ _ _ hj.somePath fun u => (hj.somePath_mem u).1
    rw [hΦU _ _ _ fun u => hj.somePath_mem u, toAdd_one,
      hG₁G₂ y' ⟨hy's, ((mem_entrySet F hh hs hφ hU hedge).1 hB).2.2⟩, hGG₁ y' hB,
      hG0 y' hy's hy', zero_sub, eq_comm, neg_eq_zero] at h1
    exact h1
  have := hG₂ c d p hp
  rw [hzero d (p.target ▸ hp 1) hd, hzero c (p.source ▸ hp 0) hc, sub_zero] at this
  exact Multiplicative.toAdd.injective (this.trans toAdd_one.symm)

end FarFloer.FibredDetection
