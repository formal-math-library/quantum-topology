/-
A circle about a zero of index one crosses each orbit out of it once.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Discs
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FlowChart
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Trace
import Canon.KnotFloer.Proofs.Fibred.StateParity

/-!
# The circle of a disc out of a zero

In a linear chart at a zero of index one of a side flow a small circle in the plane of rising
coordinates meets every orbit out of the zero, other than the zero, exactly once.  A component of
a connection is one orbit, so the components are as many as the crossings of the connection with
the circle; these are finite, and at each of them the circle passes from one side of the disc
into the zero of index two to the other.

## Main results

* `FarFloer.FibredDetection.exists_linearBox`
* `FarFloer.FibredDetection.exists_flow_eq_discPoint`, `eq_of_flow_discPoint`
* `FarFloer.FibredDetection.bijOn_connectionOrbits`, `finite_connectionOrbits`
* `FarFloer.FibredDetection.exists_crossing_sign`
-/

noncomputable section

open Set Filter Topology Function Real Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

/-- The point at an angle of the circle of a radius in the plane of the last two coordinates. -/
def discPoint (r u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, r * cos u, r * sin u]

/-- The coordinates of a point of the circle. -/
@[simp]
theorem discPoint_apply (r u : ℝ) (l : Fin 3) :
    discPoint r u l = ![0, r * cos u, r * sin u] l := rfl

/-- The circle is continuous in the angle. -/
theorem continuous_discPoint (r : ℝ) : Continuous (discPoint r) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun l => by
    fin_cases l <;> simp <;> fun_prop)

/-- The circle lies in the cube of its radius. -/
theorem discPoint_mem_coordBox {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : discPoint r u ∈ coordBox r :=
  fun l => by
    fin_cases l
    · simpa using hr
    · simpa [abs_mul, abs_of_nonneg hr] using mul_le_of_le_one_right hr (abs_cos_le_one u)
    · simpa [abs_mul, abs_of_nonneg hr] using mul_le_of_le_one_right hr (abs_sin_le_one u)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}
  {φ : ℝ → N → N}

omit [T2Space N] in
/-- Near a point a chart with vertical field moves orbit segments by translation. -/
theorem eventually_chart_flow {X : N → EuclideanSpace ℝ (Fin 3)} (hφ : IsFlowOf φ X)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {p : N} (hp : p ∈ e.source)
    (hv : ∀ x ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e x (X x) = EuclideanSpace.single 2 (1 : ℝ)) :
    ∃ η > (0 : ℝ), ∀ᶠ x in 𝓝 p, x ∈ e.source ∧ ∀ t ∈ Ioo (-η) η,
      φ t x ∈ e.source ∧ e (φ t x) = e x + t • EuclideanSpace.single 2 (1 : ℝ) := by
  have hc : ContinuousAt (fun q : ℝ × N => φ q.1 q.2) ((0 : ℝ), p) :=
    hφ.contMDiff.continuous.continuousAt
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), p), φ q.1 q.2 ∈ e.source :=
    hc.preimage_mem_nhds (by rw [hφ.map_zero]; exact e.open_source.mem_nhds hp)
  rw [nhds_prod_eq] at hev
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.1 hev
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 ha
  refine ⟨η, hη, ?_⟩
  filter_upwards [hb, e.open_source.mem_nhds hp] with x hx hxs
  have hin : ∀ t ∈ Ioo (-η) η, φ t x ∈ e.source := fun t ht =>
    hab (hball (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 ht)) hx
  refine ⟨hxs, fun t ht => ⟨hin t ht, ?_⟩⟩
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
  have hd : ∀ u ∈ Ioo (-η) η,
      HasDerivAt (fun u => e (φ u x) - u • v) 0 u := fun u hu => by
    have h1 := hasDerivAt_chart_orbit hφ he (hin u hu)
    rw [hv _ (hin u hu)] at h1
    exact (h1.sub ((hasDerivAt_id u).smul_const v)).congr_deriv (by simp [v])
  have hdiff : DifferentiableOn ℝ (fun u => e (φ u x) - u • v) (Ioo (-η) η) := fun u hu =>
    (hd u hu).differentiableAt.differentiableWithinAt
  have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_lt_zero.2 hη, hη⟩
  have := (convex_Ioo (-η) η).is_const_of_fderivWithin_eq_zero hdiff (fun u hu => by
    rw [fderivWithin_of_isOpen isOpen_Ioo hu, (hd u hu).hasFDerivAt.fderiv]
    ext; simp) h0 ht
  simp only [hφ.map_zero, zero_smul, sub_zero] at this
  rw [this, sub_add_cancel]

variable [CompactSpace N] (F : SideFlow o h s) (hh : Chartwise.IsCompactSide h)
  (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field)

include hs hφ in
omit [CompactSpace N] in
/-- A point with an orbit out of a zero is not lower than it. -/
theorem height_ge_of_mem_unstableIn {x r : N} (hx : x ∈ unstableIn h F.field r) :
    F.height r ≤ F.height x := by
  have hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s := hs.mdifferentiable (by simp)
  have := (F.reverse hsd).height_le_of_mem_stableIn hφ.reverse (x := x) (r := r)
    ((stableIn_neg h F.field r).ge hx)
  simpa [SideFlow.reverse] using this

include hh hs hφ in
/-- **A box about a zero of index one.** A linear chart and a cube in which the disc out of the
zero is the plane of rising coordinates and no other orbit comes out of a zero. -/
theorem exists_linearBox (i : Fin F.size) :
    ∃ (χ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) (r : ℝ),
      IsLinearChart F.field (F.low i) 1 χ ∧ 0 < r ∧ coordBox r ⊆ χ.target ∧
      ∀ y ∈ coordBox r, 0 < h (χ.symm y) ∧
        (y 0 = 0 → χ.symm y ∈ unstableIn h F.field (F.low i)) ∧
        (y 0 ≠ 0 → ∀ q, χ.symm y ∉ unstableIn h F.field q) := by
  obtain ⟨hp0, hlin, hpneg⟩ := F.low_zero i
  obtain ⟨χ, hc⟩ := hlin.exists_chart
  have hU : χ.target ∩ χ.symm ⁻¹' ({x | 0 < h x} ∩ {x | F.height x < 0}) ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
    refine (χ.isOpen_inter_preimage_symm ((isOpen_lt continuous_const hh.contMDiff.continuous).inter
      (isOpen_lt F.contMDiff_height.continuous continuous_const))).mem_nhds ?_
    rw [← hc.map_center]
    exact ⟨χ.map_source hc.mem_source, by
      simpa [χ.left_inv hc.mem_source] using And.intro hp0 hpneg⟩
  obtain ⟨r, hr0, hrU⟩ := exists_coordBox_subset hU
  have hr : coordBox r ⊆ χ.target := fun y hy => (hrU hy).1
  have hleave : ∀ y : EuclideanSpace ℝ (Fin 3), |y 0| = r → y 1 = 0 → y 2 = 0 →
      ∃ u ≤ 0, h (φ u (χ.symm y)) < 0 := by
    intro y h0 h1 h2
    have hy : y ∈ coordBox r := fun l => by fin_cases l <;> simp [h0, h1, h2, hr0.le]
    have hmem : ∀ t ≥ (0 : ℝ), linFlow 1 t y ∈ coordBox r := fun t ht l => by
      fin_cases l
      · simp only [linFlow_apply, abs_mul, abs_exp]
        refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 ?_)) (hy 0)
        simpa [morseSign] using ht
      · simp [h1, hr0.le]
      · simp [h2, hr0.le]
    have hst : χ.symm y ∈ stableIn h F.field (F.low i) := by
      rw [mem_stableIn_iff F.contMDiff_field hφ]
      refine ⟨fun t ht => ?_,
        (hc.tendsto_atTop_iff hφ F.contMDiff_field hr0 hr).2 ⟨0, ?_⟩⟩
      · rw [hc.flow_symm hφ F.contMDiff_field hr hy (hmem t ht)]
        exact (hrU (hmem t ht)).2.1
      · rw [hφ.map_zero, χ.right_inv (hr hy)]
        refine ⟨χ.map_target (hr hy), hy, fun l hl => ?_⟩
        fin_cases l
        · norm_num [morseSign] at hl
        · exact h1
        · exact h2
    have hne : χ.symm y ≠ F.low i := fun e => by
      have := congrArg χ e
      rw [χ.right_inv (hr hy), hc.map_center] at this
      simp [this, hr0.ne] at h0
    obtain ⟨t, ht, hneg⟩ := F.exists_neg_backward hh hs hφ (hrU hy).2.1 (fun k hk => by
        rcases eq_or_ne (χ.symm y) (F.low k) with e | e
        · refine hne (tendsto_nhds_unique tendsto_const_nhds
            (((mem_stableIn_iff F.contMDiff_field hφ).1 hst).2.congr fun u => ?_))
          rw [e, F.flow_low hφ k u]
        · exact F.notMem_stableIn_low hφ hk e i hst)
      (fun j hj => by
        linarith [height_ge_of_mem_unstableIn F hs hφ hj, (F.high_zero j).2.2,
          F.height_le_of_mem_stableIn hφ hst])
    exact ⟨t, ht.le, hneg⟩
  obtain ⟨ρ, hρ, hρr, hout⟩ := (F.isEdgeFlow hh hs hφ).exists_box_leaves hc hr0 hr hleave
  refine ⟨χ, ρ, hc, hρ, (coordBox_mono hρr).trans hr, fun y hy => ?_⟩
  have hyr := coordBox_mono hρr hy
  refine ⟨(hrU hyr).2.1, fun hy0 => ?_, fun hy0 q hq => ?_⟩
  · rw [mem_unstableIn_iff F.contMDiff_field hφ]
    refine ⟨fun t ht => ?_, (hc.tendsto_atBot_iff hφ F.contMDiff_field hr0 hr).2 ⟨0, ?_⟩⟩
    · have := linFlow_mem_coordBox_backwards hyr hy0 ht
      rw [hc.flow_symm hφ F.contMDiff_field hr hyr this]
      exact (hrU this).2.1
    · rw [hφ.map_zero, χ.right_inv (hr hyr)]
      refine ⟨χ.map_target (hr hyr), hyr, fun l hl => ?_⟩
      fin_cases l
      · exact hy0
      all_goals norm_num [morseSign] at hl
  · obtain ⟨u, hu, hneg⟩ := hout y hy hy0
    exact hneg.not_gt (((mem_unstableIn_iff F.contMDiff_field hφ).1 hq).1 u hu)

variable {χ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} {r : ℝ} {i : Fin F.size}
  (hχ : IsLinearChart F.field (F.low i) 1 χ) (hr : 0 < r) (hrt : coordBox r ⊆ χ.target)
  (hbox : ∀ y ∈ coordBox r, 0 < h (χ.symm y) ∧
    (y 0 = 0 → χ.symm y ∈ unstableIn h F.field (F.low i)) ∧
    (y 0 ≠ 0 → ∀ q, χ.symm y ∉ unstableIn h F.field q))

include hr hbox in
omit [CompactSpace N] [T2Space N] in
/-- The circle lies on the disc. -/
theorem discPoint_mem_unstableIn (u : ℝ) :
    χ.symm (discPoint r u) ∈ unstableIn h F.field (F.low i) :=
  (hbox _ (discPoint_mem_coordBox hr.le u)).2.1 (by simp)

include hχ hr hrt in
omit [T2Space N] [CompactSpace N] in
/-- The circle misses the zero. -/
theorem discPoint_ne_low (u : ℝ) : χ.symm (discPoint r u) ≠ F.low i := fun e => by
  have h1 := congrArg χ e
  rw [χ.right_inv (hrt (discPoint_mem_coordBox hr.le u)), hχ.map_center] at h1
  have h2 : r * cos u = 0 := by simpa using congrArg (fun z => z.ofLp 1) h1
  have h3 : r * sin u = 0 := by simpa using congrArg (fun z => z.ofLp 2) h1
  have := cos_sq_add_sin_sq u
  rw [(mul_eq_zero.1 h2).resolve_left hr.ne', (mul_eq_zero.1 h3).resolve_left hr.ne'] at this
  norm_num at this

include hφ hχ hr hrt in
omit [CompactSpace N] in
/-- **An orbit meets the circle once.** -/
theorem eq_of_flow_discPoint {t u v : ℝ} (htu : φ t (χ.symm (discPoint r u)) =
    χ.symm (discPoint r v)) : t = 0 ∧ ((v : Angle) = u) := by
  have key : ∀ {t u v : ℝ}, t ≤ 0 → φ t (χ.symm (discPoint r u)) = χ.symm (discPoint r v) →
      t = 0 ∧ ((v : Angle) = u) := by
    intro t u v ht he
    have hb := discPoint_mem_coordBox hr.le u
    have hb' := linFlow_mem_coordBox_backwards hb (by simp) ht
    rw [hχ.flow_symm hφ F.contMDiff_field hrt hb hb'] at he
    have h1 := χ.symm.injOn (hrt hb') (hrt (discPoint_mem_coordBox hr.le v)) he
    have hc : exp t * (r * cos u) = r * cos v := by
      simpa [morseSign] using congrArg (fun z => z.ofLp 1) h1
    have hs : exp t * (r * sin u) = r * sin v := by
      simpa [morseSign] using congrArg (fun z => z.ofLp 2) h1
    have hc' : exp t * cos u = cos v := mul_left_cancel₀ hr.ne' (by linarith)
    have hs' : exp t * sin u = sin v := mul_left_cancel₀ hr.ne' (by linarith)
    have he1 : exp t ^ 2 = 1 := by
      linear_combination congrArg (· ^ 2) hc' + congrArg (· ^ 2) hs' -
        (exp t) ^ 2 * cos_sq_add_sin_sq u + cos_sq_add_sin_sq v
    have he2 : exp t = 1 := (pow_eq_one_iff_of_nonneg (exp_pos t).le two_ne_zero).1 he1
    refine ⟨exp_eq_one_iff t |>.1 he2, Angle.cos_sin_inj ?_ ?_⟩
    · rw [he2, one_mul] at hc'; exact hc'.symm
    · rw [he2, one_mul] at hs'; exact hs'.symm
  rcases le_total t 0 with ht | ht
  · exact key ht htu
  · have := key (t := -t) (by linarith) (show φ (-t) (χ.symm (discPoint r v)) =
      χ.symm (discPoint r u) by rw [← htu, ← hφ.map_add, neg_add_cancel, hφ.map_zero])
    exact ⟨by linarith [this.1], this.2.symm⟩

include hφ hχ hr hrt hbox in
omit [CompactSpace N] in
/-- **Every orbit out of the zero meets the circle.** -/
theorem exists_flow_eq_discPoint {x : N} (hx : x ∈ unstableIn h F.field (F.low i))
    (hne : x ≠ F.low i) :
    ∃ t u, φ t x = χ.symm (discPoint r u) ∧ ∀ v ∈ uIcc 0 t, 0 < h (φ v x) := by
  obtain ⟨hpos, hlim⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hx
  have hnear : χ.source ∩ χ ⁻¹' Metric.ball 0 r ∈ 𝓝 (F.low i) :=
    (χ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hχ.mem_source, by simp [hχ.map_center, hr]⟩
  obtain ⟨T, hT, hTs, hTb⟩ := ((eventually_le_atBot (0 : ℝ)).and (hlim.eventually hnear)).exists
  set z := χ (φ T x) with hz
  have hzn : ‖z‖ < r := mem_ball_zero_iff.1 hTb
  have hzb : z ∈ coordBox r := fun l => ((Real.norm_eq_abs _).ge.trans
    (PiLp.norm_apply_le z l)).trans hzn.le
  have hTU : φ T x ∈ unstableIn h F.field (F.low i) :=
    (flow_mem_unstableIn_iff F.contMDiff_field hφ fun v hv => hpos v (by
      rw [uIcc_of_ge hT] at hv; exact hv.2)).2 hx
  have hz0 : z 0 = 0 := by
    by_contra h0
    exact (hbox z hzb).2.2 h0 (F.low i) (by rwa [hz, χ.left_inv hTs])
  set w : ℂ := ⟨z 1, z 2⟩ with hw
  have hwz : ‖w‖ = ‖z‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [hz0, w]
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 fun e => hne <| by
    have e1 : φ T x = F.low i := by
      rw [← χ.left_inv hTs, ← hz, e, ← hχ.map_center, χ.left_inv hχ.mem_source]
    rw [← hφ.map_zero x, show (0 : ℝ) = -T + T by ring, hφ.map_add, e1, F.flow_low hφ]
  set τ := Real.log (r / ‖z‖)
  have hexp : exp τ = r / ‖z‖ := exp_log (div_pos hr hzp)
  have hτ : 0 ≤ τ := log_nonneg (by rw [le_div_iff₀ hzp, one_mul]; exact hzn.le)
  have hlin : linFlow 1 τ z = discPoint r w.arg := by
    have hwne : w ≠ 0 := norm_pos_iff.1 (hwz ▸ hzp)
    ext l
    fin_cases l
    · simp [hz0]
    · simp [morseSign, hexp, Complex.cos_arg hwne, hwz]
      simp [w]
      ring
    · simp [morseSign, hexp, Complex.sin_arg, hwz]
      simp [w]
      ring
  have hzlin : linFlow 1 τ z ∈ coordBox r := hlin ▸ discPoint_mem_coordBox hr.le _
  refine ⟨τ + T, w.arg, ?_, fun v hv => ?_⟩
  · rw [hφ.map_add, hχ.flow_eq hφ F.contMDiff_field hrt hTs hzb hzlin, hlin]
  · by_cases hv0 : v ≤ 0
    · exact hpos v hv0
    have hvI : v - T ∈ uIcc 0 τ := by
      rw [uIcc_of_le hτ]
      rcases mem_uIcc.1 hv with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hb := linFlow_mem_coordBox hzb hzlin hvI
    rw [show v = (v - T) + T by ring, hφ.map_add,
      hχ.flow_eq hφ F.contMDiff_field hrt hTs hzb hb]
    exact (hbox _ hb).1

include hφ in
omit [CompactSpace N] in
/-- The orbit of a point of a connection stays in the connection. -/
theorem range_flow_subset_connection {j : Fin F.size} {x : N} (hx : x ∈ F.connection i j) :
    range (fun t => φ t x) ⊆ F.connection i j := by
  rintro _ ⟨t, rfl⟩
  have hpos : ∀ v : ℝ, 0 < h (φ v x) := fun v => (le_total v 0).elim
    (((mem_unstableIn_iff F.contMDiff_field hφ).1 hx.1).1 v)
    (((mem_stableIn_iff F.contMDiff_field hφ).1 hx.2).1 v)
  exact ⟨(flow_mem_unstableIn_iff F.contMDiff_field hφ fun v _ => hpos v).2 hx.1,
    (flow_mem_stableIn_iff F.contMDiff_field hφ fun v _ => hpos v).2 hx.2⟩

include hφ in
omit [CompactSpace N] [T2Space N] in
/-- Near a point of a connection the connection is its orbit. -/
theorem eventually_mem_range_flow {j : Fin F.size} {p : N} (hp : p ∈ F.connection i j) :
    ∀ᶠ y in 𝓝 p, y ∈ F.connection i j → y ∈ range fun t => φ t p := by
  obtain ⟨e, he, hpe, he0, -, hv, hpl⟩ := F.transverse i j p hp
  obtain ⟨η, hη, hev⟩ := eventually_chart_flow hφ he hpe fun x hx => (hv x hx).2
  have h2 : ∀ᶠ y in 𝓝 p, |e y 2| < η :=
    ((continuous_abs.comp (PiLp.continuous_apply 2 _ (2 : Fin 3))).continuousAt.comp
      (e.continuousAt hpe)).eventually (eventually_lt_nhds (by simp [he0, hη]))
  filter_upwards [e.open_source.mem_nhds hpe, h2] with y hy hy2 hyc
  obtain ⟨hin, heq⟩ := hev.self_of_nhds.2 (e y 2) (abs_lt.1 hy2)
  refine ⟨e y 2, (e.injOn hin hy ?_)⟩
  rw [heq, he0, zero_add]
  ext l
  fin_cases l
  · simpa using ((hpl y hy).2.1.1 hyc.2).symm
  · simpa using ((hpl y hy).1.1 hyc.1).symm
  · simp

include hφ in
omit [CompactSpace N] in
/-- A component of a connection is one orbit. -/
theorem connectedComponentIn_connection {j : Fin F.size} {p : N} (hp : p ∈ F.connection i j) :
    connectedComponentIn (F.connection i j) p = range fun t => φ t p := by
  have hsub := range_flow_subset_connection F hφ hp
  refine Subset.antisymm (fun q hq => ?_)
    ((isPreconnected_range (hφ.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).subset_connectedComponentIn
        ⟨0, hφ.map_zero p⟩ hsub)
  set C := connectedComponentIn (F.connection i j) p
  classical
  let f : N → Bool := fun y => decide (y ∈ range fun t => φ t p)
  have hf : f q = f p := by
    refine isPreconnected_connectedComponentIn.constant (f := f) (fun y hy => ?_) hq
      (mem_connectedComponentIn hp)
    have hyc := connectedComponentIn_subset _ _ hy
    refine (continuousWithinAt_const (b := f y)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [(eventually_mem_range_flow F hφ hyc).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hzC
    obtain ⟨t, rfl⟩ := hz (connectedComponentIn_subset _ _ hzC)
    refine decide_eq_decide.2 ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      exact ⟨-t + u, by
        show φ (-t + u) p = y
        rw [hφ.map_add, show φ u p = φ t y from hu, ← hφ.map_add, neg_add_cancel, hφ.map_zero]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨t + u, (hφ.map_add t u p)⟩
  have hpp : f p = true := decide_eq_true ⟨0, hφ.map_zero p⟩
  exact of_decide_eq_true (hf.trans hpp)

include hh hs hφ hχ hr hrt hbox in
/-- Near an angle no other angle of the circle is on a disc into a zero. -/
theorem eventually_discPoint_crossing (u : ℝ) :
    ∀ᶠ v in 𝓝 u, ∀ j, χ.symm (discPoint r v) ∈ stableIn h F.field (F.high j) → v = u := by
  set c : ℝ → N := fun v => χ.symm (discPoint r v)
  have hcont : Continuous c := χ.continuousOn_symm.comp_continuous (continuous_discPoint r)
    fun v => hrt (discPoint_mem_coordBox hr.le v)
  have hU : ∀ v, c v ∈ unstableIn h F.field (F.low i) := discPoint_mem_unstableIn F hr hbox
  have hne : ∀ v, c v ≠ F.low i := fun v => discPoint_ne_low F hχ hr hrt v
  by_cases hno : ∀ j, c u ∉ stableIn h F.field (F.high j)
  · filter_upwards [hcont.continuousAt.eventually
      ((F.eventually_notMem_stableIn_low hh hs hφ (hU u) (hne u)).2 hno)] with v hv j hj
    exact absurd hj (hv _)
  push Not at hno
  obtain ⟨j, hj⟩ := hno
  obtain ⟨e, -, hpe, -, -, -, hpl⟩ := F.transverse i j (c u) ⟨hU u, hj⟩
  filter_upwards [hcont.continuousAt.eventually (e.open_source.mem_nhds hpe),
    hcont.continuousAt.eventually (eventually_mem_range_flow F hφ ⟨hU u, hj⟩),
    Metric.ball_mem_nhds u pi_pos] with v hv hvo hvu k hk
  obtain rfl : k = j := by_contra fun e => (hpl _ hv).2.2.2 k e hk
  obtain ⟨t, ht⟩ := hvo ⟨hU v, hk⟩
  obtain ⟨-, hang⟩ := eq_of_flow_discPoint F hφ hχ hr hrt ht
  obtain ⟨m, hm⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  rw [Metric.mem_ball, Real.dist_eq, hm, abs_mul, abs_of_pos (two_pi_pos)] at hvu
  have hm0 : |(m : ℝ)| < 1 := by nlinarith [pi_pos, abs_nonneg (m : ℝ)]
  have : m = 0 := by
    rw [← Int.abs_lt_one_iff]
    exact_mod_cast hm0
  rw [this, Int.cast_zero, mul_zero, sub_eq_zero] at hm
  exact hm

include hh hs hφ hχ hr hrt hbox in
/-- The circle crosses the discs into zeros at finitely many angles of a turn. -/
theorem finite_crossings :
    {v ∈ Icc (0 : ℝ) (2 * π) | ∃ j, χ.symm (discPoint r v) ∈
      stableIn h F.field (F.high j)}.Finite := by
  obtain ⟨t, -, ht⟩ := isCompact_Icc.elim_nhds_subcover _
    fun u (_ : u ∈ Icc (0 : ℝ) (2 * π)) =>
      eventually_discPoint_crossing F hh hs hφ hχ hr hrt hbox u
  refine t.finite_toSet.subset fun v ⟨hv, j, hj⟩ => ?_
  obtain ⟨u, hu, hvu⟩ := mem_iUnion₂.1 (ht hv)
  exact (hvu j hj).symm ▸ hu

include hφ hχ hr hrt hbox in
omit [CompactSpace N] in
/-- **Components of a connection are crossings.** The components of a connection correspond to
the angles in a turn at which the circle meets it. -/
theorem bijOn_connectionOrbits (j : Fin F.size) (a : ℝ) :
    BijOn (fun v => connectedComponentIn (F.connection i j) (χ.symm (discPoint r v)))
      {v ∈ Ico a (a + 2 * π) | χ.symm (discPoint r v) ∈ stableIn h F.field (F.high j)}
      (connectionOrbits F i j) := by
  have hU := discPoint_mem_unstableIn F hr hbox
  refine ⟨fun v hv => mem_image_of_mem _ ⟨hU v, hv.2⟩, fun v hv w hw hvw => ?_, ?_⟩
  · simp only [connectedComponentIn_connection F hφ (show χ.symm (discPoint r v) ∈
      F.connection i j from ⟨hU v, hv.2⟩), connectedComponentIn_connection F hφ
      (show χ.symm (discPoint r w) ∈ F.connection i j from ⟨hU w, hw.2⟩)] at hvw
    have hmem : χ.symm (discPoint r w) ∈ range fun t => φ t (χ.symm (discPoint r v)) :=
      hvw ▸ ⟨0, hφ.map_zero _⟩
    obtain ⟨t, ht⟩ := hmem
    obtain ⟨-, hang⟩ := eq_of_flow_discPoint F hφ hχ hr hrt ht
    obtain ⟨m, hm⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    have h1 : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hv.1.1, hv.1.2, hw.1.1, hw.1.2, two_pi_pos]
    have : m = 0 := by
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast h1
    rw [this, Int.cast_zero, mul_zero, sub_eq_zero] at hm
    exact hm.symm
  · rintro _ ⟨p, hp, rfl⟩
    have hne : p ≠ F.low i := fun e => by
      have h1 := (mem_stableIn_iff F.contMDiff_field hφ).1 hp.2
      simp only [e, F.flow_low hφ i] at h1
      simpa using F.injective (a₁ := .inl i) (a₂ := .inr j)
        (tendsto_nhds_unique tendsto_const_nhds h1.2)
    obtain ⟨t, u, htu, -⟩ := exists_flow_eq_discPoint F hφ hχ hr hrt hbox hp.1 hne
    set v := toIcoMod two_pi_pos a u with hv
    have hdv : χ.symm (discPoint r v) = φ t p := by
      rw [htu]
      congr 1
      ext l
      obtain ⟨k, hk⟩ : ∃ k : ℤ, v = u - k * (2 * π) :=
        ⟨toIcoDiv two_pi_pos a u, by rw [← zsmul_eq_mul, self_sub_toIcoDiv_zsmul]⟩
      rw [hk]
      fin_cases l <;> simp [cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
    have hmem := range_flow_subset_connection F hφ hp (mem_range_self t)
    refine ⟨v, ⟨toIcoMod_mem_Ico two_pi_pos a u, hdv ▸ hmem.2⟩, ?_⟩
    show connectedComponentIn _ (χ.symm (discPoint r v)) = _
    rw [hdv]
    exact (connectedComponentIn_eq (show φ t p ∈ connectedComponentIn (F.connection i j) p by
      rw [connectedComponentIn_connection F hφ hp]; exact mem_range_self t)).symm

include hh hs hφ in
/-- **Every connection has finitely many components.** -/
theorem finite_connectionOrbits (k j : Fin F.size) : (connectionOrbits F k j).Finite := by
  obtain ⟨e, ρ, he, hρ, het, heb⟩ := exists_linearBox F hh hs hφ k
  refine (bijOn_connectionOrbits F hφ he hρ het heb j 0).image_eq ▸ Finite.image _ ?_
  refine (finite_crossings F hh hs hφ he hρ het heb).subset fun v hv => ?_
  exact ⟨⟨hv.1.1, by linarith [hv.1.2]⟩, j, hv.2⟩

include hφ hχ hr hrt hbox in
omit [CompactSpace N] in
/-- **Crossing of the circle.** At an angle on the disc into a zero of index two the circle passes
to the other side of it: in every chart with vertical field in which that disc is the plane of the
first coordinate and the disc of the circle that of the second, the first coordinate changes
sign. -/
theorem exists_crossing_sign {j : Fin F.size} {u : ℝ}
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) (hu : χ.symm (discPoint r u) ∈ e.source)
    (hv : ∀ x ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e x (F.field x) = EuclideanSpace.single 2 (1 : ℝ))
    (hpl : ∀ x ∈ e.source, (x ∈ unstableIn h F.field (F.low i) ↔ e x 1 = 0) ∧
      (x ∈ stableIn h F.field (F.high j) ↔ e x 0 = 0))
    (huj : χ.symm (discPoint r u) ∈ stableIn h F.field (F.high j)) :
    ∃ ε > 0, (∀ v ∈ Ioo (u - ε) (u + ε), χ.symm (discPoint r v) ∈ e.source) ∧
      ∀ v ∈ Ioo (u - ε) u, ∀ w ∈ Ioo u (u + ε),
        e (χ.symm (discPoint r v)) 0 * e (χ.symm (discPoint r w)) 0 < 0 := by
  set c : ℝ → N := fun v => χ.symm (discPoint r v)
  have hcont : Continuous c := χ.continuousOn_symm.comp_continuous (continuous_discPoint r)
    fun v => hrt (discPoint_mem_coordBox hr.le v)
  obtain ⟨η, hη, hev⟩ := eventually_chart_flow hφ he hu hv
  have hg2 : ContinuousAt (fun v => e (c v) 2) u :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp
      (ContinuousAt.comp (g := e) (e.continuousAt hu) hcont.continuousAt)
  have hnear : ∀ᶠ v in 𝓝 u, (c v ∈ e.source ∧ ∀ t ∈ Ioo (-η) η,
      φ t (c v) ∈ e.source ∧ e (φ t (c v)) = e (c v) + t • EuclideanSpace.single 2 (1 : ℝ)) ∧
      |e (c v) 2 - e (c u) 2| < η / 2 :=
    (hcont.continuousAt.eventually hev).and
      ((hg2.sub continuousAt_const).abs.eventually
        (eventually_lt_nhds (by simpa using half_pos hη)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set δ := min ε π
  have hδ : 0 < δ := lt_min hε pi_pos
  have hB : ∀ v ∈ Ioo (u - δ) (u + δ), (c v ∈ e.source ∧ ∀ t ∈ Ioo (-η) η,
      φ t (c v) ∈ e.source ∧ e (φ t (c v)) = e (c v) + t • EuclideanSpace.single 2 (1 : ℝ)) ∧
      |e (c v) 2 - e (c u) 2| < η / 2 := fun v hv => hball (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1, hv.2, min_le_left ε π])
  set g : ℝ → ℝ := fun v => e (c v) 0 with hg
  have hgc : ContinuousOn g (Ioo (u - δ) (u + δ)) := fun v hv =>
    ((PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.comp
      (ContinuousAt.comp (g := e) (e.continuousAt (hB v hv).1.1)
        hcont.continuousAt)).continuousWithinAt
  have hinj : InjOn g (Ioo (u - δ) (u + δ)) := by
    intro v hv' w hw hvw
    obtain ⟨⟨hvs, hvf⟩, hv2⟩ := hB v hv'
    obtain ⟨⟨hws, -⟩, hw2⟩ := hB w hw
    have hu1 : ∀ {x : ℝ}, c x ∈ e.source → e (c x) 1 = 0 := fun hx =>
      (hpl _ hx).1.1 (discPoint_mem_unstableIn F hr hbox _)
    set τ := e (c w) 2 - e (c v) 2 with hτ
    obtain ⟨h3, h4⟩ := hvf τ ⟨by linarith [(abs_lt.1 hv2).2, (abs_lt.1 hw2).1],
      by linarith [(abs_lt.1 hv2).1, (abs_lt.1 hw2).2]⟩
    have hfl : φ τ (c v) = c w := e.injOn h3 hws (by
      rw [h4]
      ext l
      fin_cases l
      · simpa [g] using hvw
      · simp [hu1 hvs, hu1 hws]
      · simp [τ])
    obtain ⟨-, hang⟩ := eq_of_flow_discPoint F hφ hχ hr hrt hfl
    obtain ⟨m, hm⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    have h1 : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hv'.1, hv'.2, hw.1, hw.2, min_le_right ε π, two_pi_pos]
    have : m = 0 := by
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast h1
    rw [this, Int.cast_zero, mul_zero, sub_eq_zero] at hm
    exact hm.symm
  have hgu : g u = 0 := (hpl _ hu).2.1 huj
  refine ⟨δ, hδ, fun v hv => (hB v hv).1.1, fun v hv w hw => ?_⟩
  have hvI : v ∈ Ioo (u - δ) (u + δ) := ⟨hv.1, by linarith [hv.2]⟩
  have hwI : w ∈ Ioo (u - δ) (u + δ) := ⟨by linarith [hw.1], hw.2⟩
  have huI : u ∈ Ioo (u - δ) (u + δ) := ⟨by linarith, by linarith⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith) hgc hinj with hm | hm
  · nlinarith [hm hvI huI hv.2, hm huI hwI hw.1]
  · nlinarith [hm hvI huI hv.2, hm huI hwI hw.1]

end FarFloer.FibredDetection
