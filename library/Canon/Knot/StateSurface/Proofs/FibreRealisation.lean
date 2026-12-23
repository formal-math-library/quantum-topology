/-
The regions beside the arcs of a code drawn in the plane.
-/
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.PlaneRealisation

/-!
# The regions beside the arcs of a plane realisation

On the left of each arc of a code drawn in the plane there is one component of the complement of
the arcs.  Each corner at a crossing lies in the region left of its first arc, which is also the
one left of the edge back along its second arc, and every point off the arcs is in one of these
regions: its nearest point on the arcs is no crossing.  No Jordan curve theorem is used.

## Main results

* `SkeinStructure.StateSurface.exists_corner_leftRegion`: the corners.
* `SkeinStructure.StateSurface.exists_mem_leftRegion`: there are no other regions.
-/

noncomputable section

open Set Filter Topology Complex
open Canon (complexDet)

namespace SkeinStructure.StateSurface

variable {D : Canon.UnorientedDiagram} (R : D.PlaneRealisation)

/-- Near an interior point of an arc the points just to its left lie in one component of the
complement of the arcs, the same all along the arc. The proof is that of
`Canon.UnorientedDiagram.PlaneRealisation.exists_leftValue`, with components for values. -/
theorem exists_leftRegion (x : Fin D.numCrossings × Fin 4) :
    ∃ p ∈ R.supportᶜ, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ m, 0 < complexDet (deriv (R.arc x) t) m →
      ∀ᶠ w in 𝓝 (t, m) ×ˢ 𝓝[>] (0 : ℝ),
        R.arc x w.1.1 + w.2 • w.1.2 ∈ connectedComponentIn R.supportᶜ p := by
  classical
  set S : Set (ℝ × ℂ) := Ioo 0 1 ×ˢ {ζ : ℂ | 0 < ζ.im}
  have hS : IsPreconnected S :=
    ((convex_Ioo 0 1).prod (convex_halfSpace_im_gt 0)).isPreconnected
  let dir : ℝ × ℂ → ℝ × ℂ := fun w => (w.1, deriv (R.arc x) w.1 * w.2)
  have hdir : Continuous dir :=
    continuous_fst.prodMk (((R.continuous_deriv_arc x).comp continuous_fst).mul continuous_snd)
  have hdet : ∀ w ∈ S, 0 < complexDet (deriv (R.arc x) w.1) (dir w).2 := by
    rintro ⟨t, ζ⟩ ⟨-, hζ⟩
    have hn : 0 < Complex.normSq (deriv (R.arc x) t) := Complex.normSq_pos.2 (R.deriv_ne_zero x t)
    have he : complexDet (deriv (R.arc x) t) (deriv (R.arc x) t * ζ) =
        Complex.normSq (deriv (R.arc x) t) * ζ.im := by
      simp [complexDet, Complex.normSq_apply]; ring
    exact he ▸ mul_pos hn hζ
  have hval : ∀ w ∈ S, ∃ p ∈ R.supportᶜ, ∀ᶠ w' in 𝓝 (dir w) ×ˢ 𝓝[>] (0 : ℝ),
      R.arc x w'.1.1 + w'.2 • w'.1.2 ∈ connectedComponentIn R.supportᶜ p := by
    intro w hw
    obtain ⟨η, hη, hoff⟩ := R.exists_off_arc hw.1 (hdet w hw).ne'
    set T : Set ((ℝ × ℂ) × ℝ) := Metric.ball (dir w) η ×ˢ Ioo 0 η
    have hT : IsPreconnected T := ((convex_ball (dir w) η).prod (convex_Ioo 0 η)).isPreconnected
    have hsub : (fun v : (ℝ × ℂ) × ℝ => R.arc x v.1.1 + v.2 • v.1.2) '' T ⊆ R.supportᶜ := by
      rintro _ ⟨⟨⟨t, m⟩, s⟩, ⟨htm, hs⟩, rfl⟩
      rw [← ball_prod_same] at htm
      exact hoff t htm.1 m htm.2 s hs.1.ne' (by rw [abs_of_pos hs.1]; exact hs.2)
    have hmid : (dir w, η / 2) ∈ T :=
      ⟨Metric.mem_ball_self hη, half_pos hη, half_lt_self hη⟩
    refine ⟨_, hsub (mem_image_of_mem _ hmid),
      mem_of_superset (prod_mem_prod (Metric.ball_mem_nhds _ hη) (Ioo_mem_nhdsGT hη))
        fun v hv => ?_⟩
    exact (hT.image _ (((R.contDiff x).continuous.comp (continuous_fst.comp continuous_fst)).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))).continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem _ hmid) hsub (mem_image_of_mem _ hv)
  choose! val hvalmem hval' using hval
  have hloc : IsLocallyConstant fun w : S => connectedComponentIn R.supportᶜ (val w) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hval' w w.2)
    filter_upwards [(hdir.comp continuous_subtype_val).continuousAt.eventually
      (eventually_eventually_nhds.2 hP)] with w' hw'
    obtain ⟨P', hP', Q', hQ', hPQ'⟩ := eventually_prod_iff.1 (hval' w' w'.2)
    obtain ⟨s, hs, hs'⟩ := (hQ.and hQ').exists
    rw [connectedComponentIn_eq (hPQ' (hP'.self_of_nhds) hs'),
      connectedComponentIn_eq (hPQ hw'.self_of_nhds hs)]
    rfl
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hhalf : ((1 / 2 : ℝ), I) ∈ S := ⟨⟨by norm_num, by norm_num⟩, by simp⟩
  refine ⟨val ((1 / 2 : ℝ), I), hvalmem _ hhalf, fun t ht m hm => ?_⟩
  have hd := R.deriv_ne_zero x t
  have hw : (t, m / deriv (R.arc x) t) ∈ S := by
    refine ⟨ht, ?_⟩
    show 0 < (m / deriv (R.arc x) t).im
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ (Complex.normSq_pos.2 hd)
    simp only [complexDet] at hm
    linarith
  have := hval' _ hw
  rw [hloc.apply_eq_of_preconnectedSpace ⟨_, hw⟩ ⟨_, hhalf⟩,
    show dir (t, m / deriv (R.arc x) t) = (t, m) by
      simp only [dir]; rw [mul_div_cancel₀ _ hd]] at this
  exact this

/-- The region on the left of an arc. -/
def leftRegion (x : Fin D.numCrossings × Fin 4) : Set ℂ :=
  connectedComponentIn R.supportᶜ (exists_leftRegion R x).choose

/-- The region on the left of an arc is preconnected. -/
theorem isPreconnected_leftRegion (x : Fin D.numCrossings × Fin 4) :
    IsPreconnected (leftRegion R x) :=
  isPreconnected_connectedComponentIn

/-- The region on the left of an arc is off the diagram. -/
theorem leftRegion_subset (x : Fin D.numCrossings × Fin 4) : leftRegion R x ⊆ R.supportᶜ :=
  connectedComponentIn_subset _ _

/-- The region is the component of each of its points. -/
theorem connectedComponentIn_eq_leftRegion {x : Fin D.numCrossings × Fin 4} {p : ℂ}
    (hp : p ∈ leftRegion R x) : connectedComponentIn R.supportᶜ p = leftRegion R x :=
  (connectedComponentIn_eq hp).symm

/-- A preconnected set off the arcs that meets a region lies in it. -/
theorem subset_leftRegion {x : Fin D.numCrossings × Fin 4} {S : Set ℂ} (hS : IsPreconnected S)
    (hsub : S ⊆ R.supportᶜ) {p : ℂ} (hp : p ∈ S) (hpx : p ∈ leftRegion R x) :
    S ⊆ leftRegion R x :=
  connectedComponentIn_eq_leftRegion R hpx ▸ hS.subset_connectedComponentIn hp hsub

/-- The points just left of an interior point of an arc are in its region. -/
theorem eventually_mem_leftRegion {x : Fin D.numCrossings × Fin 4} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {m : ℂ} (hm : 0 < complexDet (deriv (R.arc x) t) m) :
    ∀ᶠ w in 𝓝 (t, m) ×ˢ 𝓝[>] (0 : ℝ), R.arc x w.1.1 + w.2 • w.1.2 ∈ leftRegion R x :=
  (exists_leftRegion R x).choose_spec.2 t ht m hm

/-- A small step along an arc, divided by the step, tends to the velocity. -/
theorem tendsto_smul_arc_sub (x : Fin D.numCrossings × Fin 4) :
    Tendsto (fun k : ℝ => k⁻¹ • (R.arc x k - R.point x.1)) (𝓝[>] 0) (𝓝 (deriv (R.arc x) 0)) := by
  refine (((R.hasDerivAt_arc x 0).tendsto_slope_zero_right).congr fun k => ?_)
  rw [zero_add, R.arc_zero]

/-- **The corners.**  The corner between an arc and the next one lies in the region on the left of
the first and in the region on the left of the edge back along the second. -/
theorem exists_corner_leftRegion (c : Fin D.numCrossings) (s : Fin 4) :
    ∃ η > 0, ∀ h ∈ Ioo 0 η, ∀ k ∈ Ioo 0 η,
      R.arc (c, s) h + R.arc (c, s + 1) k - R.point c ∈
        leftRegion R (c, s) ∩ leftRegion R (D.edge (c, s + 1)) := by
  set x : Fin D.numCrossings × Fin 4 := (c, s)
  set y : Fin D.numCrossings × Fin 4 := (c, s + 1)
  obtain ⟨η, hη, hη1, hcorner⟩ := R.exists_corner c s
  have hF : Continuous fun w : ℝ × ℂ => complexDet (deriv (R.arc x) w.1) w.2 := by
    have := R.continuous_deriv_arc x
    simp only [complexDet]
    fun_prop
  have hG : Continuous fun w : ℝ × ℂ => complexDet (-deriv (R.arc y) w.1) w.2 := by
    have := R.continuous_deriv_arc y
    simp only [complexDet]
    fun_prop
  have hpos : 0 < complexDet (deriv (R.arc x) 0) (deriv (R.arc y) 0) := R.det_pos c s
  have hpos' : 0 < complexDet (-deriv (R.arc y) 0) (deriv (R.arc x) 0) := by
    simp only [complexDet, Complex.neg_re, Complex.neg_im] at hpos ⊢
    linarith
  have hx0 : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 < complexDet (deriv (R.arc x) h) (deriv (R.arc y) 0) :=
    (((hF.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (eventually_gt_nhds hpos))).filter_mono nhdsWithin_le_nhds
  have hy0 : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      0 < complexDet (-deriv (R.arc y) k) (deriv (R.arc x) 0) :=
    (((hG.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (eventually_gt_nhds hpos'))).filter_mono nhdsWithin_le_nhds
  set Q : Set ℂ := (fun w : ℝ × ℝ => R.arc x w.1 + R.arc y w.2 - R.point c) ''
    (Ioo 0 η ×ˢ Ioo 0 η)
  have hQ : IsPreconnected Q :=
    ((convex_Ioo 0 η).prod (convex_Ioo 0 η)).isPreconnected.image _
      ((((R.contDiff x).continuous.comp continuous_fst).add
        ((R.contDiff y).continuous.comp continuous_snd)).sub continuous_const).continuousOn
  have hQsub : Q ⊆ R.supportᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hcorner w.1 hw.1 w.2 hw.2
  obtain ⟨h₀, hh₀, hh₀η⟩ := (hx0.and (Ioo_mem_nhdsGT hη)).exists
  obtain ⟨k₀, hk₀, hk₀η⟩ := (hy0.and (Ioo_mem_nhdsGT hη)).exists
  have hmeetx : ∃ p ∈ Q, p ∈ leftRegion R x := by
    have hev := eventually_mem_leftRegion R (x := x)
      ⟨hh₀η.1, hh₀η.2.trans_le hη1⟩ hh₀
    have ht : Tendsto (fun k : ℝ => ((h₀, k⁻¹ • (R.arc y k - R.point c)), k)) (𝓝[>] 0)
        (𝓝 (h₀, deriv (R.arc y) 0) ×ˢ 𝓝[>] (0 : ℝ)) :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_smul_arc_sub R y)).prodMk tendsto_id
    obtain ⟨k, hk, hkη⟩ := ((ht.eventually hev).and (Ioo_mem_nhdsGT hη)).exists
    refine ⟨_, ⟨(h₀, k), ⟨hh₀η, hkη⟩, rfl⟩, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hkη.1.ne', one_smul] at hk
    show R.arc x h₀ + R.arc y k - R.point c ∈ _
    rwa [add_sub_assoc]
  have hmeety : ∃ p ∈ Q, p ∈ leftRegion R (D.edge y) := by
    have hd : 0 < complexDet (deriv (R.arc (D.edge y)) (1 - k₀)) (deriv (R.arc x) 0) := by
      rw [R.deriv_arc_edge, sub_sub_cancel]
      exact hk₀
    have hev := eventually_mem_leftRegion R (x := D.edge y)
      ⟨by linarith [hk₀η.2, hη1], by linarith [hk₀η.1]⟩ hd
    have ht : Tendsto (fun h : ℝ => ((1 - k₀, h⁻¹ • (R.arc x h - R.point c)), h)) (𝓝[>] 0)
        (𝓝 (1 - k₀, deriv (R.arc x) 0) ×ˢ 𝓝[>] (0 : ℝ)) :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_smul_arc_sub R x)).prodMk tendsto_id
    obtain ⟨h, hh, hhη⟩ := ((ht.eventually hev).and (Ioo_mem_nhdsGT hη)).exists
    refine ⟨_, ⟨(h, k₀), ⟨hhη, hk₀η⟩, rfl⟩, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hhη.1.ne', one_smul, R.arc_edge, sub_sub_cancel] at hh
    show R.arc x h + R.arc y k₀ - R.point c ∈ _
    rwa [add_comm (R.arc x h), add_sub_assoc]
  obtain ⟨p, hp, hpx⟩ := hmeetx
  obtain ⟨q, hq, hqy⟩ := hmeety
  exact ⟨η, hη, fun h hh k hk => ⟨subset_leftRegion R hQ hQsub hp hpx ⟨(h, k), ⟨hh, hk⟩, rfl⟩,
    subset_leftRegion R hQ hQsub hq hqy ⟨(h, k), ⟨hh, hk⟩, rfl⟩⟩⟩

/-- The region left of an arc is the one left of the next arc along its face. -/
theorem leftRegion_edge_turn (c : Fin D.numCrossings) (s : Fin 4) :
    leftRegion R (D.edge (c, s + 1)) = leftRegion R (c, s) := by
  obtain ⟨η, hη, h⟩ := exists_corner_leftRegion R c s
  have hm := h (η / 2) ⟨half_pos hη, half_lt_self hη⟩ (η / 2) ⟨half_pos hη, half_lt_self hη⟩
  rw [← connectedComponentIn_eq_leftRegion R hm.2, connectedComponentIn_eq_leftRegion R hm.1]

/-- The arc of a nearest point leaves it at a right angle or more: it does not come closer. -/
theorem inner_deriv_nonpos {x : Fin D.numCrossings × Fin 4} {p : ℂ}
    (hmin : ∀ v ∈ R.support, dist (R.point x.1) p ≤ dist v p) :
    (p - R.point x.1).re * (deriv (R.arc x) 0).re +
      (p - R.point x.1).im * (deriv (R.arc x) 0).im ≤ 0 := by
  set q := R.point x.1
  set γ := R.arc x
  have hd : HasDerivAt γ (deriv γ 0) 0 := R.hasDerivAt_arc x 0
  have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).sub_const p.re
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd).sub_const p.im
  have hg := (hre.mul hre).add (him.mul him)
  by_contra! hlt
  have hneg : (Complex.reCLM (deriv γ 0) * (γ 0).re - Complex.reCLM (deriv γ 0) * p.re) +
      (Complex.imCLM (deriv γ 0) * (γ 0).im - Complex.imCLM (deriv γ 0) * p.im) < 0 := by
    simp only [γ, R.arc_zero, Complex.reCLM_apply, Complex.imCLM_apply]
    simp only [q, Complex.sub_re, Complex.sub_im] at hlt
    linarith
  have h2 := hg.tendsto_slope_zero_right
  simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply] at h2 hneg
  obtain ⟨t, ht, htp, ht1⟩ := ((h2.eventually (eventually_lt_nhds
    (show _ < (0 : ℝ) by linarith))).and (Ioo_mem_nhdsGT one_pos)).exists
  have hle := hmin (γ t) (R.mem_support ⟨htp.le, ht1.le⟩)
  rw [dist_eq_norm, dist_eq_norm, Complex.norm_def, Complex.norm_def,
    Real.sqrt_le_sqrt_iff (Complex.normSq_nonneg _), Complex.normSq_apply,
    Complex.normSq_apply] at hle
  simp only [γ, q, zero_add, R.arc_zero] at ht hle
  simp only [smul_eq_mul, Complex.sub_re, Complex.sub_im] at ht hle
  nlinarith [mul_neg_of_pos_of_neg htp ht, mul_inv_cancel₀ htp.ne']

/-- **There are no other regions**: a point off the arcs is left of one of them. -/
theorem exists_mem_leftRegion (hne : D.numCrossings ≠ 0) {p : ℂ} (hp : p ∉ R.support) :
    ∃ x, p ∈ leftRegion R x := by
  have : Nonempty (Fin D.numCrossings) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
  have hK : IsCompact R.support :=
    isCompact_iUnion fun x => isCompact_Icc.image (R.contDiff x).continuous
  obtain ⟨c₀⟩ := this
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn
    ⟨R.point c₀, R.arc_zero (c₀, 0) ▸ R.mem_support ⟨le_rfl, zero_le_one⟩⟩
    (f := fun v => dist v p) (continuous_id.dist continuous_const).continuousOn
  have hmin : ∀ v ∈ R.support, dist q p ≤ dist v p := fun v hv => hmin hv
  obtain ⟨x, u, hu, rfl⟩ := mem_iUnion.1 hq
  have hcross : ∀ c, R.arc x u ≠ R.point c := by
    intro c he
    rw [he] at hmin
    set m := p - R.point c
    have hle : ∀ s, m.re * (deriv (R.arc (c, s)) 0).re +
        m.im * (deriv (R.arc (c, s)) 0).im ≤ 0 := fun s => inner_deriv_nonpos R (x := (c, s)) hmin
    have heq : ∀ s, m.re * (deriv (R.arc (c, s)) 0).re +
        m.im * (deriv (R.arc (c, s)) 0).im = 0 := fun s => by
      obtain ⟨r, hr, ho⟩ := R.opposite c s
      have h := hle (s + 2)
      simp only [ho, Complex.neg_re, Complex.neg_im, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul] at h
      nlinarith [hle s]
    have hdet := R.det_pos c 0
    simp only [complexDet] at hdet
    have e0 := heq 0
    have e1 := heq (0 + 1)
    have hre : m.re = 0 := (mul_eq_zero.1 (show m.re * _ = 0 by
      linear_combination (deriv (R.arc (c, 0 + 1)) 0).im * e0 -
        (deriv (R.arc (c, 0)) 0).im * e1)).resolve_right hdet.ne'
    have him : m.im = 0 := (mul_eq_zero.1 (show m.im * _ = 0 by
      linear_combination (deriv (R.arc (c, 0)) 0).re * e1 -
        (deriv (R.arc (c, 0 + 1)) 0).re * e0)).resolve_right hdet.ne'
    have hpc : p = R.point c := sub_eq_zero.1 (Complex.ext hre him)
    exact hp (hpc ▸ R.arc_zero (c, 0) ▸ R.mem_support ⟨le_rfl, zero_le_one⟩)
  have hu' : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨hu.1.lt_of_ne fun e => hcross _ (by rw [← e, R.arc_zero]),
      hu.2.lt_of_ne fun e => hcross _ (by rw [e, R.arc_one])⟩
  set m := p - R.arc x u
  have hm : m ≠ 0 := sub_ne_zero.2 fun e => hp (e ▸ R.mem_support hu)
  -- the nearest point is at a right angle
  have horth : m.re * (deriv (R.arc x) u).re + m.im * (deriv (R.arc x) u).im = 0 := by
    have hd : HasDerivAt (R.arc x) (deriv (R.arc x) u) u := R.hasDerivAt_arc x u
    have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd).sub_const p.re
    have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd).sub_const p.im
    have hmin' : IsLocalMin (fun t => (Complex.reCLM (R.arc x t) - p.re) *
        (Complex.reCLM (R.arc x t) - p.re) + (Complex.imCLM (R.arc x t) - p.im) *
          (Complex.imCLM (R.arc x t) - p.im)) u := by
      filter_upwards [Ioo_mem_nhds hu'.1 hu'.2] with t ht
      have h := hmin _ (R.mem_support (x := x) (Ioo_subset_Icc_self ht))
      rw [dist_eq_norm, dist_eq_norm, Complex.norm_def, Complex.norm_def,
        Real.sqrt_le_sqrt_iff (Complex.normSq_nonneg _), Complex.normSq_apply,
        Complex.normSq_apply] at h
      simpa using h
    have h0 := hmin'.hasDerivAt_eq_zero ((hre.mul hre).add (him.mul him))
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at h0
    simp only [m, Complex.sub_re, Complex.sub_im]
    linarith
  have hseg : ∀ s ∈ Ioc (0 : ℝ) 1, R.arc x u + s • m ∉ R.support := fun s hs hmem => by
    have h := hmin _ hmem
    rw [dist_eq_norm, dist_eq_norm, show R.arc x u + s • m - p = (s - 1) • m by
      simp only [m, Complex.real_smul]; push_cast; ring, norm_smul, ← norm_neg (R.arc x u - p),
      neg_sub, Real.norm_eq_abs, abs_of_nonpos (by linarith [hs.2])] at h
    nlinarith [norm_pos_iff.2 hm, hs.1]
  have key : ∀ (y : Fin D.numCrossings × Fin 4) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      R.arc y t = R.arc x u → 0 < complexDet (deriv (R.arc y) t) m → p ∈ leftRegion R y := by
    intro y t ht he hdet
    have hev := eventually_mem_leftRegion R ht hdet
    have htend : Tendsto (fun s : ℝ => ((t, m), s)) (𝓝[>] 0)
        (𝓝 (t, m) ×ˢ 𝓝[>] (0 : ℝ)) := tendsto_const_nhds.prodMk tendsto_id
    obtain ⟨s, hs, hs1⟩ := ((htend.eventually hev).and (Ioc_mem_nhdsGT one_pos)).exists
    rw [he] at hs
    refine subset_leftRegion R (S := (fun s : ℝ => R.arc x u + s • m) '' Ioc 0 1)
      (isPreconnected_Ioc.image _ (by fun_prop)) ?_ (mem_image_of_mem _ hs1) hs
      ⟨1, ⟨one_pos, le_rfl⟩, by simp [m]⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hseg s hs
  rcases lt_trichotomy (complexDet (deriv (R.arc x) u) m) 0 with h | h | h
  · refine ⟨D.edge x, key _ (1 - u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
      (by rw [R.arc_edge, sub_sub_cancel]) ?_⟩
    rw [R.deriv_arc_edge, sub_sub_cancel]
    simp only [complexDet, Complex.neg_re, Complex.neg_im] at h ⊢
    linarith
  · simp only [complexDet] at h
    have hn := R.deriv_ne_zero x u
    set v := deriv (R.arc x) u
    have h1 : (m.re * m.re + m.im * m.im) * (v.re * v.re + v.im * v.im) = 0 := by
      linear_combination (m.re * v.re + m.im * v.im) * horth + (v.re * m.im - v.im * m.re) * h
    rw [← Complex.normSq_apply, ← Complex.normSq_apply, mul_eq_zero, Complex.normSq_eq_zero,
      Complex.normSq_eq_zero] at h1
    exact absurd h1 (not_or.2 ⟨hm, hn⟩)
  · exact ⟨x, key x u hu' rfl h⟩

end SkeinStructure.StateSurface
