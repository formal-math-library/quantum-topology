/-
A bordered diagram of genus one whose two circles cross twice.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.Manifold3.SphereCircleEquator

/-!
# The diagram of `S² × S¹` without a ball whose circles cross twice

On the torus of two angles the circle `α` is `v = 1` and the circle `β` is the graph of the sine, a
copy of `α` that crosses it twice.  The two bigons between them have the multiplicities `1` and `-1`
in every periodic domain up to a factor, so the diagram is provincially admissible though it has
periodic domains that vanish at the puncture.
-/

namespace BorderedFloer.AnalyticDiagramTest

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer
open Manifold3.SphereCircle (exp_ne_exp)

/-- The circle `u ↦ (u, exp (i Im u))`, a copy of the horizontal circle that crosses it twice. -/
noncomputable def wave (u : Circle) : AngleTorus := AngleTorus.mk u (Circle.exp (u : ℂ).im)

/-- The wave as a set. -/
theorem range_wave : range wave = {q : AngleTorus | q.2 = Circle.exp (q.1 : ℂ).im} :=
  Set.ext fun q => ⟨by rintro ⟨u, rfl⟩; rfl, fun h => ⟨q.1, Prod.ext rfl h.symm⟩⟩

/-- The wave in the plane of the two angles is the graph of the sine. -/
theorem wave_eq_proj (s : Circle) (θ : ℝ) :
    wave (s * Circle.exp θ) = proj ((((s : ℂ).arg + θ : ℝ) : ℂ) +
      (Real.sin ((s : ℂ).arg + θ) : ℂ) * Complex.I) := by
  have e : s * Circle.exp θ = Circle.exp ((s : ℂ).arg + θ) := by
    rw [Circle.exp_add, Circle.exp_arg]
  rw [proj_ofReal_add, e, wave, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The velocity of the wave. -/
theorem velocity_wave (s : Circle) : velocity wave s = 1 + (s : ℂ).re * Complex.I := by
  have hd : HasDerivAt (fun θ : ℝ => (((s : ℂ).arg + θ : ℝ) : ℂ) +
      (Real.sin ((s : ℂ).arg + θ) : ℂ) * Complex.I)
      (((1 : ℝ) : ℂ) + ((Real.cos ((s : ℂ).arg + 0) * 1 : ℝ) : ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => (s : ℂ).arg + θ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    exact h1.ofReal_comp.add (((Real.hasDerivAt_sin _).comp (0 : ℝ) h1).ofReal_comp.mul_const _)
  have h := deriv_chartAt_of_eq_proj (wave_eq_proj s) hd
  rw [add_zero, mul_one, Complex.cos_arg (Circle.coe_ne_zero s), Circle.norm_coe, div_one,
    Complex.ofReal_one] at h
  exact h

/-- The wave is smoothly embedded. -/
theorem isSmoothEmbedding_wave : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ wave := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (wave ∘ Circle.exp) :=
    contMDiff_of_eq_proj (c := wave)
      (φ := fun θ : ℝ => (θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)
      (fun θ => by rw [proj_ofReal_add, wave, Circle.coe_exp, Complex.exp_ofReal_mul_I_im])
      (Complex.ofRealCLM.contDiff.add
        ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const))
  rw [← Manifold.circleDescent_comp_exp wave]
  refine Manifold.isSmoothEmbedding_circleDescent (by simp) hsm
    (Circle.periodic_exp.comp wave) (fun t => mfderiv_ne_zero_of_deriv hsm t ?_) fun s t h => ?_
  · have e : deriv (fun θ => chartAt ℂ ((wave ∘ Circle.exp) t)
          ((wave ∘ Circle.exp) (t + θ))) 0 =
        deriv (fun θ => chartAt ℂ ((wave ∘ Circle.exp) t) ((wave ∘ Circle.exp) θ)) t := by
      rw [deriv_comp_const_add (f := fun θ => chartAt ℂ ((wave ∘ Circle.exp) t)
        ((wave ∘ Circle.exp) θ)), add_zero]
    rw [← e]
    have e' := velocity_wave (Circle.exp t)
    simp only [velocity, ← Circle.exp_add] at e'
    exact e'.symm ▸ fun h => by simpa using congrArg Complex.re h
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst h)
    exact ⟨m, by linarith⟩

/-- The imaginary part of a point of the circle is between `-1` and `1`. -/
theorem abs_im_le (u : Circle) : |(u : ℂ).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (Circle.norm_coe u).le

/-- The wave meets the horizontal circle where the imaginary part vanishes. -/
theorem exp_im_eq_one {u : Circle} (h : Circle.exp (u : ℂ).im = 1) : (u : ℂ).im = 0 := by
  have h1 := abs_le.1 (abs_im_le u)
  have := Real.pi_gt_three
  rcases lt_trichotomy (u : ℂ).im 0 with h0 | h0 | h0
  · exact absurd (h.trans Circle.exp_zero.symm) (exp_ne_exp h0 (by linarith))
  · exact h0
  · exact absurd (h.trans Circle.exp_zero.symm).symm (exp_ne_exp h0 (by linarith))

/-- The diagram of genus one with empty boundary circle whose circle `β` is a copy of the circle
`α` that crosses it twice: that of `S² × S¹` without a ball, as `parallel`. -/
noncomputable def doubleCrossing : AnalyticBorderedDiagram emptyCircle where
  Surface := AngleTorus
  alphaCount := 1
  genus_spec := torus_genus_one
  puncture := AngleTorus.mk 1 (Circle.exp π)
  endChart := endChart (AngleTorus.mk 1 (Circle.exp π))
  endChart_spec := endChart_spec _
  angle q := q.elim0
  angle_spec := ⟨fun q => q.elim0, fun q => q.elim0⟩
  beta _ := wave
  alpha _ := horizontal 1
  arc i := i.elim0
  circle_spec := by
    have h : ∀ q ∈ (endChart (AngleTorus.mk 1 (Circle.exp π))).source,
        q.2 ≠ Circle.exp (q.1 : ℂ).im ∧ q.2 ≠ 1 := fun q hq => by
      obtain ⟨x, y, -, hy, -, e⟩ := near_puncture hq
      change q.2 = Circle.exp π * Circle.exp y at e
      rw [← Circle.exp_add] at e
      have h1 := abs_le.1 (abs_im_le q.1)
      rw [abs_lt] at hy
      have := Real.pi_gt_three
      rw [e]
      exact ⟨(exp_ne_exp (by linarith) (by linarith)).symm,
        fun h => exp_ne_exp (by linarith) (by linarith) (Circle.exp_zero.trans h.symm)⟩
    exact ⟨fun _ => ⟨isSmoothEmbedding_wave, Set.disjoint_left.2 fun q hq hs =>
        (h q hs).1 (range_wave.subset hq)⟩,
      fun _ => ⟨(isSmoothEmbedding_circles _).1, Set.disjoint_left.2 fun q hq hs =>
        (h q hs).2 ((range_horizontal 1).subset hq)⟩,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩
  arc_spec := ⟨fun i => i.elim0, fun i => i.elim0⟩
  arc_rays i := i.elim0
  transverse := ⟨fun _ _ s t h => by
    have h0 := exp_im_eq_one (congrArg Prod.snd h).symm
    rw [(velocity_circles _ s).1, velocity_wave]
    simp only [map_one, one_mul, Complex.add_im, Complex.one_im,
      Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    intro hr
    have := Circle.normSq_coe t
    simp [Complex.normSq_apply, h0, hr] at this, fun i => i.elim0⟩
  connected := by
    have hp : (AngleTorus.mk 1 (Circle.exp π)).2 = 1 * Circle.exp π := (one_mul _).symm
    have hα := isConnected_compl_horizontal π (AngleTorus.mk 1 (Circle.exp π)) Real.pi_pos
      (by linarith [Real.pi_pos]) 1 hp
    constructor
    · have e0 : ∀ f : Fin (2 * 0) → Set AngleTorus, ⋃ i, f i = ∅ := fun f =>
        iUnion_eq_empty.2 fun i => i.elim0
      simpa only [iUnion_const, e0, union_empty, range_horizontal] using hα
    · let σ : AngleTorus → AngleTorus := fun q => AngleTorus.mk q.1 (q.2 * Circle.exp (q.1 : ℂ).im)
      have hσ : Continuous σ := continuous_mk AngleTorus.continuous_fst
        (AngleTorus.continuous_snd.mul (Circle.exp.continuous.comp (Complex.continuous_im.comp
          (continuous_subtype_val.comp AngleTorus.continuous_fst))))
      rw [iUnion_const, range_wave]
      convert hα.image σ hσ.continuousOn using 1
      ext q
      constructor
      · intro hq
        refine ⟨AngleTorus.mk q.1 (q.2 / Circle.exp (q.1 : ℂ).im), ?_,
          Prod.ext rfl (div_mul_cancel q.2 _)⟩
        rintro (h | h)
        · have h1 : q.1 = 1 := congrArg Prod.fst h
          have h2 : q.2 / Circle.exp (q.1 : ℂ).im = Circle.exp π := congrArg Prod.snd h
          exact hq (Or.inl (Prod.ext h1 (show q.2 = Circle.exp π from by simpa [h1] using h2)))
        · exact hq (Or.inr (div_eq_one.1 h))
      · rintro ⟨r, hr, rfl⟩ (h | h)
        · have h1 : r.1 = 1 := congrArg Prod.fst h
          have h2 : r.2 * Circle.exp (r.1 : ℂ).im = Circle.exp π := congrArg Prod.snd h
          exact hr (Or.inl (Prod.ext h1 (show r.2 = Circle.exp π from by simpa [h1] using h2)))
        · exact hr (Or.inr (mul_eq_right.1 h))

/-- The two bigons between the circles, with the multiplicities `1` and `-1`. -/
noncomputable def bigons (q : AngleTorus) : ℤ :=
  (if 0 < (q.2 : ℂ).arg then 0 else 1) + if 0 < (q.1 : ℂ).im - (q.2 : ℂ).arg then -1 else 0

/-- The bigons do not reach the points across from the horizontal circle. -/
theorem bigons_eq_zero {q : AngleTorus} (hq : (q.2 : ℂ).re < 0) : bigons q = 0 := by
  have hq' : π / 2 < |(q.2 : ℂ).arg| := lt_of_not_ge fun h =>
    hq.not_ge (Complex.abs_arg_le_pi_div_two_iff.1 h)
  have h := abs_le.1 (abs_im_le q.1)
  have := Real.pi_gt_three
  rcases lt_abs.1 hq' with h' | h'
  · simp [bigons, show 0 < (q.2 : ℂ).arg by linarith,
      show (q.1 : ℂ).im ≤ (q.2 : ℂ).arg by linarith]
  · simp [bigons, show ¬ 0 < (q.2 : ℂ).arg by linarith,
      show (q.2 : ℂ).arg < (q.1 : ℂ).im by linarith]

/-- The multiplicities split along the two circles. -/
theorem isSplit_bigons : FloerAnalysis.IsSplit (range (horizontal 1)) (range wave) bigons := by
  have h2 : Continuous fun q : AngleTorus => (q.2 : ℂ) :=
    continuous_subtype_val.comp AngleTorus.continuous_snd
  have h1 : Continuous fun q : AngleTorus => (q.1 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp AngleTorus.continuous_fst)
  intro p
  by_cases hp : (p.2 : ℂ).re < 0
  · exact ⟨{q | (q.2 : ℂ).re < 0}, isOpen_lt (Complex.continuous_re.comp h2) continuous_const, hp,
      0, 0, continuousOn_const, continuousOn_const, fun q hq => bigons_eq_zero hq.1⟩
  · let V : Set AngleTorus := {q | (q.2 : ℂ) ∈ Complex.slitPlane}
    have ha : ContinuousOn (fun q : AngleTorus => (q.2 : ℂ).arg) V := fun q hq =>
      (ContinuousAt.comp (f := fun q : AngleTorus => (q.2 : ℂ))
        (Complex.continuousAt_arg hq) h2.continuousAt).continuousWithinAt
    refine ⟨V, Complex.isOpen_slitPlane.preimage h2, Complex.mem_slitPlane_iff_arg.2
        ⟨fun h => hp (Complex.arg_eq_pi_iff.1 h).1, Circle.coe_ne_zero _⟩,
      _, _, FloerAnalysis.continuousOn_ite_pos (ha.mono sdiff_subset) (fun q hq h => hq.2 ?_) 0 1,
      FloerAnalysis.continuousOn_ite_pos (h1.continuousOn.sub (ha.mono sdiff_subset))
        (fun q hq h => hq.2 ?_) (-1) 0, fun q _ => rfl⟩
    · rw [range_horizontal]
      show q.2 = 1
      rw [← Circle.exp_arg q.2, h, Circle.exp_zero]
    · rw [range_wave]
      show q.2 = _
      rw [show (q.1 : ℂ).im = (q.2 : ℂ).arg from sub_eq_zero.1 h, Circle.exp_arg]

/-- The points of the circles of the diagram and its puncture. -/
theorem mem_doubleCrossing {q : AngleTorus} : (q ∈ doubleCrossing.alphaSet ↔
      q = AngleTorus.mk 1 (Circle.exp π) ∨ q ∈ range (horizontal 1)) ∧
    (q ∈ doubleCrossing.betaSet ↔ q ∈ range wave) := by
  refine ⟨⟨?_, ?_⟩, fun h => (mem_iUnion.1 h).elim fun _ => id,
    fun h => mem_iUnion.2 ⟨(0 : Fin 1), h⟩⟩
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr ((mem_iUnion.1 h).elim fun _ => id)
    · exact (mem_iUnion.1 h).elim fun i => i.elim0
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), h⟩))

/-- A smoothly embedded circle is a family of one curve. -/
theorem isCurveFamily_one {c : Circle → AngleTorus}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    CurveFamily.IsCurveFamily fun _ : Fin 1 => c := by
  have := SmoothEmbedding.isManifold_real AngleTorus
  have hs := SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := (id : AngleTorus → AngleTorus)) Topology.IsEmbedding.id contMDiff_id
    (fun x => by rw [mfderiv_id]; exact Function.injective_id) (α := c) (fun _ => rfl) hc
  exact ⟨fun _ => hc.isEmbedding.injective, fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ => hs.1.of_le (WithTop.coe_le_coe.2 le_top), fun _ => hs.2⟩

/-- At each crossing of the two circles there is a crossing chart. -/
theorem exists_chart_doubleCrossing {p : AngleTorus}
    (hp : p ∈ doubleCrossing.alphaSet ∩ doubleCrossing.betaSet) :
    ∃ c, Manifold3.IsCrossingChart univ doubleCrossing.alphaSet doubleCrossing.betaSet p c := by
  have hne : p ≠ AngleTorus.mk 1 (Circle.exp π) := by
    rintro rfl
    have h := range_wave.subset (mem_doubleCrossing.2.1 hp.2)
    change Circle.exp π = Circle.exp ((1 : Circle) : ℂ).im at h
    exact exp_pi_ne_one (h.trans (by simp))
  obtain ⟨s, rfl⟩ := (mem_doubleCrossing.1.1 hp.1).resolve_left hne
  obtain ⟨t, ht⟩ := mem_doubleCrossing.2.1 hp.2
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  have ha := isCurveFamily_one (isSmoothEmbedding_circles 1).1
  have hb := isCurveFamily_one isSmoothEmbedding_wave
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, hU, -, -, hax⟩ :=
    FloerAnalysis.exists_straightening_crossing one_ne_zero ha hb doubleCrossing.transverse.1
      ha.contMDiff hb.contMDiff (i := 0) (j := 0) ht.symm
      (isClosed_singleton.isOpen_compl.mem_nhds hne)
  let c : OpenPartialHomeomorph (univ : Set AngleTorus) ℂ :=
    (Homeomorph.Set.univ AngleTorus).toOpenPartialHomeomorph.trans Ψ
  have hc : c.target = Metric.ball 0 1 := by simp [c, hΨ.target_eq]
  refine ⟨c, hc, (congrArg Ψ.symm hΨ.map_self.symm).trans (Ψ.left_inv hΨ.mem_source),
    fun z hz => ?_⟩
  have hz' : z ∈ Ψ.target := hΨ.target_eq ▸ hz
  have h := hax _ (Ψ.map_target hz')
  rw [Ψ.right_inv hz', iUnion_const, iUnion_const] at h
  exact ⟨mem_doubleCrossing.1.trans ((or_iff_right (hU (Ψ.map_target hz'))).trans h.1),
    mem_doubleCrossing.2.trans h.2⟩

/-- The diagram of the double crossing is provincially admissible: the two bigons add up to zero in
a periodic domain that vanishes at the puncture. -/
theorem doubleCrossing_provinciallyAdmissible : doubleCrossing.IsProvinciallyAdmissible := by
  classical
  intro m hm h0 hpos y hy
  have : LocallyConnectedSpace doubleCrossing.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  let p₀ := AngleTorus.mk 1 (Circle.exp π)
  have hA : IsClosed doubleCrossing.alphaSet := by
    rw [show doubleCrossing.alphaSet = {p₀} ∪ range (horizontal 1) from
      Set.ext fun q => mem_doubleCrossing.1]
    exact isClosed_singleton.union
      (isCompact_range (isSmoothEmbedding_circles 1).1.isEmbedding.continuous).isClosed
  have hB : IsClosed doubleCrossing.betaSet := by
    rw [show doubleCrossing.betaSet = range wave from Set.ext fun q => mem_doubleCrossing.2]
    exact (isCompact_range isSmoothEmbedding_wave.isEmbedding.continuous).isClosed
  let m' : AngleTorus → ℤ := fun q => if q = p₀ then 0 else m q
  have hsplit : FloerAnalysis.IsSplit (range (horizontal 1)) (range wave) m' := by
    intro p
    by_cases hp : p = p₀
    · refine ⟨doubleCrossing.endChart.source, doubleCrossing.endChart.open_source,
        hp ▸ doubleCrossing.endChart_spec.1, fun _ => 0, fun _ => 0, continuousOn_const,
        continuousOn_const, fun q hq => ?_⟩
      by_cases hq0 : q = p₀
      · exact if_pos hq0
      · exact (if_neg hq0).trans (h0 q ⟨hq.1, fun h =>
          (mem_doubleCrossing.1.1 h).elim hq0 fun h => hq.2 (Or.inl h)⟩)
    · obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := FloerAnalysis.isSplit_of_isPeriodicDomain hA hB
        (fun p hp => exists_chart_doubleCrossing hp) hm p
      refine ⟨U \ {p₀}, hU.sdiff isClosed_singleton, ⟨hpU, hp⟩, f, g,
        hf.mono fun q hq => ⟨hq.1.1, fun h => (mem_doubleCrossing.1.1 h).elim hq.1.2 hq.2⟩,
        hg.mono fun q hq => ⟨hq.1.1, fun h => hq.2 (mem_doubleCrossing.2.1 h)⟩, fun q hq => ?_⟩
      exact (if_neg hq.1.2).trans (hfg q ⟨hq.1.1, fun h => h.elim
        (fun h => (mem_doubleCrossing.1.1 h).elim hq.1.2 fun h => hq.2 (Or.inl h))
        fun h => hq.2 (Or.inr (mem_doubleCrossing.2.1 h))⟩)
  have hπ := Real.pi_gt_three
  let P : ℝ × ℝ → AngleTorus := fun x => AngleTorus.mk (Circle.exp x.1) (Circle.exp x.2)
  have hP : Continuous P := continuous_mk (Circle.exp.continuous.comp continuous_fst)
    (Circle.exp.continuous.comp continuous_snd)
  have hoff : ∀ x : ℝ × ℝ, |x.2| ≤ π → (x.2 ≠ 0 → P x ∉ range (horizontal 1)) ∧
      (x.2 ≠ Real.sin x.1 → P x ∉ range wave) := by
    intro x hx
    have hne : ∀ t : ℝ, |t| ≤ 1 → x.2 ≠ t → Circle.exp x.2 ≠ Circle.exp t := fun t ht h => by
      rw [abs_le] at hx ht
      rcases h.lt_or_gt with h | h
      · exact exp_ne_exp h (by linarith)
      · exact (exp_ne_exp h (by linarith)).symm
    refine ⟨fun h h' => hne 0 (by simp) h ?_, fun h h' => hne _ (Real.abs_sin_le_one x.1) h ?_⟩
    · exact ((range_horizontal 1).subset h').trans Circle.exp_zero.symm
    · have h2 := range_wave.subset h'
      change Circle.exp x.2 = Circle.exp (Circle.exp x.1 : ℂ).im at h2
      rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h2
  have key : ∀ {S : Set AngleTorus} {h : AngleTorus → ℤ} {J : Set (ℝ × ℝ)}, ContinuousOn h S →
      IsPreconnected J → (∀ x ∈ J, P x ∈ S) → ∀ x ∈ J, ∀ z ∈ J, h (P x) = h (P z) :=
    fun hh hJ hS x hx z hz => FloerAnalysis.eq_of_continuousOn_of_isPreconnected hh
      (hJ.image P hP.continuousOn) (image_subset_iff.2 hS) ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩
  have hreg : ∀ {J : Set (ℝ × ℝ)}, IsPreconnected J →
      (∀ x ∈ J, |x.2| ≤ π ∧ x.2 ≠ 0 ∧ x.2 ≠ Real.sin x.1) → ∀ x ∈ J, ∀ z ∈ J, m' (P x) = m' (P z) :=
    fun hJ h => key hsplit.continuousOn hJ fun x hx h' => h'.elim
      ((hoff x (h x hx).1).1 (h x hx).2.1) ((hoff x (h x hx).1).2 (h x hx).2.2)
  -- the region of the puncture
  have hcirc : ∀ s, m' (P (s, π)) = 0 := fun s => by
    refine (hreg (J := univ ×ˢ {π}) (isPreconnected_univ.prod isPreconnected_singleton) ?_ (s, π)
      ⟨trivial, rfl⟩ (0, π) ⟨trivial, rfl⟩).trans
        (if_pos (show P (0, π) = p₀ from Prod.ext Circle.exp_zero rfl))
    rintro ⟨a, b⟩ ⟨-, rfl⟩
    have := Real.sin_le_one a
    exact ⟨(abs_of_pos Real.pi_pos).le, Real.pi_ne_zero, by simp only; linarith⟩
  have hout : ∀ s t : ℝ, |t| ≤ π → (0 < t ∧ Real.sin s < t ∨ t < 0 ∧ t < Real.sin s) →
      m' (P (s, t)) = 0 := by
    rintro s t ht (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [abs_le] at ht
    · refine (hreg (J := {s} ×ˢ Icc t π) (isPreconnected_singleton.prod isPreconnected_Icc) ?_
        (s, t) ⟨rfl, le_rfl, ht.2⟩ (s, π) ⟨rfl, ht.2, le_rfl⟩).trans (hcirc s)
      rintro ⟨a, b⟩ ⟨rfl, hb⟩
      exact ⟨abs_le.2 ⟨by linarith [hb.1], hb.2⟩, (h1.trans_le hb.1).ne', (h2.trans_le hb.1).ne'⟩
    · refine (hreg (J := {s} ×ˢ Icc (-π) t) (isPreconnected_singleton.prod isPreconnected_Icc) ?_
        (s, t) ⟨rfl, ht.1, le_rfl⟩ (s, -π) ⟨rfl, le_rfl, ht.1⟩).trans ?_
      · rintro ⟨a, b⟩ ⟨rfl, hb⟩
        exact ⟨abs_le.2 ⟨hb.1, by linarith [hb.2]⟩, (hb.2.trans_lt h1).ne, (hb.2.trans_lt h2).ne⟩
      · rw [← hcirc s]
        exact congrArg m' (Prod.ext rfl (Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩))
  -- the two bigons
  have hbig : ∀ s s' l l' : ℝ, |s| < π → |s'| < π → 0 < s * s' → l ∈ Ioo (0 : ℝ) 1 →
      l' ∈ Ioo (0 : ℝ) 1 → m' (P (s, l * Real.sin s)) = m' (P (s', l' * Real.sin s')) := by
    intro s s' l l' hs hs' hss hl hl'
    refine hreg (J := (fun x : ℝ × ℝ => (x.1, x.2 * Real.sin x.1)) ''
      ((Ioo (-π) π ∩ {v | 0 < s * v}) ×ˢ Ioo 0 1)) ?_ ?_ _ ⟨(s, l), ⟨⟨abs_lt.1 hs, ?_⟩, hl⟩, rfl⟩ _
      ⟨(s', l'), ⟨⟨abs_lt.1 hs', hss⟩, hl'⟩, rfl⟩
    · exact ((((convex_Ioo _ _).inter (convex_halfSpace_gt
        (LinearMap.lsmul ℝ ℝ s).isLinear 0)).isPreconnected).prod isPreconnected_Ioo).image _
          (Continuous.continuousOn (by fun_prop))
    · rintro _ ⟨⟨v, w⟩, ⟨⟨hv, hsv⟩, hw⟩, rfl⟩
      have h0 : Real.sin v ≠ 0 := fun h =>
        (right_ne_zero_of_mul hsv.ne') ((Real.sin_eq_zero_iff_of_lt_of_lt hv.1 hv.2).1 h)
      refine ⟨?_, mul_ne_zero hw.1.ne' h0, fun h => hw.2.ne (mul_eq_right₀ h0 |>.1 h)⟩
      rw [abs_mul, abs_of_pos hw.1]
      nlinarith [hw.1, hw.2, Real.abs_sin_le_one v]
    · exact mul_self_pos.2 (left_ne_zero_of_mul hss.ne')
  -- the two sums over opposite corners at the crossing agree
  obtain ⟨U, hU, hU0, f, g, hf, hg, hfg⟩ := hsplit (P (0, 0))
  obtain ⟨δ, hδ, hδ1, hδU⟩ : ∃ δ > 0, δ < 1 ∧
      ∀ x : ℝ × ℝ, |x.1| < 2 * δ → |x.2| < 2 * δ → P x ∈ U := by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (hU.preimage hP) (0, 0) hU0
    refine ⟨min (r / 2) (1 / 2), by positivity, by linarith [min_le_right (r / 2) (1 / 2 : ℝ)],
      fun x h1 h2 => h ?_⟩
    have := min_le_left (r / 2) (1 / 2 : ℝ)
    rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨by rw [Real.norm_eq_abs]; linarith, by rw [Real.norm_eq_abs]; linarith⟩
  have hloc : ∀ {C : Set AngleTorus} {c : ℝ → ℝ} {h : AngleTorus → ℤ}, Continuous c →
      (∀ s, |c s| ≤ |s|) → (∀ x : ℝ × ℝ, |x.2| ≤ π → x.2 ≠ c x.1 → P x ∉ C) →
      ContinuousOn h (U \ C) → ∀ {s s' w w' : ℝ}, |s| < δ → |s'| < δ → |w| < δ → |w'| < δ →
        0 < w * w' → h (P (s, w + c s)) = h (P (s', w' + c s')) := by
    intro C c h hc hcs hC hh s s' w w' hs hs' hw hw' hww
    refine key (J := (fun x : ℝ × ℝ => (x.1, x.2 + c x.1)) ''
      (Ioo (-δ) δ ×ˢ (Ioo (-δ) δ ∩ {v | 0 < w * v}))) hh ?_ ?_
      _ ⟨(s, w), ⟨abs_lt.1 hs, abs_lt.1 hw, ?_⟩, rfl⟩
      _ ⟨(s', w'), ⟨abs_lt.1 hs', abs_lt.1 hw', hww⟩, rfl⟩
    · exact (isPreconnected_Ioo.prod ((convex_Ioo _ _).inter (convex_halfSpace_gt
        (LinearMap.lsmul ℝ ℝ w).isLinear 0)).isPreconnected).image _
          (Continuous.continuousOn (by fun_prop))
    · rintro _ ⟨⟨a, b⟩, ⟨ha, hb, hwb⟩, rfl⟩
      have h1 := abs_lt.2 ha
      have h2 := abs_lt.2 hb
      have h3 : |b + c a| < 2 * δ := (abs_add_le _ _).trans_lt (by linarith [hcs a])
      exact ⟨hδU _ (by linarith) h3, hC _ (by linarith) fun h =>
        right_ne_zero_of_mul hwb.ne' (by simpa using h)⟩
    · exact mul_self_pos.2 (left_ne_zero_of_mul hww.ne')
  set e := Real.sin (δ / 2) with he
  have he0 : 0 < e := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have he1 : e < δ / 2 := Real.sin_lt (by linarith)
  have hneg : Real.sin (-(δ / 2)) = -e := Real.sin_neg _
  have hd : |δ / 2| < δ := by rw [abs_lt]; constructor <;> linarith
  have hd' : |-(δ / 2)| < δ := by rwa [abs_neg]
  have habs : ∀ r : ℝ, -2 < r → r < 2 → |r * e| < δ := fun r h1 h2 => by
    rw [abs_lt]; constructor <;> nlinarith
  have hfe := fun {s s' w w' : ℝ} => hloc (c := fun _ => 0) continuous_const (by simp)
    (fun x hx => (hoff x hx).1) hf (s := s) (s' := s') (w := w) (w' := w')
  have hge := fun {s s' w w' : ℝ} => hloc Real.continuous_sin (fun s => Real.abs_sin_le_abs)
    (fun x hx => (hoff x hx).2) hg (s := s) (s' := s') (w := w) (w' := w')
  have e1 := hfe hd hd (habs (1 / 2) (by norm_num) (by norm_num))
    (habs (3 / 2) (by norm_num) (by norm_num)) (by positivity)
  have e2 := hfe hd' hd' (habs (-(1 / 2)) (by norm_num) (by norm_num))
    (habs (-(3 / 2)) (by norm_num) (by norm_num)) (by nlinarith)
  have e3 := hge hd hd' (habs (-(1 / 2)) (by norm_num) (by norm_num))
    (habs (-(1 / 2)) (by norm_num) (by norm_num)) (by nlinarith)
  have e4 := hge hd hd' (habs (1 / 2) (by norm_num) (by norm_num))
    (habs (1 / 2) (by norm_num) (by norm_num)) (by positivity)
  rw [hneg, ← he] at e3 e4
  rw [add_zero, add_zero] at e1 e2
  rw [show -(1 / 2) * e + e = 1 / 2 * e by ring,
    show -(1 / 2) * e + -e = -(3 / 2) * e by ring] at e3
  rw [show 1 / 2 * e + e = 3 / 2 * e by ring, show 1 / 2 * e + -e = -(1 / 2) * e by ring] at e4
  have hv : ∀ s r : ℝ, |s| < δ → -2 < r → r < 2 → r * e ≠ 0 → r * e ≠ Real.sin s →
      m' (P (s, r * e)) = f (P (s, r * e)) + g (P (s, r * e)) := fun s r hs h1 h2 h3 h4 => by
    have := habs r h1 h2
    exact hfg _ ⟨hδU _ (by linarith) (by linarith), fun h => h.elim
      ((hoff (s, r * e) (by linarith)).1 h3) ((hoff (s, r * e) (by linarith)).2 h4)⟩
  have va := hv (δ / 2) (1 / 2) hd (by norm_num) (by norm_num) (by positivity) (by linarith)
  have vb := hv (δ / 2) (3 / 2) hd (by norm_num) (by norm_num) (by positivity) (by linarith)
  have vc := hv (-(δ / 2)) (-(1 / 2)) hd' (by norm_num) (by norm_num) (by nlinarith) (by linarith)
  have vd := hv (-(δ / 2)) (-(3 / 2)) hd' (by norm_num) (by norm_num) (by nlinarith) (by linarith)
  rw [hout _ _ (by have := habs (3 / 2) (by norm_num) (by norm_num); linarith)
    (Or.inl ⟨by positivity, by linarith⟩)] at vb
  rw [hout _ _ (by have := habs (-(3 / 2)) (by norm_num) (by norm_num); linarith)
    (Or.inr ⟨by linarith, by linarith⟩)] at vd
  have hnn : ∀ s r : ℝ, |s| < δ → -2 < r → r < 2 → r * e ≠ 0 → r * e ≠ Real.sin s →
      0 ≤ m' (P (s, r * e)) := fun s r hs h1 h2 h3 h4 => by
    have := habs r h1 h2
    by_cases h : P (s, r * e) = p₀
    · exact (if_pos h).ge
    · refine (hpos (P (s, r * e)) ?_).trans_eq (if_neg h).symm
      rintro (h' | h')
      · exact (mem_doubleCrossing.1.1 h').elim h ((hoff (s, r * e) (by linarith)).1 h3)
      · exact (hoff (s, r * e) (by linarith)).2 h4 (mem_doubleCrossing.2.1 h')
  have na := hnn (δ / 2) (1 / 2) hd (by norm_num) (by norm_num) (by positivity) (by linarith)
  have nc := hnn (-(δ / 2)) (-(1 / 2)) hd' (by norm_num) (by norm_num) (by nlinarith) (by linarith)
  have hy0 : y ≠ p₀ := fun h => hy (Or.inl (mem_doubleCrossing.1.2 (Or.inl h)))
  have hyA : y ∉ range (horizontal 1) := fun h => hy (Or.inl (mem_doubleCrossing.1.2 (Or.inr h)))
  have hyB : y ∉ range wave := fun h => hy (Or.inr (mem_doubleCrossing.2.2 h))
  rw [show m y = m' y from (if_neg hy0).symm]
  obtain ⟨s, t, hs, ht, rfl⟩ : ∃ s t : ℝ, (-π < s ∧ s ≤ π) ∧ |t| ≤ π ∧ y = P (s, t) :=
    ⟨_, _, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, Complex.abs_arg_le_pi _,
      Prod.ext (Circle.exp_arg y.1).symm (Circle.exp_arg y.2).symm⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hyA ((range_horizontal 1).superset Circle.exp_zero)
  have hts : t ≠ Real.sin s := by
    rintro rfl
    refine hyB (range_wave.superset (congrArg Circle.exp ?_))
    exact ((congrArg Complex.im (Circle.coe_exp s)).trans (Complex.exp_ofReal_mul_I_im s)).symm
  by_cases ho : 0 < t ∧ Real.sin s < t ∨ t < 0 ∧ t < Real.sin s
  · exact hout s t ht ho
  rcases ht0.lt_or_gt with h1 | h1
  · have h2 : Real.sin s < t := lt_of_le_of_ne (not_lt.1 fun h => ho (Or.inr ⟨h1, h⟩)) hts.symm
    have hs0 : s < 0 := not_le.1 fun h => by linarith [Real.sin_nonneg_of_nonneg_of_le_pi h hs.2]
    have h := hbig s (-(δ / 2)) (t / Real.sin s) (1 / 2) (abs_lt.2 ⟨hs.1, by linarith⟩)
      (by linarith) (by nlinarith) ⟨div_pos_of_neg_of_neg h1 (by linarith),
        (div_lt_one_of_neg (by linarith)).2 h2⟩ (by norm_num)
    rw [div_mul_cancel₀ _ (by linarith), hneg, show 1 / 2 * -e = -(1 / 2) * e by ring] at h
    linarith
  · have h2 : t < Real.sin s := lt_of_le_of_ne (not_lt.1 fun h => ho (Or.inl ⟨h1, h⟩)) hts
    have hs0 : 0 < s := not_le.1 fun h => by
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le h hs.1.le]
    have hsπ : s < π := lt_of_le_of_ne hs.2 fun h => by rw [h, Real.sin_pi] at h2; linarith
    have h := hbig s (δ / 2) (t / Real.sin s) (1 / 2) (abs_lt.2 ⟨hs.1, hsπ⟩) (by linarith)
      (by positivity) ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).2 h2⟩ (by norm_num)
    rw [div_mul_cancel₀ _ (by linarith)] at h
    linarith

/-- The difference of the bigons is a periodic domain that vanishes at the puncture. -/
theorem doubleCrossing_bigons : doubleCrossing.IsPeriodicDomain bigons ∧
    (∀ y ∈ doubleCrossing.endChart.source, bigons y = 0) ∧
      ∃ y ∉ doubleCrossing.alphaSet ∪ doubleCrossing.betaSet, bigons y = 1 := by
  have h0 : ∀ q ∈ doubleCrossing.endChart.source, bigons q = 0 := fun q hq => by
    obtain ⟨x, y, -, hy, -, e⟩ := near_puncture hq
    change q.2 = Circle.exp π * Circle.exp y at e
    refine bigons_eq_zero ?_
    have hc : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo (by
      rw [abs_lt] at hy
      constructor <;> linarith [Real.pi_gt_three])
    rw [e, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm,
      Real.cos_add_pi]
    linarith
  have hπ := Real.pi_gt_three
  have hi : ((Circle.exp (-(π / 2)) : Circle) : ℂ).im = -1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
  refine ⟨FloerAnalysis.isPeriodicDomain_of_isSplit (fun p => ?_) ?_, h0,
    AngleTorus.mk (Circle.exp (-(π / 2))) (Circle.exp (-(1 / 2))), ?_, ?_⟩
  · obtain ⟨U, hU, hp, f, g, hf, hg, h⟩ := isSplit_bigons p
    exact ⟨U, hU, hp, f, g,
      hf.mono (sdiff_subset_sdiff_right fun q hq => mem_doubleCrossing.1.2 (Or.inr hq)),
      hg.mono (sdiff_subset_sdiff_right fun q hq => mem_doubleCrossing.2.2 hq),
      fun q hq => h q ⟨hq.1, fun h => hq.2 (h.imp (fun h => mem_doubleCrossing.1.2 (Or.inr h))
        mem_doubleCrossing.2.2)⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine h0 _ (doubleCrossing.endChart.map_target ?_)
    rw [doubleCrossing.endChart_spec.2.2.1, mem_ball_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le]
    exact ht.2
  · rintro (h | h)
    · rcases mem_doubleCrossing.1.1 h with h | h
      · exact exp_ne_exp (by linarith) (by linarith) (congrArg Prod.snd h)
      · exact exp_ne_exp (by norm_num) (by linarith)
          (((range_horizontal 1).subset h).trans Circle.exp_zero.symm)
    · have h' := range_wave.subset (mem_doubleCrossing.2.1 h)
      change Circle.exp (-(1 / 2)) = Circle.exp ((Circle.exp (-(π / 2)) : Circle) : ℂ).im at h'
      rw [hi] at h'
      exact exp_ne_exp (by norm_num) (by linarith) h'.symm
  · have ha : ((Circle.exp (-(1 / 2)) : Circle) : ℂ).arg = -(1 / 2) :=
      Circle.arg_exp (by linarith) (by linarith)
    change (if 0 < ((Circle.exp (-(1 / 2)) : Circle) : ℂ).arg then (0 : ℤ) else 1) +
      (if 0 < ((Circle.exp (-(π / 2)) : Circle) : ℂ).im -
        ((Circle.exp (-(1 / 2)) : Circle) : ℂ).arg then -1 else 0) = 1
    rw [ha, hi]
    norm_num

end BorderedFloer.AnalyticDiagramTest
