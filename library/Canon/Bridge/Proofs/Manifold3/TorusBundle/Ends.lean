import Canon.Bridge.Proofs.Manifold3.TorusBundle.Coordinates
import Mathlib.Topology.Homotopy.Equiv

/-!
# The ends of the tubes of a necklace in the torus bundle

The tube of a ring runs into the tube about its circle in the mapping torus, and a parallel of the
core turning `n` times meridionally winds round that circle `n + e` or `n - e` times, `e` the
exponent of the twist, by the parity of the ring.  The tube of the first coordinate circle runs
into the tube about the circle over the puncture.

## Main results

* `Canon.TorusNecklace.exists_forall_ringEnd`, `Canon.TorusNecklace.exists_nullhomotopic_ringEnd`;
* `Canon.TorusNecklace.exists_forall_axisEnd`.
-/

noncomputable section

open Set Metric Topology Complex Filter
open scoped ComplexConjugate

namespace Canon.TorusNecklace

open SeifertHandle (ringIndex ringBend crossCoord alongCoord)

theorem crossCoord_ringIndex (k : ℤ) (P : SeifertHandle.Product) :
    crossCoord (ringIndex k) P = cross k P.1.1 := by
  unfold cross
  split_ifs with h
  · rw [SeifertHandle.ringIndex_of_even h]; rfl
  · rw [SeifertHandle.ringIndex_of_odd (Int.not_even_iff_odd.1 h)]; rfl

theorem alongCoord_ringIndex (k : ℤ) (P : SeifertHandle.Product) :
    alongCoord (ringIndex k) P = along k P.1.1 := by
  unfold along
  split_ifs with h
  · rw [SeifertHandle.ringIndex_of_even h]; rfl
  · rw [SeifertHandle.ringIndex_of_odd (Int.not_even_iff_odd.1 h)]; rfl

theorem circle_ne_exp_pi_iff (t : Circle) : t ≠ Circle.exp Real.pi ↔ (t : ℂ) ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg, and_iff_left (Circle.coe_ne_zero t)]
  constructor
  · intro h h'
    exact h ((Circle.exp_arg t).symm.trans (by rw [h']))
  · rintro h rfl
    exact h (Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl)

theorem continuousAt_arg_circle {t : Circle} (ht : t ≠ Circle.exp Real.pi) :
    ContinuousAt (fun t : Circle => (t : ℂ).arg) t :=
  (continuousAt_arg ((circle_ne_exp_pi_iff t).1 ht)).comp continuous_subtype_val.continuousAt

/-- An angle from `-π` to `π` with exponential off `-1` is the argument. -/
theorem arg_exp_of_ne {x : ℝ} (hx : |x| ≤ Real.pi) (h : Circle.exp x ≠ Circle.exp Real.pi) :
    (Circle.exp x : ℂ).arg = x := by
  obtain ⟨h0, h1⟩ := abs_le.1 hx
  refine Circle.arg_exp (lt_of_le_of_ne h0 fun e => h ?_) h1
  rw [← e]
  exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩

/-- A map into the circle which avoids a point is nullhomotopic in the strong sense that it has a
continuous angle. -/
theorem exists_angle {f : Circle → Circle} (hf : Continuous f)
    (h : ∀ x, f x ≠ Circle.exp Real.pi) :
    ∃ θ : Circle → ℝ, Continuous θ ∧ ∀ z, Circle.exp (θ z) = f z :=
  ⟨fun z => (f z : ℂ).arg, continuous_iff_continuousAt.2 fun z =>
    (continuousAt_arg_circle (h z)).comp hf.continuousAt, fun z => Circle.exp_arg _⟩

/-- A map into the circle with a continuous angle is nullhomotopic. -/
theorem nullhomotopic_of_angle {a : C(Circle, Circle)} {θ : Circle → ℝ} (hθ : Continuous θ)
    (h : ∀ z, Circle.exp (θ z) = a z) : a.Nullhomotopic :=
  ⟨1, ⟨{ toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * θ p.2)
         continuous_toFun := Circle.exp.continuous.comp
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
             (hθ.comp continuous_snd))
         map_zero_left := fun z => by simp [h]
         map_one_left := fun z => by simp }⟩⟩

/-- The point of the circle along and the level of a ring in the image of its tube. -/
def alongShift (e : ℤ → ℤ) (k : ℤ) (c d : Circle) (b : ℝ) : Circle :=
  d * twist c (2 * (b / Real.pi) + 1 / 2) ^ e k

variable (m : ℕ) [NeZero m] {e : ℤ → ℤ}

theorem toBundle_liftTube (he : Function.Periodic e (2 * m)) (k : ℤ) {q : Circle × ℂ}
    (h : SeifertHandle.tube (ringIndex k) q ∈ SeifertHandle.curvesᶜ)
    (hb : |ringBend k q h| ≤ Real.pi / 4) :
    toBundle m e (spherePoint (SeifertHandle.liftTube m k q)) =
      MappingTorusB.mk _ (Manifold3.torusAutomorphism (sweep m e k)
        (shear k (e k) (2 * (ringBend k q h / Real.pi) + 1 / 2)
          (SeifertHandle.exteriorHomeomorph ⟨_, h⟩ : SeifertHandle.Product).1.1),
        ((k : ℝ) + ringBend k q h / Real.pi) / (2 * m)) := by
  have hc : SeifertHandle.liftTube m k q ∈ (SeifertHandle.liftCurves m)ᶜ := fun hc => h (by
    rw [← SeifertHandle.coverMap_liftTube m k q]; exact hc)
  have hp : planePoint (spherePoint (SeifertHandle.liftTube m k q)) ∈
      (SeifertHandle.liftCurves m)ᶜ := by rwa [planePoint_spherePoint]
  rw [toBundle_eq m hp, show (⟨_, hp⟩ : ↥(SeifertHandle.liftCurves m)ᶜ) = ⟨_, hc⟩ from
    Subtype.ext (planePoint_spherePoint _), productEmbedding,
    SeifertHandle.liftExterior_liftTube m k q hc h]
  set b := ringBend k q h
  set P := (SeifertHandle.exteriorHomeomorph ⟨_, h⟩ : SeifertHandle.Product)
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hx : (P.1.1, Circle.exp ((Real.pi * k + b) / m)) =
      heightPoint (P.1.1, ((k : ℝ) + b / Real.pi) / (2 * m)) := by
    refine Prod.ext rfl (congrArg Circle.exp ?_)
    field_simp
  rw [hx, sweepFun_heightPoint m he]
  have hv : 2 * (m : ℝ) * (((k : ℝ) + b / Real.pi) / (2 * m)) = k + b / Real.pi := by field_simp
  have hb' : |b / Real.pi| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]; linarith
  obtain ⟨b0, b1⟩ := abs_le.1 hb'
  simp only [hv]
  rw [(levelMap_eq m he (k := k) (x := (P.1.1, (k : ℝ) + b / Real.pi))
    ⟨by show _ ≤ (k : ℝ) + b / Real.pi; linarith, by show (k : ℝ) + b / Real.pi ≤ _; linarith⟩).1,
    bandMap, bandParam_of_abs_le (by simpa using hb')]
  simp

/-- The middle of the tube about a ring in the torus. -/
def bandPoint (w : ℂ) : Circle × ℝ :=
  (Circle.exp (Real.pi + 2 * Real.pi * squeeze w.re), squeeze w.im)

theorem isOpenMap_bandPoint : IsOpenMap bandPoint := by
  have key : bandPoint = Prod.map (fun x : ℝ => Circle.exp (Real.pi + 2 * Real.pi * squeeze x))
      squeeze ∘ Complex.equivRealProdCLM.toHomeomorph := by
    funext w
    simp [bandPoint]
  rw [key]
  exact ((Circle.isCoveringMap_exp.isOpenMap.comp ((Homeomorph.addLeft Real.pi).isOpenMap.comp
    ((Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap.comp
      isOpenEmbedding_squeeze.isOpenMap))).prodMap isOpenEmbedding_squeeze.isOpenMap).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenMap

theorem exp_band_ne_one (x : ℝ) : Circle.exp (Real.pi + 2 * Real.pi * squeeze x) ≠ 1 := fun h => by
  refine exp_squeeze_ne x ?_
  rw [Circle.exp_add, mul_eq_one_iff_inv_eq] at h
  rw [← h, SeifertHandle.inv_exp_pi]

/-- Thin tubes of a ring run into the tube about its circle. -/
theorem exists_forall_ringEnd (he : Function.Periodic e (2 * m)) (k : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε ≤ 1 / 40 ∧ ∀ q : Circle × ℂ, q.2 ≠ 0 → ‖q.2‖ < ε →
      ∃ h : SeifertHandle.tube (ringIndex k) q ∈ SeifertHandle.curvesᶜ, ∃ w ∈ ball (0 : ℂ) δ,
        |ringBend k q h| ≤ Real.pi / 4 ∧
        cross k (SeifertHandle.exteriorHomeomorph ⟨_, h⟩ : SeifertHandle.Product).1.1 ≠ 1 ∧
        toBundle m e (spherePoint (SeifertHandle.liftTube m k q)) =
          ringTube m e k (alongShift e k
            (cross k (SeifertHandle.exteriorHomeomorph ⟨_, h⟩ : SeifertHandle.Product).1.1)
            (along k (SeifertHandle.exteriorHomeomorph ⟨_, h⟩ : SeifertHandle.Product).1.1)
            (ringBend k q h), w) := by
  set W := bandPoint '' ball 0 δ ∩ univ ×ˢ Ioo (-(1 / 4)) (1 / 4) with hW
  have hWo : IsOpen W := (isOpenMap_bandPoint _ isOpen_ball).inter (isOpen_univ.prod isOpen_Ioo)
  have hW0 : (Circle.exp Real.pi, (0 : ℝ)) ∈ W :=
    ⟨⟨0, mem_ball_self hδ, by simp [bandPoint, squeeze]⟩, mem_univ _, by norm_num⟩
  set T : Set Circle := {t | t ≠ Circle.exp Real.pi}
  let g : Circle × Circle → Circle × ℝ := fun p => (p.1, (p.2 : ℂ).arg / Real.pi)
  have hg : ContinuousOn g (univ ×ˢ T) := fun p hp =>
    (continuousAt_fst.prodMk (((continuousAt_arg_circle hp.2).comp continuousAt_snd).div_const
      _)).continuousWithinAt
  set V : Set SeifertHandle.Product :=
    (fun P => (crossCoord (ringIndex k) P, P.2 * Circle.exp (-(Real.pi * k)))) ⁻¹'
      (univ ×ˢ T ∩ g ⁻¹' W) with hV
  have hVo : IsOpen V := (hg.isOpen_inter_preimage (isOpen_univ.prod isOpen_ne) hWo).preimage
    ((SeifertHandle.continuous_crossCoord _).prodMk (continuous_snd.mul continuous_const))
  have hVc : range (SeifertHandle.core (ringIndex k)) ⊆ V := by
    rintro _ ⟨z, rfl⟩
    have h1 : (SeifertHandle.core (ringIndex k) z).2 * Circle.exp (-(Real.pi * k)) = 1 := by
      rw [SeifertHandle.core_snd, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
    rw [hV, mem_preimage, h1]
    refine ⟨⟨mem_univ _, fun e => ?_⟩, ?_⟩
    · exact (circle_ne_exp_pi_iff 1).2 (by simp) e
    · simp only [mem_preimage, g, SeifertHandle.crossCoord_core]
      simpa using hW0
  obtain ⟨ε, hε, hε', hU⟩ := SeifertHandle.exists_forall_tube_mem _ hVo hVc
  refine ⟨ε, hε, hε', fun q hq hlt => ?_⟩
  obtain ⟨h, ⟨-, hT⟩, hgW⟩ := hU q hq hlt
  refine ⟨h, ?_⟩
  set P := (SeifertHandle.exteriorHomeomorph ⟨_, h⟩ : SeifertHandle.Product)
  set b := ringBend k q h
  have hPb : P.2 * Circle.exp (-(Real.pi * k)) = Circle.exp b := by
    rw [← SeifertHandle.exp_ringBend k q h, mul_right_comm, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero, one_mul]
  simp only [mem_preimage, g, hPb, crossCoord_ringIndex] at hT hgW
  rw [arg_exp_of_ne (SeifertHandle.abs_ringBend_le k hq (hlt.le.trans hε') h)
    (show Circle.exp b ≠ Circle.exp Real.pi from hT)] at hgW
  obtain ⟨⟨w, hw, hwP⟩, -, hbI⟩ := hgW
  simp only [bandPoint, Prod.mk.injEq] at hwP
  have hb : |b| ≤ Real.pi / 4 := by
    have h4 : |b / Real.pi| ≤ 1 / 4 := abs_le.2 ⟨hbI.1.le, hbI.2.le⟩
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos] at h4
    linarith
  refine ⟨w, hw, hb, hwP.1 ▸ exp_band_ne_one _, ?_⟩
  rw [toBundle_liftTube m he k h hb, ringTube]
  refine congrArg (MappingTorusB.mk _) ?_
  simp only [nearRing, hwP.1, hwP.2]
  rfl

/-- A parallel turning so that the turns round the circle cancel is nullhomotopic along it. -/
theorem exists_nullhomotopic_ringEnd (he : Function.Periodic e (2 * m)) (k : ℤ) {n : ℤ}
    (hn : n = if Even k then -e k else e k) :
    ∃ ε > 0, ∀ r : ℝ, 0 < r → r < ε → ∃ a : C(Circle, Circle), a.Nullhomotopic ∧ ∀ z : Circle,
      ∃ w, ringTube m e k (a z, w) =
        toBundle m e (spherePoint (SeifertHandle.liftTube m k (z, r * ((z ^ n : Circle) : ℂ)))) := by
  classical
  set i := ringIndex k
  -- near the core the coordinate along follows the middle
  let f : ↥(closedBall (0 : ℂ) (1 / 40)) × Circle → Circle := fun p => alongCoord i (SeifertHandle.solid i (p.2, p.1)) * p.2⁻¹
  have hfc : Continuous f := ((SeifertHandle.continuous_alongCoord i).comp
    ((SeifertHandle.continuousOn_solid i).comp_continuous
      (f := fun p : ↥(closedBall (0 : ℂ) (1 / 40)) × Circle => ((p.2, (p.1 : ℂ)) : Circle × ℂ))
      (by fun_prop) fun p => ⟨mem_univ _, p.1.2⟩)).mul
    continuous_snd.inv
  have h0 : ∀ w : Circle, f (⟨0, mem_closedBall_self (by norm_num)⟩, w) ≠ Circle.exp Real.pi := by
    intro w e
    obtain ⟨u, hu, hne⟩ := SeifertHandle.solid_zero_spec i w
    have e' : u * w⁻¹ = Circle.exp Real.pi := by
      rw [← e]
      show u * w⁻¹ = alongCoord i (SeifertHandle.solid i (w, 0)) * w⁻¹
      rw [hu, SeifertHandle.alongCoord_core]
    refine hne ?_
    rw [mul_inv_eq_iff_eq_mul.1 e', Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I]
    ring
  have hev := IsCompact.eventually_forall_of_forall_eventually (X := ↥(closedBall (0 : ℂ) (1 / 40)))
    (P := fun y w => f (y, w) ≠ Circle.exp Real.pi) (x₀ := ⟨0, mem_closedBall_self (by norm_num)⟩)
    (isCompact_univ (X := Circle)) fun w _ => (isOpen_ne.preimage hfc).mem_nhds (h0 w)
  obtain ⟨ε₁, hε₁, hf⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ε₂, hε₂, hε₂', hend⟩ := exists_forall_ringEnd m he k one_pos
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun r hr hlt => ?_⟩
  have hr2 : r < ε₂ := hlt.trans_le (min_le_right _ _)
  have hr40 : r ≤ 1 / 40 := hr2.le.trans hε₂'
  let q : Circle → Circle × ℂ := fun z => (z, r * ((z ^ n : Circle) : ℂ))
  have hq0 : ∀ z, (q z).2 ≠ 0 := fun z =>
    mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
  have hqn : ∀ z, ‖(q z).2‖ = r := fun z => by simp [q, Circle.norm_coe, abs_of_pos hr]
  choose h w hw hb hc1 hρ using fun z => hend (q z) (hq0 z) ((hqn z).trans_lt hr2)
  let x : Circle → ↥SeifertHandle.curvesᶜ := fun z => ⟨_, h z⟩
  have hqc : Continuous q := continuous_id.prodMk
    (continuous_const.mul (continuous_subtype_val.comp (continuous_zpow n)))
  have hxc : Continuous x := ((SeifertHandle.continuous_tube i).comp hqc).subtype_mk _
  let P : Circle → SeifertHandle.Product := fun z => SeifertHandle.exteriorHomeomorph (x z)
  have hPc : Continuous fun z => (P z).1.1 := continuous_subtype_val.comp (continuous_fst.comp
    (continuous_subtype_val.comp (SeifertHandle.exteriorHomeomorph.continuous.comp hxc)))
  let b : Circle → ℝ := fun z => ringBend k (q z) (h z)
  have hbc : Continuous b := by
    have hα : Continuous fun z => SeifertHandle.ringAlpha k (q z) := by
      unfold SeifertHandle.ringAlpha; split_ifs <;> fun_prop
    exact hα.add (SeifertHandle.continuous_levelShift.comp hxc)
  let τ : Circle → ℝ := fun z => 2 * (b z / Real.pi) + 1 / 2
  have hτ : ∀ z, τ z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h4 : |b z / Real.pi| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]; linarith [hb z]
    obtain ⟨h4, h4'⟩ := abs_le.1 h4
    exact ⟨by simp only [τ]; linarith, by simp only [τ]; linarith⟩
  -- the complement is off the core
  have hoff : ∀ z, cross k (P z).1.1 = Circle.exp Real.pi → τ z ≠ 1 / 2 := fun z hc ht => by
    have hb0 : b z = 0 := by
      have : b z / Real.pi = 0 := by simp only [τ] at ht; linarith
      simpa [Real.pi_ne_zero] using this
    refine (SeifertHandle.exteriorHomeomorph (x z)).2 ?_
    refine mem_iUnion.2 ?_
    refine ⟨i, along k (P z).1.1, Prod.ext (Subtype.ext ?_) ?_⟩
    · have hp := point_cross_along k (P z).1.1
      rw [hc] at hp
      refine Eq.trans ?_ hp
      show (SeifertHandle.core (ringIndex k) (along k (P z).1.1)).1.1 = _
      unfold point
      split_ifs with he'
      · rw [SeifertHandle.ringIndex_of_even he']; rfl
      · rw [SeifertHandle.ringIndex_of_odd (Int.not_even_iff_odd.1 he')]; rfl
    · rw [SeifertHandle.core_snd, ← SeifertHandle.exp_ringBend k (q z) (h z),
        show ringBend k (q z) (h z) = 0 from hb0, Circle.exp_zero, mul_one]
  let v : Circle → Circle := fun z => twist (cross k (P z).1.1) (τ z)
  have hvc : Continuous v := continuousOn_twist.comp_continuous
    (f := fun z => (cross k (P z).1.1, τ z))
    (((continuous_cross k).comp hPc).prodMk
      ((continuous_const.mul (hbc.div_const _)).add continuous_const))
    fun z => chord_ne_zero (hτ z) (hoff z)
  set s : ℤ := if Even k then 1 else -1 with hs
  -- the meridian turns once, in the sense of the parity
  have hv : ∀ z, v z * (Circle.exp (Real.pi / 2) * z ^ s)⁻¹ ≠ Circle.exp Real.pi := by
    intro z hz
    obtain ⟨s1, s2⟩ :=
      SeifertHandle.image_tube_signs k (hq0 z) ((hqn z).le.trans hr40) (h z)
    have hne := chord_ne_zero (hτ z) (hoff z)
    have e1 : (v z : ℂ) = -(I * ((z ^ s : Circle) : ℂ)) := by
      rw [mul_inv_eq_iff_eq_mul.1 hz, Circle.coe_mul, Circle.coe_mul, Circle.coe_exp,
        Circle.coe_exp, Complex.exp_pi_mul_I, show ((Real.pi / 2 : ℝ) : ℂ) * I = Real.pi / 2 * I by
          push_cast; ring, Complex.exp_pi_div_two_mul_I]
      ring
    rw [show v z = twist (cross k (P z).1.1) (τ z) from rfl, coe_twist hne] at e1
    set c := cross k (P z).1.1 with hc
    have hsr : 0 ≤ (c : ℂ).im * (z : ℂ).re := by
      rw [crossCoord_ringIndex] at s1
      exact s1
    have hN : 0 < ‖chord c (τ z)‖ := norm_pos_iff.2 hne
    rw [div_eq_iff (ofReal_ne_zero.2 hN.ne')] at e1
    set σ : ℝ := if Even k then (z : ℂ).im else -(z : ℂ).im with hσ
    have hbσ : 0 ≤ b z * σ := by
      simp only [hσ]
      split_ifs at s2 ⊢
      · exact s2
      · simpa using s2
    have hu : ((z ^ s : Circle) : ℂ) = ⟨(z : ℂ).re, σ⟩ := by
      simp only [hs, hσ]
      split_ifs
      · simp
      · rw [zpow_neg_one, Circle.coe_inv_eq_conj]
        exact Complex.ext (Complex.conj_re _) (Complex.conj_im _)
    rw [hu] at e1
    obtain ⟨N, hN', hNdef⟩ : ∃ N, 0 < N ∧ N = ‖chord c (τ z)‖ := ⟨_, hN, rfl⟩
    rw [← hNdef] at e1
    have hre : 1 - τ z + τ z * (c : ℂ).re = σ * N := by
      simpa [chord] using congrArg Complex.re e1
    have him : τ z * (c : ℂ).im = -((z : ℂ).re * N) := by
      simpa [chord] using congrArg Complex.im e1
    have hz0 : (z : ℂ).re = 0 := by
      have h1 : 0 ≤ τ z * ((c : ℂ).im * (z : ℂ).re) := mul_nonneg (hτ z).1 hsr
      rw [← mul_assoc, him] at h1
      have h2 : (z : ℂ).re * (z : ℂ).re * N ≤ 0 := by linarith
      have h3 : (z : ℂ).re * (z : ℂ).re ≤ 0 := nonpos_of_mul_nonpos_left h2 hN'
      exact mul_self_eq_zero.1 (le_antisymm h3 (mul_self_nonneg _))
    rw [hz0, zero_mul, neg_zero] at him
    rcases mul_eq_zero.1 him with hτ0 | hc0
    · rw [hτ0] at hre
      have hb' : b z < 0 := by
        have : b z / Real.pi < 0 := by simp only [τ] at hτ0; linarith
        exact neg_of_div_neg_left this Real.pi_pos.le
      nlinarith
    · have hcn := SeifertHandle.re_sq_add_im_sq c
      rw [hc0] at hcn
      rcases mul_self_eq_one_iff.1 (by linarith : (c : ℂ).re * (c : ℂ).re = 1) with hr1 | hr1
      · exact hc1 z (Circle.ext (Complex.ext (by simpa using hr1) (by simpa using hc0)))
      · rw [hr1] at hre
        simp only [τ] at hre
        have hb' : σ * N * (b z) = -(4 / Real.pi) * b z ^ 2 := by rw [← hre]; ring
        have h0 : b z = 0 := by
          have h1 : 0 ≤ σ * N * b z := by
            have := mul_nonneg hbσ hN'.le
            linarith
          have h2 : b z ^ 2 ≤ 0 := by
            by_contra h
            have : 0 < 4 / Real.pi * b z ^ 2 := mul_pos (by positivity) (not_le.1 h)
            linarith
          exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
        exact hoff z (Circle.ext (by
          rw [Circle.coe_exp, Complex.exp_pi_mul_I]
          exact Complex.ext (by simpa using hr1) (by simpa using hc0))) (by simp [τ, h0])
  let u : Circle → Circle := fun z => along k (P z).1.1
  have huc : Continuous u := (continuous_along k).comp hPc
  have hu : ∀ z, u z * (z ^ n)⁻¹ ≠ Circle.exp Real.pi := fun z => by
    obtain ⟨h', e⟩ := SeifertHandle.filling.gluing i z (z ^ n) r hr hr40
    have e' : P z = SeifertHandle.solid i (z ^ n, r * z) := e
    show along k (P z).1.1 * _ ≠ _
    rw [← alongCoord_ringIndex, e']
    have hnorm : ‖(r : ℂ) * z‖ = r := by simp [Circle.norm_coe, abs_of_pos hr]
    refine hf (y := ⟨(r : ℂ) * z, mem_closedBall_zero_iff.2 (hnorm.le.trans hr40)⟩) ?_ _
      (mem_univ _)
    rw [Subtype.dist_eq, dist_zero_right, hnorm]
    exact hlt.trans_le (min_le_left _ _)
  obtain ⟨θ₁, hθ₁c, hθ₁⟩ := exists_angle (huc.mul (continuous_zpow n).inv) hu
  obtain ⟨θ₂, hθ₂c, hθ₂⟩ := exists_angle
    (hvc.mul (continuous_const.mul (continuous_zpow s)).inv) hv
  have hns : n + s * e k = 0 := by rw [hn, hs]; split_ifs <;> ring
  let a : C(Circle, Circle) := ⟨fun z => u z * v z ^ e k, huc.mul (hvc.zpow _)⟩
  refine ⟨a, nullhomotopic_of_angle (θ := fun z => θ₁ z + e k * (θ₂ z + Real.pi / 2))
    (hθ₁c.add (continuous_const.mul (hθ₂c.add continuous_const))) (fun z => ?_),
    fun z => ⟨w z, (hρ z).symm⟩⟩
  show _ = u z * v z ^ e k
  rw [Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_add, hθ₁, hθ₂]
  have h1 : v z * (Circle.exp (Real.pi / 2) * z ^ s)⁻¹ * Circle.exp (Real.pi / 2) =
      v z * (z ^ s)⁻¹ := by
    rw [mul_inv, mul_assoc, mul_comm (Circle.exp (Real.pi / 2))⁻¹, inv_mul_cancel_right]
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [h1, mul_zpow, inv_zpow, ← zpow_mul, eq_neg_of_add_eq_zero_left hns, zpow_neg, inv_inv]
  rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]

/-- The tube of the first coordinate circle with discs scaled by `c`, in the sphere. -/
def axisSource (c : ℝ) (p : Circle × ℂ) : SphereThree :=
  exteriorPoint (Circle.exp ((c : ℂ) * p.2 / I).arg)
    ((√(1 - c ^ 2 * ‖p.2‖ ^ 2) : ℝ) * (p.1 : ℂ))

/-- Thin tubes of the circle run into the tube about the circle over the puncture, at the level
of the direction of the disc. -/
theorem exists_forall_axisEnd {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, η ≤ 1 / 2 ∧ ∀ (c : ℝ) (p : Circle × ℂ), 0 < c → p.2 ≠ 0 → c * ‖p.2‖ < η →
      axisSource c p ∈ (necklaceSet m)ᶜ ∧ ∃ w ∈ ball (0 : ℂ) δ,
        toBundle m e (axisSource c p) =
          axisTube m e (Circle.exp ((c : ℂ) * p.2 / I).arg, w) := by
  have hT : Continuous fun q : ℂ =>
      ((Circle.exp (Real.pi * q.re), Circle.exp (Real.pi * q.im)) : Pt) := by fun_prop
  have h0 : (0 : ℂ) ∈ (fun q : ℂ =>
      ((Circle.exp (Real.pi * q.re), Circle.exp (Real.pi * q.im)) : Pt)) ⁻¹'
        (smallPoint '' ball 0 δ) := ⟨0, mem_ball_self hδ, by
      rw [smallPoint_zero]
      simp
      rfl⟩
  obtain ⟨η₀, hη₀, hsub⟩ := Metric.isOpen_iff.1
    ((isOpenEmbedding_smallPoint.isOpenMap _ isOpen_ball).preimage hT) 0 h0
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℝ, 1000 ≤ R ∧ 8 / η₀ < R :=
    ⟨max 1000 (8 / η₀) + 1, by linarith [le_max_left (1000 : ℝ) (8 / η₀)],
      by linarith [le_max_right (1000 : ℝ) (8 / η₀)]⟩
  refine ⟨1 / R, by positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith), fun c p hc hp hlt => ?_⟩
  have hn : 0 < c * ‖p.2‖ := mul_pos hc (norm_pos_iff.2 hp)
  have hR1 : 1 / R ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  set ρ := √(1 - c ^ 2 * ‖p.2‖ ^ 2) with hρ
  have hsq : (c * ‖p.2‖) ^ 2 < 1 := by nlinarith
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]
    nlinarith [pow_pos hn 2]
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρR : 1 - ρ ≤ (c * ‖p.2‖) ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 * ‖p.2‖ ^ 2 by nlinarith)
    rw [← hρ] at this
    nlinarith
  set x : ℂ := conj ((ρ : ℂ) * p.1) with hx
  have hxn : ‖x‖ = ρ := by simp [hx, Circle.norm_coe, abs_of_nonneg hρ0]
  set t := Circle.exp ((c : ℂ) * p.2 / I).arg
  have hsrc : axisSource c p = spherePoint (stretchPlane x, t) := by
    rw [spherePoint, shrinkPlane_stretchPlane (by rw [hxn]; exact hρ1), hx, Complex.conj_conj]
    rfl
  have hu : R ≤ ‖stretchPlane x‖ := by
    rw [stretchPlane, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_max_of_le_left (by norm_num)), hxn]
    have h1 : c * ‖p.2‖ < 1 / R := hlt
    have h2 : 1 - ρ ≤ 1 / (2 * R) := by
      refine hρR.trans ?_
      have h3 : 1 / R ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h4 : 1 / (2 * R) = 1 / 2 * (1 / R) := by ring
      rw [h4]
      nlinarith
    have h5 : 2 * R ≤ 1 / (1 - ρ) := by
      rw [le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * R)
      rw [mul_one_div_cancel (by linarith)] at this
      exact this
    have h6 : (1 : ℝ) / 2 ≤ ρ := by
      have : 1 / (2 * R) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    calc R = 2 * R * (1 / 2) := by ring
      _ ≤ max 4 (1 / (1 - ρ)) * ρ :=
        mul_le_mul (h5.trans (le_max_right _ _)) h6 (by norm_num) (by positivity)
  obtain ⟨hmem, heq⟩ := toBundle_far (e := e) m (hR.trans hu) t
  rw [hsrc]
  refine ⟨hmem, ?_⟩
  set q := SeifertHandle.endInverse (stretchPlane x)
  have hq : q ∈ ball (0 : ℂ) η₀ := by
    rw [mem_ball_zero_iff]
    refine (SeifertHandle.norm_endInverse_le (by linarith)).trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hη₀] at hR'
    nlinarith
  obtain ⟨w, hw, hwq⟩ := hsub hq
  exact ⟨w, hw, heq.trans (by rw [axisTube, hwq])⟩

end Canon.TorusNecklace

end
