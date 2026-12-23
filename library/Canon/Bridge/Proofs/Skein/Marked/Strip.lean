/-
Directions transversal to framed curves, and the strips they span.
-/
import Canon.Bridge.Proofs.Skein.Marked.Normal
import Canon.Bridge.Proofs.Skein.Marked.Parts

/-!
# Strips across framed curves

Along a framed curve there is a smooth field of coefficients of a spanning motion whose velocity
makes, with the velocity of the curve and the framing, a positive frame; at an end with upward
framing it is horizontal and tangent to the boundary.  Moving the curve by the motion with these
coefficients, scaled by the level, gives a strip with the curve as middle line and the field as
velocity across it.

## Main definitions and results

* `Skein.MarkedBridge.exists_acrossCoeff`, `Skein.MarkedBridge.exists_periodicAcrossCoeff`: the
  coefficients along arcs and along loops.
* `Skein.MarkedBridge.stripMap`: the strip, with its velocity across the middle line.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V × F → F}

/-! ### The velocity fields of curves -/

/-- The velocity of an arc is a smooth field. -/
theorem contMDiffOn_arcVelocityField {γ : ℝ → F × ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ γ (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨γ t, arcVelocity γ t⟩ : FramedPoint F)) (Icc 0 1) := by
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun t => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    fun t => (Bundle.contMDiffAt_totalSpace (E := (TangentSpace 𝓘(ℝ) : ℝ → Type _))).2
      ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := (1 : ℝ))⟩
  exact (hγ.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn).comp hs.contMDiffOn fun t ht => ht

/-- The velocity of a closed curve is a smooth field. -/
theorem contMDiff_curveVelocityField {γ : ℝ → F × ℝ} (hγ : ContMDiff 𝓘(ℝ) thickeningModel ∞ γ) :
    ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨γ t, curveVelocity thickeningModel γ t⟩ : FramedPoint F)) := by
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun t => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    fun t => (Bundle.contMDiffAt_totalSpace (E := (TangentSpace 𝓘(ℝ) : ℝ → Type _))).2
      ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := (1 : ℝ))⟩
  exact (hγ.contMDiff_tangentMap (m := ∞) le_rfl).comp hs

/-! ### Coefficients -/

variable (o : ManifoldOrientation (𝓡∂ 2) F)

/-- Two independent vectors and some third vector, put in the middle, form a frame. -/
theorem exists_vol_middle_ne_zero (x : F) {u w : Vec3} (h : LinearIndependent ℝ ![u, w]) :
    ∃ b, vol o x u b w ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_vol_ne_zero o x h
  refine ⟨b, ?_⟩
  rw [vol, det3_swap_right, mul_neg]
  exact neg_ne_zero.2 hb

/-- The coefficients which put the velocity of the motion on the positive side of a curve with a
framing form a convex set. -/
theorem convex_setOf_vol_middle_pos (P : V × F → F) (x : F) (u w : Vec3) :
    Convex ℝ {c : V × ℝ | 0 < vol o x u (pushVec P x c.1, c.2) w} := by
  intro c hc d hd α β hα hβ hαβ
  have e : ((pushVec P x (α • c + β • d).1, (α • c + β • d).2) : Vec3) =
      α • (pushVec P x c.1, c.2) + β • (pushVec P x d.1, d.2) := by
    ext <;> simp
  show 0 < vol o x u _ w
  rw [e, vol_add_middle, vol_smul_middle, vol_smul_middle]
  rcases hα.eq_or_lt with rfl | hα'
  · rw [zero_add] at hαβ
    subst hαβ
    simpa using hd
  · nlinarith [mul_pos hα' hc, mul_nonneg hβ (le_of_lt hd)]

/-- Being on the positive side is open along a framed curve. -/
theorem eventually_vol_middle_pos (hP : IsMotion P) {X : Type*} [TopologicalSpace X] {s : Set X}
    {A W : X → FramedPoint F} {t : X} (hA : ContinuousWithinAt A s t)
    (hW : ContinuousWithinAt W s t) (hAW : ∀ y ∈ insert t s, (W y).proj = (A y).proj) (c : V × ℝ)
    (h : 0 < vol o (A t).proj.1 (A t).vector (pushVec P (A t).proj.1 c.1, c.2) (W t).vector) :
    ∀ᶠ y in 𝓝[s] t,
      0 < vol o (A y).proj.1 (A y).vector (pushVec P (A y).proj.1 c.1, c.2) (W y).vector := by
  have hproj : Continuous (Bundle.TotalSpace.proj : FramedPoint F → F × ℝ) :=
    (Bundle.contMDiff_proj (IB := thickeningModel) (n := ∞)
      (TangentSpace thickeningModel : F × ℝ → Type _)).continuous
  have hp : ContinuousWithinAt (fun y => (A y).proj) s t :=
    hproj.continuousAt.comp_continuousWithinAt hA
  have hlift : Continuous fun z : (F × ℝ) × (V × ℝ) => liftVec P z.1 z.2 :=
    (contMDiff_liftVec hP).continuous
  have hN : ContinuousWithinAt (fun y => liftVec P (A y).proj c) s t :=
    hlift.continuousAt.comp_continuousWithinAt (f := fun y => ((A y).proj, c))
      (hp.prodMk continuousWithinAt_const)
  exact eventually_vol_pos o (A := A) (B := fun y => liftVec P (A y).proj c) (C := W) hA hN hW
    (fun _ _ => rfl) (fun y hy => congrArg Prod.fst (hAW y hy)) h

/-- A spanning motion has a direction on the positive side of an interior point of a framed
curve. -/
theorem exists_coeff_of_isInteriorPoint {x : F} (hx : (𝓡∂ 2).IsInteriorPoint x)
    (hspan : IsSpanningAt P x) {u w : Vec3} (h : LinearIndependent ℝ ![u, w]) :
    ∃ c : V × ℝ, 0 < vol o x u (pushVec P x c.1, c.2) w := by
  obtain ⟨b, hb⟩ := exists_vol_middle_ne_zero o x h
  obtain ⟨v, hv⟩ := hspan.1 hx b.1
  refine ⟨vol o x u b w • (v, b.2), ?_⟩
  have e : ((pushVec P x (vol o x u b w • (v, b.2)).1, (vol o x u b w • (v, b.2)).2) : Vec3) =
      vol o x u b w • b := by
    simp [hv]
    rfl
  rw [e, vol_smul_middle]
  exact mul_self_pos.2 hb

/-- A spanning motion has a horizontal direction on the positive side of a transversal end of a
framed curve with upward framing. -/
theorem exists_coeff_of_isBoundaryPoint (hP : IsMotion P) {x : F}
    (hx : (𝓡∂ 2).IsBoundaryPoint x) (hspan : IsSpanningAt P x) {u : Vec3} (hu : u.1 0 ≠ 0)
    {k : ℝ} (hk : k ≠ 0) :
    ∃ c : V × ℝ, c.2 = 0 ∧ 0 < vol o x u (pushVec P x c.1, c.2) (0, k) := by
  obtain ⟨v, hv⟩ := hspan.2
  have h0 := hP.pushVec_apply_zero hx v
  have hv1 : pushVec P x v 1 ≠ 0 := fun h1 => hv <| by
    ext i
    fin_cases i
    exacts [h0, h1]
  have key : vol o x u (pushVec P x v, (0 : ℝ)) (0, k) =
      k * (chartSign o x * (u.1 0 * pushVec P x v 1)) := by
    rw [vol, det3_up, SmoothDisc.cross, h0]
    ring
  refine ⟨(vol o x u (pushVec P x v, (0 : ℝ)) (0, k)) • (v, 0), by simp, ?_⟩
  have hd : vol o x u (pushVec P x v, (0 : ℝ)) (0, k) ≠ 0 := by
    rw [key]
    exact mul_ne_zero hk (mul_ne_zero (chartSign_ne_zero o x) (mul_ne_zero hu hv1))
  set d := vol o x u (pushVec P x v, (0 : ℝ)) (0, k)
  have e : ((pushVec P x (d • (v, (0 : ℝ))).1, (d • (v, (0 : ℝ))).2) : Vec3) =
      d • (pushVec P x v, (0 : ℝ)) := by
    simp
  rw [e, vol_smul_middle]
  exact mul_self_pos.2 hd

/-- **Coefficients across an arc**: positive along the arc and horizontal at its ends. -/
theorem exists_acrossCoeff (hP : IsMotion P) (hspan : ∀ x, IsSpanningAt P x)
    {A : ℝ → FramedPoint F} (hA : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ A (Icc 0 1))
    (hint : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (A t).proj.1)
    (hend : ∀ b, (𝓡∂ 2).IsBoundaryPoint (A (endTime b)).proj.1)
    (htr : ∀ b, (arcVelocity (fun u => (A u).proj) (endTime b)).1 0 ≠ 0)
    (hind : ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![arcVelocity (fun u => (A u).proj) t, (A t).vector])
    (hv : ∀ b, ∃ k > (0 : ℝ), (A (endTime b)).vector = (0, k)) :
    ∃ f : ℝ → V × ℝ, ContDiff ℝ ∞ f ∧ (∀ b, (f (endTime b)).2 = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < vol o (A t).proj.1 (arcVelocity (fun u => (A u).proj) t)
        (pushVec P (A t).proj.1 (f t).1, (f t).2) (A t).vector := by
  have hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun u => (A u).proj) (Icc 0 1) :=
    (Bundle.contMDiff_proj _).comp_contMDiffOn hA
  have hvel := (contMDiffOn_arcVelocityField hγ).continuousOn
  set C : ℝ → Set (V × ℝ) := fun t => {c | (t ∈ Icc (0 : ℝ) 1 → c ∈ {c : V × ℝ |
      0 < vol o (A t).proj.1 (arcVelocity (fun u => (A u).proj) t)
        (pushVec P (A t).proj.1 c.1, c.2) (A t).vector}) ∧ (t = 0 ∨ t = 1 → c.2 = 0)}
  have hC : ∀ t, Convex ℝ (C t) := fun t c hc d hd α β hα hβ hαβ =>
    ⟨fun ht => convex_setOf_vol_middle_pos o P _ _ _ (hc.1 ht) (hd.1 ht) hα hβ hαβ,
      fun ht => by simp [hc.2 ht, hd.2 ht]⟩
  have hopen : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : V × ℝ, c ∈ {c : V × ℝ |
      0 < vol o (A t).proj.1 (arcVelocity (fun u => (A u).proj) t)
        (pushVec P (A t).proj.1 c.1, c.2) (A t).vector} →
      ∀ᶠ y in 𝓝 t, y ∈ Icc (0 : ℝ) 1 → c ∈ {c : V × ℝ |
        0 < vol o (A y).proj.1 (arcVelocity (fun u => (A u).proj) y)
          (pushVec P (A y).proj.1 c.1, c.2) (A y).vector} := fun t ht c hc =>
    eventually_nhdsWithin_iff.1 (eventually_vol_middle_pos o hP (hvel t ht)
      (hA.continuousOn t ht) (fun _ _ => rfl) c hc)
  suffices hloc : ∀ t, ∃ c, ∀ᶠ y in 𝓝 t, c ∈ C y by
    obtain ⟨f, hf, hfC⟩ := exists_contDiff_selection hC hloc
    exact ⟨f, hf, fun b => (hfC _).2 (by cases b <;> simp [endTime]), fun t ht => (hfC t).1 ht⟩
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with y hy
    exact ⟨fun h => absurd h hy, fun h => absurd (by
      rcases h with rfl | rfl <;> simp : y ∈ Icc (0 : ℝ) 1) hy⟩
  by_cases hte : t = 0 ∨ t = 1
  · obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
      rcases hte with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    obtain ⟨k, hk, hw⟩ := hv b
    obtain ⟨c, hc0, hc⟩ := exists_coeff_of_isBoundaryPoint o hP (hend b) (hspan _) (htr b) hk.ne'
    refine ⟨c, (hopen _ ht c (by rw [hw]; exact hc)).mono fun y hy => ⟨hy, fun _ => hc0⟩⟩
  · have hti : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht.1.lt_of_ne fun e => hte (.inl e.symm), ht.2.lt_of_ne fun e => hte (.inr e)⟩
    obtain ⟨c, hc⟩ := exists_coeff_of_isInteriorPoint o (hint t hti) (hspan _) (hind t ht)
    refine ⟨c, ?_⟩
    filter_upwards [hopen t ht c hc, isOpen_Ioo.mem_nhds hti] with y hy hy'
    exact ⟨hy, fun h => by rcases h with rfl | rfl <;> simp at hy'⟩

/-- **Coefficients across a loop**, with the period of the loop. -/
theorem exists_periodicAcrossCoeff (hP : IsMotion P) (hspan : ∀ x, IsSpanningAt P x)
    {A : ℝ → FramedPoint F} (hA : ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ A)
    (hper : ∀ t, A (t + 1) = A t) (hint : ∀ t, (𝓡∂ 2).IsInteriorPoint (A t).proj.1)
    (hind : ∀ t, LinearIndependent ℝ
      ![(curveVelocity thickeningModel (fun u => (A u).proj) t : Vec3), (A t).vector]) :
    ∃ f : ℝ → V × ℝ, ContDiff ℝ ∞ f ∧ Periodic f 1 ∧
      ∀ t, 0 < vol o (A t).proj.1 (curveVelocity thickeningModel (fun u => (A u).proj) t)
        (pushVec P (A t).proj.1 (f t).1, (f t).2) (A t).vector := by
  have hγ : ContMDiff 𝓘(ℝ) thickeningModel ∞ (fun u => (A u).proj) :=
    (Bundle.contMDiff_proj _).comp hA
  have hvel := (contMDiff_curveVelocityField hγ).continuous
  set C : ℝ → Set (V × ℝ) := fun t => {c : V × ℝ |
    0 < vol o (A t).proj.1 (curveVelocity thickeningModel (fun u => (A u).proj) t)
      (pushVec P (A t).proj.1 c.1, c.2) (A t).vector}
  have hC : ∀ t, Convex ℝ (C t) := fun t => convex_setOf_vol_middle_pos o P _ _ _
  obtain ⟨g, hg, hgC⟩ := exists_contDiff_selection hC fun t => by
    obtain ⟨c, hc⟩ := exists_coeff_of_isInteriorPoint o (hint t) (hspan _) (hind t)
    refine ⟨c, ?_⟩
    have := eventually_vol_middle_pos o hP (s := univ) hvel.continuousWithinAt
      hA.continuous.continuousWithinAt (fun _ _ => rfl) c hc
    rwa [nhdsWithin_univ] at this
  -- the conditions repeat with the loop, so two shifts are mixed into a periodic choice
  have hCper : ∀ (n : ℤ) t, C (t - n) = C t := fun n t => by
    have hp : Periodic A 1 := hper
    have hA' : ∀ y, A (y - n) = A y := fun y => by
      have := hp.sub_int_mul_eq n (x := y)
      rwa [mul_one] at this
    have hv : (curveVelocity thickeningModel (fun u => (A u).proj) (t - n) : Vec3) =
        curveVelocity thickeningModel (fun u => (A u).proj) t := by
      have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => u - n) t (ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id t).sub_const _).hasMFDerivAt
      have h := ((hγ.mdifferentiableAt (by simp) (x := t - n)).hasMFDerivAt.comp t hd)
      rw [show (fun u => (A u).proj) ∘ (fun u : ℝ => u - n) = fun u => (A u).proj from
        funext fun u => congrArg Bundle.TotalSpace.proj (hA' u)] at h
      exact (congrArg (fun L : ℝ →L[ℝ] Vec3 => L 1) h.mfderiv).symm
    simp only [C, hA', hv]
  set w : ℝ → ℝ := fun t => Real.smoothTransition (1 / 2 - Real.cos (2 * Real.pi * t))
  have hw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hwper : Periodic w 1 := fun t => by
    simp only [w, mul_add, mul_one, Real.cos_add_two_pi]
  have hcos : ∀ x : ℝ, |x| < 1 / 8 → 1 / 2 ≤ Real.cos (2 * Real.pi * x) := fun x hx => by
    have h := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * x)
    have h2 : |2 * Real.pi * x| ≤ 1 := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_le_four, Real.pi_pos, abs_nonneg x]
    nlinarith [(sq_le_one_iff_abs_le_one _).2 h2]
  have hw0 : ∀ n : ℤ, ∀ t : ℝ, |t - n| < 1 / 8 → w t = 0 := fun n t ht => by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
    have := hcos _ ht
    rwa [mul_sub, mul_comm (2 * Real.pi) (n : ℝ), Real.cos_sub_int_mul_two_pi] at this
  have hw1 : ∀ n : ℤ, ∀ t : ℝ, |t + 1 / 2 - n| < 1 / 8 → w t = 1 := fun n t ht => by
    refine Real.smoothTransition.one_of_one_le ?_
    have := hcos _ ht
    rw [show 2 * Real.pi * (t + 1 / 2 - n) = 2 * Real.pi * t + Real.pi - n * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi, Real.cos_add_pi] at this
    linarith
  refine ⟨fun t => w t • g (Int.fract t) + (1 - w t) • g (Int.fract (t + 1 / 2) - 1 / 2),
    contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have hG : ∀ c : ℝ, ∀ n : ℤ, (n : ℝ) < t + c → t + c < n + 1 →
        ContDiffAt ℝ ∞ (fun y => g (Int.fract (y + c) - c)) t := fun c n h1 h2 => by
      refine (hg.comp ((contDiff_id.add (contDiff_const (c := c))).sub
        (contDiff_const (c := (n : ℝ) + c)))).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show (n : ℝ) - c < t by linarith)
        (show t < (n : ℝ) + 1 - c by linarith)] with y hy
      show g (Int.fract (y + c) - c) = g (y + c - (n + c))
      rw [Int.fract, Int.floor_eq_iff.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      ring_nf
    by_cases h : Int.fract t = 0
    · have ht : ((⌊t⌋ : ℤ) : ℝ) = t := by rw [Int.fract] at h; linarith
      have h1 := hG (1 / 2) ⌊t⌋ (by linarith) (by linarith)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 8)] with y hy
      rw [hw0 ⌊t⌋ y (by rw [ht, ← Real.dist_eq]; exact Metric.mem_ball.1 hy)]
      simp
    · have h1 : ContDiffAt ℝ ∞ (fun y => g (Int.fract y)) t := by
        have := hG 0 ⌊t⌋ (by
          have := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm h)
          rw [Int.fract] at this; linarith) (by linarith [Int.lt_floor_add_one t])
        simpa using this
      by_cases h2 : Int.fract (t + 1 / 2) = 0
      · -- only the first shift jumps away from the integers, where its weight is one
        have ht : ((⌊t + 1 / 2⌋ : ℤ) : ℝ) = t + 1 / 2 := by rw [Int.fract] at h2; linarith
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 8)] with y hy
        have hy' := Metric.mem_ball.1 hy
        rw [Real.dist_eq] at hy'
        have hy1 : w y = 1 := hw1 ⌊t + 1 / 2⌋ y (by rwa [ht, add_sub_add_right_eq_sub])
        simp [hy1]
      · exact (hw.contDiffAt.smul h1).add ((contDiffAt_const.sub hw.contDiffAt).smul
          (hG (1 / 2) ⌊t + 1 / 2⌋ (by
            have := lt_of_le_of_ne (Int.fract_nonneg (t + 1 / 2)) (Ne.symm h2)
            rw [Int.fract] at this; linarith) (Int.lt_floor_add_one _)))
  · simp only [hwper t, Int.fract_add_one]
    rw [show t + 1 + 1 / 2 = t + 1 / 2 + 1 by ring, Int.fract_add_one]
  · have e1 : C (Int.fract t) = C t := by rw [Int.fract, hCper]
    have e2 : C (Int.fract (t + 1 / 2) - 1 / 2) = C t := by
      rw [Int.fract, show t + 1 / 2 - (⌊t + 1 / 2⌋ : ℝ) - 1 / 2 = t - (⌊t + 1 / 2⌋ : ℝ) by ring,
        hCper]
    exact hC t (e1 ▸ hgC _ :) (e2 ▸ hgC _ :) (Real.smoothTransition.nonneg _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (add_sub_cancel _ _)

/-! ### The strip -/

/-- The curve `γ` moved by the motion and a change of height with the coefficients `f`, scaled by
the level. -/
def stripMap (P : V × F → F) (f : ℝ → V × ℝ) (γ : ℝ → F × ℝ) (p : ℝ × ℝ) : F × ℝ :=
  (P (p.2 • (f p.1).1, (γ p.1).1), (γ p.1).2 + p.2 * (f p.1).2)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The derivative of a strip across its middle line. -/
theorem hasMFDerivAt_stripMap_level (hP : IsMotion P) (f : ℝ → V × ℝ) (γ : ℝ → F × ℝ) (t : ℝ) :
    ∃ L : ℝ →L[ℝ] Vec3, HasMFDerivAt 𝓘(ℝ) thickeningModel (fun s => stripMap P f γ (t, s)) 0 L ∧
      L 1 = (pushVec P (γ t).1 (f t).1, (f t).2) := by
  have hl : HasFDerivAt (fun s : ℝ => s • (f t).1)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (f t).1) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const _
  have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) (fun s : ℝ => P (s • (f t).1, (γ t).1)) 0
      ((mfderiv 𝓘(ℝ, V) (𝓡∂ 2) (fun v => P (v, (γ t).1)) ((0 : ℝ) • (f t).1)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (f t).1)) :=
    HasMFDerivAt.comp (g := fun v => P (v, (γ t).1)) (0 : ℝ)
      ((hP.contMDiff_orbit (γ t).1).mdifferentiableAt (by simp)).hasMFDerivAt hl.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => (γ t).2 + s * (f t).2) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (f t).2) :=
    (((hasFDerivAt_id (0 : ℝ)).smul_const (f t).2).const_add (γ t).2).hasMFDerivAt
  refine ⟨_, h1.prodMk h2, ?_⟩
  show ((mfderiv 𝓘(ℝ, V) (𝓡∂ 2) (fun v => P (v, (γ t).1)) ((0 : ℝ) • (f t).1) ((1 : ℝ) • (f t).1),
    (1 : ℝ) • (f t).2) : Vec3) = _
  rw [zero_smul, one_smul, one_smul]
  rfl

end Skein.MarkedBridge
