import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Ends
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.CircleLifts
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Lemmas.Topology.PlanarSignFamily

/-!
# Positively parametrised figures in the plane

After turning some nodes and flipping some bands every chart of a figure in the plane preserves
orientation; then each end segment runs the same way round its node.

Route: the sources read the direction off their pictures; here it is the constancy of the local
degree on the strip across an end.

## Main results

* `Canon.ShadowRow.RibbonFigure.Positive`: all charts preserve orientation;
* `Canon.ShadowRow.RibbonFigure.exists_positive`: turning and flipping makes a figure positive;
* `Canon.ShadowRow.RibbonFigure.exists_endLift`: the increasing angle along an end segment;
* `Canon.ShadowRow.RibbonFigure.mirror`: the conjugate figure, positive again.
-/

open Set Metric Function Filter
open scoped Real Topology ComplexConjugate

noncomputable section

namespace Canon.ShadowRow

theorem conjCLE_symm_apply (z : ℂ) : Complex.conjCLE.symm z = conj z :=
  Complex.conjCLE.symm_apply_eq.2 (Complex.conj_conj z).symm

/-- Preserving orientation before a conjugation is preserving it after one. -/
theorem isOrientationPreservingAt_comp_conj_iff {g : ℂ → ℂ} {x : ℂ} :
    IsOrientationPreservingAt (g ∘ conj) (conj x) ↔
      IsOrientationPreservingAt (fun z => conj (g z)) x := by
  have h := isOrientationPreservingAt_conj_iff Complex.conjCLE
    (g := fun z => conj (g z)) (x := x)
  have e : (⇑Complex.conjCLE ∘ (fun z => conj (g z)) ∘ ⇑Complex.conjCLE.symm) = g ∘ conj := by
    funext z
    simp [conjCLE_symm_apply]
  rw [e] at h
  simpa using h

/-- Polar coordinates with an increasing angle preserve orientation. -/
theorem isOrientationPreservingAt_polar {η : ℝ → ℝ} {lo hi : ℝ}
    (hc : ContinuousOn η (Ioo lo hi)) (hm : StrictMonoOn η (Ioo lo hi)) {p : ℂ} (hre : -1 < p.re)
    (him : p.im ∈ Ioo lo hi) :
    IsOrientationPreservingAt
      (fun z : ℂ => ((1 + z.re : ℝ) : ℂ) * circleMap 0 1 (η z.im)) p := by
  obtain ⟨δ, hδ, hδη⟩ := Metric.continuousAt_iff.1
    (hc.continuousAt (isOpen_Ioo.mem_nhds him)) 1 one_pos
  obtain ⟨R, hR, hR1, hR2, hR3, hR4⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ δ ∧ R ≤ 1 ∧ R ≤ p.re + 1 ∧
      R ≤ min (p.im - lo) (hi - p.im) :=
    ⟨min (min δ 1) (min (p.re + 1) (min (p.im - lo) (hi - p.im))),
      lt_min (lt_min hδ one_pos) (lt_min (by linarith) (lt_min (by linarith [him.1])
        (by linarith [him.2]))), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hball : ∀ z ∈ ball p R, -1 < z.re ∧ z.im ∈ Ioo lo hi ∧ |η z.im - η p.im| < 1 ∧
      |z.im - p.im| < 1 := by
    intro z hz
    have hd := mem_ball_iff_norm.1 hz
    have h₁ : |z.re - p.re| < R := (Complex.abs_re_le_norm (z - p)).trans_lt hd
    have h₂ : |z.im - p.im| < R := (Complex.abs_im_le_norm (z - p)).trans_lt hd
    refine ⟨by linarith [abs_lt.1 h₁], ⟨?_, ?_⟩, ?_, h₂.trans_le hR2⟩
    · linarith [abs_lt.1 h₂, min_le_left (p.im - lo) (hi - p.im)]
    · linarith [abs_lt.1 h₂, min_le_right (p.im - lo) (hi - p.im)]
    · exact hδη (x := z.im) (by rw [Real.dist_eq]; exact h₂.trans_le hR1)
  set A : ℝ → ℝ → ℝ := fun t y => (1 - t) * y + t * η y
  set Ra : ℝ → ℝ → ℝ := fun t x => (1 - t) * Real.exp x + t * (1 + x)
  have h := Complex.isOrientationPreservingAt_of_family (p := p) (R := R) (H := fun q : ℝ × ℂ =>
    (Ra q.1 q.2.re : ℂ) * circleMap 0 1 (A q.1 q.2.im)) hR ?_ ?_ ?_
  · refine h.congr (Eventually.of_forall fun z => ?_)
    simp [A, Ra]
  · have hη : ContinuousOn (fun q : ℝ × ℂ => η q.2.im) (Icc (0 : ℝ) 1 ×ˢ ball p R) :=
      hc.comp (by fun_prop) fun q hq => (hball _ hq.2).2.1
    have hA : ContinuousOn (fun q : ℝ × ℂ => A q.1 q.2.im) (Icc (0 : ℝ) 1 ×ˢ ball p R) :=
      (ContinuousOn.mul (by fun_prop) (by fun_prop)).add ((continuousOn_fst).mul hη)
    refine ContinuousOn.mul ?_ ((continuous_circleMap 0 1).comp_continuousOn hA)
    exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
  · intro t ht z hz w hw e
    dsimp only at e
    obtain ⟨hz1, hz2, hz3, hz4⟩ := hball z hz
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hball w hw
    have hpos : ∀ x : ℝ, -1 < x → 0 < Ra t x := fun x hx => by
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · simp [Ra, Real.exp_pos]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) (Real.exp_pos x).le)
          (mul_pos h0 (by linarith))
    have hr : Ra t z.re = Ra t w.re := by
      have := congrArg (‖·‖) e
      simpa [Real.norm_of_nonneg (hpos _ hz1).le, Real.norm_of_nonneg (hpos _ hw1).le,
        abs_of_pos (hpos _ hz1), abs_of_pos (hpos _ hw1)] using this
    have hRa : StrictMono (Ra t) := fun x y hxy => by
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · simpa [Ra] using Real.exp_lt_exp.2 hxy
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hxy.le)
          (by linarith [ht.2])) (mul_lt_mul_of_pos_left (by linarith) h0)
    have hA : StrictMonoOn (A t) (Ioo lo hi) := fun x hx y hy hxy => by
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · simpa [A] using hxy
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (by linarith [ht.2]))
          (mul_lt_mul_of_pos_left (hm hx hy hxy) h0)
    rw [hr, mul_right_inj' (Complex.ofReal_ne_zero.2 (hpos _ hw1).ne')] at e
    have hclose : |A t z.im - A t w.im| < 2 * π := by
      have e1 : A t z.im - A t w.im =
          (1 - t) * (z.im - w.im) + t * (η z.im - η w.im) := by simp only [A]; ring
      have d1 : |z.im - w.im| ≤ 2 := by
        linarith [abs_sub_le z.im p.im w.im, abs_sub_comm p.im w.im]
      have d2 : |η z.im - η w.im| ≤ 2 := by
        linarith [abs_sub_le (η z.im) (η p.im) (η w.im), abs_sub_comm (η p.im) (η w.im)]
      rw [e1]
      calc _ ≤ |(1 - t) * (z.im - w.im)| + |t * (η z.im - η w.im)| := abs_add_le _ _
        _ ≤ (1 - t) * 2 + t * 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t),
              abs_of_nonneg ht.1]
            exact add_le_add (mul_le_mul_of_nonneg_left d1 (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left d2 ht.1)
        _ < 2 * π := by linarith [Real.pi_gt_three]
    exact Complex.ext (hRa.injective hr) (hA.injOn hz2 hw2 (eq_of_circleMap_eq e hclose))
  · refine (Complex.isOrientationPreservingAt_of_hasDerivAt (Complex.hasDerivAt_exp p)
      (Complex.exp_ne_zero p) (Eventually.of_forall fun _ =>
        Complex.continuous_exp.continuousAt)).congr (Eventually.of_forall fun z => ?_)
    simp only [A, Ra, sub_zero, one_mul, zero_mul, add_zero, circleMap, zero_add,
      Complex.ofReal_one, Complex.ofReal_exp]
    rw [← Complex.exp_add, Complex.re_add_im]

/-- The open rectangle of a band in the plane of its parameters. -/
def bandInner : Set ℂ := {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (-1 : ℝ) 1}

theorem isOpen_bandInner : IsOpen bandInner :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem convex_bandInner : Convex ℝ bandInner :=
  ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)

namespace RibbonFigure

variable {N B : Type*}

/-- All charts of the figure preserve orientation. -/
def Positive (F : RibbonFigure ℂ N B) : Prop :=
  (∀ n, ∀ z ∈ ball (0 : ℂ) 1, IsOrientationPreservingAt (F.node n) z) ∧
    ∀ e, ∀ z ∈ bandInner, IsOrientationPreservingAt (fun w => F.band e (w.re, w.im)) z

theorem continuousOn_injOn_bandPlane (F : RibbonFigure ℂ N B) (e : B) :
    ContinuousOn (fun w : ℂ => F.band e (w.re, w.im)) bandInner ∧
      InjOn (fun w : ℂ => F.band e (w.re, w.im)) bandInner := by
  have hm : ∀ w ∈ bandInner, ((w.re, w.im) : ℝ × ℝ) ∈ bandDomain := fun w hw =>
    ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  refine ⟨(F.continuousOn_band e).comp (by fun_prop) hm, fun z hz w hw h => ?_⟩
  have := F.injOn_band e (hm z hz) (hm w hw) h
  exact Complex.ext (congrArg Prod.fst this) (congrArg Prod.snd this)

/-- Turning some nodes and flipping some bands makes a figure positive. -/
theorem exists_positive (F : RibbonFigure ℂ N B) :
    ∃ (τ : N → Bool) (σ : B → Bool), ((F.turnNodes τ).flip σ).Positive := by
  classical
  have hfr : 2 ≤ Module.finrank ℝ ℂ := Complex.finrank_real_complex.ge
  set τ : N → Bool := fun n => !decide (IsOrientationPreservingAt (F.node n) 0)
  set m : ℂ := ⟨1 / 2, 0⟩
  set σ : B → Bool := fun e =>
    !decide (IsOrientationPreservingAt (fun w => F.band e (w.re, w.im)) m)
  have hm : m ∈ bandInner := by norm_num [bandInner, m]
  refine ⟨τ, σ, fun n z hz => ?_, fun e z hz => ?_⟩
  · have hc := (((F.turnNodes τ).flip σ).continuousOn_node n).mono
      (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
    have hi := (((F.turnNodes τ).flip σ).injOn_node n).mono
      (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
    refine LocalDegree.isOrientationPreservingAt_of_isPreconnected hfr isOpen_ball hc hi
      (convex_ball _ _).isPreconnected Subset.rfl (mem_ball_self one_pos) hz ?_
    show IsOrientationPreservingAt (F.node n ∘ conjIf (τ n)) 0
    by_cases h : IsOrientationPreservingAt (F.node n) 0
    · simp [τ, h, conjIf, comp_def]
    · have h' := (Complex.isOrientationPreservingAt_or_conj isOpen_ball
        ((F.continuousOn_node n).mono ball_subset_closedBall)
        ((F.injOn_node n).mono ball_subset_closedBall) (mem_ball_self one_pos)).resolve_left h
      have := isOrientationPreservingAt_comp_conj_iff.2 h'
      simpa [τ, h, conjIf, comp_def] using this
  · obtain ⟨hc, hi⟩ := ((F.turnNodes τ).flip σ).continuousOn_injOn_bandPlane e
    refine LocalDegree.isOrientationPreservingAt_of_isPreconnected hfr isOpen_bandInner hc hi
      convex_bandInner.isPreconnected Subset.rfl hm hz ?_
    show IsOrientationPreservingAt (fun w => F.band e (bandFlip (σ e) (w.re, w.im))) m
    by_cases h : IsOrientationPreservingAt (fun w => F.band e (w.re, w.im)) m
    · simp [σ, h]
    · obtain ⟨hc', hi'⟩ := F.continuousOn_injOn_bandPlane e
      have h' := (Complex.isOrientationPreservingAt_or_conj isOpen_bandInner hc' hi'
        hm).resolve_left h
      have h'' := isOrientationPreservingAt_comp_conj_iff.2 h'
      rw [show conj m = m from Complex.conj_eq_iff_im.2 rfl] at h''
      refine h''.congr (Eventually.of_forall fun w => ?_)
      simp [σ, h, bandFlip]

variable {F : RibbonFigure ℂ N B}

/-- **The direction of an end.** In a positive figure the angle increases along each end segment,
the transverse parameter being read by `endSign`, and by less than a turn. -/
theorem exists_endLift (hF : F.Positive) (e : B) (b : Bool) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc (-1) 1) ∧ StrictMonoOn θ (Icc (-1) 1) ∧
      θ 1 < θ (-1) + 2 * π ∧
      ∀ a ∈ Icc (-1 : ℝ) 1, circleMap 0 1 (θ a) = F.endPoint e b (endSign b a) := by
  set u : ℝ → ℂ := fun a => F.endPoint e b (endSign b a)
  have hus : ∀ a ∈ Icc (-1 : ℝ) 1, u a ∈ sphere (0 : ℂ) 1 := fun a ha =>
    F.endPoint_mem e b (endSign_mem ha)
  have huc : ContinuousOn u (Icc (-1) 1) :=
    (F.continuousOn_endPoint e b).comp (continuous_endSign b).continuousOn fun _ => endSign_mem
  have hui : InjOn u (Icc (-1) 1) := fun a ha a' ha' h => by
    simpa using congrArg (endSign b) (F.injOn_endPoint e b (endSign_mem ha) (endSign_mem ha') h)
  obtain ⟨l, hl, hle⟩ := ContinuousLog.hasLogOn_of_isCompact_convex isCompact_Icc (convex_Icc _ _)
    huc fun a ha => ne_of_mem_sphere (hus a ha) one_ne_zero
  set θ : ℝ → ℝ := fun a => (l a).im
  have hθ : ∀ a ∈ Icc (-1 : ℝ) 1, circleMap 0 1 (θ a) = u a := fun a ha => by
    have h1 := mem_sphere_zero_iff_norm.1 (hus a ha)
    rw [hle a ha, Complex.norm_exp, Real.exp_eq_one_iff] at h1
    rw [hle a ha]
    conv_rhs => rw [← Complex.re_add_im (l a), h1]
    simp [circleMap, θ]
  have hθc : ContinuousOn θ (Icc (-1) 1) := Complex.continuous_im.comp_continuousOn hl
  have hθi : InjOn θ (Icc (-1) 1) := fun a ha a' ha' h => hui ha ha' (by
    rw [← hθ a ha, ← hθ a' ha', h])
  have hmono : StrictMonoOn θ (Icc (-1) 1) := by
    refine (hθc.strictMonoOn_of_injOn_Icc' (by norm_num) hθi).resolve_right fun hanti => ?_
    set q : ℂ := ⟨-(1 / 2), 0⟩
    set q' : ℂ := ⟨1 / 2, 0⟩
    have hq : q ∈ stripDomain := by norm_num [stripDomain, q]
    have hq' : q' ∈ stripDomain := by norm_num [stripDomain, q']
    -- the band side
    have hband : IsOrientationPreservingAt (F.endStrip e b) q' := by
      have haff : ∀ (c d x : ℂ), c ≠ 0 → IsOrientationPreservingAt (fun z => c * z + d) x :=
        fun c d x hc => Complex.isOrientationPreservingAt_of_hasDerivAt
          (by simpa using ((hasDerivAt_id x).const_mul c).add_const d) hc
          (Eventually.of_forall fun _ => by fun_prop)
      set T : ℂ → ℂ := fun z => (cond b (-1) 1 : ℂ) * z + (endTime b : ℂ)
      have hTq : T q' ∈ bandInner := by
        cases b <;> norm_num [T, bandInner, q', endTime]
      have hT : IsOrientationPreservingAt T q' := haff _ _ _ (by cases b <;> simp)
      refine ((hF.2 e (T q') hTq).comp hT).congr ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (0 : ℝ) < q'.re by norm_num [q'])] with z hz
      rw [endStrip, if_neg (not_le.2 hz)]
      simp only [comp_apply, T, stripBand]
      cases b <;> simp [endTime, endSign]
      ring_nf
    have hstrip := LocalDegree.isOrientationPreservingAt_of_isPreconnected
      Complex.finrank_real_complex.ge isOpen_stripDomain (F.continuousOn_endStrip e b)
      (F.injOn_endStrip e b) convex_stripDomain.isPreconnected Subset.rfl hq' hq hband
    -- the node side
    set P : ℂ → ℂ := fun z => ((1 + z.re : ℝ) : ℂ) * circleMap 0 1 (θ z.im)
    have hPev : F.endStrip e b =ᶠ[𝓝 q] F.node (F.ends e b) ∘ P := by
      filter_upwards [isOpen_stripDomain.mem_nhds hq,
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
          (show q.re < 0 by norm_num [q])] with z hz hz0
      simp only [endStrip, if_pos hz0.le, comp_apply, P, hθ z.im ⟨hz.2.1.le, hz.2.2.le⟩, u]
    have hPball : ∀ᶠ z in 𝓝 q, ContinuousAt P z ∧ P z ∈ ball (0 : ℂ) 1 := by
      filter_upwards [isOpen_stripDomain.mem_nhds hq,
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
          (show q.re < 0 by norm_num [q])] with z hz hz0
      refine ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.comp (continuous_const.add Complex.continuous_re)
          ).continuousAt.mul ((continuous_circleMap 0 1).continuousAt.comp
            ((hθc.continuousAt (Icc_mem_nhds hz.2.1 hz.2.2)).comp
              Complex.continuous_im.continuousAt))
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, norm_circleMap_zero, abs_one,
          mul_one, Real.norm_of_nonneg (by linarith [hz.1.1])]
        linarith [show z.re < 0 from hz0]
    have hP : IsOrientationPreservingAt P q := by
      have hnode := hF.1 (F.ends e b) (P q) hPball.self_of_nhds.2
      have hk : IsOrientationPreservingAt
          (invFunOn (F.node (F.ends e b)) (closedBall (0 : ℂ) 1))
          (F.node (F.ends e b) (P q)) := by
        have hinj := (F.injOn_node (F.ends e b)).mono
          (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
        have hcont := (F.continuousOn_node (F.ends e b)).mono
          (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
        have hop := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball hcont hinj
        refine hnode.of_leftInverse ((F.injOn_node _).leftInvOn_invFunOn
          (ball_subset_closedBall hPball.self_of_nhds.2)) ?_ ?_
        · exact eventually_of_mem (hop.mem_nhds ⟨_, hPball.self_of_nhds.2, rfl⟩) fun y hy =>
            (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) (F.continuousOn_node _)
              (F.injOn_node _)).continuousAt (mem_of_superset (hop.mem_nhds hy)
                (image_mono ball_subset_closedBall))
        · exact eventually_of_mem (hop.mem_nhds ⟨_, hPball.self_of_nhds.2, rfl⟩) fun y hy =>
            invFunOn_eq (image_mono ball_subset_closedBall hy)
      refine (IsOrientationPreservingAt.comp (g := F.node (F.ends e b) ∘ P)
        (by simpa using hk) (hstrip.congr hPev)).congr ?_
      filter_upwards [hPball] with z hz
      exact (F.injOn_node _).leftInvOn_invFunOn (ball_subset_closedBall hz.2)
    -- with the angle decreasing it is reversing
    have hrev := isOrientationPreservingAt_polar (η := fun y => θ (-y)) (lo := -1) (hi := 1)
      (hθc.comp continuous_neg.continuousOn fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (fun x hx y hy hxy => hanti ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy))
      (p := conj q) (by norm_num [q]) (by norm_num [q])
    have hrev' : IsOrientationPreservingAt (P ∘ conj) (conj q) := by
      refine hrev.congr (Eventually.of_forall fun z => ?_)
      simp [P]
    exact Complex.not_isOrientationPreservingAt_conj hP
      (isOrientationPreservingAt_comp_conj_iff.1 hrev')
  refine ⟨θ, hθc, hmono, lt_of_not_ge fun hge => ?_, hθ⟩
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc (by norm_num) hθc
    (⟨by linarith [Real.two_pi_pos], hge⟩ : θ (-1) + 2 * π ∈ Icc (θ (-1)) (θ 1))
  have h1 : u a = u (-1) := by
    rw [← hθ a ha, ← hθ _ (left_mem_Icc.2 (by norm_num)), he]
    exact periodic_circleMap 0 1 _
  rw [hui ha (left_mem_Icc.2 (by norm_num)) h1] at he
  linarith [Real.two_pi_pos]

/-- The conjugate figure, with the nodes turned and the bands flipped back. -/
def mirror (F : RibbonFigure ℂ N B) : RibbonFigure ℂ N B :=
  ((F.map conj Complex.continuous_conj.continuousOn (starRingEnd ℂ).injective.injOn).turnNodes
    fun _ => true).flip fun _ => true

theorem mirror_ends (F : RibbonFigure ℂ N B) : F.mirror.ends = F.ends := rfl

theorem mirror_endPoint (F : RibbonFigure ℂ N B) (e : B) (b : Bool) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) : F.mirror.endPoint e b a = conj (F.endPoint e b (-a)) := by
  have ha' : -a ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  rw [mirror, flip_endPoint, turnNodes_endPoint (by simpa using ha'), map_endPoint _ _
    (by simpa using ha')]
  simp [conjIf]

theorem Positive.mirror (hF : F.Positive) : F.mirror.Positive := by
  refine ⟨fun n z hz => ?_, fun e z hz => ?_⟩
  · have h := (isOrientationPreservingAt_conj_iff Complex.conjCLE).2 (hF.1 n (conj z)
      (by simpa using hz))
    simp only [Complex.conjCLE_apply, Complex.conj_conj] at h
    refine h.congr (Eventually.of_forall fun w => ?_)
    simp [RibbonFigure.mirror, conjIf, conjCLE_symm_apply]
  · have h := (isOrientationPreservingAt_conj_iff Complex.conjCLE).2 (hF.2 e (conj z)
      (by
        obtain ⟨h1, h2, h3⟩ := hz
        exact ⟨by simpa using h1, by simp; linarith, by simp; linarith⟩))
    simp only [Complex.conjCLE_apply, Complex.conj_conj] at h
    refine h.congr (Eventually.of_forall fun w => ?_)
    simp [RibbonFigure.mirror, bandFlip, conjCLE_symm_apply]

end RibbonFigure

end Canon.ShadowRow

end
