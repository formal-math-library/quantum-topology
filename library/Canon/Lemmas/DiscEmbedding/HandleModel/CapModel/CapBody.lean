/-
The embedded collared body of one child of a cap.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.CollarMap
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Fronts
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.RawMeet
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.RiseMeet

/-!
# The model of one child of a cap

The rest of a twisted handle and the sweep of its face to the front of the corner are taken by
the shear, and continued by the rise to the socket.  Since what is sheared stays behind the
plane and in the strip, this is an embedding of the collared body.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.mem_strip_of_shear_eq_circle`: the sheared shadow in a
  thin tube.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_capBody`: the embedding.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

namespace CapModel

/-- The place in the square of a fibre of the child, read with the reflection `r`. -/
def riseSquare (r : Bool) (b : ℂ) : ℝ × ℝ := (b.im, (if r then 1 else -1) * b.re)

theorem continuous_riseSquare (r : Bool) : Continuous (riseSquare r) := by
  unfold riseSquare
  fun_prop

theorem riseSquare_mem (r : Bool) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    riseSquare r b ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  refine ⟨abs_le.1 ((abs_im_le_norm b).trans hb), abs_le.1 ?_⟩
  rw [riseSquare, abs_mul, show |(if r then (1 : ℝ) else -1)| = 1 by cases r <;> simp, one_mul]
  exact (abs_re_le_norm b).trans hb

theorem riseSquare_injective (r : Bool) : Injective (riseSquare r) := fun b b' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Complex.ext (mul_left_cancel₀ (by cases r <;> norm_num) h2) h1

theorem socketParam_pi_eq : socketParam Real.pi = socketParam (-Real.pi) + 1 := by
  rw [socketParam_pi, socketParam_neg_pi]
  norm_num

end CapModel

open CapModel StageHandle

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq pq' : (ι × ℂ) × (ι × ℂ)}
  {w η X₀ k R e : ℝ}

/-- The shadow is behind the plane in the tubes, as `P.exists_shadow_behind` gives. -/
def IsBehind (R e X₀ : ℝ) : Prop :=
  ∀ pq ∈ C.pairs, ∀ pq' ∈ C.pairs, ∀ y, P.IsShadowed e X₀ y → ∀ s h X Y : ℝ,
    |h| ≤ R → |X| ≤ R → |Y| ≤ R →
    P.quadrant pq' y = P.loop pq ((s : ℂ) + (h : ℂ) * I,
      cornerPhase * ((X : ℂ) + (Y : ℂ) * I)) →
    pq' = pq ∧ X ≤ X₀ ∧ |h| ≤ 12 * e ∧ |Y| ≤ 12 * e

/-- **The sheared shadow in a thin tube** is behind the plane, in the strip. -/
theorem mem_strip_of_shear_eq_circle {H : M → M} (hH : P.IsShearing H R pq) (hi : Injective H)
    (hb : P.IsBehind R e X₀) (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs) (hw : 0 < w) (he : 0 ≤ e)
    (h16 : 16 * e ≤ X₀) {y : (ℝ × ℝ) × ℂ} (hy : P.IsShadowed e X₀ y) {p : ℂ × ℂ}
    (h1 : w * |p.1.im| ≤ R) (h2 : w * ‖p.2‖ ≤ R / 2)
    (heq : H (P.quadrant pq' y) = P.circle w pq p) :
    pq' = pq ∧ (circleFibre w p.2).re ≤ X₀ ∧ |(circleFibre w p.2).im| ≤ 2 * X₀ := by
  obtain ⟨X, Y, hX, hY, hv, hyl⟩ := hH.exists_eq_loop P hi hw h1 h2 heq
  obtain ⟨rfl, g1, -, g3⟩ := hb pq h pq' h' y hy _ _ X Y
    ((abs_bandOffset_le hw _).trans h1) hX hY hyl
  refine ⟨rfl, by simpa [hv] using g1, ?_⟩
  rw [hv]
  show |Y - max X 0| ≤ 2 * X₀
  obtain ⟨y1, y2⟩ := abs_le.1 g3
  have : max X 0 ≤ X₀ := max_le g1 (by linarith)
  rw [abs_le]
  constructor <;> linarith [le_max_right X 0]

/-- **The embedded collared body of a child.** -/
theorem exists_capBody {H : M ≃ₜ M} (hH : P.IsShearing H R pq) (hb : P.IsBehind R e X₀)
    (h : pq ∈ C.pairs) (r : Bool) (htube : IsTube J circlePeriods (P.circle w pq))
    (hrise : RiseSizes w η X₀ k (2 * X₀)) (hwR : 4 * (w * η) ≤ R) (hRt : 8 * R ≤ P.scale)
    (hrow : P.RowsIn (2 * R)) (he : 0 < e) (h6 : 6 * e ≤ R) (h16 : 16 * e ≤ X₀) (hXR : X₀ ≤ R)
    {F : ℝ → ℝ → ℂ → M}
    (hFc : ContinuousOn (fun p : ℝ × ℝ × ℂ => F p.1 p.2.1 p.2.2)
      (Icc 0 3 ×ˢ (Icc (-Real.pi) Real.pi ×ˢ closedBall 0 1)))
    (hFends : ∀ u ∈ Icc (0 : ℝ) 3, ∀ b : ℂ, ‖b‖ ≤ 1 → F u (-Real.pi) b = F u Real.pi b)
    (hF0 : ∀ a, ∀ b : ℂ, ‖b‖ ≤ 1 → F 0 a b = P.rowPlumbing pq e r
      (levelPlace (rowSense (C.sign pq) r) (levelKink (rowSense (C.sign pq) r) (loopPoint a, b))))
    (hF3 : ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 → F 3 a b = P.loop pq
      ((socketParam a : ℂ) + ((k * b.im : ℝ) : ℂ) * I,
        cornerPhase * ((X₀ : ℂ) + ((k * ((if r then 1 else -1) * b.re) : ℝ) : ℂ) * I)))
    (hFi : ∀ u ∈ Icc (0 : ℝ) 3, ∀ u' ∈ Icc (0 : ℝ) 3, ∀ a ∈ Icc (-Real.pi) Real.pi,
      ∀ a' ∈ Icc (-Real.pi) Real.pi, ∀ b b' : ℂ, ‖b‖ ≤ 1 → ‖b'‖ ≤ 1 →
        F u a b = F u' a' b' → u = u' ∧ loopPoint a = loopPoint a' ∧ b = b')
    (hFbody : ∀ u ∈ Icc (0 : ℝ) 3, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
      ∀ z ∈ levelBody (rowSense (C.sign pq) r),
        F u a b = P.rowPlumbing pq e r (levelPlace (rowSense (C.sign pq) r) z) → u = 0)
    (hFsh : ∀ u ∈ Icc (0 : ℝ) 3, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
      ∃ y, P.IsShadowed e X₀ y ∧ F u a b = P.quadrant pq y) :
    ∃ B : ℂ × ℂ → M, ContinuousOn B (collaredBody (rowSense (C.sign pq) r)) ∧
      InjOn B (collaredBody (rowSense (C.sign pq) r)) ∧
      (∀ z ∈ levelBody (rowSense (C.sign pq) r),
        B z = H (P.rowPlumbing pq e r (levelPlace (rowSense (C.sign pq) r) z))) ∧
      ∀ q ∈ capCollar,
        (q.1 ≤ 3 → B (levelKink (rowSense (C.sign pq) r) (collarPlace q)) =
          H (F q.1 q.2.1 q.2.2)) ∧
        (3 ≤ q.1 → B (levelKink (rowSense (C.sign pq) r) (collarPlace q)) =
          P.risePoint w η X₀ k pq (socketParam q.2.1) (q.1 - 3) (riseSquare r q.2.2)) := by
  classical
  set n := rowSense (C.sign pq) r
  have hn : n = 1 ∨ n = -1 := rowSense_eq _ _
  have hw := hrise.width_pos
  have hη := hrise.level_pos
  have hR : 0 ≤ R := by linarith
  set β : ℂ × ℂ → M := fun z => H (P.rowPlumbing pq e r (levelPlace n z)) with hβ
  have hK := P.isPlumbed_rowPlumbing he (h6.trans (by linarith : R ≤ 2 * R))
    (by linarith [P.scale_pos.1]) hrow h r
  have hβc : ContinuousOn β (levelBody n) :=
    H.continuous.comp_continuousOn (continuousOn_comp_levelPlace hn hK)
  have hβi : InjOn β (levelBody n) := H.injective.comp_injOn (injOn_comp_levelPlace hn hK)
  let G : ℝ × ℝ × ℂ → M := fun q => if q.1 ≤ 3 then H (F q.1 q.2.1 q.2.2) else
    P.risePoint w η X₀ k pq (socketParam q.2.1) (q.1 - 3) (riseSquare r q.2.2)
  have hmeet3 : ∀ q ∈ capCollar, q.1 = 3 → H (F q.1 q.2.1 q.2.2) =
      P.risePoint w η X₀ k pq (socketParam q.2.1) (q.1 - 3) (riseSquare r q.2.2) := by
    rintro ⟨t, a, b⟩ ⟨-, ha, hb'⟩ (rfl : t = 3)
    have hb := mem_closedBall_zero_iff.1 hb'
    dsimp only
    rw [hF3 a ha b hb, sub_self, P.risePoint_zero hrise _ (riseSquare_mem r hb)]
    have hk : ∀ x : ℝ, |x| ≤ 1 → |k * x| ≤ R := fun x hx => by
      rw [abs_mul, abs_of_pos hrise.side_pos]
      nlinarith [hrise.side_le, hrise.side_pos, hrise.narrow, abs_nonneg x, hrise.plane_pos]
    have hu := riseSquare_mem r hb
    set v : ℂ := ⟨X₀, k * ((if r then 1 else -1) * b.re)⟩
    rw [show (X₀ : ℂ) + ((k * ((if r then 1 else -1) * b.re) : ℝ) : ℂ) * I = v from
        Complex.ext (by simp [v]) (by simp [v]),
      hH _ _ v (hk _ ((abs_im_le_norm b).trans hb))
        (show |X₀| ≤ R by rw [abs_of_pos hrise.plane_pos]; exact hXR)
        ((hk _ (abs_le.2 hu.2)).trans (by linarith))]
    show P.loop pq (_, cornerPhase * ⟨X₀, k * ((if r then 1 else -1) * b.re) - max X₀ 0⟩) = _
    rw [max_eq_left hrise.plane_pos.le]
    rfl
  have hGlow : ∀ q ∈ capCollar, q.1 ≤ 3 → G q = H (F q.1 q.2.1 q.2.2) :=
    fun q _ h3 => if_pos h3
  have hGhigh : ∀ q ∈ capCollar, 3 ≤ q.1 → G q =
      P.risePoint w η X₀ k pq (socketParam q.2.1) (q.1 - 3) (riseSquare r q.2.2) :=
    fun q hq h3 => by
      rcases h3.eq_or_lt with e3 | e3
      · rw [hGlow q hq e3.symm.le]
        exact hmeet3 q hq e3.symm
      · exact if_neg (not_le.2 e3)
  -- the rise is off what is sheared
  have hne : ∀ q ∈ capCollar, 3 < q.1 → ∀ {pq'}, pq' ∈ C.pairs → ∀ y, P.IsShadowed e X₀ y →
      P.risePoint w η X₀ k pq (socketParam q.2.1) (q.1 - 3) (riseSquare r q.2.2) ≠
        H (P.quadrant pq' y) := by
    intro q hq h3 pq' h' y hy heq
    have hu := riseSquare_mem r (mem_closedBall_zero_iff.1 hq.2.2)
    have hl : q.1 - 3 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hq.1.2]⟩
    obtain ⟨n1, n2⟩ := hrise.norm_socketRise_le ⟨hl.1.le, hl.2⟩ hu
    obtain ⟨-, g1, g2⟩ := P.mem_strip_of_shear_eq_circle hH H.injective hb h h' hw he.le h16 hy
      (p := (⟨socketParam q.2.1, (socketRise w η X₀ k (q.1 - 3) (riseSquare r q.2.2)).1⟩,
        (socketRise w η X₀ k (q.1 - 3) (riseSquare r q.2.2)).2))
      (show w * |_| ≤ R by
        linarith [mul_le_mul_of_nonneg_left n1 hw.le, mul_pos hw hη])
      (show w * ‖_‖ ≤ R / 2 by linarith [mul_le_mul_of_nonneg_left n2 hw.le]) heq.symm
    exact hrise.circleFibre_socketRise_ne hl hu g1 g2 rfl
  have hG : ContinuousOn G capCollar := by
    have hT : capCollar = capCollar ∩ {q | q.1 ≤ 3} ∪ capCollar ∩ {q | 3 ≤ q.1} := by
      rw [← inter_union_distrib_left, show {q : ℝ × ℝ × ℂ | q.1 ≤ 3} ∪ {q | 3 ≤ q.1} = univ from
        eq_univ_of_forall fun q => le_total q.1 3, inter_univ]
    have hcl : IsClosed capCollar :=
      isClosed_Icc.prod (isClosed_Icc.prod isClosed_closedBall)
    rw [hT]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.congr ?_ fun q hq => hGlow q hq.1 hq.2)
      (ContinuousOn.congr ?_ fun q hq => hGhigh q hq.1 hq.2)
      (hcl.inter (isClosed_le continuous_fst continuous_const))
      (hcl.inter (isClosed_le continuous_const continuous_fst))
    · exact H.continuous.comp_continuousOn
        (hFc.mono fun q hq => ⟨⟨hq.1.1.1, hq.2⟩, hq.1.2⟩)
    · have hs : ContinuousOn (fun q : ℝ × ℝ × ℂ => socketParam q.2.1)
          (capCollar ∩ {q | 3 ≤ q.1}) :=
        continuousOn_socketParam.comp (continuous_fst.comp continuous_snd).continuousOn
          fun q hq => hq.1.2.1
      have hr := (continuousOn_socketRise hrise).comp
        (f := fun q : ℝ × ℝ × ℂ => (q.1 - 3, riseSquare r q.2.2))
        ((continuous_fst.sub continuous_const).prodMk
          ((continuous_riseSquare r).comp (continuous_snd.comp continuous_snd))).continuousOn
        (fun q (hq : q ∈ capCollar ∩ {q | 3 ≤ q.1}) =>
          ⟨mem_univ _, riseSquare_mem r (mem_closedBall_zero_iff.1 hq.1.2.2)⟩)
      refine htube.contMDiff.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ hr.snd)
      refine ((continuous_ofReal.comp_continuousOn hs).add
        ((continuous_ofReal.comp_continuousOn hr.fst).mul continuousOn_const
          (g := fun _ => I))).congr fun q _ => ?_
      exact Complex.ext (by simp) (by simp)
  have hGi : ∀ q ∈ capCollar, ∀ q' ∈ capCollar, G q = G q' → collarPlace q = collarPlace q' := by
    have key : ∀ {q q' : ℝ × ℝ × ℂ}, q.1 = q'.1 → loopPoint q.2.1 = loopPoint q'.2.1 →
        q.2.2 = q'.2.2 → collarPlace q = collarPlace q' := fun h1 h2 h3 => by
      rw [collarPlace, collarPlace, h1, h2, h3]
    rintro ⟨t, a, b⟩ hq ⟨t', a', b'⟩ hq' he'
    obtain ⟨ht, ha, hb'⟩ := id hq
    obtain ⟨ht', ha', hb''⟩ := id hq'
    have hbn := mem_closedBall_zero_iff.1 hb'
    have hbn' := mem_closedBall_zero_iff.1 hb''
    rcases le_or_gt t 3 with h3 | h3 <;> rcases le_or_gt t' 3 with h3' | h3'
    · rw [hGlow _ hq h3, hGlow _ hq' h3'] at he'
      obtain ⟨e1, e2, e3⟩ := hFi t ⟨ht.1, h3⟩ t' ⟨ht'.1, h3'⟩ a ha a' ha' b b' hbn hbn'
        (H.injective he')
      exact key e1 e2 e3
    · rw [hGlow _ hq h3, hGhigh _ hq' h3'.le] at he'
      obtain ⟨y, hy, hFy⟩ := hFsh t ⟨ht.1, h3⟩ a ha b hbn
      rw [hFy] at he'
      exact absurd he'.symm (hne _ hq' h3' h y hy)
    · rw [hGhigh _ hq h3.le, hGlow _ hq' h3'] at he'
      obtain ⟨y, hy, hFy⟩ := hFsh t' ⟨ht'.1, h3'⟩ a' ha' b' hbn'
      rw [hFy] at he'
      exact absurd he' (hne _ hq h3 h y hy)
    · rw [hGhigh _ hq h3.le, hGhigh _ hq' h3'.le] at he'
      obtain ⟨e2, hs⟩ := (htube.eq_iff _ _).1 he'
      obtain ⟨m, hm⟩ := mem_circlePeriods.1 hs
      have hre := congrArg Complex.re hm
      have him := congrArg Complex.im hm
      simp only [intCast_re, intCast_im, Complex.sub_re, Complex.sub_im] at hre him
      have hsq := socketRise_injOn hrise
        (show (t - 3, riseSquare r b) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from
          ⟨⟨by linarith, by linarith [ht.2]⟩, riseSquare_mem r hbn⟩)
        (show (t' - 3, riseSquare r b') ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from
          ⟨⟨by linarith, by linarith [ht'.2]⟩, riseSquare_mem r hbn'⟩)
        (Prod.ext (by dsimp only; linarith) e2)
      obtain ⟨el, eb⟩ := Prod.ext_iff.1 hsq
      have hexp : exp ((2 * Real.pi * socketParam a : ℝ) * I) =
          exp ((2 * Real.pi * socketParam a' : ℝ) * I) := by
        rw [exp_eq_exp_iff_exists_int]
        refine ⟨-m, ?_⟩
        rw [show socketParam a = socketParam a' - (m : ℝ) by linarith]
        push_cast
        ring
      have hl : loopPoint a = loopPoint a' := by
        rw [loopPoint_eq, loopPoint_eq]
        congr 2
        exact exp_eq_of_ends (f := fun x => x / (2 * Real.pi))
          (by field_simp [Real.pi_ne_zero]; ring)
          (eq_or_ends_of_exp_eq strictMonoOn_socketParam socketParam_pi_eq ha ha' hexp)
      exact key (by linarith [el]) hl (riseSquare_injective r eb)
  suffices hsuff : (∀ t ∈ Icc (0 : ℝ) 4, ∀ b ∈ closedBall (0 : ℂ) 1,
      G (t, -Real.pi, b) = G (t, Real.pi, b)) ∧
      (∀ q ∈ capCollar, q.1 = 0 → G q = β (levelKink n (collarPlace q))) ∧
      ∀ q ∈ capCollar, ∀ z ∈ levelBody n, G q = β z → q.1 = 0 by
    obtain ⟨B, hBc, hBi, hBβ, hBG⟩ :=
      exists_collarMap hn hβc hβi hG hsuff.1 hsuff.2.1 hGi hsuff.2.2
    exact ⟨B, hBc, hBi, hBβ, fun q hq => ⟨fun h3 => (hBG q hq).trans (hGlow q hq h3),
      fun h3 => (hBG q hq).trans (hGhigh q hq h3)⟩⟩
  refine ⟨fun t ht b hb => ?_, fun q hq h0 => ?_, fun q hq z hz he' => ?_⟩
  · have hπ := Real.pi_pos
    have hl : (t, -Real.pi, b) ∈ capCollar := ⟨ht, ⟨le_rfl, by linarith⟩, hb⟩
    have hr' : (t, Real.pi, b) ∈ capCollar := ⟨ht, ⟨by linarith, le_rfl⟩, hb⟩
    rcases le_or_gt t 3 with h3 | h3
    · rw [hGlow _ hl h3, hGlow _ hr' h3, hFends t ⟨ht.1, h3⟩ b (mem_closedBall_zero_iff.1 hb)]
    · rw [hGhigh _ hl h3.le, hGhigh _ hr' h3.le]
      refine (htube.eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨1, ?_⟩⟩
      rw [socketParam_pi_eq]
      exact Complex.ext (by simp) (by simp)
  · rw [hGlow q hq (by linarith), h0, hF0 _ _ (mem_closedBall_zero_iff.1 hq.2.2)]
    simp [hβ, collarPlace, h0]
  · rcases le_or_gt q.1 3 with h3 | h3
    · rw [hGlow q hq h3] at he'
      exact hFbody _ ⟨hq.1.1, h3⟩ _ hq.2.1 _ (mem_closedBall_zero_iff.1 hq.2.2) z hz
        (H.injective he')
    · rw [hGhigh q hq h3.le] at he'
      obtain ⟨y, hy, hyz⟩ := P.exists_shadowed_pushedBody he (by linarith) h16 (by linarith) h r
        hn (levelPush_mem (handle_bound hz.1).2) hz.2
      rw [hβ] at he'
      refine absurd ?_ (hne q hq h3 h y hy)
      rw [he', hyz]
      rfl

end PlumbedDiscs.CornerPlan

end DiscEmbedding
