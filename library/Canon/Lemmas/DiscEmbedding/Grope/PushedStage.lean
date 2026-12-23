/-
Small pushes of stages off the stages.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StageMeridian

/-!
# Pushed stages

Stages pushed a little in the imaginary fibre direction miss all stages: the pieces of a stage are
kept discs, tubes and punctured tori, which fit together in the pushed copies as they do in the
stage, as the tubes only move within their boxes.

## Main results

* `DiscEmbedding.TubedDiscs.eventually_pushed_notMem`: pushed stages miss all stages.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The norm of an imaginary number. -/
theorem norm_ofReal_mul_I (η : ℝ) : ‖(η : ℂ) * I‖ = |η| := by simp

/-- A point pushed in the imaginary direction is no real point. -/
theorem ofReal_add_mul_I_ne {η : ℝ} (hη : η ≠ 0) (s t : ℝ) : (s : ℂ) + η * I ≠ t := fun h => by
  simpa [hη] using congrArg Complex.im h

/-- Near a compact set of parameters the images of a small push miss a closed set which the
images of the points miss. -/
theorem eventually_forall_notMem {A P : Type*} [TopologicalSpace A] [TopologicalSpace P]
    {K : Set A} (hK : IsCompact K) {U : Set P} (hU : IsOpen U) {g : P → M} (hg : ContinuousOn g U)
    {φ : A × ℝ → P} (hφ : Continuous φ) (hKU : ∀ a ∈ K, φ (a, 0) ∈ U)
    {Z : Set M} (hZ : IsClosed Z) (h : ∀ a ∈ K, g (φ (a, 0)) ∉ Z) :
    ∀ᶠ η : ℝ in 𝓝 0, ∀ a ∈ K, g (φ (a, η)) ∉ Z := by
  refine hK.eventually_forall_of_forall_eventually fun a ha => ?_
  have hg' : ContinuousAt g (φ (a, 0)) := hg.continuousAt (hU.mem_nhds (hKU a ha))
  have hc : ContinuousAt (fun q : ℝ × A => g (φ (q.2, q.1))) (0, a) :=
    hg'.comp_of_eq (f := fun q : ℝ × A => φ (q.2, q.1)) (by fun_prop) rfl
  exact hc.eventually_mem (hZ.isOpen_compl.mem_nhds (h a ha))

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι) {pq : (ι × ℂ) × (ι × ℂ)}

/-- A pushed kept point is no kept point. -/
theorem pushed_kept_ne_kept {i j : ι} {x y : ℂ} (hx : x ∈ T.kept i) (hy : y ∈ T.kept j) {η : ℝ}
    (hη : η ≠ 0) (hηr : |η| < T.tubeRadius) :
    T.toFun i (x, (η : ℂ) * I) ≠ T.toFun j (y, 0) := fun he => by
  obtain ⟨-, -, h⟩ | ⟨pq, h, ⟨hi, -, hxp, -⟩ | ⟨-, hj, hyp, -⟩⟩ :=
    PlumbedDiscs.eq_cases (T.kept_subset_closedBall i hx) (T.kept_subset_closedBall j hy)
      ((norm_ofReal_mul_I η).trans_lt (hηr.trans T.tubeRadius_lt_radius))
      (by simpa using T.radius_pos) he
  · simpa [hη] using congrArg Complex.im h
  · linarith [hx.2 pq h hi, T.tubeRadius_pos.1,
      show ‖x - pq.1.2‖ = 0 by simp [hxp, sheetFlip_zero]]
  · have hd : ‖y - pq.1.2‖ = |η| := by
      rw [hyp, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip, norm_ofReal_mul_I]
    linarith [hy.2 pq h hj]

/-- A pushed kept point is no point of a tube. -/
theorem pushed_kept_ne_tube (h : pq ∈ T.pairs) {i : ι} {x a : ℂ} {t η : ℝ} (hx : x ∈ T.kept i)
    (ha : ‖a‖ = T.tubeRadius) (ht : t ∈ Icc 0 T.height) (hη : η ≠ 0) (hηr : |η| < T.tubeRadius) :
    T.toFun i (x, (η : ℂ) * I) ≠ T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ)) := fun he => by
  have ha' : ‖a‖ < T.radius := ha ▸ T.tubeRadius_lt_radius
  have hη' : ‖(η : ℂ) * I‖ < T.radius :=
    (norm_ofReal_mul_I η).trans_lt (hηr.trans T.tubeRadius_lt_radius)
  obtain ⟨-, -, h0⟩ | ⟨pq', h', ⟨-, hj, -, hyp⟩ | ⟨-, hj, hyp, -⟩⟩ :=
    PlumbedDiscs.eq_cases (T.kept_subset_closedBall i hx)
      (PlumbedDiscs.add_mem_closedBall_fst h ha') hη' (T.norm_ofReal_lt_radius ht) he
  · simpa [hη] using congrArg Complex.im h0
  · exact PlumbedDiscs.false_of_norm_sub_lt h h' hj.symm (x := pq.1.2 + a) (by simpa)
      (by rw [hyp, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]; exact hη')
  · obtain rfl := PlumbedDiscs.eq_of_norm_sub_lt h h' hj.symm (x := pq.1.2 + a) (by simpa)
      (by rw [hyp, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]; exact hη')
    have : ‖a‖ = |η| := by
      rw [add_left_cancel hyp, PlumbedDiscs.norm_sheetFlip, norm_ofReal_mul_I]
    linarith

/-- A pushed tube point is no kept point. -/
theorem pushed_tube_ne_kept (h : pq ∈ T.pairs) {j : ι} {y a : ℂ} {t η : ℝ} (hy : y ∈ T.kept j)
    (ha : ‖a‖ = T.tubeRadius) (hη : η ≠ 0) (hηr : ‖(t : ℂ) + η * I‖ < T.radius) :
    T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ) + η * I) ≠ T.toFun j (y, 0) := fun he => by
  have ha' : ‖a‖ < T.radius := ha ▸ T.tubeRadius_lt_radius
  obtain ⟨-, -, h0⟩ | ⟨pq', h', ⟨hi, -, hxp, -⟩ | ⟨hi, -, -, hxp⟩⟩ :=
    PlumbedDiscs.eq_cases (PlumbedDiscs.add_mem_closedBall_fst h ha')
      (T.kept_subset_closedBall j hy) hηr (by simpa using T.radius_pos) he
  · exact ofReal_add_mul_I_ne hη t 0 (by simpa using h0)
  · rw [sheetFlip_zero, add_zero] at hxp
    obtain rfl := PlumbedDiscs.eq_of_norm_sub_lt h h' hi.symm (x := pq.1.2 + a) (by simpa)
      (by simpa [hxp] using T.radius_pos)
    linarith [T.tubeRadius_pos.1, show ‖a‖ = 0 by simp [add_eq_left.1 hxp]]
  · rw [sheetFlip_zero, add_zero] at hxp
    exact PlumbedDiscs.false_of_norm_sub_lt h h' hi.symm (x := pq.1.2 + a) (by simpa)
      (by simpa [hxp] using T.radius_pos)

/-- The points of a torus near the top of its tube. -/
theorem tube_eq_torus (h : pq ∈ T.pairs) {a : ℂ} (ha : ‖a‖ ≤ T.tubeRadius) {b : ℂ}
    (hb : ‖b - T.height‖ ≤ T.tubeRadius) :
    T.toFun pq.1.1 (pq.1.2 + a, b) = T.torus pq (a, b - T.height) := by
  rw [T.torus_eq pq h a _ ha hb, add_sub_cancel]

/-- **Pushed stages miss all stages.** -/
theorem eventually_pushed_notMem [T2Space M] [Finite ι] :
    ∀ᶠ η : ℝ in 𝓝[≠] 0,
      (∀ i, ∀ x ∈ T.kept i, T.toFun i (x, (η : ℂ) * I) ∉ ⋃ j, T.stage j) ∧
      ∀ pq ∈ T.pairs,
        (∀ a : ℂ, ∀ t ∈ Icc 0 T.height, ‖a‖ = T.tubeRadius →
          T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ) + η * I) ∉ ⋃ j, T.stage j) ∧
        ∀ z ∈ puncturedPlane T.tubeRadius, T.torus pq (z, (η : ℂ) * I) ∉ ⋃ j, T.stage j := by
  classical
  have hr := T.tubeRadius_pos.1
  set H := T.height - T.tubeRadius / 2 with hH
  have hU : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius) := isOpen_ball.prod isOpen_ball
  have htd : ∀ q ∈ T.pairs, ∀ k : ℂ × ℝ, k ∈ T.tubeDomain →
      (q.1.2 + k.1, (k.2 : ℂ) + ((0 : ℝ) : ℂ) * I) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius :=
    fun q hq k hk => T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst hq
      ((mem_sphere_zero_iff_norm.1 hk.1).trans_lt T.tubeRadius_lt_radius))
      (by simpa using T.norm_ofReal_lt_radius hk.2)
  have htmem : ∀ q ∈ T.pairs, ∀ k ∈ T.tubeDomain,
      T.toFun q.1.1 (q.1.2 + k.1, (k.2 : ℂ) + ((0 : ℝ) : ℂ) * I) ∈ T.tube q := fun q hq k hk => by
    rw [T.tube_eq]; exact ⟨k, hk, by simp [tubePoint]⟩
  have hkd : ∀ i, ∀ x ∈ T.kept i,
      (x, ((0 : ℝ) : ℂ) * I) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius := fun i x hx =>
    T.mk_mem_domain (T.kept_subset_closedBall i hx) (by simpa using T.radius_pos)
  have htub : IsCompact T.tubeDomain := (isCompact_sphere 0 _).prod isCompact_Icc
  have hsq : IsCompact (T.squareAbout 0) := T.isCompact_squareAbout 0
  have hlow : IsCompact (T.tubeDomain ∩ {k | k.2 ≤ H}) :=
    htub.inter_right (isClosed_le continuous_snd continuous_const)
  have hφk : Continuous fun p : ℂ × ℝ => (p.1, (p.2 : ℂ) * I) := by fun_prop
  -- pieces which are apart stay apart
  have h1 : ∀ᶠ η : ℝ in 𝓝 0, ∀ i, ∀ q ∈ T.pairs, ∀ x ∈ T.kept i,
      T.toFun i (x, (η : ℂ) * I) ∉ T.punctured q :=
    eventually_all.2 fun i => (eventually_all_finset T.pairs).2 fun q hq =>
      eventually_forall_notMem (T.isCompact_kept i) hU (T.continuousOn_toFun i) hφk (hkd i)
        (T.isCompact_punctured hq).isClosed fun x hx ⟨z, hz, he⟩ =>
          T.kept_ne_punctured hq hx hz (by simpa using he.symm)
  have h2 : ∀ᶠ η : ℝ in 𝓝 0, ∀ p ∈ T.pairs, ∀ q ∈ T.pairs,
      ∀ k ∈ (if p = q then T.tubeDomain ∩ {k | k.2 ≤ H} else T.tubeDomain),
        T.toFun p.1.1 (p.1.2 + k.1, (k.2 : ℂ) + (η : ℂ) * I) ∉ T.punctured q := by
    refine (eventually_all_finset T.pairs).2 fun p hp =>
      (eventually_all_finset T.pairs).2 fun q hq => ?_
    refine eventually_forall_notMem (φ := fun k : (ℂ × ℝ) × ℝ =>
        (p.1.2 + k.1.1, (k.1.2 : ℂ) + (k.2 : ℂ) * I)) (by split <;> assumption) hU
      (T.continuousOn_toFun _) (by fun_prop) (fun k hk => htd p hp k ?_)
      (T.isCompact_punctured hq).isClosed fun k hk hmem => ?_
    · split at hk
      exacts [hk.1, hk]
    · split at hk
      · next e =>
        subst e
        obtain ⟨z, -, he⟩ := hmem
        obtain ⟨-, ht, -⟩ := T.torus_mem_tube p hp p hp z k.1 k.2 hk.1.2
          (mem_sphere_zero_iff_norm.1 hk.1.1).le (by simpa using he)
        linarith [show k.2 ≤ H from hk.2]
      · next e =>
        exact e (T.eq_of_mem_tube_or_punctured hp hq (Or.inl (htmem p hp k hk)) (Or.inr hmem))
  have h3 : ∀ᶠ η : ℝ in 𝓝 0, ∀ p ∈ T.pairs, ∀ z ∈ T.squareAbout 0,
      (∀ j, T.torus p (z, (η : ℂ) * I) ∉ T.keptImage j) ∧ ∀ q ∈ T.pairs,
        (p ≠ q → T.torus p (z, (η : ℂ) * I) ∉ T.punctured q ∪ T.tube q) ∧
        T.torus p (z, (η : ℂ) * I) ∉ T.tubePoint p '' (T.tubeDomain ∩ {k | k.2 ≤ H}) := by
    refine (eventually_all_finset T.pairs).2 fun p hp => ?_
    have hev : ∀ {Z : Set M}, IsClosed Z → (∀ z ∈ T.squareAbout 0, T.torus p (z, 0) ∉ Z) →
        ∀ᶠ η : ℝ in 𝓝 0, ∀ z ∈ T.squareAbout 0, T.torus p (z, (η : ℂ) * I) ∉ Z := fun hZ h =>
      eventually_forall_notMem hsq isOpen_univ
        (T.isTube_torus p hp).contMDiff.continuous.continuousOn
        hφk (fun _ _ => mem_univ _) hZ fun z hz => by simpa using h z hz
    refine ((eventually_all.2 fun j => hev ((T.isCompact_kept j).image_of_continuousOn
      (T.continuousOn_kept j)).isClosed fun z hz ⟨x, hx, he⟩ =>
        T.kept_ne_punctured hp hx hz.1 he).and ((eventually_all_finset T.pairs).2 fun q hq =>
      (eventually_all.2 fun hne => hev
        ((T.isCompact_punctured hq).union (T.isCompact_tube hq)).isClosed
        fun z hz hmem => hne (T.eq_of_mem_tube_or_punctured hp hq (Or.inr ⟨z, hz.1, rfl⟩)
          hmem.symm)).and
      (hev (hlow.image_of_continuousOn
        ((T.continuousOn_tubePoint hp).mono inter_subset_left)).isClosed
        fun z hz ⟨k, hk, he⟩ => ?_))).mono fun η h z hz =>
          ⟨fun j => h.1 j z hz, fun q hq => ⟨fun hne => (h.2 q hq).1 hne z hz, (h.2 q hq).2 z hz⟩⟩
    obtain ⟨-, ht, -⟩ := T.torus_mem_tube p hp p hp z k.1 k.2 hk.1.2
      (mem_sphere_zero_iff_norm.1 hk.1.1).le he.symm
    linarith [show k.2 ≤ H from hk.2]
  have hsmall : ∀ᶠ η : ℝ in 𝓝 0, |η| < T.tubeRadius / 4 ∧ |η| < T.radius - T.height :=
    (continuous_abs.tendsto' 0 0 abs_zero).eventually
      ((gt_mem_nhds (by positivity)).and (gt_mem_nhds (sub_pos.2 T.height_pos.2)))
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hsmall, nhdsWithin_le_nhds h1,
    nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3] with η (hη : η ≠ 0) hηs h1 h2 h3
  have hηr : |η| < T.tubeRadius := by linarith [hηs.1]
  have htop : ∀ t ∈ Icc 0 T.height, ¬ t ≤ H → ‖(t : ℂ) + (η : ℂ) * I - T.height‖ ≤ T.tubeRadius ∧
      ‖(t : ℂ) - T.height‖ ≤ T.tubeRadius := fun t ht hlt => by
    have h' : ‖(t : ℂ) - T.height‖ ≤ T.tubeRadius / 2 := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.2]
    refine ⟨?_, by linarith⟩
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by rw [norm_ofReal_mul_I]; linarith [hηs.1])
  refine ⟨fun i x hx hmem => ?_, fun p hp => ⟨fun a t ht ha hmem => ?_, fun z hz hmem => ?_⟩⟩
  · obtain ⟨j, y, hy, he⟩ | ⟨q, hq, hy | hy⟩ := T.mem_iUnion_stage_iff.1 hmem
    · exact T.pushed_kept_ne_kept hx hy hη hηr he.symm
    · obtain ⟨⟨b, t⟩, ⟨hb, ht⟩, he⟩ := hy
      exact T.pushed_kept_ne_tube hq hx (mem_sphere_zero_iff_norm.1 hb) ht hη hηr he.symm
    · exact h1 i q hq x hx hy
  · have hk : (a, t) ∈ T.tubeDomain := ⟨mem_sphere_zero_iff_norm.2 ha, ht⟩
    have hn : ‖(t : ℂ) + (η : ℂ) * I‖ < T.radius := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_ofReal_mul_I, norm_real, Real.norm_of_nonneg ht.1]
      linarith [ht.2, hηs.2]
    obtain ⟨j, y, hy, he⟩ | ⟨q, hq, hy | hy⟩ := T.mem_iUnion_stage_iff.1 hmem
    · exact T.pushed_tube_ne_kept hp hy ha hη hn he.symm
    · obtain ⟨⟨b, u⟩, ⟨hb, hu⟩, he⟩ := hy
      rw [mem_sphere_zero_iff_norm] at hb
      have hbr := hb.trans_lt T.tubeRadius_lt_radius
      have har := ha.trans_lt T.tubeRadius_lt_radius
      by_cases e : q = p
      · subst e
        have := (Prod.ext_iff.1 (PlumbedDiscs.injOn_box hp
          (mk_mem_prod (by simpa using hbr) (mem_ball_zero_iff.2 (T.norm_ofReal_lt_radius hu)))
          (mk_mem_prod (by simpa using har) (mem_ball_zero_iff.2 hn)) he)).2
        exact ofReal_add_mul_I_ne hη t u this.symm
      · exact PlumbedDiscs.box_ne_box hq hp e hbr (T.norm_ofReal_lt_radius hu) har hn he
    · by_cases e : p = q
      · subst e
        by_cases hl : t ≤ H
        · exact h2 p hp p hp (a, t) (by simp [hk, hl]) hy
        · obtain ⟨z, -, he⟩ := hy
          rw [T.tube_eq_torus hp ha.le (htop t ht hl).1] at he
          have := (((T.isTube_torus p hp).eq_iff _ _).1 he).1
          exact hη (by simpa using (congrArg Complex.im this).symm)
      · exact h2 p hp q hq (a, t) (by simp [hk, e]) hy
  · obtain ⟨z', hz', he'⟩ : T.torus p (z, 0) ∈ (fun z => T.torus p (z, 0)) '' T.squareAbout 0 :=
      (T.punctured_eq hp 0).subset ⟨z, hz, rfl⟩
    have hper : T.torus p (z, (η : ℂ) * I) = T.torus p (z', (η : ℂ) * I) :=
      ((T.isTube_torus p hp).eq_iff _ _).2 ⟨rfl, (((T.isTube_torus p hp).eq_iff _ _).1 he'.symm).2⟩
    rw [hper] at hmem
    obtain ⟨hK, hP⟩ := h3 p hp z' hz'
    obtain ⟨j, y, hy, he⟩ | ⟨q, hq, hy⟩ := T.mem_iUnion_stage_iff.1 hmem
    · exact hK j ⟨y, hy, he⟩
    · by_cases e : p = q
      · subst e
        rcases hy with hy | ⟨w, -, he⟩
        · rw [T.tube_eq] at hy
          obtain ⟨⟨b, u⟩, ⟨hb, hu⟩, he⟩ := hy
          by_cases hl : u ≤ H
          · exact (hP p hp).2 ⟨(b, u), ⟨⟨hb, hu⟩, hl⟩, he⟩
          · rw [tubePoint, T.tube_eq_torus hp (mem_sphere_zero_iff_norm.1 hb).le
              (htop u hu hl).2] at he
            have := (((T.isTube_torus p hp).eq_iff _ _).1 he).1
            exact hη (by simpa using (congrArg Complex.im this).symm)
        · have := (((T.isTube_torus p hp).eq_iff _ _).1 he).1
          exact hη (by simpa using (congrArg Complex.im this).symm)
      · exact (hP q hq).1 e hy.symm

end TubedDiscs

end DiscEmbedding
