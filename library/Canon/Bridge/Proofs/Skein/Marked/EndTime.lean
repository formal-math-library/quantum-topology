/-
A time function on the thickened surface which starts positively at the ends of given bands.
-/
import Canon.Bridge.Proofs.Skein.Marked.GoodPush
import Canon.Bridge.Proofs.Skein.Marked.Normals
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A time for pushing bands at their ends

Finitely many rectangles in `F × ℝ` meet the boundary exactly in their horizontal ends.  Those
which are tangent to the wall at one point of an end leave it either all upwards or all downwards.
Then a smooth function of `F × ℝ` vanishes at the ends and on a given compact subset of the
interior, is nonnegative on the rectangles, and grows along each of them with positive speed
from every point of its ends.

Near a point of an end such a function is the coordinate across the boundary plus a multiple of
the height difference, with the sign of the tangent rectangles; these are joined by bump
functions.

## Main results

* `Skein.MarkedBridge.heightVel_mul_pos_of_tangent`: two parametrised links with the same set near
  a point of an end where both are tangent to the wall leave it in the same direction.
* `Skein.MarkedBridge.exists_endTime`: the time function.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-! ### Derivatives along the rectangle -/

/-- The derivative of a function along the rectangle. -/
def alongVel (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderivWithin ℝ ψ bandRect p (1, 0)

theorem continuousOn_alongVel {ψ : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ bandRect) :
    ContinuousOn (alongVel ψ) bandRect :=
  (hψ.continuousOn_fderivWithin uniqueDiffOn_bandRect (by simp)).clm_apply continuousOn_const

theorem alongVel_congr_of_eventuallyEq {ψ ψ' : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (h : ψ =ᶠ[𝓝[bandRect] p] ψ') : alongVel ψ p = alongVel ψ' p := by
  simp only [alongVel, h.fderivWithin_eq (h.self_of_nhdsWithin hp)]

/-- On a segment from an end on which a function grows away from the end, its value is above its
value at the end. -/
theorem lt_of_alongVel_pos {ψ : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ bandRect) {e t s : ℝ}
    (he : e = 0 ∨ e = 1) (hp : ((t, s) : ℝ × ℝ) ∈ bandRect) (hte : t ≠ e)
    (h : ∀ t' ∈ uIcc e t, 0 < (1 - 2 * e) * alongVel ψ (t', s)) : ψ (e, s) < ψ (t, s) := by
  have hmem : ∀ t' ∈ uIcc e t, ((t', s) : ℝ × ℝ) ∈ bandRect := fun t' ht' =>
    ⟨(convex_Icc 0 1).ordConnected.uIcc_subset (by rcases he with rfl | rfl <;> simp) hp.1 ht',
      hp.2⟩
  set f : ℝ → ℝ := fun t' => (1 - 2 * e) * ψ (t', s) with hf
  have hd : ∀ t' ∈ uIcc e t,
      HasDerivWithinAt f ((1 - 2 * e) * alongVel ψ (t', s)) (uIcc e t) t' := by
    intro t' ht'
    have hl : HasDerivWithinAt (fun x : ℝ => ((x, s) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) (uIcc e t) t' :=
      ((hasDerivAt_id t').prodMk (hasDerivAt_const t' s)).hasDerivWithinAt
    exact (((hψ.differentiableOn (by simp)) _ (hmem t' ht')).hasFDerivWithinAt.comp_hasDerivWithinAt
      t' hl hmem).const_mul _
  have hmono : StrictMonoOn f (uIcc e t) := by
    refine strictMonoOn_of_deriv_pos (convex_uIcc e t)
      (fun x hx => (hd x hx).continuousWithinAt) fun x hx => ?_
    rw [((hd x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.1 hx)).deriv]
    exact h x (interior_subset hx)
  rcases he with rfl | rfl
  · have := hmono left_mem_uIcc right_mem_uIcc (lt_of_le_of_ne hp.1.1 (Ne.symm hte))
    simpa [hf] using this
  · have := hmono right_mem_uIcc left_mem_uIcc (lt_of_le_of_ne hp.1.2 hte)
    simp only [hf] at this
    linarith

/-- A function which grows away from all points of both ends does so uniformly near them. -/
theorem exists_pos_forall_alongVel_pos {ψ : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ bandRect)
    (h : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → 0 < (1 - 2 * p.1) * alongVel ψ p) :
    ∃ η > (0 : ℝ), η < 1 / 2 ∧ ∀ p ∈ bandRect,
      (p.1 ≤ η → 0 < alongVel ψ p) ∧ (1 - η ≤ p.1 → alongVel ψ p < 0) := by
  have key : ∀ e, e = 0 ∨ e = 1 → ∀ᶠ t in 𝓝 e, ∀ s ∈ Icc (-1 : ℝ) 1,
      ((t, s) : ℝ × ℝ) ∈ bandRect → 0 < (1 - 2 * e) * alongVel ψ (t, s) := by
    intro e he
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hes : ((e, s) : ℝ × ℝ) ∈ bandRect :=
      ⟨by rcases he with rfl | rfl <;> norm_num, hs⟩
    exact eventually_nhdsWithin_iff.1 ((continuousOn_const.mul (continuousOn_alongVel hψ)
      (e, s) hes).eventually (isOpen_Ioi.mem_nhds (h (e, s) hes he)))
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (key 0 (Or.inl rfl))
  obtain ⟨θ, hθ, hθ'⟩ := Metric.eventually_nhds_iff.1 (key 1 (Or.inr rfl))
  refine ⟨min (min η θ / 2) (1 / 4), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun p hp => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have := hη' (y := p.1) (by
      rw [dist_zero_right, Real.norm_of_nonneg hp.1.1]
      exact (ht.trans (min_le_left _ _)).trans_lt (by linarith [min_le_left η θ])) p.2 hp.2 hp
    simpa using this
  · have := hθ' (y := p.1) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hp.1.2])]
      linarith [min_le_left (min η θ / 2) (1 / 4), min_le_right η θ]) p.2 hp.2 hp
    simp only [show (1 - 2 * (1 : ℝ)) = -1 by norm_num, neg_one_mul, Left.neg_pos_iff] at this
    exact this

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The height along a rectangle. -/
theorem contDiffOn_height {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) :
    ContDiffOn ℝ ∞ (fun q => (g q).2) bandRect :=
  (contMDiff_snd.comp_contMDiffOn hg).contDiffOn

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of the height is the height of the velocity. -/
theorem alongVel_height {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    alongVel (fun q => (g q).2) p = (bandVel g p).2 := by
  have hu := (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
  have hc := mfderiv_comp_mfderivWithin p mdifferentiableAt_snd
    ((hg p hp).mdifferentiableWithinAt (by simp)) hu
  rw [mfderiv_snd] at hc
  rw [alongVel, ← mfderivWithin_eq_fderivWithin]
  exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T (1, 0)) hc

/-- Where a rectangle with horizontal ends is tangent to the wall at an end, its height moves. -/
theorem bandVel_snd_ne_zero {g : ℝ × ℝ → F × ℝ} (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) (he : p.1 = 0 ∨ p.1 = 1) (h : (bandVel g p).1 0 = 0) :
    (bandVel g p).2 ≠ 0 := by
  intro h2
  obtain ⟨a0, a2⟩ := bandAcross_end hg hh hp he
  have li := linearIndependent_bandVel_bandAcross hg hp
  have z := LinearIndependent.pair_iff.1 li ((bandAcross g p).1 1) (-(bandVel g p).1 1) (by
    refine Prod.ext (PiLp.ext fun i => ?_) (by simp [h2, a2])
    fin_cases i <;> simp [h, a0]
    ring)
  have h1 : (bandVel g p).1 1 = 0 := neg_eq_zero.1 z.2
  refine li.ne_zero 0 ?_
  show bandVel g p = 0
  refine Prod.ext (PiLp.ext fun i => ?_) h2
  fin_cases i
  exacts [h, h1]

variable [T2Space F] [CompactSpace F] {B : Set F} {n m n' m' : ℕ}

omit [CompactSpace F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Near an interior point of an end the set of a parametrised link consists of the points of a
neighbourhood of that point of the rectangle. -/
theorem eventually_exists_of_mem_bandSystemSet {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsBandSystem thickeningModel c a) {j : Fin m} {q : ℝ × ℝ}
    (hq : q ∈ bandRect) (he : q.1 = 0 ∨ q.1 = 1) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hqU : q ∈ U) :
    ∀ᶠ y in 𝓝 (a j q), y ∈ bandSystemSet c a → ∃ p ∈ bandRect, p ∈ U ∧ a j p = y := by
  obtain ⟨⟨hcs, hper, -, -, hci⟩, hs, -, hinj, hb, -⟩ := h
  have hrect : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hann : IsCompact (bandSet c) := by
    have e : bandSet c = ⋃ i, c i '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
      ext y
      simp only [bandSet, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, Prod.exists]
      refine exists_congr fun i => ⟨?_, ?_⟩
      · rintro ⟨s, t, ht, rfl⟩
        refine ⟨Int.fract s, t, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩
        have hp : Function.Periodic (fun x => c i (x, t)) 1 := fun x => hper i x t
        have := hp.sub_int_mul_eq ⌊s⌋ (x := s)
        rwa [mul_one] at this
      · rintro ⟨s, t, ⟨-, ht⟩, rfl⟩
        exact ⟨s, t, abs_le.2 ht, rfl⟩
    exact e ▸ isCompact_iUnion fun i =>
      (isCompact_Icc.prod isCompact_Icc).image (hcs i).continuous
  set R : Set (F × ℝ) := bandSet c ∪ (⋃ k, a k '' (bandRect ∩ {p | k = j → p ∉ U})) with hR
  have hRc : IsClosed R := by
    refine hann.isClosed.union (isClosed_iUnion_of_finite fun k => ?_)
    refine ((hrect.inter_right ?_).image_of_continuousOn
      ((hs k).continuousOn.mono inter_subset_left)).isClosed
    by_cases hk : k = j
    · simp only [hk, forall_const]
      exact hU.isClosed_compl
    · simp [hk]
  have hqR : a j q ∉ R := by
    rintro (⟨i, s, t, ht, e⟩ | hk)
    · have hi := hci i s t ht
      rw [e] at hi
      exact (thickeningModel.isBoundaryPoint_iff_not_isInteriorPoint _).1 ((hb j q hq).2 he) hi
    · obtain ⟨k, p, ⟨hp, hpU⟩, e⟩ := mem_iUnion.1 hk
      obtain ⟨rfl, rfl⟩ := hinj k j p hp q hq e
      exact hpU rfl hqU
  filter_upwards [hRc.isOpen_compl.mem_nhds hqR] with y hy hmem
  rcases hmem with hmem | hmem
  · exact absurd (Or.inl hmem) hy
  · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hmem
    by_cases hk : k = j ∧ p ∈ U
    · exact ⟨p, hp, hk.2, by rw [hk.1]⟩
    · have hmem : a k p ∈ ⋃ k, a k '' (bandRect ∩ {p | k = j → p ∉ U}) :=
        mem_iUnion.2 ⟨k, p, ⟨hp, fun e hpU => hk ⟨e, hpU⟩⟩, rfl⟩
      exact absurd (Or.inr hmem) hy

omit [CompactSpace F] in
/-- **Two parametrised links with the same set near a point of their ends, both tangent to the
wall there, leave it in the same direction.** -/
theorem heightVel_mul_pos_of_tangent {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}
    (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (h' : IsMarkedLinkParam (𝓡∂ 2) B c' a')
    {j : Fin m} {j' : Fin m'} {q q' : ℝ × ℝ} (hq : q ∈ bandRect) (hq' : q' ∈ bandRect)
    (he : q.1 = 0 ∨ q.1 = 1) (he' : q'.1 = 0 ∨ q'.1 = 1) (hx : a' j' q' = a j q)
    (hset : ∀ᶠ y in 𝓝 (a j q), y ∈ bandSystemSet c' a' → y ∈ bandSystemSet c a)
    (hn : (bandVel (a j) q).1 0 = 0) (hn' : (bandVel (a' j') q').1 0 = 0) :
    0 < ((1 - 2 * q.1) * (bandVel (a j) q).2) * ((1 - 2 * q'.1) * (bandVel (a' j') q').2) := by
  have hs := h.1.2.1 j
  have hs' := h'.1.2.1 j'
  have hne : ∀ {t : ℝ}, t = 0 ∨ t = 1 → (1 - 2 * t) ≠ 0 := fun ht => by
    rcases ht with rfl | rfl <;> norm_num
  have hH := mul_ne_zero (hne he) (bandVel_snd_ne_zero ⟨hs, h.1.2.2.1 j,
    fun p hp r hr e => (h.1.2.2.2.1 j j p hp r hr e).2, h.1.2.2.2.2.1 j⟩ (h.2.1 j) hq he hn)
  have hH' := mul_ne_zero (hne he') (bandVel_snd_ne_zero ⟨hs', h'.1.2.2.1 j',
    fun p hp r hr e => (h'.1.2.2.2.1 j' j' p hp r hr e).2, h'.1.2.2.2.2.1 j'⟩
    (h'.2.1 j') hq' he' hn')
  by_contra hneg
  set ε : ℝ := (1 - 2 * q.1) * (bandVel (a j) q).2 with hε
  have hopp : ε * ((1 - 2 * q'.1) * (bandVel (a' j') q').2) < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero hH hH')
  set ψ : ℝ × ℝ → ℝ := fun p => ε * (a j p).2
  set ψ' : ℝ × ℝ → ℝ := fun p => -ε * (a' j' p).2
  have hψs : ContDiffOn ℝ ∞ ψ bandRect := contDiffOn_const.mul (contDiffOn_height hs)
  have hψ's : ContDiffOn ℝ ∞ ψ' bandRect := contDiffOn_const.mul (contDiffOn_height hs')
  have hd : ∀ (c : ℝ) {g : ℝ × ℝ → F × ℝ},
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect → ∀ p ∈ bandRect,
      alongVel (fun p => c * (g p).2) p = c * (bandVel g p).2 := fun c g hg p hp => by
    rw [← alongVel_height hg hp, alongVel, alongVel, fderivWithin_const_mul
      (uniqueDiffOn_bandRect p hp) ((contDiffOn_height hg).differentiableOn (by simp) p hp)]
    rfl
  have hpos : 0 < (1 - 2 * q.1) * alongVel ψ q := by
    rw [hd ε hs q hq, mul_left_comm]
    exact mul_self_pos.2 hH
  have hpos' : 0 < (1 - 2 * q'.1) * alongVel ψ' q' := by
    rw [hd (-ε) hs' q' hq', mul_left_comm]
    linarith
  have near : ∀ {φ : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ}, ContDiffOn ℝ ∞ φ bandRect → p₀ ∈ bandRect →
      (p₀.1 = 0 ∨ p₀.1 = 1) → 0 < (1 - 2 * p₀.1) * alongVel φ p₀ →
      ∃ r > 0, r ≤ (1 : ℝ) ∧
        ∀ p ∈ bandRect, dist p p₀ < r → p.1 ≠ p₀.1 → φ (p₀.1, p.2) < φ p := by
    intro φ p₀ hφ hp₀ hp₀e hpos
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((continuousOn_const.mul (continuousOn_alongVel hφ) p₀ hp₀).eventually
        (isOpen_Ioi.mem_nhds hpos))
    refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _,
      fun p hp hd hne => lt_of_alongVel_pos hφ hp₀e hp hne fun t ht => ?_⟩
    refine hball ⟨?_, (convex_Icc 0 1).ordConnected.uIcc_subset hp₀.1 hp.1 ht, hp.2⟩
    replace hd := hd.trans_le (min_le_left _ _)
    rw [Prod.dist_eq, max_lt_iff] at hd
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨lt_of_le_of_lt ?_ hd.1, hd.2⟩
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_sub_left_of_mem_uIcc ht
  obtain ⟨r, hr, -, hψ⟩ := near hψs hq he hpos
  obtain ⟨r', hr', hr'1, hψ'⟩ := near hψ's hq' he' hpos'
  have hev := eventually_exists_of_mem_bandSystemSet h.1 (j := j) hq he Metric.isOpen_ball
    (Metric.mem_ball_self hr (x := q))
  -- a point of the second rectangle near the end, off the wall
  have hcont : Tendsto (fun t => a' j' (t, q'.2)) (𝓝[Icc 0 1] q'.1) (𝓝 (a j q)) := by
    rw [← hx]
    exact (hs'.continuousOn q' hq').comp_of_eq
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun t ht => ⟨ht, hq'.2⟩) rfl
  have hne' : (𝓝[Icc (0 : ℝ) 1 \ {q'.1}] q'.1).NeBot := by
    rcases he' with e | e <;> rw [e]
    · rw [Icc_sdiff_left]
      exact left_nhdsWithin_Ioc_neBot zero_lt_one
    · rw [Icc_sdiff_right]
      exact right_nhdsWithin_Ico_neBot zero_lt_one
  have hsub : Tendsto (fun t => a' j' (t, q'.2)) (𝓝[Icc 0 1 \ {q'.1}] q'.1) (𝓝 (a j q)) :=
    hcont.mono_left (nhdsWithin_mono _ sdiff_subset)
  obtain ⟨t, ⟨⟨ht, htne⟩, htr⟩, htset, htev⟩ := ((eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds q'.1 hr'))).and
    ((hsub.eventually hset).and (hsub.eventually hev))).exists
  have hp' : ((t, q'.2) : ℝ × ℝ) ∈ bandRect := ⟨ht, hq'.2⟩
  obtain ⟨p, hp, hpr, hpe⟩ := htev (htset (Or.inr (mem_iUnion.2 ⟨j', _, hp', rfl⟩)))
  have hlt₁ := hψ' _ hp' (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨htr, by simpa using hr'⟩) htne
  have hpne : p.1 ≠ q.1 := by
    intro e
    have hbd := (h.1.2.2.2.2.1 j p hp).2 (e ▸ he)
    rw [hpe] at hbd
    have hd1 : dist t q'.1 < 1 := (Metric.mem_ball.1 htr).trans_le hr'1
    rcases (h'.1.2.2.2.2.1 j' _ hp').1 hbd with e' | e' <;> rcases he' with e'' | e''
    all_goals first
      | exact htne (e'.trans e''.symm)
      | (rw [Real.dist_eq, show t = _ from e', e''] at hd1; norm_num at hd1)
  have hlt₂ := hψ p hp hpr hpne
  have e₁ : (a j (q.1, p.2)).2 = (a j q).2 :=
    h.2.1 j _ (mem_bandRect_end he hp.2) q hq rfl he
  simp only [ψ, ψ'] at hlt₁ hlt₂
  rw [e₁] at hlt₂
  rw [show ((q'.1, q'.2) : ℝ × ℝ) = q' from rfl, hx, ← hpe] at hlt₁
  linarith

/-- A positive combination: nonnegative numbers `N`, whose zeros come with numbers `H` of one
sign, become positive after a multiple of `H` is added. -/
theorem exists_add_mul_pos {R : Type*} [Finite R] (N H : R → ℝ) (hN : ∀ r, 0 ≤ N r)
    (hH : ∀ r r', N r = 0 → N r' = 0 → 0 < H r * H r') : ∃ c, ∀ r, 0 < N r + c * H r := by
  by_cases h : ∃ r₀, N r₀ = 0
  · obtain ⟨r₀, hr₀⟩ := h
    have h1 : ∀ r, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N r + ε * H r₀ * H r := fun r => by
      rcases (hN r).lt_or_eq with hr | hr
      · refine nhdsWithin_le_nhds ((Continuous.tendsto' ?_ 0 (N r) (by simp)).eventually
          (isOpen_Ioi.mem_nhds hr))
        fun_prop
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [← hr, zero_add, mul_assoc]
        exact mul_pos hε (hH r₀ r hr₀ hr.symm)
    obtain ⟨ε, hε⟩ := (eventually_all.2 h1).exists
    exact ⟨ε * H r₀, hε⟩
  · exact ⟨0, fun r => by simpa using lt_of_le_of_ne (hN r) fun e => h ⟨r, e.symm⟩⟩

omit [CompactSpace F] in
/-- Near a point of the wall: the coordinate across the boundary plus a multiple of the height
difference, made a function on the thickened surface. -/
theorem exists_localEndFun {x : F × ℝ} (k : ℝ) :
    ∃ L : F × ℝ → ℝ, ContMDiff thickeningModel 𝓘(ℝ) ∞ L ∧
      (∀ y, (𝓡∂ 2).IsBoundaryPoint y.1 → y.2 = x.2 → L y = 0) ∧
      ∀ g : ℝ × ℝ → F × ℝ, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect →
        ∀ q ∈ bandRect, g q = x →
          alongVel (fun p => L (g p)) q = (bandVel g q).1 0 + k * (bandVel g q).2 := by
  obtain ⟨θ⟩ : Nonempty (SmoothBumpFunction thickeningModel x) := inferInstance
  set loc : F × ℝ → ℝ := fun y => extChartAt (𝓡∂ 2) x.1 y.1 0 + k * (y.2 - x.2) with hloc
  have hsrc : ∀ y : F × ℝ,
      y ∈ (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) x).source →
      y.1 ∈ (chartAt (EuclideanHalfSpace 2) x.1).source := fun y hy => hy.1
  refine ⟨fun y => θ y • loc y, θ.contMDiff_smul ?_, fun y hb hy => ?_, fun g hg q hq hqx => ?_⟩
  · refine ContMDiffOn.add ?_ (contMDiffOn_const.mul
      (contMDiff_snd.contMDiffOn.sub contMDiffOn_const))
    exact (contDiff_piLp_apply 2 (i := (0 : Fin 2))).contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt.comp contMDiff_fst.contMDiffOn hsrc)
  · by_cases hθ : θ y = 0
    · simp [hθ]
    · have h0 := (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
        (hsrc y (θ.support_subset_source hθ))).1 hb
      have hl : loc y = 0 := by rw [hloc]; dsimp only; rw [h0, hy]; ring
      show θ y • loc y = 0
      rw [hl, smul_zero]
  · have hev : (fun p => θ (g p) • loc (g p)) =ᶠ[𝓝[bandRect] q] fun p => loc (g p) := by
      have hc := (hg.continuousOn q hq).tendsto
      rw [hqx] at hc
      have h1 := hc.eventually θ.eventuallyEq_one
      filter_upwards [h1] with p hp
      simp [hp]
    rw [alongVel_congr_of_eventuallyEq hq hev]
    have hu := (uniqueDiffOn_bandRect q hq).uniqueMDiffWithinAt
    have hgd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect q :=
      (hg q hq).mdifferentiableWithinAt (by simp)
    have h1 := (contMDiff_fst.comp_contMDiffOn hg) q hq
    set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => (g p).1) bandRect q with hL
    have hext : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (extChartAt (𝓡∂ 2) x.1) x.1 := mdifferentiableAt_extChartAt (mem_chart_source _ x.1)
    have hF : HasFDerivWithinAt (fun p => extChartAt (𝓡∂ 2) x.1 (g p).1 0)
        ((EuclideanSpace.proj (0 : Fin 2)).comp L) bandRect q := by
      have hc := (show MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (extChartAt (𝓡∂ 2) x.1) (g q).1 by rw [hqx]; exact hext).hasMFDerivAt
          |>.comp_hasMFDerivWithinAt q (h1.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
      rw [show x.1 = (g q).1 by rw [hqx], mfderiv_extChartAt_self] at hc
      rw [show x.1 = (g q).1 by rw [hqx]]
      exact (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt q
        (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hc)
    have hH := ((contDiffOn_height hg).differentiableOn (by simp) q hq).hasFDerivWithinAt
    have htot : HasFDerivWithinAt (fun p => loc (g p))
        ((EuclideanSpace.proj (0 : Fin 2)).comp L +
          k • fderivWithin ℝ (fun p => (g p).2) bandRect q) bandRect q :=
      hF.add ((hH.sub_const x.2).const_mul k)
    have hv : (bandVel g q).1 = L ((1 : ℝ), (0 : ℝ)) := by
      have hc := mfderiv_comp_mfderivWithin q mdifferentiableAt_fst hgd hu
      rw [mfderiv_fst] at hc
      exact (congrArg (fun T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => T (1, 0)) hc).symm
    rw [alongVel, htot.fderivWithin (uniqueDiffOn_bandRect q hq), hv,
      show (bandVel g q).2 = _ from (alongVel_height hg hq).symm]
    rfl

variable {ι : Type*} [Finite ι] {N M : ι → ℕ} {c : ∀ i, Fin (N i) → ℝ × ℝ → F × ℝ}
  {a : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ}

/-- **A time which starts positively at all ends.**  Parametrised links of a marked surface with
the same points outside a compact subset `K` of the interior have a smooth function on `F × ℝ`
which vanishes near `K`, on their annuli and at their ends, is nonnegative on their rectangles and
grows along these with positive speed from every point of the ends. -/
theorem exists_endTime (h : ∀ i, IsMarkedLinkParam (𝓡∂ 2) B (c i) (a i)) {K : Set (F × ℝ)}
    (hK : IsCompact K) (hKi : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.1)
    (heq : ∀ i i', bandSystemSet (c i) (a i) \ K = bandSystemSet (c i') (a i') \ K) :
    ∃ T : F × ℝ → ℝ, ContMDiff thickeningModel 𝓘(ℝ) ∞ T ∧ (∀ᶠ y in 𝓝ˢ K, T y = 0) ∧
      (∀ i, ∀ y ∈ bandSet (c i), T y = 0) ∧
      ∀ i j, ∀ p ∈ bandRect, 0 ≤ T (a i j p) ∧ (p.1 = 0 ∨ p.1 = 1 →
        T (a i j p) = 0 ∧ 0 < (1 - 2 * p.1) * alongVel (fun q => T (a i j q)) p) := by
  classical
  have hrect : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hs : ∀ i j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a i j) bandRect :=
    fun i j => (h i).1.2.1 j
  have hbd : ∀ i j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (𝓡∂ 2).IsBoundaryPoint (a i j p).1 :=
    fun i j p hp he => TangleStack.mem_boundary_prod_real_iff.1 (((h i).1.2.2.2.2.1 j p hp).2 he)
  have hnotK : ∀ x : F × ℝ, (𝓡∂ 2).IsBoundaryPoint x.1 → x ∉ K := fun x hx hxK =>
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hx (hKi x hxK)
  have hend : ∀ b : Bool, endTime b = 0 ∨ endTime b = 1 := fun b => by cases b <;> simp [endTime]
  -- the segments of the ends
  let J := Σ i, Fin (M i) × Bool
  let seg : J → Set (F × ℝ) := fun r => a r.1 r.2.1 '' ({endTime r.2.2} ×ˢ Icc (-1) 1)
  let lev : J → ℝ := fun r => (a r.1 r.2.1 (endTime r.2.2, 0)).2
  have hdom : ∀ b : Bool, ({endTime b} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ bandRect := by
    rintro b ⟨t, s⟩ ⟨ht, hsI⟩
    obtain rfl : t = endTime b := ht
    exact mem_bandRect_end (hend b) hsI
  have hlev : ∀ r, ∀ y ∈ seg r, y.2 = lev r := by
    rintro ⟨i, j, b⟩ _ ⟨⟨t, s⟩, ⟨ht, hsI⟩, rfl⟩
    obtain rfl : t = endTime b := ht
    exact (h i).2.1 j _ (mem_bandRect_end (hend b) hsI) _ (mem_bandRect_end (hend b)
      ⟨by norm_num, by norm_num⟩) rfl (hend b)
  have hsegc : ∀ r, IsCompact (seg r) := fun r =>
    (isCompact_singleton.prod isCompact_Icc).image_of_continuousOn
      ((hs r.1 r.2.1).continuousOn.mono (hdom _))
  set E : Set (F × ℝ) := ⋃ r, seg r with hE
  have hmemE : ∀ i j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → a i j p ∈ E := by
    intro i j p hp he
    rcases he with he | he
    · exact mem_iUnion.2 ⟨⟨i, j, false⟩, p, ⟨by simp [endTime, he], hp.2⟩, rfl⟩
    · exact mem_iUnion.2 ⟨⟨i, j, true⟩, p, ⟨by simp [endTime, he], hp.2⟩, rfl⟩
  have hEb : ∀ y ∈ E, (𝓡∂ 2).IsBoundaryPoint y.1 := by
    intro y hy
    obtain ⟨⟨i, j, b⟩, ⟨t, s⟩, ⟨ht, hsI⟩, rfl⟩ := mem_iUnion.1 hy
    obtain rfl : t = endTime b := ht
    exact hbd i j _ (mem_bandRect_end (hend b) hsI) (hend b)
  -- near each point of an end
  have hlocal : ∀ x ∈ E, ∃ (O : Set (F × ℝ)) (L : F × ℝ → ℝ), IsOpen O ∧ x ∈ O ∧
      ContMDiff thickeningModel 𝓘(ℝ) ∞ L ∧ (∀ y ∈ E, y ∈ O → L y = 0) ∧
      ∀ i j, ∀ q ∈ bandRect, q.1 = 0 ∨ q.1 = 1 → a i j q ∈ O →
        0 < (1 - 2 * q.1) * alongVel (fun p => L (a i j p)) q := by
    intro x hxE
    let R := {r : J // ∃ s ∈ Icc (-1 : ℝ) 1, a r.1 r.2.1 (endTime r.2.2, s) = x}
    choose σ hσ hσx using fun r : R => r.2
    let q : R → ℝ × ℝ := fun r => (endTime r.1.2.2, σ r)
    have hq : ∀ r, q r ∈ bandRect := fun r => mem_bandRect_end (hend _) (hσ r)
    let v : R → Vec3 := fun r => bandVel (a r.1.1 r.1.2.1) (q r)
    obtain ⟨k, hk⟩ := exists_add_mul_pos (fun r => (1 - 2 * (q r).1) * (v r).1 0)
      (fun r => (1 - 2 * (q r).1) * (v r).2)
      (fun r => bandVel_normal_sign (hs _ _) (hq r) (hbd _ _ _ (hq r) (hend _)))
      (fun r r' hr hr' => by
        have hne : ∀ r : R, (1 - 2 * (q r).1) ≠ 0 := fun r => by
          rcases hend r.1.2.2 with e | e <;> simp only [q, e] <;> norm_num
        refine heightVel_mul_pos_of_tangent (h r.1.1) (h r'.1.1) (hq r) (hq r') (hend _) (hend _)
          ((hσx r').trans (hσx r).symm) ?_ ((mul_eq_zero.1 hr).resolve_left (hne r))
          ((mul_eq_zero.1 hr').resolve_left (hne r'))
        have hxK : a r.1.1 r.1.2.1 (q r) ∉ K :=
          hnotK _ (hbd _ _ _ (hq r) (hend _))
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hyK hy
        exact ((heq r.1.1 r'.1.1).symm.subset ⟨hy, hyK⟩).1)
    obtain ⟨L, hL, hL0, hLd⟩ := exists_localEndFun (x := x) k
    set bad : J → Set (ℝ × ℝ) := fun r => {endTime r.2.2} ×ˢ Icc (-1) 1 ∩
      (fun p : ℝ × ℝ => (1 - 2 * p.1) * alongVel (fun p' => L (a r.1 r.2.1 p')) p) ⁻¹' Iic 0
      with hbad
    set Z : Set (F × ℝ) := (⋃ r, {y ∈ seg r | lev r ≠ x.2}) ∪
      ⋃ r, a r.1 r.2.1 '' bad r with hZ
    have hLg : ∀ i j, ContDiffOn ℝ ∞ (fun p' => L (a i j p')) bandRect := fun i j =>
      (hL.comp_contMDiffOn (hs i j)).contDiffOn
    have hZc : IsClosed Z := by
      refine (isClosed_iUnion_of_finite fun r => ?_).union (isClosed_iUnion_of_finite fun r => ?_)
      · by_cases hr : lev r ≠ x.2
        · simpa [hr] using (hsegc r).isClosed
        · simp [hr]
      · have hc : ContinuousOn
            (fun p : ℝ × ℝ => (1 - 2 * p.1) * alongVel (fun p' => L (a r.1 r.2.1 p')) p)
            ({endTime r.2.2} ×ˢ Icc (-1) 1) :=
          ((Continuous.continuousOn (by fun_prop)).mul (continuousOn_alongVel (hLg _ _))).mono
            (hdom _)
        exact (((isCompact_singleton.prod isCompact_Icc).of_isClosed_subset
          (hc.preimage_isClosed_of_isClosed (isClosed_singleton.prod isClosed_Icc) isClosed_Iic)
          inter_subset_left).image_of_continuousOn
            ((hs _ _).continuousOn.mono (inter_subset_left.trans (hdom _)))).isClosed
    have hxZ : x ∉ Z := by
      rintro (hx | hx)
      · obtain ⟨r, hxr, hne⟩ := mem_iUnion.1 hx
        exact hne (hlev r x hxr).symm
      · obtain ⟨⟨i, j, b⟩, ⟨t, s⟩, ⟨⟨ht, hsI⟩, hle⟩, he⟩ := mem_iUnion.1 hx
        obtain rfl : t = endTime b := ht
        let r : R := ⟨⟨i, j, b⟩, s, hsI, he⟩
        have hqr : q r = (endTime b, s) :=
          ((h i).1.2.2.2.1 j j _ (hq r) _ (mem_bandRect_end (hend b) hsI)
            ((hσx r).trans he.symm)).2
        have hpos := hk r
        simp only [v, hqr] at hpos
        simp only [mem_preimage, mem_Iic, hLd _ (hs i j) _ (mem_bandRect_end (hend b) hsI) he]
          at hle
        rw [mul_add] at hle
        linarith [mul_left_comm k (1 - 2 * endTime b) (bandVel (a i j) (endTime b, s)).2]
    refine ⟨Zᶜ, L, hZc.isOpen_compl, hxZ, hL, fun y hy hyO => hL0 y (hEb y hy) ?_,
      fun i j p hp he hpO => ?_⟩
    · obtain ⟨r, hyr⟩ := mem_iUnion.1 hy
      by_contra hne
      exact hyO (Or.inl (mem_iUnion.2 ⟨r, hyr, fun e => hne ((hlev r y hyr).trans e)⟩))
    · by_contra hle
      obtain ⟨b, hb⟩ : ∃ b : Bool, p.1 = endTime b := by
        rcases he with e | e
        exacts [⟨false, by simp [endTime, e]⟩, ⟨true, by simp [endTime, e]⟩]
      exact hpO (Or.inr (mem_iUnion.2 ⟨⟨i, j, b⟩, p, ⟨⟨hb, hp.2⟩, not_lt.1 hle⟩, rfl⟩))
  choose! O L hO hxO hL hL0 hLpos using hlocal
  have hbump : ∀ x ∈ E, ∃ χ : SmoothBumpFunction thickeningModel x, tsupport χ ⊆ O x := by
    intro x hx
    obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := thickeningModel) x).mem_iff.1
      ((hO x hx).mem_nhds (hxO x hx))
    exact ⟨χ, hχ⟩
  choose χ hχ using hbump
  have hEc : IsCompact E := isCompact_iUnion hsegc
  obtain ⟨fs, hfs⟩ := hEc.elim_finite_subcover
    (fun x : E => support (χ x.1 x.2)) (fun x => (χ x.1 x.2).continuous.isOpen_support)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, by simp⟩)
  set T₀ : F × ℝ → ℝ := fun y => ∑ x ∈ fs, χ x.1 x.2 y * L x.1 y with hT₀
  have hT₀s : ContMDiff thickeningModel 𝓘(ℝ) ∞ T₀ :=
    contMDiff_finsetSum fun x _ => (χ x.1 x.2).contMDiff.mul (hL x.1 x.2)
  have hT₀g : ∀ i j, ContDiffOn ℝ ∞ (fun p => T₀ (a i j p)) bandRect := fun i j =>
    (hT₀s.comp_contMDiffOn (hs i j)).contDiffOn
  have hT₀E : ∀ y ∈ E, T₀ y = 0 := fun y hy => Finset.sum_eq_zero fun x _ => by
    by_cases hy' : y ∈ tsupport (χ x.1 x.2)
    · rw [hL0 x.1 x.2 y hy (hχ _ _ hy'), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy', zero_mul]
  have hspeed : ∀ i j, ∀ q ∈ bandRect, q.1 = 0 ∨ q.1 = 1 →
      0 < (1 - 2 * q.1) * alongVel (fun p => T₀ (a i j p)) q := by
    intro i j q hq he
    set y := a i j q
    have hu := uniqueDiffOn_bandRect q hq
    have hterm : ∀ x : E, HasFDerivWithinAt (fun p => χ x.1 x.2 (a i j p) * L x.1 (a i j p))
        (χ x.1 x.2 y • fderivWithin ℝ (fun p => L x.1 (a i j p)) bandRect q) bandRect q := by
      intro x
      have hd : ∀ f : F × ℝ → ℝ, ContMDiff thickeningModel 𝓘(ℝ) ∞ f →
          HasFDerivWithinAt (fun p => f (a i j p))
            (fderivWithin ℝ (fun p => f (a i j p)) bandRect q) bandRect q := fun f hf =>
        ((hf.comp_contMDiffOn (hs i j)).contDiffOn.differentiableOn (by simp) q
          hq).hasFDerivWithinAt
      by_cases hy' : y ∈ tsupport (χ x.1 x.2)
      · refine ((hd _ (χ x.1 x.2).contMDiff).mul (hd _ (hL x.1 x.2))).congr_fderiv ?_
        rw [hL0 x.1 x.2 y (hmemE i j q hq he) (hχ _ _ hy'), zero_smul, add_zero]
      · have h0 : χ x.1 x.2 y = 0 := image_eq_zero_of_notMem_tsupport hy'
        rw [h0, zero_smul]
        refine (hasFDerivWithinAt_const (0 : ℝ) q bandRect).congr_of_eventuallyEq ?_
          (show χ x.1 x.2 y * L x.1 y = 0 by rw [h0, zero_mul])
        filter_upwards [(hs i j).continuousOn q hq |>.tendsto.eventually
          ((isClosed_tsupport _).isOpen_compl.mem_nhds hy')] with p hp
        simp [image_eq_zero_of_notMem_tsupport hp]
    have htot : HasFDerivWithinAt (fun p => T₀ (a i j p))
        (∑ x ∈ fs, χ x.1 x.2 y • fderivWithin ℝ (fun p => L x.1 (a i j p)) bandRect q)
        bandRect q := HasFDerivWithinAt.fun_sum fun x _ => hterm x
    rw [alongVel, htot.fderivWithin hu, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
    obtain ⟨x₀, hx₀, hne⟩ : ∃ x ∈ fs, χ x.1 x.2 y ≠ 0 := by
      simpa using hfs (hmemE i j q hq he)
    have hposT : ∀ x : E, χ x.1 x.2 y ≠ 0 →
        0 < (1 - 2 * q.1) * alongVel (fun p => L x.1 (a i j p)) q := fun x hx =>
      hLpos x.1 x.2 i j q hq he (hχ _ _ (subset_tsupport _ hx))
    refine Finset.sum_pos' (fun x _ => ?_) ⟨x₀, hx₀, ?_⟩ <;>
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    · rcases eq_or_ne (χ x.1 x.2 y) 0 with e | e
      · simp [e]
      · exact mul_nonneg (χ x.1 x.2).nonneg (hposT x e).le
    · exact mul_pos (lt_of_le_of_ne (χ _ _).nonneg (Ne.symm hne)) (hposT x₀ hne)
  choose η hη hη2 hηpos using fun r : Σ i, Fin (M i) =>
    exists_pos_forall_alongVel_pos (hT₀g r.1 r.2) (hspeed r.1 r.2)
  -- the cut off
  let mid : (Σ i, Fin (M i)) → Set (F × ℝ) := fun r =>
    a r.1 r.2 '' (Icc (η r) (1 - η r) ×ˢ Icc (-1) 1)
  have hmidsub : ∀ r : Σ i, Fin (M i), Icc (η r) (1 - η r) ×ˢ Icc (-1 : ℝ) 1 ⊆ bandRect := fun r =>
    prod_mono (Icc_subset_Icc (hη r).le (by linarith [hη r])) subset_rfl
  set S : Set (F × ℝ) := (K ∪ ⋃ i, bandSet (c i)) ∪ ⋃ r, mid r with hS
  have hann : ∀ i, IsClosed (bandSet (c i)) := fun i => by
    obtain ⟨hcs, hper, -⟩ := (h i).1.1
    have e : bandSet (c i) = ⋃ l, c i l '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
      ext y
      simp only [bandSet, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, Prod.exists]
      refine exists_congr fun l => ⟨?_, ?_⟩
      · rintro ⟨s, t, ht, rfl⟩
        refine ⟨Int.fract s, t, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩
        have hp : Function.Periodic (fun x => c i l (x, t)) 1 := fun x => hper l x t
        have := hp.sub_int_mul_eq ⌊s⌋ (x := s)
        rwa [mul_one] at this
      · rintro ⟨s, t, ⟨-, ht⟩, rfl⟩
        exact ⟨s, t, abs_le.2 ht, rfl⟩
    exact e ▸ isClosed_iUnion_of_finite fun l =>
      ((isCompact_Icc.prod isCompact_Icc).image (hcs l).continuous).isClosed
  have hSc : IsClosed S := (hK.isClosed.union (isClosed_iUnion_of_finite hann)).union
    (isClosed_iUnion_of_finite fun r => ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((hs r.1 r.2).continuousOn.mono (hmidsub r))).isClosed)
  have hd : Disjoint S E := by
    rw [Set.disjoint_left]
    intro y hy hyE
    have hb := hEb y hyE
    rcases hy with (hy | hy) | hy
    · exact hnotK y hb hy
    · obtain ⟨i, l, s, t, ht, rfl⟩ := mem_iUnion.1 hy
      exact (thickeningModel.isBoundaryPoint_iff_not_isInteriorPoint _).1
        (TangleStack.mem_boundary_prod_real_iff.2 hb) ((h i).1.1.2.2.2.2 l s t ht)
    · obtain ⟨r, p, hp, rfl⟩ := mem_iUnion.1 hy
      rcases ((h r.1).1.2.2.2.2.1 r.2 p (hmidsub r hp)).1
        (TangleStack.mem_boundary_prod_real_iff.2 hb) with e | e
      · linarith [hp.1.1, hη r]
      · linarith [hp.1.2, hη r]
  obtain ⟨θ, hθ0, hθ1, hθI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (I := thickeningModel) (n := ⊤) hSc hEc.isClosed hd
  refine ⟨fun y => θ y * T₀ y, θ.contMDiff.mul hT₀s, ?_, fun i y hy => ?_,
    fun i j p hp => ⟨?_, fun he => ⟨?_, ?_⟩⟩⟩
  · exact (hθ0.filter_mono (nhdsSet_mono (subset_union_left.trans subset_union_left))).mono
      fun y hy => by simp [hy]
  · show θ y * T₀ y = 0
    rw [hθ0.self_of_nhdsSet y (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hy⟩))), zero_mul]
  · by_cases hm : p.1 ∈ Icc (η ⟨i, j⟩) (1 - η ⟨i, j⟩)
    · show 0 ≤ θ (a i j p) * T₀ (a i j p)
      rw [hθ0.self_of_nhdsSet (a i j p) (Or.inr (mem_iUnion.2 ⟨⟨i, j⟩, p, ⟨hm, hp.2⟩, rfl⟩)),
        zero_mul]
    · refine mul_nonneg (hθI _).1 ?_
      have hfar : ∀ e : ℝ, e = 0 ∨ e = 1 →
          (∀ t' ∈ uIcc e p.1, 0 < (1 - 2 * e) * alongVel (fun q => T₀ (a i j q)) (t', p.2)) →
          0 ≤ T₀ (a i j p) := by
        intro e he hpos
        have h0 := hT₀E _ (hmemE i j (e, p.2) (mem_bandRect_end he hp.2) he)
        rcases eq_or_ne p.1 e with heq | hne
        · rw [show p = (e, p.2) from Prod.ext heq rfl, h0]
        · exact (h0.symm.trans_lt (lt_of_alongVel_pos (hT₀g i j) he (t := p.1) hp hne hpos)).le
      rcases not_and_or.1 hm with hlo | hhi
      · refine hfar 0 (Or.inl rfl) fun t ht => ?_
        rw [uIcc_of_le hp.1.1] at ht
        simpa using (hηpos ⟨i, j⟩ (t, p.2) ⟨⟨ht.1, ht.2.trans hp.1.2⟩, hp.2⟩).1
          (ht.2.trans (le_of_lt (not_le.1 hlo)))
      · refine hfar 1 (Or.inr rfl) fun t ht => ?_
        rw [uIcc_of_ge hp.1.2] at ht
        have := (hηpos ⟨i, j⟩ (t, p.2) ⟨⟨hp.1.1.trans ht.1, ht.2⟩, hp.2⟩).2
          ((le_of_lt (not_le.1 hhi)).trans ht.1)
        linarith
  · simp [hT₀E _ (hmemE i j p hp he)]
  · have hev : (fun q => θ (a i j q) * T₀ (a i j q)) =ᶠ[𝓝[bandRect] p]
        fun q => T₀ (a i j q) := by
      filter_upwards [((hs i j).continuousOn p hp).tendsto.eventually
        (eventually_nhdsSet_iff_forall.1 hθ1 _ (hmemE i j p hp he))] with q hq
      simp [hq]
    rw [alongVel_congr_of_eventuallyEq hp hev]
    exact hspeed i j p hp he

end Skein.MarkedBridge
