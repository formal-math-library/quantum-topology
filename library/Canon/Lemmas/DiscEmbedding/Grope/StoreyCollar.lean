/-
A storey near the circles it stands on.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction

/-!
# Storeys near their circles

Close to one of its framed circles a storey is the collar along the positive normal ray: in the
thin tube of the circle it has real, nonnegative fibre coordinates and no offset along the fibre
of the normal direction. The stages near their sockets have fibre coordinate zero. So imaginary
pushes get off all these sets, also after more is built on the sockets.

## Main definitions and results

* `DiscEmbedding.MeetsInRealFibres`: near a circle a set has real fibre coordinates.
* `DiscEmbedding.IsStorey.exists_collar`: a storey near its circles.
* `DiscEmbedding.TubedDiscs.exists_flat_socket`: stages near sockets.
* `DiscEmbedding.TubedDiscs.exists_socket_eq`: socket coordinates of the torus.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- In a thin tube of the framed circle `C` the set `Z` has only real fibre coordinates. -/
def MeetsInRealFibres (C : ℂ × ℂ → M) (Z : Set M) : Prop :=
  ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C (z, w) ∈ Z → w.im = 0

omit [TopologicalSpace M] [ChartedSpace HM M] in
/-- The property passes to smaller sets. -/
theorem MeetsInRealFibres.mono {C : ℂ × ℂ → M} {Z Z' : Set M} (h : MeetsInRealFibres C Z)
    (hZ : Z' ⊆ Z) : MeetsInRealFibres C Z' :=
  let ⟨δ, hδ, h⟩ := h; ⟨δ, hδ, fun z w hz hw hm => h z w hz hw (hZ hm)⟩

omit [TopologicalSpace M] [ChartedSpace HM M] in
/-- The property passes to unions. -/
theorem MeetsInRealFibres.union {C : ℂ × ℂ → M} {Z Z' : Set M} (h : MeetsInRealFibres C Z)
    (h' : MeetsInRealFibres C Z') : MeetsInRealFibres C (Z ∪ Z') := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  exact ⟨min δ δ', lt_min hδ hδ', fun z w hz hw hm => hm.elim
    (h z w (hz.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)))
    (h' z w (hz.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)))⟩

/-- A statement about the points of a tube near every point of the circle holds in a thin tube. -/
theorem IsTube.exists_forall_of_eventually {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C)
    {Q : M → ℝ → ℂ → Prop} (h : ∀ s : ℝ, ∀ᶠ p in 𝓝 ((s : ℂ), (0 : ℂ)), Q (C p) p.1.im p.2) :
    ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → Q (C (z, w)) z.im w := by
  have key : ∀ᶠ q : ℂ × ℂ in 𝓝 (0, 0), ∀ s ∈ Icc (0 : ℝ) 1,
      Q (C ((s : ℂ) + q.1, q.2)) q.1.im q.2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Tendsto (fun r : (ℂ × ℂ) × ℝ => ((r.2 : ℂ) + r.1.1, r.1.2)) (𝓝 (((0, 0)), s))
        (𝓝 ((s : ℂ), (0 : ℂ))) :=
      ((by fun_prop : Continuous fun r : (ℂ × ℂ) × ℝ => ((r.2 : ℂ) + r.1.1, r.1.2)).tendsto' _ _
        (by simp))
    exact (hc.eventually (h s)).mono fun r hr => by simpa using hr
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨δ, hδ, fun z w hz hw => ?_⟩
  have hfr : ((Int.fract z.re : ℝ) : ℂ) + (z.im : ℂ) * I + (⌊z.re⌋ : ℂ) = z :=
    Complex.ext (by simp) (by simp)
  have hb := hball (y := ((z.im : ℂ) * I, w)) (by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
    exact ⟨by simpa using hz, hw⟩) (Int.fract z.re) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have := hC.apply_add (mem_circlePeriods.2 ⟨⌊z.re⌋, rfl⟩)
    (((Int.fract z.re : ℝ) : ℂ) + (z.im : ℂ) * I) w
  rw [hfr] at this
  rw [this]
  simpa using hb

/-- Attached discs with a collar on a circle are, near the circle, the collar. -/
theorem PlumbedDiscs.exists_collar [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]
    {ι : Type*} [Finite ι] (D : PlumbedDiscs J M ι) {k : ι} {C : ℂ × ℂ → M}
    (hC : IsTube J circlePeriods C) (h : D.HasCollar k C) :
    ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C (z, w) ∈ D.support →
      z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re := by
  classical
  obtain ⟨δ, hδ, hcol⟩ := h
  refine hC.exists_forall_of_eventually
    (Q := fun y t w => y ∈ D.support → t = 0 ∧ w.im = 0 ∧ 0 ≤ w.re) fun s => ?_
  set x₀ : ℂ := Complex.exp ((2 * Real.pi * s : ℝ) * I) with hx₀
  have hx₀n : ‖x₀‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hy₀ : D.toFun k (x₀, 0) = C ((s : ℂ), 0) := by
    have e := hcol s 0 0 (by simpa using hδ) (by simpa using hδ)
    simpa [hx₀, Complex.ext_iff, show (⟨s, 0⟩ : ℂ) = (s : ℂ) from rfl,
      show (⟨0, 0⟩ : ℂ) = 0 from rfl] using e
  have hdom : ∀ x ∈ closedBall (0 : ℂ) 1,
      (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius := fun x hx =>
    ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self D.radius_pos⟩
  have hp₀ := hdom x₀ (mem_closedBall_zero_iff.2 hx₀n.le)
  obtain ⟨e, hp, -, he⟩ := exists_openPartialHomeomorph (isOpen_ball.prod isOpen_ball)
    (D.contMDiffOn k) hp₀ (D.bijective_mfderiv k _ hp₀) (D.mem_interior k _ hp₀)
  -- what meets the point only through other parameters stays away from it
  let K : ι → Set ℂ := fun j =>
    if j = k then closedBall 0 1 ∩ {x | (x, (0 : ℂ)) ∈ e.source}ᶜ else closedBall 0 1
  have hK : ∀ j, IsCompact (K j) := fun j => by
    simp only [K]
    split
    · exact (isCompact_closedBall 0 1).inter_right
        (e.open_source.preimage (by fun_prop)).isClosed_compl
    · exact isCompact_closedBall 0 1
  have hKsub : ∀ j, K j ⊆ closedBall 0 1 := fun j => by
    simp only [K]; split <;> simp
  have hne : ∀ j, C ((s : ℂ), 0) ∉ (fun x => D.toFun j (x, 0)) '' K j := by
    rintro j ⟨x, hx, hxe⟩
    have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
    rw [← hy₀] at hxe
    obtain ⟨hjk, hxx, -⟩ | ⟨pq, hpq, ⟨-, -, -, hy⟩ | ⟨-, -, hy, -⟩⟩ :=
      PlumbedDiscs.eq_cases (hKsub j hx) (mem_closedBall_zero_iff.2 hx₀n.le) h0 h0 hxe
    · subst hjk hxx
      simp only [K, if_true] at hx
      exact hx.2 hp
    · rw [sheetFlip_zero, add_zero] at hy
      linarith [hy ▸ hx₀n, (D.norm_pairs pq hpq).2, D.radius_pos]
    · rw [sheetFlip_zero, add_zero] at hy
      linarith [hy ▸ hx₀n, (D.norm_pairs pq hpq).1, D.radius_pos]
  -- the parameters of the collar
  set P : ℂ × ℂ → ℂ × ℂ := fun p =>
    (((1 - p.2.re : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * p.1.re : ℝ) * I),
      (p.1.im : ℂ) + (p.2.im : ℂ) * I) with hP
  have hPc : Continuous P := by fun_prop
  have hP₀ : P ((s : ℂ), 0) = (x₀, 0) := by simp [hP, hx₀]
  have hPe : ∀ᶠ p in 𝓝 ((s : ℂ), (0 : ℂ)), P p ∈ e.source ∧ D.toFun k (P p) = C p := by
    refine Filter.Eventually.and (show ∀ᶠ p in 𝓝 ((s : ℂ), (0 : ℂ)), P p ∈ e.source from
      hPc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hP₀ ▸ hp))) ?_
    filter_upwards [Metric.ball_mem_nhds ((s : ℂ), (0 : ℂ)) (half_pos hδ)] with p hp'
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm] at hp'
    have h1 : |p.1.im| < δ / 2 := by
      have := (Complex.abs_im_le_norm _).trans_lt hp'.1
      simpa using this
    have hv : ‖(p.1.im : ℂ) + (p.2.im : ℂ) * I‖ < δ := by
      refine (norm_add_le _ _).trans_lt ?_
      simp only [norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
      linarith [(Complex.abs_im_le_norm p.2).trans_lt hp'.2]
    have e' := hcol p.1.re p.2.re ((p.1.im : ℂ) + (p.2.im : ℂ) * I)
      (by linarith [(Complex.abs_re_le_norm p.2).trans_lt hp'.2]) hv
    simpa [hP] using e'
  have hCc : ContinuousAt C ((s : ℂ), 0) := hC.contMDiff.continuous.continuousAt
  filter_upwards [hPe, eventually_all.2 fun j =>
    hCc.preimage_mem_nhds ((((hK j).image_of_continuousOn
      ((D.contMDiffOn j).continuousOn.comp (by fun_prop) fun x hx => hdom x (hKsub j hx))).isClosed
        ).isOpen_compl.mem_nhds (hne j))] with p ⟨hPs, hPC⟩ haway hmem
  obtain ⟨j, x, hx, hxp⟩ := mem_iUnion.1 hmem
  obtain ⟨rfl, hxs⟩ : j = k ∧ (x, (0 : ℂ)) ∈ e.source := by
    by_contra hcon
    refine haway j ⟨x, ?_, hxp⟩
    by_cases hjk : j = k
    · simp only [K, if_pos hjk]
      exact ⟨hx, fun h' => hcon ⟨hjk, h'⟩⟩
    · simp only [K, if_neg hjk]
      exact hx
  have := e.injOn hPs hxs (by rw [he hPs, he hxs, hPC]; exact hxp.symm)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
  have hv : p.1.im = 0 ∧ p.2.im = 0 := by simpa [hP, Complex.ext_iff] using h2
  refine ⟨hv.1, hv.2, ?_⟩
  have h3 := congrArg norm h1
  rw [hP] at h3
  simp only [norm_mul, norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs] at h3
  linarith [mem_closedBall_zero_iff.1 hx, le_abs_self (1 - p.2.re)]

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

/-- The point of the socket `s` with the coordinates `(z, w)`. -/
theorem socket_apply (s : Bool) (pq : {pq // pq ∈ T.pairs}) (z w : ℂ) :
    T.socket s pq (z, w) = T.torus pq.1 ((1 + I) / 2 + (if s then 1 else I) *
      (z.re + OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) z.im * I),
        (if s then 1 else -1) * w) := rfl

/-- Near a socket the points of its torus are points of its tube, with the fibre coordinate
reflected on the second side. -/
theorem exists_socket_eq (s : Bool) (pq : {pq // pq ∈ T.pairs}) (x₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 ((1 + I) / 2 + (if s then 1 else I) * (x₀ : ℂ)), ∀ w : ℂ, ∃ z' : ℂ, |z'.im| < δ ∧
      T.socket s pq (z', (if s then 1 else -1) * w) = T.torus pq.1 (z, w) := by
  set a : ℂ := if s then 1 else I with ha
  have ha0 : a ≠ 0 := by cases s <;> simp [ha]
  set g := OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) with hg
  set u : ℂ → ℂ := fun z => (z - (1 + I) / 2) / a with hu
  have hu0 : u ((1 + I) / 2 + a * (x₀ : ℂ)) = x₀ := by simp [hu, ha0]
  have hgt : g.target = ball (0 : ℝ) (1 / 4) :=
    OpenPartialHomeomorph.univBall_target _ (by norm_num)
  have h0 : (0 : ℝ) ∈ g.target := by rw [hgt]; simp
  have hg0 : g.symm 0 = 0 := OpenPartialHomeomorph.univBall_symm_apply_center _ _
  have hc : ContinuousAt (fun z => (u z).im) ((1 + I) / 2 + a * (x₀ : ℂ)) := by fun_prop
  have hval : (u ((1 + I) / 2 + a * (x₀ : ℂ))).im = 0 := by rw [hu0]; simp
  have h1 : ContinuousAt (fun z => g.symm (u z).im) ((1 + I) / 2 + a * (x₀ : ℂ)) :=
    ((g.continuousAt_symm h0).comp_of_eq hc hval)
  filter_upwards [h1.preimage_mem_nhds (isOpen_ball.mem_nhds (x := g.symm _) (by
      rw [hval, hg0]; exact mem_ball_self hδ)),
    hc.preimage_mem_nhds (g.open_target.mem_nhds (hval ▸ h0))] with z hz hz' w
  refine ⟨⟨(u z).re, g.symm (u z).im⟩, by simpa using hz, ?_⟩
  rw [T.socket_apply]
  congr 2
  · rw [show (⟨(u z).re, g.symm (u z).im⟩ : ℂ).im = g.symm (u z).im from rfl, g.right_inv hz',
      show ((⟨(u z).re, g.symm (u z).im⟩ : ℂ).re : ℂ) = ((u z).re : ℂ) from rfl, re_add_im]
    simp [hu, ← ha, mul_div_cancel₀ _ ha0]
  · cases s <;> simp

/-- The sockets miss the tubes. -/
theorem socket_notMem_tube (s : Bool) (pq : {pq // pq ∈ T.pairs}) (x : ℝ) :
    T.socket s pq ((x : ℂ), 0) ∉ T.tube pq.1 := by
  rintro ⟨⟨b, t⟩, ⟨hb, ht⟩, he⟩
  obtain ⟨-, -, l, hl, hzl⟩ := T.torus_mem_tube pq.1 pq.2 pq.1 pq.2 _ b t ht
    (mem_sphere_zero_iff_norm.1 hb).le ((T.socket_core_apply s pq x).symm.trans he.symm)
  have h1 : ‖(1 + I) / 2 + (if s then 1 else I) * (x : ℂ) - l‖ = T.tubeRadius := by
    rw [hzl]; exact mem_sphere_zero_iff_norm.1 hb
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  have h2 : ∀ j : ℤ, 1 / 2 ≤ |(1 / 2 : ℝ) - j| := fun j => by
    rcases le_or_gt j 0 with h0 | h0
    · have : (j : ℝ) ≤ 0 := by exact_mod_cast h0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h0
      rw [abs_of_nonpos (by linarith)]; linarith
  cases s
  · have := Complex.abs_re_le_norm ((1 + I) / 2 + (if false then 1 else I) * (x : ℂ) - l)
    rw [h1, show ((1 + I) / 2 + (if false then 1 else I) * (x : ℂ) - l).re = 1 / 2 - m by
      simp [hm]] at this
    linarith [h2 m, T.tubeRadius_pos.2.2]
  · have := Complex.abs_im_le_norm ((1 + I) / 2 + (if true then 1 else I) * (x : ℂ) - l)
    rw [h1, show ((1 + I) / 2 + (if true then 1 else I) * (x : ℂ) - l).im = 1 / 2 - n by
      simp [hn]] at this
    linarith [h2 n, T.tubeRadius_pos.2.2]

/-- Where the fibre coordinate vanishes a socket lies on the punctured torus. -/
theorem socket_zero_mem_punctured (s : Bool)
    (pq : {pq // pq ∈ T.pairs}) (z : ℂ) : T.socket s pq (z, 0) ∈ T.punctured pq.1 := by
  set g := OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)
  have hg : |g z.im| < 1 / 4 := by
    have h := g.map_source (x := z.im) (by simp [g, OpenPartialHomeomorph.univBall_source])
    rwa [OpenPartialHomeomorph.univBall_target _ (by norm_num), mem_ball_zero_iff,
      Real.norm_eq_abs] at h
  obtain ⟨hg1, hg2⟩ := abs_lt.1 hg
  have key : ∀ (m : ℤ) (t : ℝ), |t| < 1 / 4 → T.tubeRadius ≤ |1 / 2 + t - m| := fun m t ht => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    rcases le_or_gt m 0 with h0 | h0
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast h0
      exact le_trans (by linarith [T.tubeRadius_pos.2.2]) (le_abs_self _)
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
      exact le_trans (by linarith [T.tubeRadius_pos.2.2]) (neg_le_abs _)
  refine ⟨(1 + I) / 2 + (if s then 1 else I) * (z.re + g z.im * I), fun l hl => ?_,
    by simp [socket_apply, g]⟩
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  cases s
  · refine le_trans ?_ (abs_re_le_norm _)
    simpa [hm, sub_eq_add_neg] using key m (-(g z.im)) (by rwa [abs_neg])
  · refine le_trans ?_ (abs_im_le_norm _)
    simpa [hn] using key n (g z.im) hg

/-- Near their sockets the stages have fibre coordinate zero. -/
theorem exists_flat_socket [T2Space M] [Finite ι] (s : Bool) (pq : {pq // pq ∈ T.pairs}) :
    ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      T.socket s pq (z, w) ∈ ⋃ k, T.stage k → w = 0 := by
  classical
  set R : Set M := (⋃ k, T.keptImage k) ∪
    ⋃ q ∈ T.pairs.erase pq.1, T.tube q ∪ T.punctured q
  have hR : IsClosed R := by
    refine (isClosed_iUnion_of_finite fun k =>
      ((T.isCompact_kept k).image_of_continuousOn (T.continuousOn_kept k)).isClosed).union
      (isClosed_biUnion_finset fun q hq => ?_)
    exact ((T.isCompact_tube (Finset.mem_of_mem_erase hq)).union
      (T.isCompact_punctured (Finset.mem_of_mem_erase hq))).isClosed
  refine (T.isTube_socket s pq).exists_forall_of_eventually
    (Q := fun y _ w => y ∈ ⋃ k, T.stage k → w = 0) fun x => ?_
  have hy : T.socket s pq ((x : ℂ), 0) ∈ T.punctured pq.1 :=
    (T.core_socket_subset s pq ⟨x, rfl⟩).1
  have hout : T.socket s pq ((x : ℂ), 0) ∉ R ∪ T.tube pq.1 := by
    rintro ((h | h) | h)
    · obtain ⟨k, y, hyk, hye⟩ := mem_iUnion.1 h
      obtain ⟨z, hz, he⟩ := hy
      exact T.kept_ne_punctured pq.2 hyk hz (hye.trans he.symm)
    · obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 h
      exact (Finset.mem_erase.1 hq).1
        (T.eq_of_mem_tube_or_punctured (Finset.mem_of_mem_erase hq) pq.2 hq' (Or.inr hy))
    · exact T.socket_notMem_tube s pq x h
  filter_upwards [(T.isTube_socket s pq).contMDiff.continuous.continuousAt.preimage_mem_nhds
    ((hR.union (T.isCompact_tube pq.2).isClosed).isOpen_compl.mem_nhds hout)] with p hp hmem
  obtain ⟨k, y, hyk, hye⟩ | ⟨q, hq, hq'⟩ := T.mem_iUnion_stage_iff.1 hmem
  · exact (hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, y, hyk, hye⟩)))).elim
  · by_cases e : q = pq.1
    · subst e
      rcases hq' with hq' | ⟨z, -, he⟩
      · exact (hp (Or.inr hq')).elim
      · have := (((T.isTube_torus _ pq.2).eq_iff _ _).1 he).1
        cases s <;> simpa using this.symm
    · exact (hp (Or.inl (Or.inr (mem_iUnion₂.2 ⟨q, Finset.mem_erase.2 ⟨e, hq⟩, hq'⟩)))).elim

end TubedDiscs

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **A storey near its circles is their collar.** -/
theorem IsStorey.exists_collar {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    (hC : ∀ k, IsTube J circlePeriods (C k)) (k : κ) :
    ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C k (z, w) ∈ S →
      z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re := by
  cases h with
  | caps D _ hcol _ => exact D.exists_collar (hC k) (hcol k)
  | @stage _ _ _ _ n A B _ _ T hX hcol hoff _ hA hB =>
    have hcore : ∀ s : ℝ, C k ((s : ℂ), 0) ∈ X := fun s => by
      have := (hcol k).rim_eq.superset ⟨s, rfl⟩
      rw [← T.stage_inter_eq_rim hX hoff k] at this
      exact this.2
    have hsock : ∀ (s : Bool) {y : M}, y ∈ (⋃ pq : {pq // pq ∈ T.pairs},
        range fun t : ℝ => T.socket s pq ((t : ℂ), 0)) → y ∉ X := fun s y hy hyX => by
      obtain ⟨pq, hy⟩ := mem_iUnion.1 hy
      exact disjoint_left.1 (hoff _ pq.2) (Or.inr (T.core_socket_subset s pq hy).1) hyX
    obtain ⟨δ, hδ, hout⟩ := (hC k).exists_circle_mem
      (U := ((⋃ pq ∈ T.pairs, T.tube pq ∪ T.punctured pq) ∪ A ∪ B)ᶜ)
      (((isClosed_biUnion_finset fun q hq =>
        ((T.isCompact_tube hq).union (T.isCompact_punctured hq)).isClosed).union
          hA.isCompact.isClosed).union hB.isCompact.isClosed).isOpen_compl fun s => by
        rintro ((hy | hy) | hy)
        · obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hy
          exact disjoint_left.1 (hoff q hq) hy (hcore s)
        · exact hsock true (hA.inter_eq_cores.subset ⟨hy, Or.inl (hcore s)⟩) (hcore s)
        · exact hsock false (hB.inter_eq_cores.subset ⟨hy, Or.inl (Or.inl (hcore s))⟩) (hcore s)
    obtain ⟨δ', hδ', hD⟩ := T.exists_collar (hC k) (hcol k)
    refine ⟨min δ δ', lt_min hδ hδ', fun z w hz hw hmem => ?_⟩
    have hno := hout z w (hz.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
    refine hD z w (hz.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)) ?_
    obtain (hs | hA') | hB' := hmem
    · obtain ⟨j, y, hy, he⟩ | ⟨q, hq, hy⟩ := T.mem_iUnion_stage_iff.1 hs
      · exact mem_iUnion.2 ⟨j, y, T.kept_subset_closedBall j hy, he⟩
      · exact absurd (Or.inl (Or.inl (mem_iUnion₂.2 ⟨q, hq, hy⟩))) hno
    · exact absurd (Or.inl (Or.inr hA')) hno
    · exact absurd (Or.inr hB') hno

end DiscEmbedding
