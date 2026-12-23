/-
Null parallels from null pushed sockets.
-/
import Canon.Lemmas.DiscEmbedding.Grope.DualToriStage
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar

/-!
# Null parallels and cores from null pushed sockets

A socket pushed off its stage slides, over the punctured torus of its pair, to the parallel of the
dual line a quarter before it.  So when small pushes of the socket are null-homotopic in an open
set holding the pushed punctured torus and the parallel, so is that parallel.  This is what the
dual tori of the children need in a thin neighbourhood of a stage.  The core of the socket itself
dies likewise, by shrinking the push.

## Main results

* `DiscEmbedding.TubedDiscs.isNullIn_parallel_of_pushed_socket`: the parallel.
* `DiscEmbedding.IsTube.isNullIn_core_of_frequently`: the middle of a framed circle.
* `DiscEmbedding.TubedDiscs.isNullIn_socket_core_of_frequently`: the core of a socket.
-/

open Set Metric Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- When arbitrarily thin push-offs of a framed circle are null-homotopic in an open set holding
the circle, so is the circle. -/
theorem IsTube.isNullIn_core_of_frequently {K : ℂ × ℂ → M} (hK : IsTube J circlePeriods K)
    {Y : Set M} (hY : IsOpen Y) (hcore : ∀ x : ℝ, K ((x : ℂ), 0) ∈ Y)
    (hnull : ∃ᶠ w : ℂ in 𝓝 0, IsNullIn Y K 0 1 w) : IsNullIn Y K 0 1 0 := by
  obtain ⟨r, hr, hmem⟩ := hK.exists_circle_mem hY hcore
  obtain ⟨w, hw, hwr⟩ := (hnull.and_eventually (ball_mem_nhds (0 : ℂ) hr)).exists
  refine hw.of_homotopy (fun q => K ((q.2 : ℂ), ((1 - q.1 : ℝ) : ℂ) * w))
    (hK.contMDiff.continuous.comp (by fun_prop)).continuousOn
    (fun t ht x => hmem _ _ (by simpa using hr) ?_) (fun t _ x => ?_) (fun x => by simp)
    fun x => by simp
  · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
    exact (mul_le_of_le_one_left (norm_nonneg w) (by linarith [ht.1])).trans_lt
      (mem_ball_zero_iff.1 hwr)
  · simpa using hK.apply_add (mem_circlePeriods.2 ⟨1, by simp⟩) (x : ℂ) (((1 - t : ℝ) : ℂ) * w)

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

/-- The band between a middle line and its parallel a quarter before it is on the punctured
plane. -/
theorem quarter_band_mem_puncturedPlane {a b : ℂ} (hab : a = 1 ∧ b = I ∨ a = I ∧ b = 1) {u : ℝ}
    (hu : u ∈ Icc (-(1 / 4) : ℝ) 0) (x : ℝ) :
    (1 + I) / 2 + (u : ℂ) * a + b * x ∈ puncturedPlane T.tubeRadius := by
  intro l hl
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  have key : ∀ k : ℤ, (1 : ℝ) / 4 ≤ |1 / 2 + u - (k : ℝ)| := fun k => by
    rcases le_or_gt k 0 with h | h
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]
  refine T.tubeRadius_pos.2.2.le.trans ?_
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hab
  · refine le_trans ?_ (abs_re_le_norm _)
    simpa [hm] using key m
  · refine le_trans ?_ (abs_im_le_norm _)
    simpa [hn] using key n

/-- **Null parallels from null pushed sockets.** Let an open set hold the parallel of the socket
`!s` of a pair a quarter before the socket `s`, and the punctured torus pushed a little in the
imaginary direction. If small imaginary pushes of the socket `!s` are null-homotopic there, so is
that parallel: the push slides to the parallel over the pushed torus, then shrinks into it. -/
theorem isNullIn_parallel_of_pushed_socket (s : Bool) (pq : {pq // pq ∈ T.pairs}) {Y : Set M}
    (hY : IsOpen Y)
    (hline : ∀ x : ℝ, T.torus pq.1
      ((1 + I) / 2 + (-(1 / 4) : ℝ) * (if s then 1 else I) + (if s then I else 1) * x, 0) ∈ Y)
    (hband : ∀ᶠ η : ℝ in 𝓝[≠] 0, ∀ z ∈ puncturedPlane T.tubeRadius,
      T.torus pq.1 (z, (η : ℂ) * I) ∈ Y)
    (hnull : ∀ᶠ η : ℝ in 𝓝[≠] 0, IsNullIn Y (T.socket (!s) pq) 0 1 ((η : ℂ) * I)) :
    IsNullIn Y (T.torus pq.1) ((1 + I) / 2 + (-(1 / 4) : ℝ) * if s then 1 else I)
      (if s then I else 1) 0 := by
  set a : ℂ := if s then 1 else I with ha
  set b : ℂ := if s then I else 1 with hb
  set p₀ : ℂ := (1 + I) / 2 + (-(1 / 4) : ℝ) * a with hp₀
  have hab : a = 1 ∧ b = I ∨ a = I ∧ b = 1 := by cases s <;> simp [a, b]
  have hR := T.isTube_torus _ pq.2
  have hc : Continuous (T.torus pq.1) := hR.contMDiff.continuous
  have hbl : b ∈ gaussLattice := by
    cases s <;> simp [b] <;> exact AddSubgroup.subset_closure (by simp)
  have hper : ∀ z v : ℂ, T.torus pq.1 (z + b, v) = T.torus pq.1 (z, v) := fun z v =>
    hR.apply_add hbl z v
  -- small pushes of the parallel stay in the open set
  have hev : ∀ᶠ w : ℂ in 𝓝 0, ∀ x ∈ Icc (0 : ℝ) 1, T.torus pq.1 (p₀ + b * x, w) ∈ Y := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    refine ((hc.comp (by fun_prop : Continuous fun r : ℂ × ℝ =>
      (p₀ + b * r.2, r.1))).continuousAt (x := (0, x))).eventually_mem (hY.mem_nhds ?_)
    exact hline x
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set σ : ℝ := if s then -1 else 1 with hσ
  have hσt : Tendsto (fun η : ℝ => σ * η) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun η hη => ?_⟩
    · exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    · cases s <;> simpa [σ] using hη
  obtain ⟨η, ⟨hηn, hηb⟩, hηε⟩ := ((hnull.and (hσt.eventually hband)).and
    ((eventually_abs_sub_lt 0 hε).filter_mono nhdsWithin_le_nhds)).exists
  rw [sub_zero] at hηε
  set v : ℂ := ((σ * η : ℝ) : ℂ) * I with hv
  have hvε : ‖v‖ < ε := by
    cases s <;> simpa [v, σ] using hηε
  have h1 : IsNullIn Y (T.torus pq.1) p₀ b v := by
    refine hηn.of_homotopy (fun q => T.torus pq.1
      ((1 + I) / 2 + ((-(q.1 / 4) : ℝ) : ℂ) * a + b * q.2, v))
      (hc.comp (by fun_prop)).continuousOn (fun t ht x => hηb _ ?_) (fun t _ x => ?_)
      (fun x => ?_) fun x => ?_
    · exact T.quarter_band_mem_puncturedPlane hab
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ x
    · refine Eq.trans ?_ (hper _ _)
      congr 2
      push_cast
      ring
    · rw [T.socket_apply]
      cases s <;> simp [a, b, v, σ, OpenPartialHomeomorph.univBall_apply_zero]
    · simp [p₀, mul_comm]
  refine h1.of_homotopy (fun q => T.torus pq.1 (p₀ + b * q.2, ((1 - q.1 : ℝ) : ℂ) * v))
    (hc.comp (by fun_prop)).continuousOn (fun t ht x => ?_) (fun t _ x => ?_)
    (fun x => by simp [mul_comm]) fun x => by simp [mul_comm]
  · have hfr : T.torus pq.1 (p₀ + b * x, ((1 - t : ℝ) : ℂ) * v) =
        T.torus pq.1 (p₀ + b * (Int.fract x : ℝ), ((1 - t : ℝ) : ℂ) * v) := by
      refine (hR.eq_iff _ _).2 ⟨rfl, ?_⟩
      simp only
      rw [show p₀ + b * (Int.fract x : ℝ) - (p₀ + b * x) = (-⌊x⌋ : ℤ) • b by
        rw [Int.fract, zsmul_eq_mul]; push_cast; ring]
      exact AddSubgroup.zsmul_mem _ hbl _
    rw [hfr]
    refine hball ?_ _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    rw [dist_eq_norm, sub_zero, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ht.2])]
    exact (mul_le_of_le_one_left (norm_nonneg v) (by linarith [ht.1])).trans_lt hvε
  · refine Eq.trans ?_ (hper _ _)
    congr 2
    push_cast
    ring

/-- **Null socket cores from null pushed sockets.** If arbitrarily small pushes of a socket are
null-homotopic in an open set holding the punctured torus of its pair, so is its core. -/
theorem isNullIn_socket_core_of_frequently [IsManifold J ∞ M] (s : Bool)
    (pq : {pq // pq ∈ T.pairs}) {Y : Set M} (hY : IsOpen Y) (hpunct : T.punctured pq.1 ⊆ Y)
    (hnull : ∃ᶠ w : ℂ in 𝓝 0, IsNullIn Y (T.socket s pq) 0 1 w) :
    IsNullIn Y (T.socket s pq) 0 1 0 := by
  refine (T.isTube_socket s pq).isNullIn_core_of_frequently hY (fun x => hpunct ?_) hnull
  refine ⟨_, T.quarter_band_mem_puncturedPlane (a := if s then I else 1)
    (b := if s then 1 else I) (by cases s <;> simp) ⟨by norm_num, le_rfl⟩ x, ?_⟩
  simp [T.socket_apply, OpenPartialHomeomorph.univBall_apply_zero]

end TubedDiscs

end DiscEmbedding
