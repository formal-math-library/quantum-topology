import Canon.Bridge.Proofs.Knot.Movie.FlatGraph
import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Cobordisms with one circle over a disc

A cobordism has the shape of a birth or a death over a disc when it rests outside the disc and its
level over the disc is, on one side of a time `τ`, a round circle at a constant height, and empty on
the other side. The squared radius `ρ t` is an arbitrary function: the time may have degenerate or
further critical points on the surface. At each of them the radius is strictly monotone in the
time nearby.

## Main definitions

* `Canon.sqDistTo c z`: the squared distance of `z` from `c`;
* `Canon.LinkCobordism.IsCircleShape`.

## Main results

* `Canon.LinkCobordism.IsCircleShape.rho_time`, `Canon.LinkCobordism.IsCircleShape.apex_mem`,
  `Canon.LinkCobordism.IsCircleShape.continuousOn_rho`;
* `Canon.LinkCobordism.IsCircleShape.strictMono_or_strictAnti`;
* `Canon.LinkCobordism.IsCircleShape.eventually_isShearCritical_eq`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

/-- The squared Euclidean distance of a point of the plane from `c`. -/
def sqDistTo (c z : ℝ × ℝ) : ℝ := (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2

theorem sqDistTo_self (c : ℝ × ℝ) : sqDistTo c c = 0 := by simp [sqDistTo]

theorem sqDistTo_nonneg (c z : ℝ × ℝ) : 0 ≤ sqDistTo c z := by
  unfold sqDistTo; positivity

theorem sqDistTo_eq_zero {c z : ℝ × ℝ} : sqDistTo c z = 0 ↔ z = c := by
  refine ⟨fun h => ?_, fun h => h ▸ sqDistTo_self c⟩
  have h₁ := sq_nonneg (z.1 - c.1)
  have h₂ := sq_nonneg (z.2 - c.2)
  unfold sqDistTo at h
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
    (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))

theorem sqDistTo_pos {c z : ℝ × ℝ} (h : z ≠ c) : 0 < sqDistTo c z :=
  (sqDistTo_nonneg c z).lt_of_ne fun e => h (sqDistTo_eq_zero.1 e.symm)

theorem sqDistTo_add_smul (c v : ℝ × ℝ) (s : ℝ) :
    sqDistTo c (c + s • v) = s ^ 2 * sqDistTo c (c + v) := by
  simp [sqDistTo]; ring

theorem contDiff_sqDistTo (c : ℝ × ℝ) : ContDiff ℝ ∞ (sqDistTo c) := by
  unfold sqDistTo; fun_prop

theorem mem_roundDisc_iff {c z : ℝ × ℝ} {r : ℝ} : z ∈ roundDisc c r ↔ sqDistTo c z ≤ r ^ 2 :=
  Iff.rfl

theorem mem_openRoundDisc_iff {c z : ℝ × ℝ} {r : ℝ} :
    z ∈ openRoundDisc c r ↔ sqDistTo c z < r ^ 2 := Iff.rfl

/-- At a local minimum the second derivative is not negative. -/
theorem deriv_deriv_nonneg_of_isLocalMin {φ : ℝ → ℝ} {x : ℝ} (h : IsLocalMin φ x)
    (hc : ContinuousAt φ x) : 0 ≤ deriv (deriv φ) x := by
  by_contra hneg
  push Not at hneg
  have hmax : IsLocalMax φ x := isLocalMax_of_deriv_deriv_neg hneg h.deriv_eq_zero hc
  have heq : φ =ᶠ[𝓝 x] fun _ => φ x :=
    (h.and hmax).mono fun y hy => le_antisymm hy.2 hy.1
  rw [heq.deriv.deriv_eq] at hneg
  simp at hneg

namespace LinkCobordism

variable {L₀ L₁ : Link}

/-- Over the closed disc of centre `c` and radius `r` the level of the surface is, at the times on
the side `σ` of `τ`, the round circle of squared radius `ρ t` about `c` at the height `h`, and it is
empty at the other times; outside the disc it is the set `K`, which misses the disc. -/
structure IsCircleShape (S : LinkCobordism L₀ L₁) (K : Set (EuclideanSpace ℝ (Fin 3)))
    (c : ℝ × ℝ) (r h τ σ : ℝ) (ρ : ℝ → ℝ) : Prop where
  /-- The disc is not empty. -/
  radius_pos : 0 < r
  /-- The time of the change is inside the slab. -/
  time_mem : τ ∈ Ioo (0 : ℝ) 1
  /-- The side is the later or the earlier one. -/
  sign : σ = 1 ∨ σ = -1
  /-- The resting part is closed. -/
  isClosed : IsClosed K
  /-- It misses the disc. -/
  missed : ∀ x ∈ K, (x 0, x 1) ∉ roundDisc c r
  /-- Outside the disc the surface rests. -/
  outside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ roundDisc c r →
    ((x, t) ∈ S.carrier ↔ x ∈ K)
  /-- Over the disc the level is a circle. -/
  inside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∈ roundDisc c r →
    ((x, t) ∈ S.carrier ↔ x 2 = h ∧ sqDistTo c (x 0, x 1) = ρ t)
  /-- The circle is inside the disc on one side. -/
  after : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ * (t - τ) → 0 < ρ t ∧ ρ t < r ^ 2
  /-- It is empty on the other. -/
  before : ∀ t ∈ Icc (0 : ℝ) 1, σ * (t - τ) < 0 → ρ t < 0

namespace IsCircleShape

variable {S : LinkCobordism L₀ L₁} {K : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ × ℝ}
  {r h τ σ : ℝ} {ρ : ℝ → ℝ} {p : SpaceTime}

/-- Near a point over the disc the surface consists of points of circles. -/
theorem eventually_inside (hS : S.IsCircleShape K c r h τ σ ρ)
    (hd : shadowPoint p ∈ roundDisc c r) :
    ∀ᶠ q in 𝓝[S.carrier] p, shadowPoint q ∈ roundDisc c r ∧ q.1 2 = h ∧
      sqDistTo c (shadowPoint q) = ρ q.2 := by
  have hK : ∀ᶠ q in 𝓝 p, q.1 ∉ K :=
    continuous_fst.continuousAt.eventually
      (hS.isClosed.isOpen_compl.mem_nhds fun hp => hS.missed _ hp hd)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hK, self_mem_nhdsWithin] with q hq hqS
  have hdisc : shadowPoint q ∈ roundDisc c r := by_contra fun hn =>
    hq ((hS.outside q.2 (S.mem_slab q hqS) q.1 hn).1 hqS)
  exact ⟨hdisc, (hS.inside q.2 (S.mem_slab q hqS) q.1 hdisc).1 hqS⟩

/-- A point over the disc is a point of a circle. -/
theorem height_and_sqDistTo (hS : S.IsCircleShape K c r h τ σ ρ) (hp : p ∈ S.carrier)
    (hd : shadowPoint p ∈ roundDisc c r) : p.1 2 = h ∧ sqDistTo c (shadowPoint p) = ρ p.2 :=
  (hS.inside p.2 (S.mem_slab p hp) p.1 hd).1 hp

/-- The surface has no point over the disc on the empty side. -/
theorem side_nonneg (hS : S.IsCircleShape K c r h τ σ ρ) (hp : p ∈ S.carrier)
    (hd : shadowPoint p ∈ roundDisc c r) : 0 ≤ σ * (p.2 - τ) := by
  by_contra hn
  push Not at hn
  linarith [hS.before p.2 (S.mem_slab p hp) hn, (hS.height_and_sqDistTo hp hd).2,
    sqDistTo_nonneg c (shadowPoint p)]

/-- The point of the circle at the time `t` in the first direction. -/
theorem exists_circle_point (hS : S.IsCircleShape K c r h τ σ ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : 0 ≤ ρ t) (hr : ρ t ≤ r ^ 2) :
    ((flatPoint h (c + Real.sqrt (ρ t) • (1, 0)), t) : SpaceTime) ∈ S.carrier ∧
      (c + Real.sqrt (ρ t) • (1, 0) : ℝ × ℝ) ∈ roundDisc c r ∧
      sqDistTo c (c + Real.sqrt (ρ t) • (1, 0)) = ρ t := by
  have he : sqDistTo c (c + Real.sqrt (ρ t) • (1, 0)) = ρ t := by
    simp [sqDistTo, Real.sq_sqrt h0]
  refine ⟨(hS.inside t ht _ ?_).2 ⟨rfl, he⟩, mem_roundDisc_iff.2 (he.le.trans hr), he⟩
  exact mem_roundDisc_iff.2 (he.le.trans hr)

/-- The surface has a point over the disc at the time of the change. -/
theorem exists_mem_time (hS : S.IsCircleShape K c r h τ σ ρ) :
    ∃ p ∈ S.carrier, shadowPoint p ∈ roundDisc c r ∧ p.2 = τ := by
  have hclosed : IsClosed (shadowPoint ⁻¹' roundDisc c r) :=
    (isClosed_le (by fun_prop) continuous_const).preimage (by unfold shadowPoint; fun_prop)
  have hP : IsCompact ((fun q : SpaceTime => q.2) '' (S.carrier ∩ shadowPoint ⁻¹' roundDisc c r)) :=
    (S.isCompact.inter_right hclosed).image continuous_snd
  have hlim : Tendsto (fun e : ℝ => τ + σ * e) (𝓝[>] 0) (𝓝 τ) :=
    (Continuous.tendsto' (by fun_prop) 0 τ (by simp)).mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ e in 𝓝[>] (0 : ℝ), τ + σ * e ∈ Icc (0 : ℝ) 1 :=
    hlim.eventually (Icc_mem_nhds hS.time_mem.1 hS.time_mem.2)
  have hmem := hP.isClosed.mem_of_tendsto hlim ?_
  · obtain ⟨p, ⟨hp, hd⟩, hp2⟩ := hmem
    exact ⟨p, hp, hd, hp2⟩
  filter_upwards [hI, self_mem_nhdsWithin] with e he he0
  have hside : 0 < σ * (τ + σ * e - τ) := by
    rcases hS.sign with rfl | rfl <;> simpa using he0
  obtain ⟨h0, hr⟩ := hS.after _ he hside
  obtain ⟨hm, hd, -⟩ := hS.exists_circle_point he h0.le hr.le
  exact ⟨_, ⟨hm, hd⟩, rfl⟩

/-- Near a critical point over the disc the surface is a graph over the plane whose levels are
circles. -/
theorem exists_graph (hS : S.IsCircleShape K c r h τ σ ρ) (hp : S.IsCriticalPoint p)
    (hd : shadowPoint p ∈ roundDisc c r) (hint : p.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ U f, S.IsFlatGraph h p U f ∧ ∀ z ∈ U,
      z ∈ roundDisc c r ∧ ρ (f z) = sqDistTo c z ∧ 0 ≤ σ * (f z - τ) := by
  obtain ⟨U, f, hG⟩ := hp.exists_flatGraph hint
    ((hS.eventually_inside hd).mono fun q hq => hq.2.1)
  have he : ((flatPoint h (shadowPoint p), f (shadowPoint p)) : SpaceTime) = p :=
    Prod.ext (eq_flatPoint hG.height).symm hG.apply_shadowPoint
  have ht : Tendsto (fun z => ((flatPoint h z, f z) : SpaceTime)) (𝓝 (shadowPoint p))
      (𝓝[S.carrier] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (hG.isOpen.eventually_mem hG.mem).mono hG.mem_carrier⟩
    have := ((contDiff_flatPoint h).continuous.continuousAt.prodMk
      (hG.differentiableAt hG.mem).continuousAt : ContinuousAt
        (fun z => ((flatPoint h z, f z) : SpaceTime)) (shadowPoint p))
    rwa [ContinuousAt, he] at this
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 (ht.eventually (hS.eventually_inside hd))
  refine ⟨U ∩ V, f, ⟨hG.isOpen.inter hVo, ⟨hG.mem, hpV⟩, hG.contDiffOn.mono inter_subset_left,
    hG.apply_shadowPoint, hG.height, fun z hz => hG.mem_carrier z hz.1, ?_⟩, fun z hz => ?_⟩
  · filter_upwards [hG.eventually_mem,
      eventually_nhdsWithin_of_eventually_nhds ((show Continuous shadowPoint by
        unfold shadowPoint; fun_prop).continuousAt.eventually (hVo.mem_nhds hpV))] with q hq hqV
    exact ⟨⟨hq.1, hqV⟩, hq.2⟩
  · obtain ⟨hdz, -, hsq⟩ := hV z hz.2
    exact ⟨hdz, hsq.symm, hS.side_nonneg (hG.mem_carrier z hz.1) hdz⟩

/-- A point over the disc at the time of the change is critical. -/
theorem isCriticalPoint_of_time (hS : S.IsCircleShape K c r h τ σ ρ) (hp : p ∈ S.carrier)
    (hd : shadowPoint p ∈ roundDisc c r) (hpt : p.2 = τ) : S.IsCriticalPoint p := by
  refine (isShearCritical_zero_iff hp).1 (isShearCritical_of_isLocalExtrOn
    (B := fun _ => (0 : ℝ)) (differentiable_const _) hp (hpt ▸ hS.time_mem) ?_)
  have hside : ∀ᶠ q in 𝓝[S.carrier] p, 0 ≤ σ * (q.2 - τ) := by
    filter_upwards [hS.eventually_inside hd, self_mem_nhdsWithin] with q hq hqS
    exact hS.side_nonneg hqS hq.1
  rcases hS.sign with rfl | rfl
  · exact .inl (hside.mono fun q hq => by simp only [zero_mul, add_zero, hpt]; linarith)
  · exact .inr (hside.mono fun q hq => by simp only [zero_mul, add_zero, hpt]; linarith)

/-- Along a ray in a graph of circles the time is one-to-one. -/
theorem injOn_ray {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hU : ∀ z ∈ U, ρ (f z) = sqDistTo c z) {v : ℝ × ℝ} (hv : v ≠ 0) {I : Set ℝ}
    (hI : ∀ s ∈ I, 0 ≤ s ∧ c + s • v ∈ U) : InjOn (fun s : ℝ => f (c + s • v)) I := by
  intro s hs u hu he
  have := congrArg ρ he
  rw [hU _ (hI s hs).2, hU _ (hI u hu).2, sqDistTo_add_smul c v s, sqDistTo_add_smul c v u] at this
  exact (sq_eq_sq₀ (hI s hs).1 (hI u hu).1).1 (mul_right_cancel₀
    (sqDistTo_pos fun e => hv (by simpa using e)).ne' this)

/-- At the time of the change the circle is a point. -/
theorem rho_time (hS : S.IsCircleShape K c r h τ σ ρ) : ρ τ = 0 := by
  obtain ⟨p, hp, hd, hpt⟩ := hS.exists_mem_time
  by_contra hne
  obtain ⟨U, f, hG, hU⟩ :=
    hS.exists_graph (hS.isCriticalPoint_of_time hp hd hpt) hd (hpt ▸ hS.time_mem)
  set v := shadowPoint p - c with hv
  have hzv : c + (1 : ℝ) • v = shadowPoint p := by simp [v]
  have hv0 : v ≠ 0 := fun e => hne <| by
    have := (hU _ hG.mem).2.1
    rwa [hG.apply_shadowPoint, hpt, show shadowPoint p = c from sub_eq_zero.1 e,
      sqDistTo_self] at this
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1
    (hG.isOpen.preimage (show Continuous fun s : ℝ => c + s • v by fun_prop)) 1
    (show c + (1 : ℝ) • v ∈ U by rw [hzv]; exact hG.mem)
  set e := min (η / 2) (1 / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e ≤ η / 2 ∧ e ≤ 1 / 2 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hI : ∀ s ∈ Icc (1 - e) (1 + e), 0 ≤ s ∧ c + s • v ∈ U := fun s hs =>
    ⟨by linarith [hs.1], hsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])⟩
  have hcont : ContinuousOn (fun s : ℝ => f (c + s • v)) (Icc (1 - e) (1 + e)) :=
    hG.contDiffOn.continuousOn.comp (by fun_prop) fun s hs => (hI s hs).2
  have h1 : f (c + (1 : ℝ) • v) = τ := by rw [hzv, hG.apply_shadowPoint, hpt]
  have hm : (1 : ℝ) - e < 1 ∧ (1 : ℝ) < 1 + e := ⟨by linarith, by linarith⟩
  have hb := (hU _ (hI (1 - e) ⟨le_rfl, by linarith⟩).2).2.2
  have hc := (hU _ (hI (1 + e) ⟨by linarith, le_rfl⟩).2).2.2
  rcases hcont.strictMonoOn_of_injOn_Icc' (by linarith)
    (injOn_ray (fun z hz => (hU z hz).2.1) hv0 hI) with hmono | hanti
  · have l := hmono ⟨le_rfl, by linarith⟩ ⟨hm.1.le, hm.2.le⟩ hm.1
    have g := hmono ⟨hm.1.le, hm.2.le⟩ ⟨by linarith, le_rfl⟩ hm.2
    simp only [h1] at l g
    rcases hS.sign with rfl | rfl <;> linarith
  · have l := hanti ⟨le_rfl, by linarith⟩ ⟨hm.1.le, hm.2.le⟩ hm.1
    have g := hanti ⟨hm.1.le, hm.2.le⟩ ⟨by linarith, le_rfl⟩ hm.2
    simp only [h1] at l g
    rcases hS.sign with rfl | rfl <;> linarith

/-- The centre at the time of the change is on the surface. -/
theorem apex_mem (hS : S.IsCircleShape K c r h τ σ ρ) :
    ((flatPoint h c, τ) : SpaceTime) ∈ S.carrier :=
  (hS.inside τ (Ioo_subset_Icc_self hS.time_mem) _
    (mem_roundDisc_iff.2 (by simpa [sqDistTo_self] using sq_nonneg r))).2
    ⟨rfl, by simp [sqDistTo_self, hS.rho_time]⟩

/-- The times of the circle. -/
def times (τ σ : ℝ) : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ σ * (t - τ)}

/-- The squared radius is from nought to less than the square of the radius of the disc. -/
theorem rho_mem (hS : S.IsCircleShape K c r h τ σ ρ) {t : ℝ} (ht : t ∈ times τ σ) :
    0 ≤ ρ t ∧ ρ t < r ^ 2 := by
  rcases ht.2.eq_or_lt with h0 | h0
  · have : t = τ := by
      rcases hS.sign with rfl | rfl <;> linarith
    rw [this, hS.rho_time]
    exact ⟨le_rfl, pow_pos hS.radius_pos 2⟩
  · exact (hS.after t ht.1 h0).imp_left le_of_lt

/-- The squared radius is continuous at the times of the circle. -/
theorem continuousOn_rho (hS : S.IsCircleShape K c r h τ σ ρ) : ContinuousOn ρ (times τ σ) := by
  have hgraph : IsClosed {y : ℝ × ℝ | y.1 ∈ times τ σ ∧ y.2 = ρ y.1} := by
    have hP : IsCompact (S.carrier ∩ shadowPoint ⁻¹' roundDisc c r) :=
      S.isCompact.inter_right ((isClosed_le (by fun_prop) continuous_const).preimage
        (by unfold shadowPoint; fun_prop))
    convert (hP.image (f := fun q : SpaceTime => (q.2, sqDistTo c (shadowPoint q)))
      (by unfold shadowPoint sqDistTo; fun_prop)).isClosed using 1
    ext ⟨t, a⟩
    simp only [mem_ofPred_eq, mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨ht, rfl⟩
      obtain ⟨hm, hd, hsq⟩ :=
        hS.exists_circle_point ht.1 (hS.rho_mem ht).1 (hS.rho_mem ht).2.le
      exact ⟨_, ⟨hm, hd⟩, Prod.ext rfl hsq⟩
    · rintro ⟨q, ⟨hq, hd⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact ⟨⟨S.mem_slab q hq, hS.side_nonneg hq hd⟩, (hS.height_and_sqDistTo hq hd).2⟩
  intro t ht
  refine tendsto_of_seq_tendsto fun x hx => tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨hxt, hxmem⟩ := tendsto_nhdsWithin_iff.1 (hx.comp hns)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hxmem
  obtain ⟨a, -, ms, hms, ha⟩ := (isCompact_Icc (a := 0) (b := r ^ 2)).tendsto_subseq
    (x := fun n => ρ (x (ns (n + N)))) fun n =>
      ⟨(hS.rho_mem (hN _ (Nat.le_add_left N n))).1, (hS.rho_mem (hN _ (Nat.le_add_left N n))).2.le⟩
  refine ⟨fun n => ms n + N, ?_⟩
  have hlim : Tendsto (fun n => (x (ns (ms n + N)), ρ (x (ns (ms n + N))))) atTop (𝓝 (t, a)) :=
    ((hxt.comp (tendsto_add_atTop_nat N)).comp hms.tendsto_atTop).prodMk_nhds ha
  have hta := (hgraph.mem_of_tendsto hlim
    (Eventually.of_forall fun n => ⟨hN _ (Nat.le_add_left N _), rfl⟩)).2
  simp only at hta
  exact hta ▸ ha

/-- Where a strictly monotone `φ` has `ρ (φ s) = s ^ 2 * k` the function `ρ` is monotone alike. -/
theorem strictMonoOn_of_ray {φ : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hk : 0 < k)
    (hc : ContinuousOn φ (Icc a b)) (hρ : ∀ s ∈ Icc a b, ρ (φ s) = s ^ 2 * k) :
    (StrictMonoOn φ (Icc a b) → StrictMonoOn ρ (Icc (φ a) (φ b))) ∧
      (StrictAntiOn φ (Icc a b) → StrictAntiOn ρ (Icc (φ b) (φ a))) := by
  constructor
  · intro hm y hy y' hy' hlt
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hab hc hy
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hab hc hy'
    rw [hρ s hs, hρ u hu]
    have hsu : s < u := (hm.lt_iff_lt hs hu).1 hlt
    have : 0 ≤ s := ha.trans hs.1
    gcongr
  · intro hm y hy y' hy' hlt
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc' hab hc hy
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' hab hc hy'
    rw [hρ s hs, hρ u hu]
    have hsu : u < s := (hm.lt_iff_gt hs hu).1 hlt
    have : 0 ≤ u := ha.trans hu.1
    gcongr

/-- The radius of the circle rises with the time near `t`. -/
def RisesNear (ρ : ℝ → ℝ) (τ σ t : ℝ) : Prop :=
  ∃ ε > 0, StrictMonoOn ρ (times τ σ ∩ Metric.ball t ε)

/-- The radius of the circle falls with the time near `t`. -/
def FallsNear (ρ : ℝ → ℝ) (τ σ t : ℝ) : Prop :=
  ∃ ε > 0, StrictAntiOn ρ (times τ σ ∩ Metric.ball t ε)

/-- Near a critical point over the disc the radius is strictly monotone in the time. -/
theorem strictMono_or_strictAnti (hS : S.IsCircleShape K c r h τ σ ρ) (hp : S.IsCriticalPoint p)
    (hd : shadowPoint p ∈ roundDisc c r) (hint : p.2 ∈ Ioo (0 : ℝ) 1) :
    RisesNear ρ τ σ p.2 ∨ FallsNear ρ τ σ p.2 := by
  obtain ⟨U, f, hG, hU⟩ := hS.exists_graph hp hd hint
  by_cases hz : shadowPoint p = c
  · -- the point of the change: rays begin at it
    have hpt : f c = τ ∧ p.2 = τ := by
      have h0 := (hS.height_and_sqDistTo hp.1 hd).2
      rw [hz, sqDistTo_self] at h0
      have : p.2 = τ := by
        rcases (hS.side_nonneg hp.1 hd).eq_or_lt with e | e
        · rcases hS.sign with rfl | rfl <;> linarith
        · linarith [(hS.after p.2 (S.mem_slab p hp.1) e).1]
      exact ⟨by rw [← this, ← hG.apply_shadowPoint, hz], this⟩
    obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1
      (hG.isOpen.preimage (show Continuous fun s : ℝ => c + s • ((1 : ℝ), (0 : ℝ)) by fun_prop)) 0
      (show c + (0 : ℝ) • ((1 : ℝ), (0 : ℝ)) ∈ U by simpa [← hz] using hG.mem)
    have hI : ∀ s ∈ Icc 0 (η / 2), 0 ≤ s ∧ c + s • ((1 : ℝ), (0 : ℝ)) ∈ U := fun s hs =>
      ⟨hs.1, hsub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
        linarith [hs.1, hs.2])⟩
    set φ := fun s : ℝ => f (c + s • ((1 : ℝ), (0 : ℝ))) with hφ
    have hcont : ContinuousOn φ (Icc 0 (η / 2)) :=
      hG.contDiffOn.continuousOn.comp (by fun_prop) fun s hs => (hI s hs).2
    have hρ : ∀ s ∈ Icc 0 (η / 2), ρ (φ s) = s ^ 2 * 1 := fun s hs => by
      rw [hφ, (hU _ (hI s hs).2).2.1, sqDistTo_add_smul]
      simp [sqDistTo]
    have h0 : φ 0 = τ := by simp [φ, hpt.1, ← Prod.zero_eq_mk]
    have hside := (hU _ (hI (η / 2) ⟨by linarith, le_rfl⟩).2).2.2
    have hmt := strictMonoOn_of_ray (a := 0) (b := η / 2) (by linarith) le_rfl one_pos hcont hρ
    rw [h0] at hmt
    rcases hcont.strictMonoOn_of_injOn_Icc' (by linarith)
      (injOn_ray (fun z hz => (hU z hz).2.1) (by simp) hI) with hm | hm
    · have hlt : τ < φ (η / 2) := h0 ▸ hm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      refine .inl ⟨φ (η / 2) - τ, by linarith, (hmt.1 hm).mono fun y hy => ?_⟩
      have h1 := hy.2
      rw [hpt.2, Metric.mem_ball, Real.dist_eq, abs_lt] at h1
      rcases hS.sign with rfl | rfl
      · exact ⟨by linarith [hy.1.2], by linarith⟩
      · nlinarith
    · have hlt : φ (η / 2) < τ := h0 ▸ hm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      refine .inr ⟨τ - φ (η / 2), by linarith, (hmt.2 hm).mono fun y hy => ?_⟩
      have h1 := hy.2
      rw [hpt.2, Metric.mem_ball, Real.dist_eq, abs_lt] at h1
      rcases hS.sign with rfl | rfl
      · nlinarith
      · exact ⟨by linarith, by linarith [hy.1.2]⟩
  · set v := shadowPoint p - c with hv
    have hzv : c + (1 : ℝ) • v = shadowPoint p := by simp [v]
    have hv0 : v ≠ 0 := fun e => hz (sub_eq_zero.1 e)
    obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1
      (hG.isOpen.preimage (show Continuous fun s : ℝ => c + s • v by fun_prop)) 1
      (show c + (1 : ℝ) • v ∈ U by rw [hzv]; exact hG.mem)
    set e := min (η / 2) (1 / 2) with he
    have he0 : 0 < e := lt_min (by linarith) (by norm_num)
    have he1 : e ≤ η / 2 ∧ e ≤ 1 / 2 := ⟨min_le_left _ _, min_le_right _ _⟩
    have hI : ∀ s ∈ Icc (1 - e) (1 + e), 0 ≤ s ∧ c + s • v ∈ U := fun s hs =>
      ⟨by linarith [hs.1], hsub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])⟩
    set φ := fun s : ℝ => f (c + s • v) with hφ
    have hcont : ContinuousOn φ (Icc (1 - e) (1 + e)) :=
      hG.contDiffOn.continuousOn.comp (by fun_prop) fun s hs => (hI s hs).2
    have hρ : ∀ s ∈ Icc (1 - e) (1 + e), ρ (φ s) = s ^ 2 * sqDistTo c (c + v) := fun s hs => by
      rw [hφ, (hU _ (hI s hs).2).2.1, sqDistTo_add_smul]
    have hk : 0 < sqDistTo c (c + v) := sqDistTo_pos (by simpa using hv0)
    have h1 : φ 1 = p.2 := by rw [hφ]; simp only [hzv, hG.apply_shadowPoint]
    have hmt := strictMonoOn_of_ray (by linarith : 1 - e ≤ 1 + e) (by linarith) hk hcont hρ
    have hmid : (1 : ℝ) ∈ Icc (1 - e) (1 + e) := ⟨by linarith, by linarith⟩
    rcases hcont.strictMonoOn_of_injOn_Icc' (by linarith)
      (injOn_ray (fun z hz => (hU z hz).2.1) hv0 hI) with hm | hm
    · have l := hm ⟨le_rfl, by linarith⟩ hmid (by linarith)
      have g := hm hmid ⟨by linarith, le_rfl⟩ (by linarith : 1 < 1 + e)
      rw [h1] at l g
      refine .inl ⟨min (p.2 - φ (1 - e)) (φ (1 + e) - p.2), lt_min (by linarith) (by linarith),
        (hmt.1 hm).mono fun y hy => ?_⟩
      have h2 := hy.2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h2
      constructor <;> linarith [h2.1, h2.2, min_le_left (p.2 - φ (1 - e)) (φ (1 + e) - p.2),
        min_le_right (p.2 - φ (1 - e)) (φ (1 + e) - p.2)]
    · have l := hm ⟨le_rfl, by linarith⟩ hmid (by linarith)
      have g := hm hmid ⟨by linarith, le_rfl⟩ (by linarith : 1 < 1 + e)
      rw [h1] at l g
      refine .inr ⟨min (p.2 - φ (1 + e)) (φ (1 - e) - p.2), lt_min (by linarith) (by linarith),
        (hmt.2 hm).mono fun y hy => ?_⟩
      have h2 := hy.2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h2
      constructor <;> linarith [h2.1, h2.2, min_le_left (p.2 - φ (1 + e)) (φ (1 - e) - p.2),
        min_le_right (p.2 - φ (1 + e)) (φ (1 - e) - p.2)]

/-- Near a critical point over the disc a shear by a weight of the sign of the monotonicity times
the squared distance from the centre leaves no stationary point but the point of the change. -/
theorem eventually_isShearCritical_eq (hS : S.IsCircleShape K c r h τ σ ρ)
    (hp : S.IsCriticalPoint p) (hd : shadowPoint p ∈ roundDisc c r) (hint : p.2 ∈ Ioo (0 : ℝ) 1)
    {B : SpaceTime → ℝ} {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hB : B =ᶠ[𝓝 p] fun q => β q.2 * sqDistTo c (shadowPoint q))
    (hrise : RisesNear ρ τ σ p.2 → 0 < β p.2) (hfall : FallsNear ρ τ σ p.2 → β p.2 < 0) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[S.carrier] p,
      S.IsShearCritical B x.1 x.2 → x.2 = (flatPoint h c, τ) := by
  obtain ⟨U, f, hG, hU⟩ := hS.exists_graph hp hd hint
  -- the radial derivative has the sign of `β`
  obtain ⟨ε, hε, hmonoε, hβsign⟩ : ∃ ε > 0,
      (StrictMonoOn ρ (times τ σ ∩ Metric.ball p.2 ε) ∧ 0 < β p.2 ∨
        StrictAntiOn ρ (times τ σ ∩ Metric.ball p.2 ε) ∧ β p.2 < 0) ∧ β p.2 ≠ 0 := by
    rcases hS.strictMono_or_strictAnti hp hd hint with ⟨ε, hε, hm⟩ | ⟨ε, hε, hm⟩
    · exact ⟨ε, hε, .inl ⟨hm, hrise ⟨ε, hε, hm⟩⟩, (hrise ⟨ε, hε, hm⟩).ne'⟩
    · exact ⟨ε, hε, .inr ⟨hm, hfall ⟨ε, hε, hm⟩⟩, (hfall ⟨ε, hε, hm⟩).ne⟩
  set z₀ := shadowPoint p
  have hf0 : f z₀ = p.2 := hG.apply_shadowPoint
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ f z ∈ Metric.ball p.2 ε ∧ 0 < β (f z) * β p.2 ∧
      B =ᶠ[𝓝 (flatPoint h z, f z)] fun q => β q.2 * sqDistTo c (shadowPoint q) := by
    have hfc : ContinuousAt f z₀ := (hG.differentiableAt hG.mem).continuousAt
    have hgc : ContinuousAt (fun z => ((flatPoint h z, f z) : SpaceTime)) z₀ :=
      (contDiff_flatPoint h).continuous.continuousAt.prodMk hfc
    have he : ((flatPoint h z₀, f z₀) : SpaceTime) = p :=
      Prod.ext (eq_flatPoint hG.height).symm hG.apply_shadowPoint
    refine (hG.isOpen.eventually_mem hG.mem).and
      ((hfc.eventually (Metric.isOpen_ball.mem_nhds
          (by rw [hf0]; exact Metric.mem_ball_self hε))).and
      (((hβ.continuous.continuousAt.comp hfc).mul continuousAt_const |>.eventually_const_lt
        (show 0 < β (f z₀) * β p.2 by rw [hf0]; exact mul_self_pos.2 hβsign)).and
      (hgc.eventually (p := fun q => B =ᶠ[𝓝 q] fun q => β q.2 * sqDistTo c (shadowPoint q)) ?_)))
    show ∀ᶠ y in 𝓝 ((flatPoint h z₀, f z₀) : SpaceTime), _
    rw [he]
    exact hB.eventuallyEq_nhds
  have hfac : ∀ᶠ x in 𝓝 (0 : ℝ) ×ˢ 𝓝 z₀,
      0 < 1 + x.1 * (deriv β (f x.2) * sqDistTo c x.2) := by
    have hd' : Tendsto (fun x : ℝ × (ℝ × ℝ) => deriv β (f x.2) * sqDistTo c x.2)
        (𝓝 (0 : ℝ) ×ˢ 𝓝 z₀) (𝓝 (deriv β (f z₀) * sqDistTo c z₀)) :=
      ((((hβ.continuous_deriv (by simp)).continuousAt.comp
        (hG.differentiableAt hG.mem).continuousAt).mul
        (contDiff_sqDistTo c).continuous.continuousAt).tendsto).comp tendsto_snd
    have := tendsto_const_nhds (x := (1 : ℝ)).add ((tendsto_fst (f := 𝓝 (0 : ℝ))).mul hd')
    simp only [zero_mul, add_zero] at this
    exact this.eventually_const_lt one_pos
  have hshadow : Tendsto shadowPoint (𝓝[S.carrier] p) (𝓝 z₀) :=
    ((show Continuous shadowPoint by unfold shadowPoint; fun_prop).tendsto p).mono_left
      nhdsWithin_le_nhds
  filter_upwards [((tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk
      (hshadow.comp tendsto_snd)).eventually hfac, (hshadow.comp tendsto_snd).eventually hnear,
    tendsto_snd.eventually hG.eventually_mem, tendsto_fst.eventually self_mem_nhdsWithin]
    with ⟨δ, q⟩ hfacq ⟨hzU, hball, hsgn, hBeq⟩ ⟨_, hq2, hqh⟩ hδ hcrit
  simp only [Function.comp_apply] at hfacq hzU hball hsgn hBeq
  set z := shadowPoint q
  have hq : q = (flatPoint h z, f z) := Prod.ext (eq_flatPoint hqh) hq2
  by_cases hzc : z = c
  · rw [hq, hzc]
    refine Prod.ext rfl (?_ : f c = τ)
    have h0 := (hU c (hzc ▸ hzU))
    rw [sqDistTo_self] at h0
    rcases h0.2.2.eq_or_lt with e | e
    · rcases hS.sign with rfl | rfl <;> linarith
    · have hslab := S.mem_slab _ (hG.mem_carrier c (hzc ▸ hzU))
      linarith [(hS.after _ hslab e).1, h0.2.1]
  exfalso
  set v := z - c
  have hv : c + v = z := by simp [v]
  have hk : 0 < sqDistTo c z := sqDistTo_pos hzc
  set D := fderiv ℝ f z v
  -- the radial derivative of the time
  have hφd : HasDerivAt (fun s : ℝ => f (c + s • v)) D 1 := by
    refine (hG.differentiableAt hzU).hasFDerivAt.comp_hasDerivAt_of_eq 1 ?_ (by simp [v])
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const v).const_add c
  have hev : ∀ᶠ s in 𝓝 (1 : ℝ), 0 < s ∧ c + s • v ∈ U ∧ f (c + s • v) ∈ Metric.ball p.2 ε :=
    (eventually_gt_nhds one_pos).and
      (((show Continuous fun s : ℝ => c + s • v by fun_prop).continuousAt.eventually
        (hG.isOpen.mem_nhds (by simpa [hv] using hzU))).and
        (hφd.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by simpa [hv] using hball))))
  obtain ⟨η, hη, hball'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hρs : ∀ s ∈ Metric.ball (1 : ℝ) η, ρ (f (c + s • v)) = s ^ 2 * sqDistTo c z ∧
      f (c + s • v) ∈ times τ σ ∩ Metric.ball p.2 ε := fun s hs => by
    obtain ⟨hs0, hsU, hsb⟩ := hball' s hs
    exact ⟨by rw [(hU _ hsU).2.1, sqDistTo_add_smul, hv],
      ⟨⟨S.mem_slab _ (hG.mem_carrier _ hsU), (hU _ hsU).2.2⟩, hsb⟩⟩
  have hderiv : deriv (fun s : ℝ => f (c + s • v)) 1 = D := hφd.deriv
  have hsquare : ∀ s ∈ Metric.ball (1 : ℝ) η, ∀ u ∈ Metric.ball (1 : ℝ) η, s ≤ u →
      ρ (f (c + s • v)) ≤ ρ (f (c + u • v)) := fun s hs u hu hsu => by
    rw [(hρs s hs).1, (hρs u hu).1]
    have := (hball' s hs).1
    gcongr
  have hBz : fderiv ℝ B (flatPoint h z, f z) (flatPoint 0 v, D) =
      deriv β (f z) * D * sqDistTo c z + β (f z) * (2 * sqDistTo c z) := by
    rw [hBeq.fderiv_eq]
    set pt : SpaceTime := (flatPoint h z, f z)
    have hβd : HasFDerivAt (fun q : SpaceTime => β q.2)
        (deriv β (f z) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) pt :=
      ((hβ.differentiable (by simp) (f z)).hasDerivAt.comp_hasFDerivAt pt hasFDerivAt_snd)
    let P₀ : SpaceTime →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ)
    let P₁ : SpaceTime →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ)
    have hsq : HasFDerivAt (fun q : SpaceTime => sqDistTo c (shadowPoint q))
        ((2 * (z.1 - c.1)) • P₀ + (2 * (z.2 - c.2)) • P₁) pt := by
      have h0 := (P₀.hasFDerivAt (x := pt)).sub_const c.1
      have h1 := (P₁.hasFDerivAt (x := pt)).sub_const c.2
      have h2 := (h0.pow 2).add (h1.pow 2)
      exact h2.congr_fderiv (by ext <;> simp [P₀, P₁, pt])
    rw [(hβd.fun_mul hsq).fderiv]
    simp [pt, P₀, P₁, v, sqDistTo, shadowPoint]
    ring
  have heq := hG.fderiv_add_eq_zero hzU (hq ▸ hcrit) v
  rw [hBz] at heq
  have hrw : D * (1 + δ * (deriv β (f z) * sqDistTo c z)) +
      2 * δ * β (f z) * sqDistTo c z = 0 := by linear_combination heq
  rcases hmonoε with ⟨hm, hb⟩ | ⟨hm, hb⟩
  · have hb' : 0 < β (f z) := (mul_pos_iff_of_pos_right hb).1 hsgn
    have hmono : MonotoneOn (fun s : ℝ => f (c + s • v)) (Metric.ball 1 η) :=
        fun s hs u hu hsu => by
      by_contra hlt
      exact (hm (hρs u hu).2 (hρs s hs).2 (not_le.1 hlt)).not_ge (hsquare s hs u hu hsu)
    have hD := hmono.derivWithin_nonneg (x := 1)
    rw [derivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hη), hderiv] at hD
    nlinarith [mul_nonneg hD hfacq.le, mul_pos (mul_pos hδ hb') hk]
  · have hb' : β (f z) < 0 := by nlinarith
    have hmono : AntitoneOn (fun s : ℝ => f (c + s • v)) (Metric.ball 1 η) :=
        fun s hs u hu hsu => by
      by_contra hlt
      exact (hm (hρs s hs).2 (hρs u hu).2 (not_le.1 hlt)).not_ge (hsquare s hs u hu hsu)
    have hD := hmono.derivWithin_nonpos (x := 1)
    rw [derivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hη), hderiv] at hD
    nlinarith [mul_nonneg (neg_nonneg.2 hD) hfacq.le, mul_pos (mul_pos hδ (neg_pos.2 hb')) hk]

end IsCircleShape

end LinkCobordism

end Canon
