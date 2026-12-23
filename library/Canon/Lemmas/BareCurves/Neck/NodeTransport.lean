/-
Transport of tangent vectors to the curves with a band or a hole at a node.
-/
import Canon.Lemmas.BareCurves.Neck.BandDiscs
import Canon.Lemmas.BareCurves.Neck.HoleDiscs
import Canon.Lemmas.BareCurves.Neck.NodeEnds
import Canon.Lemmas.BareCurves.Neck.Times

/-!
# Transport to the curves near a node

Tangent vectors along a curve with a node are carried to the curves with a band or a hole.  Near the
node this is given by simple formulas in coordinates.

## Main results

* `BareCurves.exists_isTransport_path`: transport that is given near the node is continued.
* `BareCurves.Band.exists_transport`, `BareCurves.Hole.exists_transport`: the transport.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

/-- The curves `v r` near a node as maps of a part of the domain of the curve with the node: they
are holomorphic, and their boundary lies on the threefold. -/
theorem eventually_isHolomorphic_path {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {J₀ : ℝ → EndoField E X} {v : ℝ → BareMap (range i)}
    {y : ℝ → S → X} {F : ∀ r, S → (v r).carrier} {G : ∀ r, (v r).carrier → S} {O : Set S}
    (hO : IsOpen O) {δ : ℝ} (hδ : 0 < δ) (hu : IsBorderedCurve (J₀ 0) i (y 0))
    (hv : ∀ᶠ e in 𝓝[>] 0, IsBorderedCurve (J₀ (e ^ 2)) i (v (e ^ 2)).toFun)
    (hF : ∀ r ∈ Ioo 0 (δ ^ 2), ∀ p ∈ O, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (F r) p ∧
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (G r) (F r p) ∧
      (∀ᶠ q in 𝓝 p, G r (F r q) = q ∧ (v r).toFun (F r q) = y r q ∧
        (F r q ∈ (𝓡∂ 2).boundary (v r).carrier ↔ q ∈ (𝓡∂ 2).boundary S)) ∧
      ∀ᶠ q in 𝓝 (F r p), F r (G r q) = q) {p : S} (hp : p ∈ O) :
    ∀ᶠ q : ℝ × S in 𝓝 (0, p),
      (∀ a, ∃ b, structureAt (J₀ (q.1 ^ 2)) (y (q.1 ^ 2) q.2)
        (curveDeriv (E := E) (y (q.1 ^ 2)) q.2 a) = curveDeriv (y (q.1 ^ 2)) q.2 b) ∧
      (q.2 ∈ (𝓡∂ 2).boundary S → y (q.1 ^ 2) q.2 ∈ range i) := by
  obtain ⟨ε, hε, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hv
  filter_upwards [continuousAt_fst.eventually (ball_mem_nhds (0 : ℝ) (lt_min hδ hε)),
    continuousAt_snd.eventually (hO.mem_nhds hp)]
  rintro ⟨e, q⟩ he hq
  obtain ⟨he, he'⟩ : |e| < δ ∧ |e| < ε := by simpa [Real.dist_eq] using he
  rcases eq_or_ne e 0 with rfl | h0
  · rw [zero_pow two_ne_zero]
    exact ⟨fun a => ⟨_, (hu.isHolomorphic q a).symm⟩, fun h => hu.mapsTo h⟩
  have h1 : IsBorderedCurve (J₀ (|e| ^ 2)) i (v (|e| ^ 2)).toFun := hv ⟨abs_pos.2 h0, he'⟩
  rw [sq_abs] at h1
  obtain ⟨h2, h3, h4, h5⟩ := hF (e ^ 2) ⟨by positivity, sq_lt_sq.2 (by rwa [abs_of_pos hδ])⟩ q hq
  obtain ⟨h6, h7, h8⟩ := h4.self_of_nhds
  refine ⟨fun a => ?_, fun h => h7 ▸ h1.mapsTo (h8.2 h)⟩
  obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (F (e ^ 2)) q D :=
    ⟨_, (h2.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have h9 : curveDeriv (E := E) (y (e ^ 2)) q =
      (curveDeriv (E := E) (v (e ^ 2)).toFun (F (e ^ 2) q)).comp D :=
    ((((h1.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp q hD).congr_of_eventuallyEq
      (h4.mono fun q hq => hq.2.1.symm)).mfderiv
  have h10 : Function.Injective D := by
    have h11 := ((h3.mdifferentiableAt (by simp)).hasMFDerivAt.comp q hD).congr_of_eventuallyEq
      (h4.mono fun q hq => hq.1.symm)
    exact Function.LeftInverse.injective fun a =>
      DFunLike.congr_fun (hasMFDerivAt_unique h11 (hasMFDerivAt_id q)) a
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 h10 (turn (D a))
  refine ⟨b, ?_⟩
  have h11 := h1.isHolomorphic (F (e ^ 2) q) (D a)
  rw [h7] at h11
  rw [h9]
  exact h11.symm.trans (congrArg _ hb.symm)

/-- **Transport to the curves near a node**, in a given way near the node. -/
theorem exists_isTransport_path [IsManifold (𝓡 3) ∞ M] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
    {J₀ : ℝ → EndoField E X} {v : ℝ → BareMap (range i)} {y : ℝ → S → X}
    {F : ∀ r, S → (v r).carrier} (hJ : IsSmoothFamily (fun e => J₀ (e ^ 2)) (0 : ℝ))
    (hu : IsBorderedCurve (J₀ 0) i (y 0))
    (hv : ∀ᶠ e in 𝓝[>] 0, IsBorderedCurve (J₀ (e ^ 2)) i (v (e ^ 2)).toFun) {N C : Set S}
    (hC : IsClosed C) (hN : N ⊆ interior C) (hs : ∀ p ∉ N, ∀ᶠ r in 𝓝 (0, p),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => y q.1 q.2) r)
    (hF : ∀ p ∉ N, ∃ O, IsOpen O ∧ p ∈ O ∧ ∃ δ > 0, ∃ G : ∀ r, (v r).carrier → S,
      ∀ r ∈ Ioo 0 (δ ^ 2), ∀ p ∈ O, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (F r) p ∧
        ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (G r) (F r p) ∧
        (∀ᶠ q in 𝓝 p, G r (F r q) = q ∧ (v r).toFun (F r q) = y r q ∧
          (F r q ∈ (𝓡∂ 2).boundary (v r).carrier ↔ q ∈ (𝓡∂ 2).boundary S)) ∧
        ∀ᶠ q in 𝓝 (F r p), F r (G r q) = q) {Θ₀ Θ₀' : ℝ → S → E →L[ℝ] E}
    (h₀ : IsTransport (fun e => J₀ (e ^ 2)) i 0 (fun e => y (e ^ 2)) (C \ N) Θ₀ Θ₀') :
    ∃ Θ Θ' : ℝ → S → E →L[ℝ] E,
      IsTransport (fun e => J₀ (e ^ 2)) i 0 (fun e => y (e ^ 2)) Nᶜ Θ Θ' ∧
        ∀ p ∈ C, ∀ e, Θ e p = Θ₀ e p := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hu.finrank_eq]; omega)
  have key (p : S) (hp : p ∉ N) : ∀ᶠ q : ℝ × S in 𝓝 (0, p),
      (∀ a, ∃ b, structureAt (J₀ (q.1 ^ 2)) (y (q.1 ^ 2) q.2)
        (curveDeriv (E := E) (y (q.1 ^ 2)) q.2 a) = curveDeriv (y (q.1 ^ 2)) q.2 b) ∧
      (q.2 ∈ (𝓡∂ 2).boundary S → y (q.1 ^ 2) q.2 ∈ range i) := by
    obtain ⟨O, hO, hpO, δ, hδ, G, hG⟩ := hF p hp
    exact eventually_isHolomorphic_path hO hδ hu hv hG hpO
  have hs' (p : S) (hp : p ∉ N) : ∀ᶠ r in 𝓝 (0, p), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × S => y (q.1 ^ 2) q.2) r := by
    have h1 : Tendsto (fun q : ℝ × S => (q.1 ^ 2, q.2)) (𝓝 (0, p)) (𝓝 (0, p)) := by
      have h2 := ((continuous_pow 2).comp continuous_fst).prodMk (continuous_snd (X := ℝ) (Y := S))
      simpa only [Function.comp_apply, zero_pow two_ne_zero] using h2.tendsto (0, p)
    filter_upwards [h1.eventually (hs p hp)] with q hq
    exact ContMDiffAt.comp (g := fun q : ℝ × S => y q.1 q.2)
      (f := fun q : ℝ × S => (q.1 ^ 2, q.2)) q hq
        (((contDiff_id.pow 2).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  obtain ⟨Θ, Θ', hΘ, h⟩ := exists_isTransport_eqOn (y := fun e => y (e ^ 2)) hJ
    (by simpa only [zero_pow two_ne_zero] using hu) hC hN hs'
    (fun p hp => (key p hp).mono fun q hq => hq.1) (fun p hp => (key p hp).mono fun q hq => hq.2) h₀
  exact ⟨Θ, Θ', hΘ, fun p hp e => (h p hp e).1⟩

variable {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The first end of a curve with a band. -/
theorem Band.isNodeEnd_left (B : Band J' i t₀ u) : IsNodeEnd B.chart B.region B.path B.radius
    (halfDisc B.radius) B.left (.proj 0) ![1, 0, 0] ![0, -1, 0] where
  isOpen_image := by simpa using B.isEdgeDisc_left.isOpen_image isOpen_univ
  apply_fst := rfl
  apply_snd := rfl
  chart_eq r hr a ha har := ⟨(B.path_left r hr a ha har).1, (B.path_left r hr a ha har).2.trans (by
    simp [neg_div])⟩

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The second end of a curve with a band. -/
theorem Band.isNodeEnd_right (B : Band J' i t₀ u) : IsNodeEnd B.chart B.region B.path B.radius
    (halfDisc B.radius) B.right (.proj 1) ![0, 1, 0] ![-1, 0, 0] where
  isOpen_image := by simpa using B.isEdgeDisc_right.isOpen_image isOpen_univ
  apply_fst := rfl
  apply_snd := rfl
  chart_eq r hr a ha har := ⟨(B.path_right r hr a ha har).1,
    (B.path_right r hr a ha har).2.trans (by simp [neg_div])⟩

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- What holds near the node holds on small half discs. -/
theorem Band.exists_forall_halfDisc (B : Band J' i t₀ u) {P : u.carrier → Prop}
    (h : ∀ᶠ p in 𝓝ˢ {B.left 0, B.right 0}, P p) :
    ∃ s ∈ Ioo 0 B.radius, ∀ a ∈ halfDisc s, P (B.left a) ∧ P (B.right a) := by
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩
  have key {α : ℂ → u.carrier} (hα : IsEdgeDisc B.radius α) (h : ∀ᶠ p in 𝓝 (α 0), P p) :
      ∃ s > 0, ∀ a ∈ halfDisc B.radius, ‖a‖ < s → P (α a) := by
    obtain ⟨s, hs, h1⟩ := Metric.mem_nhdsWithin_iff.1
      ((hα.contMDiffOn.continuousOn 0 h0).eventually h)
    exact ⟨s, hs, fun a ha has => h1 ⟨mem_ball_zero_iff.2 has, ha⟩⟩
  obtain ⟨s, hs, h1⟩ := key B.isEdgeDisc_left (eventually_nhdsSet_iff_forall.1 h _ (.inl rfl))
  obtain ⟨s', hs', h2⟩ := key B.isEdgeDisc_right (eventually_nhdsSet_iff_forall.1 h _ (.inr rfl))
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (lt_min hs hs') B.radius_pos)
  obtain ⟨h3, h4⟩ := lt_min_iff.1 hδ'
  refine ⟨δ, ⟨hδ, h4⟩, fun a ha => ?_⟩
  have ha' : a ∈ halfDisc B.radius := ⟨ha.1, ha.2.trans h4⟩
  exact ⟨h1 a ha' (ha.2.trans (lt_min_iff.1 h3).1), h2 a ha' (ha.2.trans (lt_min_iff.1 h3).2)⟩

/-- On half discs of radius `s` the transport `Θ` is given in coordinates. -/
def Band.IsFlatTransport (B : Band J' i t₀ u) (s : ℝ) (Θ : ℝ → u.carrier → E →L[ℝ] E) : Prop :=
  ∀ e ∈ ball 0 B.radius, ∀ a ∈ halfDisc s, a ≠ 0 → e ^ 2 ≤ s * ‖a‖ →
    (∀ v, let z := chartVector (B.chart 0) (u.toFun (B.left a)) v
      chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a)) (Θ e (B.left a) v) =
        (z 0 + z 1) • ![1, e ^ 2 / a ^ 2, 0] + z 1 • ![-1, 1, 0] + z 2 • ![0, 0, 1]) ∧
    ∀ v, let z := chartVector (B.chart 0) (u.toFun (B.right a)) v
      chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.right a)) (Θ e (B.right a) v) =
        (z 0 + z 1) • ![e ^ 2 / a ^ 2, 1, 0] - z 0 • ![-1, 1, 0] + z 2 • ![0, 0, 1]

/-- On a disc of radius `s` the transport `Θ` is given in coordinates. -/
def Hole.IsFlatTransport (B : Hole J' i t₀ u) (s : ℝ) (Θ : ℝ → u.carrier → E →L[ℝ] E) : Prop :=
  ∀ e ∈ ball 0 B.radius, ∀ a ∈ ball (0 : ℂ) s, a ≠ 0 → e ^ 2 ≤ s * ‖a‖ → ∀ v,
    let z := chartVector (B.chart 0) (u.toFun (B.disc a)) v
    chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a)) (Θ e (B.disc a) v) =
      ((z 0 + Complex.I * z 1) / 2) •
          (![1, -Complex.I, 0] - (e ^ 2 / a ^ 2 : ℂ) • ![1, Complex.I, 0]) +
        ((z 0 - Complex.I * z 1) / 2 * (1 + √5 * e / a + e ^ 2 / a ^ 2)) • ![1, Complex.I, 0] +
        z 2 • ![0, 0, 1]

variable [IsManifold (𝓡 3) ∞ M]

/-- **Transport to the curves with a band**, which is given in coordinates near the node. -/
theorem Band.exists_transport (B : Band J' i t₀ u) (hJ : IsSmoothFamily J' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
      threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) {s : ℝ}
    (hs : s ∈ Ioo 0 B.radius) :
    ∃ Θ Θ' : ℝ → u.carrier → E →L[ℝ] E, IsTransport (fun e => J' (B.time (e ^ 2))) i 0
        (fun e => B.path (e ^ 2)) {B.left 0, B.right 0}ᶜ Θ Θ' ∧ B.IsFlatTransport s Θ := by
  classical
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hu.finrank_eq]; omega)
  have := u.borderedRiemannSurface.toT2Space
  have hu' : IsBorderedCurve (J' (B.time 0)) i (B.path 0) := by rwa [B.time_zero, B.path_zero]
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩
  have hne {a : ℂ} (ha : a ∈ halfDisc B.radius) : (a ≠ 0 → B.left a ≠ B.left 0) ∧
      B.left a ≠ B.right 0 ∧ (a ≠ 0 → B.right a ≠ B.right 0) ∧ B.right a ≠ B.left 0 :=
    ⟨fun h h' => h (B.isEdgeDisc_left.injOn ha h0 h'),
      fun h => disjoint_left.1 B.disjoint ⟨a, ha, rfl⟩ ⟨0, h0, h.symm⟩,
      fun h h' => h (B.isEdgeDisc_right.injOn ha h0 h'),
      fun h => disjoint_left.1 B.disjoint ⟨0, h0, rfl⟩ ⟨a, ha, h⟩⟩
  obtain ⟨Θ₁, Θ₁', h₁, h₁'⟩ := B.isNodeEnd_left.exists_transport B.radius_pos B.isFlatChart hu'
    (fun a ha ha0 => B.eventually_contMDiffAt_path _ ((hne ha).1 ha0) (hne ha).2.1)
    (m := -(.proj 0 + .proj 1)) (m' := 0) (by simp) rfl fun a ha hb =>
      ⟨(B.isEdgeDisc_left.mem_boundary_iff a ha).1 hb, fun k => by fin_cases k <;> simp,
        fun z hz => by simp [hz]⟩
  obtain ⟨Θ₂, Θ₂', h₂, h₂'⟩ := B.isNodeEnd_right.exists_transport B.radius_pos B.isFlatChart hu'
    (fun a ha ha0 => B.eventually_contMDiffAt_path _ (hne ha).2.2.2 ((hne ha).2.2.1 ha0))
    (m := -(.proj 0 + .proj 1)) (m' := 0) (by simp) rfl fun a ha hb =>
      ⟨(B.isEdgeDisc_right.mem_boundary_iff a ha).1 hb, fun k => by fin_cases k <;> simp,
        fun z hz => by simp [hz]⟩
  let Θ₀ (Θ₁ Θ₂ : ℝ → u.carrier → E →L[ℝ] E) (e : ℝ) (p : u.carrier) : E →L[ℝ] E :=
    if p ∈ B.left '' halfDisc B.radius then Θ₁ e p else Θ₂ e p
  have h₀ : IsTransport (fun e => J' (B.time (e ^ 2))) i 0 (fun e => B.path (e ^ 2))
      (B.parts (closedBall 0 s) \ {B.left 0, B.right 0}) (Θ₀ Θ₁ Θ₂) (Θ₀ Θ₁' Θ₂') := by
    refine isTransport_of_forall ?_
    rintro p ⟨⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hp⟩
    · refine ⟨Θ₁, Θ₁', h₁.mono (singleton_subset_iff.2 ⟨a, ⟨ha.1, ?_⟩, rfl⟩), ?_⟩
      · rintro rfl
        exact hp (.inl rfl)
      · filter_upwards [continuousAt_snd.eventually
          (B.isNodeEnd_left.isOpen_image.mem_nhds ⟨a, ha.1, rfl⟩)] with q hq
        exact ⟨if_pos hq, if_pos hq⟩
    · refine ⟨Θ₂, Θ₂', h₂.mono (singleton_subset_iff.2 ⟨a, ⟨ha.1, ?_⟩, rfl⟩), ?_⟩
      · rintro rfl
        exact hp (.inr rfl)
      · filter_upwards [continuousAt_snd.eventually
          (B.isNodeEnd_right.isOpen_image.mem_nhds ⟨a, ha.1, rfl⟩)] with q hq
        have hq' := disjoint_right.1 B.disjoint hq
        exact ⟨if_neg hq', if_neg hq'⟩
  have hN : {B.left 0, B.right 0} ⊆ interior (B.parts (closedBall 0 s)) := by
    refine Subset.trans ?_ (interior_maximal (B.parts_mono ball_subset_closedBall)
      (B.isOpen_parts isOpen_ball))
    rintro _ (rfl | rfl)
    exacts [(B.left_mem_parts h0).2 (mem_ball_self hs.1),
      (B.right_mem_parts h0).2 (mem_ball_self hs.1)]
  obtain ⟨Θ, Θ', hΘ, hΘC⟩ := exists_isTransport_path (J₀ := fun r => J' (B.time r)) (y := B.path)
    (F := B.map) (B.isSmoothFamily hJ) hu' (B.eventually_isBorderedCurve hJ hu hr hB)
    (B.isClosed_parts hs.2) hN (fun p hp => B.eventually_contMDiffAt_path p (fun h => hp (.inl h))
      fun h => hp (.inr h)) (fun p hp => by
      obtain ⟨δ, hδ, h3⟩ := B.exists_forall_halfDisc (P := (· ≠ p)) (eventually_nhdsSet_iff_forall.2
        fun q hq => eventually_ne_nhds fun h => hp (h ▸ hq))
      have h4 : δ / 2 ∈ Ioo 0 B.radius := ⟨half_pos hδ.1, (half_lt_self hδ.1).trans hδ.2⟩
      obtain ⟨G, hG⟩ := B.exists_inverse h4
      refine ⟨_, isOpen_offDiscs B.radius_pos B.isEdgeDisc_left B.isEdgeDisc_right ?_,
        fun a ha ha' => ?_, _, h4.1, G, hG⟩
      · rw [sq]
        exact mul_lt_mul_of_pos_left h4.2 B.radius_pos
      · have h5 := h3 a
          ⟨ha.1, (le_of_mul_le_mul_left ha' B.radius_pos).trans_lt (half_lt_self hδ.1)⟩
        exact ⟨h5.1.symm, h5.2.symm⟩) h₀
  refine ⟨Θ, Θ', hΘ, fun e he a ha ha0 hea => ?_⟩
  have ha' : a ∈ halfDisc B.radius := ⟨ha.1, ha.2.trans hs.2⟩
  have has : a ∈ closedBall 0 s := mem_closedBall_zero_iff.2 ha.2.le
  have hea' := hea.trans (mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg a))
  have h3 : Θ e (B.left a) = Θ₁ e (B.left a) :=
    (hΘC _ ((B.left_mem_parts ha').2 has) e).trans (if_pos ⟨a, ha', rfl⟩)
  have h4 : Θ e (B.right a) = Θ₂ e (B.right a) := (hΘC _ ((B.right_mem_parts ha').2 has) e).trans
    (if_neg (disjoint_right.1 B.disjoint ⟨a, ha', rfl⟩))
  rw [h3, h4, ← B.path_zero]
  refine ⟨fun v => (h₁' e he a ha' ha0 hea' v).trans ?_,
    fun v => (h₂' e he a ha' ha0 hea' v).trans ?_⟩
  · ext k
    fin_cases k <;> simp [div_pow]
    ring
  · ext k
    fin_cases k <;> simp [div_pow]
    ring

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The end of a curve with a hole. -/
theorem Hole.isNodeEnd (B : Hole J' i t₀ u) : IsNodeEnd B.chart B.region B.path B.radius
    (ball 0 B.radius) B.disc ((2 : ℂ)⁻¹ • (.proj 0 + Complex.I • .proj 1)) ![1, -Complex.I, 0]
      ![1, Complex.I, 0] where
  isOpen_image := B.isOpen_image_disc isOpen_ball subset_rfl
  apply_fst := by
    simp
    norm_num
  apply_snd := by simp
  chart_eq r hr a ha har := ⟨(B.path_disc r hr a ha har).1, (B.path_disc r hr a ha har).2.trans (by
    ext k
    fin_cases k <;> simp
    ring)⟩

/-- **Transport to the curves with a hole**, which is given in coordinates near the node. -/
theorem Hole.exists_transport (B : Hole J' i t₀ u) (hJ : IsSmoothFamily J' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
      threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) {s : ℝ}
    (hs : s ∈ Ioo 0 B.radius) :
    ∃ Θ Θ' : ℝ → u.carrier → E →L[ℝ] E, IsTransport (fun e => J' (B.time (e ^ 2))) i 0
        (fun e => B.path (e ^ 2)) {B.disc 0}ᶜ Θ Θ' ∧ B.IsFlatTransport s Θ := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hu.finrank_eq]; omega)
  have := u.borderedRiemannSurface.toT2Space
  have hu' : IsBorderedCurve (J' (B.time 0)) i (B.path 0) := by rwa [B.time_zero, B.path_zero]
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := mem_ball_self B.radius_pos
  obtain ⟨Θ₁, Θ₁', h₁, h₁'⟩ := B.isNodeEnd.exists_transport B.radius_pos B.isFlatChart hu'
    (fun a ha ha0 => B.eventually_contMDiffAt_path _ fun h => ha0 (B.injOn_disc ha h0 h))
    (m := -Complex.I • .proj 1) (m' := (√5 : ℂ) • normalForm) (by simp) (by simp [normalForm_apply])
    fun a ha hb => absurd (B.disc_mem_interior a ha)
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.not.2 (not_not.2 hb))
  have h₀ : B.disc '' closedBall 0 s \ {B.disc 0} ⊆ B.disc '' (ball 0 B.radius \ {0}) := by
    rintro _ ⟨⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ⟨closedBall_subset_ball hs.2 ha, fun h' => h (congrArg B.disc h')⟩, rfl⟩
  obtain ⟨Θ, Θ', hΘ, hΘC⟩ := exists_isTransport_path (J₀ := fun r => J' (B.time r)) (y := B.path)
    (F := B.map) (N := {B.disc 0}) (B.isSmoothFamily hJ) hu'
    (B.eventually_isBorderedCurve hJ hu hr hB) (B.isClosed_image_disc hs.2)
    (singleton_subset_iff.2 (mem_interior.2 ⟨_, image_mono ball_subset_closedBall,
      B.isOpen_image_disc isOpen_ball (ball_subset_ball hs.2.le), 0, mem_ball_self hs.1, rfl⟩))
    B.eventually_contMDiffAt_path (fun p hp => by
      obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1
        ((B.contMDiffOn_disc.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)).eventually_ne
          (y := p) fun h => hp h.symm)
      obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hε B.radius_pos)
      obtain ⟨h4, h5⟩ := lt_min_iff.1 hδ'
      obtain ⟨G, hG⟩ := B.exists_inverse ⟨hδ, h5⟩
      refine ⟨_, (B.isClosed_image_disc h5).isOpen_compl, ?_, δ, hδ, G, hG⟩
      rintro ⟨a, ha, rfl⟩
      exact h3 a (closedBall_subset_ball h4 ha) rfl) (h₁.mono h₀)
  refine ⟨Θ, Θ', hΘ, fun e he a ha ha0 hea v => ?_⟩
  have ha' : a ∈ ball 0 B.radius := ball_subset_ball hs.2.le ha
  rw [hΘC _ ⟨a, ball_subset_closedBall ha, rfl⟩, ← B.path_zero]
  refine (h₁' e he a ha' ha0
    (hea.trans (mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg a))) v).trans ?_
  generalize chartVector (E := E) (B.chart 0) (B.path 0 (B.disc a)) v = z
  ext k
  fin_cases k <;> simp [div_pow, normalForm_apply]
  · ring
  · linear_combination z 1 * Complex.I_mul_I

end BareCurves

end
