/-
Signs of rigid solutions are constant along a family, though their late ends move.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedPaths
import Canon.InstantonFloer.Closed.Proofs.Naturality.PointFraming
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingSwitchTheory
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RigidCount
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeRoot
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformEndDecay

/-!
# Signs of rigid solutions along a family

The solutions near a rigid one need not keep its late end: it moves by a small gauge
transformation.  Splicing a path from the moved end back to the first one returns to paths with
fixed ends, along segments of which signs without unknowns and equations are constant.  The short
path counts `1`: the moved end is the transform by a square, and the short path then has the sign
of a path spliced to its transform.

* `FarTopology.InstantonClosed.IsSwitchableFamily.isPathSign_eq`: constancy along a family.
* `FarTopology.InstantonClosed.isPathSign_eq_one_of_orbit`: short paths in the orbit count `1`.
* `FarTopology.InstantonClosed.exists_radius_eventually_isPathSign_splice`: the moved end spliced
  back.
* `FarTopology.InstantonClosed.exists_radius_isPathSign_moved_end`: the moved end.
* `FarTopology.InstantonClosed.exists_radius_eventually_isRigidSign_iff`: rigid signs are locally
  constant.
* `FarTopology.InstantonClosed.exists_radius_eventually_isRigidSign_iff_iff`: the same, comparing
  with the signs of the given solution.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {L : ℝ → Pair M → Pair M} {fα fβ : Border (PairPath M) (PairPath M)}

/-- All framings without unknowns and equations give one sign. -/
theorem IsSwitchable.isPathSign_eq_of_level_zero (h : IsSwitchable e L fα fβ)
    {b b' : Border (PairPath M) (PairPath M)} (hm : b.m = 0) (hn : b.n = 0) (hm' : b'.m = 0)
    (hn' : b'.n = 0) (hb : IsPathFraming e L b) (hb' : IsPathFraming e L b') {s s' : ℤ}
    (hs : IsPathSign e L b fα fβ s) (hs' : IsPathSign e L b' fα fβ s') : s' = s := by
  rw [h.eq_relSign_mul hb hb' hs hs',
    relSign_eq_one_of_level_zero h.linear hm' hn' hm hn hb'.2 hb.2, one_mul]

/-- **Signs are constant along a family** each member of which has a framing without unknowns and
equations. -/
theorem IsSwitchableFamily.isPathSign_eq {L : ℝ → ℝ → Pair M → Pair M}
    (h : IsSwitchableFamily e L fα fβ)
    (hzero : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ b, b.m = 0 ∧ b.n = 0 ∧ IsPathFraming e (L σ) b)
    {b b' : Border (PairPath M) (PairPath M)} (hm : b.m = 0) (hn : b.n = 0) (hm' : b'.m = 0)
    (hn' : b'.n = 0) (hb : IsPathFraming e (L 0) b) (hb' : IsPathFraming e (L 1) b') {s s' : ℤ}
    (hs : IsPathSign e (L 0) b fα fβ s) (hs' : IsPathSign e (L 1) b' fα fβ s') : s' = s := by
  choose B hBm hBn hB using fun σ : Icc (0 : ℝ) 1 => hzero σ σ.2
  have hsw : ∀ σ : Icc (0 : ℝ) 1, IsSwitchable e (L σ) fα fβ := fun σ => h.switchable σ σ.2
  choose f _ hf using fun σ : Icc (0 : ℝ) 1 => (hsw σ).exists_isPathSign (hB σ)
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun σ₀ => by
    have ev := h.eventually_isPathSign σ₀.2 (hB σ₀) (hf σ₀)
    rw [nhds_subtype_eq_comap_nhdsWithin]
    filter_upwards [ev.comap _] with τ hτ
    exact (hsw τ).isPathSign_eq_of_level_zero (hBm σ₀) (hBn σ₀) (hBm τ) (hBn τ) hτ.1 (hB τ) hτ.2
      (hf τ)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  set i₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  set i₁ : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have e₀ : f i₀ = s :=
    (hsw i₀).isPathSign_eq_of_level_zero hm hn (hBm i₀) (hBn i₀) hb (hB i₀) hs (hf i₀)
  have e₁ : s' = f i₁ :=
    (hsw i₁).isPathSign_eq_of_level_zero (hBm i₁) (hBn i₁) hm' hn' (hB i₁) hb' (hf i₁) hs'
  exact e₁.trans ((hloc.apply_eq_of_preconnectedSpace i₁ i₀).trans e₀)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Glued borders without unknowns and equations have none. -/
theorem gluedBorder_level_zero {x y : Border (PairPath M) (PairPath M)} (hxm : x.m = 0)
    (hxn : x.n = 0) (hym : y.m = 0) (hyn : y.n = 0) (p : ℝ × ℝ) :
    (gluedBorder x y p).m = 0 ∧ (gluedBorder x y p).n = 0 := by
  obtain ⟨m, n, φ, R, N⟩ := x
  obtain ⟨m', n', φ', R', N'⟩ := y
  change m = 0 at hxm
  change n = 0 at hxn
  change m' = 0 at hym
  change n' = 0 at hyn
  exact ⟨show m + m' = 0 by omega, show n + n' = 0 by omega⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A mixture of two forms is as near a third as they are. -/
theorem norm_mix_sub_le {χ : ℝ} (hχ : χ ∈ Icc (0 : ℝ) 1) {a b c : ℍ[ℝ]} {ε : ℝ}
    (ha : χ ≠ 0 → ‖a - c‖ ≤ ε) (hb : χ ≠ 1 → ‖b - c‖ ≤ ε) :
    ‖χ • a + (1 - χ) • b - c‖ ≤ ε := by
  rw [show χ • a + (1 - χ) • b - c = χ • (a - c) + (1 - χ) • (b - c) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hχ.1,
    abs_of_nonneg (sub_nonneg.2 hχ.2)]
  rcases eq_or_ne χ 0 with h0 | h0
  · simpa [h0] using hb (by rw [h0]; exact zero_ne_one)
  · rcases eq_or_ne χ 1 with h1 | h1
    · simpa [h1] using ha h0
    · nlinarith [ha h0, hb h1, hχ.1, hχ.2]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A spliced path is a mixture of the two paths. -/
theorem preglue_eq_mix (η : Form M) (A A' : ℝ → Form M) (T t : ℝ) (i : Fin 3) (x : M) :
    preglue η A A' T t i x =
      spliceCutOff t • A (t + T) i x + (1 - spliceCutOff t) • A' (t - T) i x := by
  simp only [preglue, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
  module

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- The switch theory at one parameter. -/
theorem HasMovingSwitchTheory.at {X : Type*} [TopologicalSpace X] {P' : PerturbationFamily e'}
    {π' : P'.Element} {Φ : X → ℝ → Form M → Pair M → Pair M}
    (h : HasMovingSwitchTheory P π P' π' Φ) (x : X) :
    HasMovingSwitchTheory P π P' π' fun _ : Unit => Φ x :=
  ⟨fun _ => h.switchable x, fun _ α β B fα fβ _ hα hβ hB =>
    h.family (fun _ => x) α β B fα fβ continuousOn_const hα hβ hB⟩

variable [CompactSpace M] (hS : HasSwitchTheory P π) (d : OrientationData P π) {β : Form M}
  (hβ : β ∈ criticalSet P π) (hβi : IsIrreducible e β) {ε : ℝ}
  (hzero : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A, IsEndPath e p q A →
    (∀ t i x, ‖A t i x - β i x‖ ≤ ε) →
      ∃ b, b.m = 0 ∧ b.n = 0 ∧ IsPathFraming e (fun t => hessian P π (A t)) b)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Two connections are joined by a splicing of the constant paths. -/
theorem isEndPath_splice_const {p q : Form M} (hp : IsConnection p) (hq : IsConnection q) :
    IsEndPath e p q fun t => preglue q (fun _ => p) (fun _ => q) 0 t := by
  have hz : ∀ (c : Form M) (S : Set ℝ), IsExpSmall e S fun _ : ℝ => ((0 : M → ℍ[ℝ]), c - c) :=
    fun c S => by
      rw [sub_self]
      exact ⟨1, one_pos, Cylinder.isBoundedBy_zero⟩
  exact isEndPath_preglue hp hq hq (fun _ => hp) (fun a => (hp a).1.comp contMDiff_snd)
    (fun _ => hq) (fun a => (hq a).1.comp contMDiff_snd) (hz p _) (hz q _) 0

include hS hβ hβi hzero in
/-- **Short paths in an orbit count `1`.**  A path near an irreducible critical point from the
transform by a square to the point has sign `1` for a framing without unknowns and equations. -/
theorem isPathSign_eq_one_of_orbit (hε : 0 ≤ ε) {h : M → ℍ[ℝ]} (hh : h ∈ gaugeGroup M)
    (h₁ : ∀ i x, ‖gaugeTransform e h β i x - β i x‖ ≤ ε)
    (h₂ : ∀ i x, ‖gaugeTransform e h (gaugeTransform e h β) i x - β i x‖ ≤ ε)
    {c : ℝ → Form M} (hc : IsEndPath e (gaugeTransform e h (gaugeTransform e h β)) β c)
    (hcn : ∀ t i x, ‖c t i x - β i x‖ ≤ ε) {b : Border (PairPath M) (PairPath M)} (hm : b.m = 0)
    (hn : b.n = 0) (hb : IsPathFraming e (fun t => hessian P π (c t)) b) {s : ℤ}
    (hs : IsPathSign e (fun t => hessian P π (c t)) b
      (pointFraming d (gaugeTransform e h (gaugeTransform e h β))) (pointFraming d β) s) :
    s = 1 := by
  set β₁ := gaugeTransform e h β with hβ₁
  set β₂ := gaugeTransform e h β₁ with hβ₂
  have hc₁ : β₁ ∈ criticalSet P π := gaugeTransform_mem_criticalSet P π hh hβ
  have hc₂ : β₂ ∈ criticalSet P π := gaugeTransform_mem_criticalSet P π hh hc₁
  have hi₁ : IsIrreducible e β₁ := isIrreducible_gaugeTransform hβi hh
  have hi₂ : IsIrreducible e β₂ := isIrreducible_gaugeTransform hi₁ hh
  have hf₀ := isEndFraming_pointFraming d hβ hβi
  have hf₁ := isEndFraming_pointFraming d hc₁ hi₁
  have hf₂ := isEndFraming_pointFraming d hc₂ hi₂
  set c₁ : ℝ → Form M := fun t => preglue β (fun _ => β₁) (fun _ => β) 0 t with hc₁d
  set c₂ : ℝ → Form M := fun t => gaugeTransform e h (c₁ t) with hc₂d
  have hp₁ : IsEndPath e β₁ β c₁ := isEndPath_splice_const hc₁.1 hβ.1
  have hp₂ : IsEndPath e β₂ β₁ c₂ := hp₁.gaugeTransform hc₁.1 hβ.1 hh
  have hn₁ : ∀ t i x, ‖c₁ t i x - β i x‖ ≤ ε := fun t i x => by
    rw [hc₁d]
    dsimp only
    rw [preglue_eq_mix]
    exact norm_mix_sub_le (spliceCutOff_mem t) (fun _ => h₁ i x) fun _ => by simpa using hε
  have hn₂ : ∀ t i x, ‖c₂ t i x - β i x‖ ≤ ε := fun t i x => by
    have haff : c₂ t i x = spliceCutOff t • β₂ i x + (1 - spliceCutOff t) • β₁ i x := by
      simp only [hc₂d, hc₁d, hβ₂, gaugeTransform, preglue_eq_mix]
      simp only [hβ₁, gaugeTransform, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      module
    rw [haff]
    exact norm_mix_sub_le (spliceCutOff_mem t) (fun _ => h₂ i x) fun _ => h₁ i x
  obtain ⟨b₁, hm₁, hn₁', hb₁⟩ := hzero _ hc₁ _ hβ c₁ hp₁ hn₁
  have hsw₁ := hS.switchable _ _ _ _ _ hf₁ hf₀ hp₁
  obtain ⟨t₁, htu, ht₁⟩ := hsw₁.exists_isPathSign hb₁
  have hb₂ := hb₁.gaugeTransform hh hp₁.1
  have ht₂ := ht₁.gaugeTransform hh hp₁.1
  rw [push_gaugeBorderEquiv (e := e) hh (pointFraming d β₁),
    push_gaugeBorderEquiv (e := e) hh (pointFraming d β),
    ← pointFraming_gaugeTransform d hc₁ hi₁ hh, ← pointFraming_gaugeTransform d hβ hβi hh] at ht₂
  obtain ⟨T, hTb, hTs⟩ := ((hS.spliced β₂ β₁ β c₂ c₁ _ _ _ hf₂ hf₁ hf₀ hp₂
    hp₁).eventually_isPathSign hb₂ hb₁ ht₂ ht₁ htu htu).exists
  have hW := isEndPath_preglue hc₂.1 hβ.1 hc₁.1 hp₂.1 hp₂.2.1 hp₁.1 hp₁.2.1 hp₂.2.2.1
    hp₁.2.2.2 T
  have hWn : ∀ t i x, ‖preglue β₁ c₂ c₁ T t i x - β i x‖ ≤ ε := fun t i x => by
    rw [preglue_eq_mix]
    exact norm_mix_sub_le (spliceCutOff_mem t) (fun _ => hn₂ _ i x) fun _ => hn₁ _ i x
  obtain ⟨hgm, hgn⟩ := gluedBorder_level_zero hm₁ hn₁'
    (((gaugeBorderEquiv e hh).push_levels b₁).1.trans hm₁)
    (((gaugeBorderEquiv e hh).push_levels b₁).2.trans hn₁') (id T, -T)
  have key := (hS.family β₂ β _ c _ _ hf₂ hf₀ hW hc).isPathSign_eq (fun σ hσ => ?_) hgm hgn hm hn
    (by simpa using hTb) (by simpa using hb) (by simpa using hTs) (by simpa using hs)
  · rw [key]
    exact Int.isUnit_mul_self htu
  · refine hzero _ hc₂ _ hβ _ (hW.segment hc hc₂.1 hβ.1 σ) fun t i x => ?_
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [add_comm]
    refine (le_of_eq (congrArg norm ?_)).trans
      (norm_mix_sub_le hσ (fun _ => hcn t i x) fun _ => hWn t i x)
    rfl

include hS hβ hβi hzero in
/-- **A moved end spliced back keeps the sign.**  Spliced from a transform near an irreducible
critical point back to the point, a path keeps the sign of its framing, glued to a framing without
unknowns and equations of the short path. -/
theorem exists_radius_eventually_isPathSign_splice (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ Φ : ℝ → Form M → Pair M → Pair M,
      HasSplicedSwitchTheory P π P π P π Φ (fun _ => hessian P π) (fun _ => Φ) (-1) →
      ∀ α fα k u, IsEndFraming P π α fα → k ∈ gaugeGroup M →
      IsEndPath e α (gaugeTransform e k β) u → (∀ i x, ‖gaugeTransform e k β i x - β i x‖ ≤ δ) →
      ∀ (b' : Border (PairPath M) (PairPath M)) (s' : ℤ),
        IsPathFraming e (fun t => Φ t (u t)) b' →
        IsPathSign e (fun t => Φ t (u t)) b' fα (pointFraming d (gaugeTransform e k β)) s' →
        IsUnit s' →
        ∃ bc : Border (PairPath M) (PairPath M), bc.m = 0 ∧ bc.n = 0 ∧ ∀ᶠ T : ℝ in atTop,
          let W := fun t => preglue (gaugeTransform e k β) u
            (fun t => preglue β (fun _ => gaugeTransform e k β) (fun _ => β) 0 t) T (t + -1 * T)
          IsEndPath e α β W ∧
            IsPathFraming e (fun t => Φ t (W t))
              (gluedBorder bc b' (T - -1 * T, -T - -1 * T)) ∧
            IsPathSign e (fun t => Φ t (W t)) (gluedBorder bc b' (T - -1 * T, -T - -1 * T))
              fα (pointFraming d β) s' := by
  obtain ⟨δ₀, hδ₀, hroot⟩ := exists_radius_gauge_root hβ.1 hβi hε
  refine ⟨min δ₀ (ε / 2), lt_min hδ₀ (half_pos hε), (min_le_right _ _).trans (by linarith), ?_⟩
  intro Φ hspl α fα k u hα hk hu hqn b' s' hb' hs' hsu
  set δ := min δ₀ (ε / 2)
  set q := gaugeTransform e k β
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hε)
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  have hq : q ∈ criticalSet P π := gaugeTransform_mem_criticalSet P π hk hβ
  have hqi : IsIrreducible e q := isIrreducible_gaugeTransform hβi hk
  have hfq := isEndFraming_pointFraming d hq hqi
  have hf₀ := isEndFraming_pointFraming d hβ hβi
  obtain ⟨h, hh, hhk, hh₁⟩ := hroot k hk fun i x => (hqn i x).trans (min_le_left _ _)
  set c : ℝ → Form M := fun t => preglue β (fun _ => q) (fun _ => β) 0 t with hcd
  have hc : IsEndPath e q β c := isEndPath_splice_const hq.1 hβ.1
  have hcn : ∀ t i x, ‖c t i x - β i x‖ ≤ δ := fun t i x => by
    rw [hcd]
    dsimp only
    rw [preglue_eq_mix]
    exact norm_mix_sub_le (spliceCutOff_mem t) (fun _ => hqn i x) fun _ => by simpa using hδ.le
  obtain ⟨bc, hbcm, hbcn, hbc⟩ :=
    hzero _ hq _ hβ c hc fun t i x => (hcn t i x).trans (by linarith)
  obtain ⟨tc, -, htc⟩ := (hS.switchable _ _ _ _ _ hfq hf₀ hc).exists_isPathSign hbc
  obtain rfl : tc = 1 := isPathSign_eq_one_of_orbit hS d hβ hβi hzero hε.le hh hh₁
    (fun i x => by rw [hhk]; exact (hqn i x).trans (by linarith)) (c := c) (by rw [hhk]; exact hc)
    (fun t i x => (hcn t i x).trans (by linarith)) hbcm hbcn hbc (by rw [hhk]; exact htc)
  refine ⟨bc, hbcm, hbcn, ?_⟩
  filter_upwards [(hspl α q β u c _ _ _ hα hfq hf₀ hu hc).eventually_isPathSign hb' hbc hs' htc
    hsu isUnit_one] with T ⟨hTb, hTs⟩
  exact ⟨(isEndPath_preglue hα.1.1 hβ.1 hq.1 hu.1 hu.2.1 hc.1 hc.2.1 hu.2.2.1 hc.2.2.2
    T).comp_add_time hα.1.1 hβ.1 (-1 * T), hTb, by simpa using hTs⟩

include hS hβ hβi hzero in
/-- **A moved end keeps the sign.**  Near a path from `α` to an irreducible critical point, near
which paths have framings without unknowns and equations, a path from `α` to a transform of the
point has the sign of the path. -/
theorem exists_radius_isPathSign_moved_end (hε : 0 < ε) :
    ∃ δ > 0, ∀ Φ : ℝ → Form M → Pair M → Pair M,
      HasMovingSwitchTheory P π P π (fun _ : Unit => Φ) →
      HasSplicedSwitchTheory P π P π P π Φ (fun _ => hessian P π) (fun _ => Φ) (-1) →
      ∀ α fα A k u, IsEndFraming P π α fα → IsEndPath e α β A → k ∈ gaugeGroup M →
      IsEndPath e α (gaugeTransform e k β) u → (∀ t i x, ‖u t i x - A t i x‖ ≤ δ) →
      (∀ q ∈ criticalSet P π, ∀ A', IsEndPath e α q A' →
        (∀ t i x, ‖A' t i x - A t i x‖ ≤ ε) →
          ∃ b, b.m = 0 ∧ b.n = 0 ∧ IsPathFraming e (fun t => Φ t (A' t)) b) →
      ∀ (b b' : Border (PairPath M) (PairPath M)) (s s' : ℤ),
        b.m = 0 → b.n = 0 → b'.m = 0 → b'.n = 0 →
        IsPathFraming e (fun t => Φ t (A t)) b → IsPathFraming e (fun t => Φ t (u t)) b' →
        IsPathSign e (fun t => Φ t (A t)) b fα (pointFraming d β) s →
        IsPathSign e (fun t => Φ t (u t)) b' fα (pointFraming d (gaugeTransform e k β)) s' →
          s' = s := by
  obtain ⟨δ₀, hδ₀, hδ₀ε, hsplice⟩ :=
    exists_radius_eventually_isPathSign_splice hS d hβ hβi hzero hε
  refine ⟨δ₀ / 2, half_pos hδ₀, ?_⟩
  intro Φ hsw hspl α fα A k u hα hA hk hu hnear hbij b b' s s' hm hn hm' hn' hb hb' hs hs'
  set δ := δ₀ / 2 with hδd
  set q := gaugeTransform e k β
  have hδ : 0 < δ := half_pos hδ₀
  have hq : q ∈ criticalSet P π := gaugeTransform_mem_criticalSet P π hk hβ
  have hfq := isEndFraming_pointFraming d hq (isIrreducible_gaugeTransform hβi hk)
  have hf₀ := isEndFraming_pointFraming d hβ hβi
  have hlate : ∀ η > 0, ∀ᶠ t in atTop, ∀ i x, ‖A t i x - β i x‖ ≤ η := fun η hη =>
    eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hA.2.2.2 hη
  have hqn : ∀ i x, ‖q i x - β i x‖ ≤ δ := fun i x => le_of_forall_pos_le_add fun η hη => by
    obtain ⟨t, h1, h2⟩ := ((hlate (η / 2) (half_pos hη)).and
      (eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hu.2.2.2
        (half_pos hη))).exists
    have h3 := norm_sub_le_norm_sub_add_norm_sub (q i x) (u t i x) (β i x)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (u t i x) (A t i x) (β i x)
    have h5 := h2 i x
    rw [norm_sub_rev] at h5
    linarith [h1 i x, hnear t i x]
  have hsu := (hsw.switchable () _ _ _ _ _ hα hfq hu).isUnit_of_isPathSign hb' hs'
  obtain ⟨bc, hbcm, hbcn, hev⟩ := hsplice Φ hspl α fα k u hα hk hu
    (fun i x => (hqn i x).trans (by linarith)) b' s' hb' hs' hsu
  set c : ℝ → Form M := fun t => preglue β (fun _ => q) (fun _ => β) 0 t with hcd
  have hcn : ∀ t i x, ‖c t i x - β i x‖ ≤ δ := fun t i x => by
    rw [hcd]
    dsimp only
    rw [preglue_eq_mix]
    exact norm_mix_sub_le (spliceCutOff_mem t) (fun _ => hqn i x) fun _ => by simpa using hδ.le
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlate δ hδ)
  obtain ⟨T, ⟨hW, hTb, hTs⟩, hT⟩ := (hev.and (eventually_ge_atTop (R + 1))).exists
  have hWn : ∀ t i x, ‖preglue q u c T (t + -1 * T) i x - A t i x‖ ≤ ε := fun t i x => by
    rw [preglue_eq_mix, show t + -1 * T + T = t by ring]
    refine norm_mix_sub_le (spliceCutOff_mem _) (fun _ => (hnear t i x).trans (by linarith))
      fun hne => ?_
    have ht : R ≤ t := by
      by_contra hlt
      exact hne (spliceCutOff_of_le (by linarith [not_le.1 hlt]))
    have h3 := norm_sub_le_norm_sub_add_norm_sub (c (t + -1 * T - T) i x) (β i x) (A t i x)
    have h4 := hR t ht i x
    rw [norm_sub_rev] at h4
    linarith [hcn (t + -1 * T - T) i x]
  obtain ⟨hgm, hgn⟩ := gluedBorder_level_zero hbcm hbcn hm' hn' (T - -1 * T, -T - -1 * T)
  have key := (hsw.family (fun _ => ()) α β _ _ _ continuousOn_const hα hf₀
    (isEndCurve_segment hA hW hα.1.1 hβ.1)).isPathSign_eq (fun σ hσ => ?_) hm hn hgm hgn
    (by simpa using hb) (by simpa using hTb) (by simpa using hs) (by simpa using hTs)
  · exact key
  · refine hbij _ hβ _ (hA.segment hW hα.1.1 hβ.1 σ) fun t i x => ?_
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [add_comm]
    exact norm_mix_sub_le hσ (fun _ => hWn t i x) fun _ => by simpa using hε.le

omit hzero

include hS in
/-- **Signs of rigid solutions are locally constant.**  Let the paths near a rigid solution with
sign `s` have framings without unknowns and equations at the nearby parameters, as do those near
the late end.  Then the solutions near it at nearby parameters have the one sign `s`. -/
theorem exists_radius_eventually_isRigidSign_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {F : X → ℝ → OrientedFrame o} {G : X → ℝ → Form M → Form M}
    (hsw : HasMovingSwitchTheory P π P π fun x => pathOperatorAt e (F x) (G x))
    (hspl : ∀ x, HasSplicedSwitchTheory P π P π P π (pathOperatorAt e (F x) (G x))
      (fun _ => hessian P π) (fun _ => pathOperatorAt e (F x) (G x)) (-1))
    {a b : IrreducibleCriticalClass P π} {x₀ : X} {A₀ : ℝ → Form M} {s : ℤ}
    (hs : IsRigidSign (F x₀) (G x₀) d a b A₀ s) (hε : 0 < ε)
    (hend : ∀ g ∈ gaugeGroup M, ∃ η > 0, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A,
      IsEndPath e p q A → (∀ t i y, ‖A t i y - gaugeTransform e g (d.rep b) i y‖ ≤ η) →
        ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e (fun t => hessian P π (A t)) c)
    (hnear : ∀ᶠ x in 𝓝 x₀, ∀ q ∈ criticalSet P π, ∀ A, IsEndPath e (d.rep a) q A →
      (∀ t i y, ‖A t i y - A₀ t i y‖ ≤ ε) →
        ∃ c, c.m = 0 ∧ c.n = 0 ∧
          IsPathFraming e (fun t => pathOperatorAt e (F x) (G x) t (A t)) c) :
    ∃ δ > 0, ∀ᶠ x in 𝓝 x₀, ∀ u ∈ rigidSolutions (F x) (G x) d a b,
      (∀ t i y, ‖u t i y - A₀ t i y‖ ≤ δ) →
        ∀ σ, IsRigidSign (F x) (G x) d a b u σ ↔ σ = s := by
  obtain ⟨-, g₀, hg₀, hsol, b₀, hm₀, hn₀, hb₀, hs₀⟩ := hs
  have hcrit : ∀ c, d.rep c ∈ criticalSet P π := fun c => by
    obtain ⟨B, hB, -⟩ := (d.representative c).2
    have hB' : B.1 = d.rep c := hB
    exact hB' ▸ B.2.1
  have hA : IsEndPath e (d.rep a) (gaugeTransform e g₀ (d.rep b)) A₀ :=
    ⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩
  set β₀ := gaugeTransform e g₀ (d.rep b) with hβ₀d
  have hβ₀ : β₀ ∈ criticalSet P π := gaugeTransform_mem_criticalSet P π hg₀ (hcrit b)
  have hβ₀i : IsIrreducible e β₀ := isIrreducible_gaugeTransform (isIrreducible_rep d b) hg₀
  have hfα := isEndFraming_pointFraming d (hcrit a) (isIrreducible_rep d a)
  have hpf : ∀ g ∈ gaugeGroup M, (d.framing b).transport (gaugeConj g) (gaugeConj g⁻¹) =
      pointFraming d (gaugeTransform e g (d.rep b)) := fun g hg =>
    (pointFraming_rep_gauge d b hg).symm
  rw [← pointFraming_rep d a, hpf g₀ hg₀] at hs₀
  obtain ⟨η, hη, hzero⟩ := hend g₀ hg₀
  set ε' := min ε η
  obtain ⟨δ, hδ, hmove⟩ := exists_radius_isPathSign_moved_end (ε := ε') hS d hβ₀ hβ₀i
    (fun p hp q hq A hA' hn => hzero p hp q hq A hA' fun t i y =>
      (hn t i y).trans (min_le_right _ _)) (lt_min hε hη)
  refine ⟨min δ ε, lt_min hδ hε, ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx u hu hun
  -- the solution at `x₀` has the same sign at `x`
  set γ : ℝ → X := fun σ => (1 - σ) • x₀ + σ • x with hγ
  have hγm : ∀ σ ∈ Icc (0 : ℝ) 1, γ σ ∈ Metric.ball x₀ r := fun σ hσ =>
    (convex_ball x₀ r) (Metric.mem_ball_self hr) hx (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel 1 σ)
  obtain ⟨bx, hmx, hnx, hbx⟩ := hball hx _ hβ₀ A₀ hA fun t i y => by simpa using hε.le
  obtain ⟨sx, -, hsx⟩ := (hsw.switchable x _ _ _ _ _ hfα
    (isEndFraming_pointFraming d hβ₀ hβ₀i) hA).exists_isPathSign hbx
  have hcurve : IsEndCurve e (d.rep a) β₀ fun _ : ℝ => A₀ := by
    simpa [← add_smul] using isEndCurve_segment hA hA (hcrit a).1 hβ₀.1
  obtain rfl : sx = s := (hsw.family γ _ _ _ _ _ (by fun_prop) hfα
      (isEndFraming_pointFraming d hβ₀ hβ₀i) hcurve).isPathSign_eq
    (fun σ hσ => hball (hγm σ hσ) _ hβ₀ A₀ hA fun t i y => by simpa using hε.le)
    hm₀ hn₀ hmx hnx (by simpa [hγ] using hb₀) (by simpa [hγ] using hbx)
    (by simpa [hγ] using hs₀) (by simpa [hγ] using hsx)
  obtain ⟨g, hg, hu', hker⟩ := hu
  have hmoved : ∀ g ∈ gaugeGroup M, IsPathSolution e (F x) (G x) (d.rep a)
      (gaugeTransform e g (d.rep b)) u → ∀ c σ, c.m = 0 → c.n = 0 →
      IsPathFraming e (fun t => pathOperatorAt e (F x) (G x) t (u t)) c →
      IsPathSign e (fun t => pathOperatorAt e (F x) (G x) t (u t)) c (d.framing a)
        ((d.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)) σ → σ = sx := by
    intro g hg hsol' c σ hcm hcn hc hσ
    have hk : (fun y => star (g₀ y) * g y) ∈ gaugeGroup M :=
      mul_mem_gaugeGroup (star_mem_gaugeGroup hg₀) hg
    have hkg : gaugeTransform e (fun y => star (g₀ y) * g y) β₀ =
        gaugeTransform e g (d.rep b) := by
      rw [gaugeTransform_mul e (star_mem_gaugeGroup hg₀) hg, hβ₀d,
        gaugeTransform_star_gaugeTransform hg₀]
    rw [← pointFraming_rep d a, hpf g hg, ← hkg] at hσ
    exact hmove _ (hsw.at x) (hspl x) _ _ A₀ _ u hfα hA hk
      (hkg ▸ ⟨hsol'.1, hsol'.2.1, hsol'.2.2.2.1, hsol'.2.2.2.2⟩)
      (fun t i y => (hun t i y).trans (min_le_left _ _))
      (fun q hq A' hA' hn => hball hx q hq A' hA' fun t i y =>
        (hn t i y).trans (min_le_left _ _))
      bx c sx σ hmx hnx hcm hcn hbx hc hsx hσ
  intro σ
  constructor
  · rintro ⟨-, g', hg', hsol', c, hcm, hcn, hc, hσ⟩
    exact hmoved g' hg' hsol' c σ hcm hcn hc hσ
  · rintro rfl
    have hq : gaugeTransform e g (d.rep b) ∈ criticalSet P π :=
      gaugeTransform_mem_criticalSet P π hg (hcrit b)
    have hup : IsEndPath e (d.rep a) (gaugeTransform e g (d.rep b)) u :=
      ⟨hu'.1, hu'.2.1, hu'.2.2.2.1, hu'.2.2.2.2⟩
    obtain ⟨c, hcm, hcn, hc⟩ := hball hx _ hq u hup fun t i y =>
      (hun t i y).trans (min_le_right _ _)
    obtain ⟨s', -, hs'⟩ := (hsw.switchable x _ _ _ _ _ hfα
      (isEndFraming_pointFraming d hq (isIrreducible_gaugeTransform (isIrreducible_rep d b) hg))
      hup).exists_isPathSign hc
    rw [pointFraming_rep d a, ← hpf g hg] at hs'
    obtain rfl := hmoved g hg hu' c s' hcm hcn hc hs'
    exact ⟨⟨g, hg, hu', hker⟩, g, hg, hu', c, hcm, hcn, hc, hs'⟩

include hS in
/-- Signs of rigid solutions near one with one sign are those of that one. -/
theorem exists_radius_eventually_isRigidSign_iff_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {F : X → ℝ → OrientedFrame o} {G : X → ℝ → Form M → Form M}
    (hsw : HasMovingSwitchTheory P π P π fun x => pathOperatorAt e (F x) (G x))
    (hspl : ∀ x, HasSplicedSwitchTheory P π P π P π (pathOperatorAt e (F x) (G x))
      (fun _ => hessian P π) (fun _ => pathOperatorAt e (F x) (G x)) (-1))
    {a b : IrreducibleCriticalClass P π} {x₀ : X} {A₀ : ℝ → Form M}
    (hone : ∃! σ, IsRigidSign (F x₀) (G x₀) d a b A₀ σ) (hε : 0 < ε)
    (hend : ∀ g ∈ gaugeGroup M, ∃ η > 0, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A,
      IsEndPath e p q A → (∀ t i y, ‖A t i y - gaugeTransform e g (d.rep b) i y‖ ≤ η) →
        ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e (fun t => hessian P π (A t)) c)
    (hnear : ∀ᶠ x in 𝓝 x₀, ∀ q ∈ criticalSet P π, ∀ A, IsEndPath e (d.rep a) q A →
      (∀ t i y, ‖A t i y - A₀ t i y‖ ≤ ε) →
        ∃ c, c.m = 0 ∧ c.n = 0 ∧
          IsPathFraming e (fun t => pathOperatorAt e (F x) (G x) t (A t)) c) :
    ∃ δ > 0, ∀ᶠ x in 𝓝 x₀, ∀ u ∈ rigidSolutions (F x) (G x) d a b,
      (∀ t i y, ‖u t i y - A₀ t i y‖ ≤ δ) →
        ∀ σ, IsRigidSign (F x) (G x) d a b u σ ↔ IsRigidSign (F x₀) (G x₀) d a b A₀ σ := by
  obtain ⟨s, hs, huniq⟩ := hone
  obtain ⟨δ, hδ, h⟩ :=
    exists_radius_eventually_isRigidSign_iff hS d hsw hspl hs hε hend hnear
  exact ⟨δ, hδ, h.mono fun x hx u hu hun σ =>
    (hx u hu hun σ).trans ⟨fun e => e ▸ hs, huniq σ⟩⟩

end FarTopology.InstantonClosed

end
