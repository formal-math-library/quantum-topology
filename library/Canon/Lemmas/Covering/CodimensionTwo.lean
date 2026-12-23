/-
Sections of a local system near a submanifold of codimension two.
-/
import Canon.Lemmas.Covering.Continuation
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Local systems off a submanifold of codimension two

Let `P r x` say that the function `r`, with values in a group, is near the point `x` a section of
a local system: the condition is open, it only sees the values of `r` on a set `D` whose closure
contains `x`, and two sections differ near a point by a constant factor on the right. Along a map
from a simply connected space the sections can be continued. So off a submanifold of codimension
two there is a section near each point of the submanifold, as soon as the monodromy around small
circles is trivial, and two such sections differ by a constant factor.

## Main results

* `exists_continuation_comp`: continuation along a map from a simply connected space.
* `exists_frame_of_monodromy`: a section near a submanifold of codimension two.
* `exists_frame_of_codimension_two`: the same if the monodromy around one small circle is trivial.
* `exists_eventually_eq_mul_of_codimension_two`: two sections differ by a constant factor.
-/

open Filter Topology Set Metric MulOpposite
open scoped Real

variable {M : Type*} [TopologicalSpace M] {G : Type*} [Group G] {D : Set M}
  {P : (M → G) → M → Prop}

/-- **Continuation of sections** of a local system along a map `f` from a simply connected space
`S`: a function on `S` which near each point is a section, up to a constant factor. A map of `S`
over `f` changes it by a constant factor. -/
theorem exists_continuation_comp {S : Type*} [TopologicalSpace S] [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] {f : S → M} (hf : Continuous f)
    (hD : ∀ q, f q ∈ closure D) (h1 : ∀ r x, P r x → ∀ᶠ z in 𝓝 x, P r z)
    (hu : ∀ q r s, P r (f q) → P s (f q) → ∃ g, ∀ᶠ w in 𝓝[D] (f q), s w = r w * g)
    (hex : ∀ q, ∃ r, P r (f q)) :
    ∃ v : S → G, (∀ r q, P r (f q) → ∃ g, ∀ᶠ q' in 𝓝 q, f q' ∈ D → v q' = r (f q') * g) ∧
      ∀ T : S → S, Continuous T → (∀ q, f (T q) = f q) → ∃ g, ∀ q, v (T q) = v q * g := by
  have hex' : ∀ x ∈ range f, ∃ r, P r x := forall_mem_range.2 hex
  choose! b hb using hex'
  have hrel : ∀ r, ∀ x ∈ range f, P r x → ∃ g, ∀ᶠ w in 𝓝[D] x, r w = b x w * g := by
    rintro r _ ⟨q, rfl⟩ hr
    exact hu q _ _ (hb _ ⟨q, rfl⟩) hr
  choose! rel hrel using hrel
  have hU (r : M → G) : IsOpen {q | P r (f q)} :=
    isOpen_iff_mem_nhds.2 fun q hq => hf.continuousAt.eventually (h1 r _ hq)
  have hcompat (r s : M → G) : ∀ q ∈ {q | P r (f q)} ∩ {q | P s (f q)}, ∃ g : Gᵐᵒᵖ,
      ∀ᶠ q' in 𝓝 q, rel s (f q') = g • rel r (f q') := by
    rintro q ⟨hr, hs⟩
    obtain ⟨g, hg⟩ := hu q r s hr hs
    refine ⟨op g, ?_⟩
    filter_upwards [hf.continuousAt.eventually (eventually_nhds_nhdsWithin.2 hg),
      (hU r).mem_nhds hr, (hU s).mem_nhds hs] with q' h h' h''
    have := mem_closure_iff_nhdsWithin_neBot.1 (hD q')
    obtain ⟨w, hw, hw', hw''⟩ := (h.and ((hrel r _ ⟨q', rfl⟩ h').and
      (hrel s _ ⟨q', rfl⟩ h''))).exists
    rw [hw', hw'', mul_assoc] at hw
    exact mul_left_cancel hw
  have hrigid (r : M → G) : ∀ q ∈ {q | P r (f q)}, ∀ g : Gᵐᵒᵖ,
      (∀ᶠ q' in 𝓝 q, g • rel r (f q') = rel r (f q')) → g = 1 := fun q _ g hg => by
    have h := hg.self_of_nhds
    rwa [smul_eq_mul_unop, mul_eq_left, unop_eq_one_iff] at h
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul hU hex hcompat hrigid
  refine ⟨fun q => b (f q) (f q) * dev q, fun r q hr => ?_, fun T hT hfT => ?_⟩
  · obtain ⟨g, hg⟩ := hdev r q hr
    refine ⟨g.unop, ?_⟩
    filter_upwards [hg, (hU r).mem_nhds hr] with q' h h' hq'
    rw [h, (hrel r _ ⟨q', rfl⟩ h').self_of_nhdsWithin hq', mul_assoc, smul_eq_mul_unop]
  · obtain ⟨g, hg⟩ := exists_forall_eq_smul_of_eventually_eq_smul hex hrigid hdev
      (dev' := fun q => dev (T q)) fun r q hr => by
        obtain ⟨g, hg⟩ := hdev r (T q) (by rwa [mem_ofPred_eq, hfT])
        refine ⟨g, ?_⟩
        filter_upwards [hT.continuousAt.eventually hg] with q' h
        rw [h, hfT]
    refine ⟨g.unop, fun q => ?_⟩
    dsimp only
    rw [hfT, hg, mul_assoc, smul_eq_mul_unop]

section Codimension

variable {X : Type*} [NormedAddCommGroup X] {e : OpenPartialHomeomorph M (X × ℂ)} {y : M}

/-- The points `(t, z)` whose images `(t, exp z)` lie near `(c, 0)`. -/
private def logBox (c : X) (ε : ℝ) : Set (X × ℂ) := ball c ε ×ˢ {z | z.re < Real.log ε}

private theorem isOpen_logBox (c : X) (ε : ℝ) : IsOpen (logBox c ε) :=
  isOpen_ball.prod (isOpen_lt Complex.continuous_re continuous_const)

/-- In a chart, the map `(t, z) ↦ (t, exp z)` to the complement of the submanifold. -/
private theorem exists_logBox (hy : y ∈ e.source) (h0 : (e y).2 = 0) : ∃ ε > 0,
    (∀ q ∈ logBox (e y).1 ε, (q.1, Complex.exp q.2) ∈ e.target) ∧
      ∀ᶠ z in 𝓝 y, z ∈ e.source ∧
        ((e z).2 ≠ 0 → ((e z).1, Complex.log (e z).2) ∈ logBox (e y).1 ε) := by
  obtain ⟨ε, hε, hbox⟩ := isOpen_iff.1 e.open_target (e y) (e.map_source hy)
  refine ⟨ε, hε, fun q hq => hbox ?_, ?_⟩
  · rw [← ball_prod_same, h0]
    refine ⟨hq.1, ?_⟩
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hε).1 hq.2
  · filter_upwards [(e.continuousAt hy).eventually (ball_mem_nhds _ hε),
      e.open_source.mem_nhds hy] with z hz hze
    refine ⟨hze, fun hz0 => ?_⟩
    rw [← mem_ball, ← ball_prod_same, h0] at hz
    refine ⟨hz.1, ?_⟩
    rw [mem_ofPred_eq, Complex.log_re]
    exact Real.log_lt_log (norm_pos_iff.2 hz0) (mem_ball_zero_iff.1 hz.2)

variable [NormedSpace ℝ X]

private theorem contractibleSpace_logBox {c : X} {ε : ℝ} (hε : 0 < ε) :
    ContractibleSpace (logBox c ε) :=
  ((convex_ball _ _).prod (convex_halfSpace_re_lt _) : Convex ℝ (logBox c ε)).contractibleSpace
    ⟨(c, (Real.log ε - 1 : ℝ)), mem_ball_self hε, by simp⟩

/-- **Sections near a submanifold of codimension two.** In the chart `e` the submanifold is the set
of points whose second coordinate is zero. Sections exist near each point off it, and if along all
small circles, followed once around, there are sections which are multiplied by `h`, then `h` is
trivial. Then one section is defined near `y`, off the submanifold. -/
theorem exists_frame_of_monodromy
    (h1 : ∀ r x, P r x → ∀ᶠ z in 𝓝 x, P r z)
    (h2 : ∀ r s x, P r x → (∀ᶠ z in 𝓝[D] x, s z = r z) → P s x)
    (h3 : ∀ r x g, P r x → P (fun z => r z * g) x)
    (hy : y ∈ e.source) (h0 : (e y).2 = 0) (hD : e.source ⊆ closure D)
    (hu : ∀ z ∈ e.source, (e z).2 ≠ 0 → ∀ r s, P r z → P s z → ∃ g, ∀ᶠ w in 𝓝[D] z, s w = r w * g)
    (hex : ∀ z ∈ e.source, (e z).2 ≠ 0 → ∃ r, P r z)
    (hol : ∀ h : G, (∃ ε > 0, ∀ (t : X) (ρ : ℝ), ‖t - (e y).1‖ < ε → 0 < ρ → ρ < ε →
      (∀ τ : ℝ, e.symm (t, ρ * Complex.exp (τ * Complex.I)) ∈ D) → ∃ R : ℝ → G,
        R (2 * π) = R 0 * h ∧ ∀ τ : ℝ, ∃ r, P r (e.symm (t, ρ * Complex.exp (τ * Complex.I))) ∧
          ∀ᶠ σ in 𝓝 τ, R σ = r (e.symm (t, ρ * Complex.exp (σ * Complex.I)))) → h = 1) :
    ∃ r, ∀ᶠ z in 𝓝 y, (e z).2 ≠ 0 → P r z := by
  obtain ⟨ε, hε, hbox, hlog⟩ := exists_logBox hy h0
  set S : Set (X × ℂ) := logBox (e y).1 ε
  have hSo : IsOpen S := isOpen_logBox _ _
  have : ContractibleSpace S := contractibleSpace_logBox hε
  have : LocallyPathConnectedSpace S := hSo.locallyPathConnectedSpace
  have hmem (q : S) : (q.1.1, Complex.exp q.1.2) ∈ e.target := hbox _ q.2
  set f : S → M := fun q => e.symm (q.1.1, Complex.exp q.1.2)
  have hf : Continuous f := e.continuousOn_symm.comp_continuous (by fun_prop) hmem
  have hfs (q : S) : f q ∈ e.source := e.map_target (hmem q)
  have hfe (q : S) : e (f q) = (q.1.1, Complex.exp q.1.2) := e.right_inv (hmem q)
  have hf0 (q : S) : (e (f q)).2 ≠ 0 := by
    rw [hfe]
    exact Complex.exp_ne_zero _
  obtain ⟨v, hv, hT⟩ := exists_continuation_comp hf (fun q => hD (hfs q)) h1
    (fun q => hu _ (hfs q) (hf0 q)) fun q => hex _ (hfs q) (hf0 q)
  -- the translation by the period of the exponential function does not change the continuation
  have hmap (q : S) : (q.1.1, q.1.2 + 2 * π * Complex.I) ∈ S := by
    refine ⟨q.2.1, ?_⟩
    simpa using q.2.2
  set T : S → S := fun q => ⟨(q.1.1, q.1.2 + 2 * π * Complex.I), hmap q⟩
  have hfT (q : S) : f (T q) = f q := by
    simp only [f, T, Complex.exp_periodic _]
  obtain ⟨h, hh⟩ := hT T (by fun_prop) hfT
  have hone : h = 1 := by
    refine hol h ⟨ε, hε, fun t ρ ht hρ hρε hc => ?_⟩
    have hq (τ : ℝ) : (t, (Real.log ρ + τ * Complex.I : ℂ)) ∈ S := by
      refine ⟨mem_ball_iff_norm.2 ht, ?_⟩
      simpa using Real.log_lt_log hρ hρε
    set c : ℝ → S := fun τ => ⟨(t, (Real.log ρ + τ * Complex.I : ℂ)), hq τ⟩
    have hfc (τ : ℝ) : f (c τ) = e.symm (t, ρ * Complex.exp (τ * Complex.I)) := by
      simp only [f, c]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
    refine ⟨fun τ => v (c τ), ?_, fun τ => ?_⟩
    · have h5 : c (2 * π) = T (c 0) := by
        simp [c, T]
      exact (congrArg v h5).trans (hh (c 0))
    · obtain ⟨r, hr⟩ := hex _ (hfs (c τ)) (hf0 (c τ))
      obtain ⟨g, hg⟩ := hv r _ hr
      refine ⟨fun z => r z * g, hfc τ ▸ h3 _ _ _ hr, ?_⟩
      have hcc : Continuous c := by fun_prop
      filter_upwards [hcc.continuousAt.eventually hg] with σ hσ
      rw [hσ (hfc σ ▸ hc σ), hfc]
  have hnat (n : ℕ) : ∀ q q' : S, q.1 = (q'.1.1, q'.1.2 + n * (2 * π * Complex.I)) →
      v q = v q' := by
    induction n with
    | zero => exact fun q q' h' => congrArg v (Subtype.ext (by simpa using h'))
    | succ n ih =>
      intro q q' h'
      rw [ih q (T q') (by rw [h']; simp only [T]; push_cast; ring_nf), hh, hone, mul_one]
  have hwell (q q' : S) (h' : f q = f q') : v q = v q' := by
    obtain ⟨h4, h5⟩ := Prod.mk.inj ((hfe q).symm.trans ((congrArg e h').trans (hfe q')))
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact hnat m q q' (Prod.ext h4 (by simpa using hn))
    · refine (hnat m q' q (Prod.ext h4.symm ?_)).symm
      rw [hn]
      push_cast
      ring
  have hopen : IsOpenMap f := by
    intro O hO
    have h4 : IsOpen ((fun q : S => ((q.1.1, Complex.exp q.1.2) : X × ℂ)) '' O) :=
      (IsOpenMap.id.prodMap Complex.isOpenMap_exp).comp hSo.isOpenMap_subtype_val _ hO
    have h5 := e.symm.isOpen_image_of_subset_source h4 (by
      rintro _ ⟨q, -, rfl⟩
      exact hmem q)
    rwa [image_image] at h5
  choose! k hk using fun z (hz : z ∈ range f) => hz
  refine ⟨fun z => v (k z), ?_⟩
  filter_upwards [hlog] with z ⟨hze, hz⟩ hz0
  have hfq : f ⟨_, hz hz0⟩ = z := by
    simp only [f]
    rw [Complex.exp_log hz0]
    exact e.left_inv hze
  obtain ⟨b, hb⟩ := hex z hze hz0
  obtain ⟨g, hg⟩ := hv b ⟨_, hz hz0⟩ (by rwa [hfq])
  refine h2 _ _ _ (h3 _ _ g hb) ?_
  have h5 := hopen.image_mem_nhds hg
  rw [hfq] at h5
  filter_upwards [mem_nhdsWithin_of_mem_nhds h5, self_mem_nhdsWithin]
  rintro _ ⟨q, hq, rfl⟩ hD'
  rw [hwell (k (f q)) q (hk _ ⟨q, rfl⟩)]
  exact hq hD'

/-- **Sections near a submanifold of codimension two**, if the monodromy around one small circle,
arbitrarily close to `y`, is trivial. -/
theorem exists_frame_of_codimension_two
    (h1 : ∀ r x, P r x → ∀ᶠ z in 𝓝 x, P r z)
    (h2 : ∀ r s x, P r x → (∀ᶠ z in 𝓝[D] x, s z = r z) → P s x)
    (h3 : ∀ r x g, P r x → P (fun z => r z * g) x)
    (hy : y ∈ e.source) (h0 : (e y).2 = 0) (hD : e.source ⊆ closure D)
    (hu : ∀ z ∈ e.source, (e z).2 ≠ 0 → ∀ r s, P r z → P s z → ∃ g, ∀ᶠ w in 𝓝[D] z, s w = r w * g)
    (hex : ∀ z ∈ e.source, (e z).2 ≠ 0 → ∃ r, P r z)
    (hol : ∀ ε > 0, ∃ t, ∃ ρ : ℝ, ‖t - (e y).1‖ < ε ∧ 0 < ρ ∧ ρ < ε ∧
      (∀ τ : ℝ, (t, ρ * Complex.exp (τ * Complex.I)) ∈ e.target ∧
        e.symm (t, ρ * Complex.exp (τ * Complex.I)) ∈ D) ∧
      ∀ R : ℝ → G, (∀ τ : ℝ, ∃ r, P r (e.symm (t, ρ * Complex.exp (τ * Complex.I))) ∧
        ∀ᶠ σ in 𝓝 τ, R σ = r (e.symm (t, ρ * Complex.exp (σ * Complex.I)))) →
          R (2 * π) = R 0) :
    ∃ r, ∀ᶠ z in 𝓝 y, (e z).2 ≠ 0 → P r z := by
  refine exists_frame_of_monodromy h1 h2 h3 hy h0 hD hu hex fun h ⟨ε, hε, hh⟩ => ?_
  obtain ⟨t, ρ, ht, hρ, hρε, hc, hR⟩ := hol ε hε
  obtain ⟨R, h4, h5⟩ := hh t ρ ht hρ hρε fun τ => (hc τ).2
  rwa [hR R h5, eq_comm, mul_eq_left] at h4

/-- **Two sections near a submanifold of codimension two** differ by a constant factor, if they do
so near the points off it. -/
theorem exists_eventually_eq_mul_of_codimension_two (hy : y ∈ e.source) (h0 : (e y).2 = 0)
    (hD : e.source ⊆ closure D) (hDe : ∀ z ∈ e.source, z ∈ D → (e z).2 ≠ 0) {r s : M → G}
    (h : ∀ z ∈ e.source, (e z).2 ≠ 0 → ∃ g, ∀ᶠ w in 𝓝[D] z, s w = r w * g) :
    ∃ g, ∀ᶠ z in 𝓝[D] y, s z = r z * g := by
  obtain ⟨ε, hε, hbox, hlog⟩ := exists_logBox hy h0
  have : ContractibleSpace (logBox (e y).1 ε) := contractibleSpace_logBox hε
  set f : logBox (e y).1 ε → M := fun q => e.symm (q.1.1, Complex.exp q.1.2)
  have hf : Continuous f := e.continuousOn_symm.comp_continuous (by fun_prop) fun q => hbox _ q.2
  have hfs (q) : f q ∈ e.source := e.map_target (hbox _ q.2)
  have hf0 (q) : (e (f q)).2 ≠ 0 := by
    simp only [f, e.right_inv (hbox _ q.2)]
    exact Complex.exp_ne_zero _
  choose g hg using fun q => h (f q) (hfs q) (hf0 q)
  have hgc : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).2 fun q => by
    filter_upwards [hf.continuousAt.eventually (eventually_nhds_nhdsWithin.2 (hg q))] with q' hq'
    have := mem_closure_iff_nhdsWithin_neBot.1 (hD (hfs q'))
    obtain ⟨w, hw, hw'⟩ := (hq'.and (hg q')).exists
    exact (mul_left_cancel (hw.symm.trans hw')).symm
  obtain ⟨q₀⟩ : Nonempty (logBox (e y).1 ε) := inferInstance
  refine ⟨g q₀, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hlog, self_mem_nhdsWithin] with z ⟨hze, hz⟩ hzD
  have hz0 := hDe z hze hzD
  have hfq : f ⟨_, hz hz0⟩ = z := by
    simp only [f]
    rw [Complex.exp_log hz0]
    exact e.left_inv hze
  have h4 := hg ⟨_, hz hz0⟩
  rw [hfq, hgc.apply_eq_of_preconnectedSpace _ q₀] at h4
  exact h4.self_of_nhdsWithin hzD

end Codimension
