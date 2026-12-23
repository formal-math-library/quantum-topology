/-
The ends of a space of polygons, one configuration at a time.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNear
import Canon.Lemmas.FloerAnalysis.TRI.VertexParity

/-!
# Ends of single configurations

In a space of polygons with a parameter a configuration with a disc at a vertex gives an end at
one value of the parameter, and a pair at a degeneration of the domain gives one with the modulus
as length.  Finitely many ends with disjoint small neighbourhoods that account for all sequences
without limit are evenly many (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.IsGluedEnd`: the neighbourhoods of one end.

## Main results

* `FloerAnalysis.natCast_card_eq_zero_of_ends`: the parity.
* `FloerAnalysis.isGluedEnd_of_vertex_gluing`, `FloerAnalysis.isGluedEnd_of_modulus_gluing`: the
  two kinds of ends.
* `FloerAnalysis.exists_forall_not_isNearVertex_pieces`,
  `FloerAnalysis.exists_forall_not_isNearVertex_readings`: disjointness.
* `FloerAnalysis.exists_isNearVertex_of_shift`: any translate of the disc serves.
-/

open Set Filter Topology

noncomputable section

namespace FloerAnalysis

open GLUB

universe u v

/-- Neighbourhoods of one configuration in the space `M` that form an end: open, shrinking, away
from each point when small, with a neck length that is continuous, large very near the
configuration and takes every large value exactly once near it. -/
structure IsGluedEnd {M : Type u} [TopologicalSpace M] (N : ℝ → Set M) : Prop where
  isOpen : ∀ ε, IsOpen (N ε)
  mono : ∀ {ε ε'}, 0 < ε → ε ≤ ε' → N ε ⊆ N ε'
  no_limit : ∀ p : M, ∃ ε > 0, ∀ᶠ u in 𝓝 p, u ∉ N ε
  exists_length : ∃ (L : M → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ContinuousOn L (N ε₀) ∧
    (∀ T, ∃ ε > 0, ∀ u ∈ N ε, T < L u) ∧ (∀ ε > 0, ∃ T, ∀ g > T, ∃ u ∈ N ε, L u = g) ∧
    ∃ ε > 0, InjOn L (N ε)

/-- **Parity of ends given one at a time.** -/
theorem natCast_card_eq_zero_of_ends {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] {ι : Type v} [Finite ι]
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) {N : ι → ℝ → Set M}
    (hN : ∀ i, IsGluedEnd (N i))
    (hdisj : ∀ i j, i ≠ j → ∃ ε > 0, Disjoint (N i ε) (N j ε))
    (hbreak : ∀ w : ℕ → M, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (w ∘ k) atTop (𝓝 p)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop, w (k n) ∈ N i ε) :
    (Nat.card ι : ZMod 2) = 0 := by
  choose L e he hcont hlarge hglue hinj using fun i => (hN i).exists_length
  choose d hd hdis using hdisj
  obtain ⟨ε₀, hε₀, hle, hled⟩ : ∃ ε > 0, (∀ i, ε ≤ e i) ∧ ∀ i j (h : i ≠ j), ε ≤ d i j h := by
    have hev' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ (∀ i, ε ≤ e i) ∧
        ∀ i j (h : i ≠ j), ε ≤ d i j h :=
      eventually_mem_nhdsWithin.and ((eventually_all.2 fun i =>
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (he i))).and
          (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h =>
            eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hd i j h))))
    exact hev'.exists.imp fun ε h => ⟨h.1, h.2⟩
  refine GluedEnds.natCast_card_eq_zero (N := N) (L := L) (ε₀ := ε₀) ⟨hε₀, fun i => (hN i).isOpen,
    fun i _ _ => (hN i).mono, fun i j h => (hdis i j h).mono ((hN i).mono hε₀ (hled i j h))
      ((hN j).mono hε₀ (hled i j h)),
    fun i => (hcont i).mono ((hN i).mono hε₀ (hle i)), hlarge, hglue, hinj,
    fun i => (hN i).no_limit, hbreak⟩ hM

variable {σ X : Type*} [MetricSpace X] {A K : Type*} [TopologicalSpace A] [TopologicalSpace K]
  [CompactSpace K] {π : σ → ℝ → K}

/-- **A disc at a vertex at one value of the parameter gives an end.** -/
theorem isGluedEnd_of_vertex_gluing [TopologicalSpace σ] [CompactSpace σ] {ev : A → C(K, X)}
    (hev : Continuous ev) {τ : A → ℝ} (hτ : Continuous τ) {τ₀ : ℝ} {f₁ f₂ : σ → ℝ → X}
    {x y z : X} (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z)
    (hlim : ∀ a, HasLimits (fun s t => ev a (π s t)) x z) (hne₁ : ∃ s t, f₁ s t ≠ x)
    (hne₂ : ∃ s t, f₂ s t ≠ z) (hc₁ : Continuous fun p : σ × ℝ => f₁ p.1 p.2)
    (hc₂ : Continuous fun p : σ × ℝ => f₂ p.1 p.2) {Φ : A → ℝ → ℝ}
    (hΦ : IsCentre (fun a s t => ev a (π s t)) f₁ f₂ (fun _ b => b) Φ)
    (hex : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a, |τ a - τ₀| ≤ ε ∧
      IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) ∧ Φ a T = 0)
    (huniq : ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a', |τ a - τ₀| ≤ ε → |τ a' - τ₀| ≤ ε →
      IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) → Φ a T = 0 →
      IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a' (π s t)) → Φ a' T = 0 → a = a') :
    IsGluedEnd fun ε => {a | |τ a - τ₀| < ε ∧
      IsNearVertex f₁ f₂ ε fun s t => ev a (π s t)} := by
  obtain ⟨L, e, he, hcont, heq, hnear⟩ :=
    exists_centred_length hev h₁ h₂ hne₁ hne₂ hc₁ hc₂ hΦ
  refine ⟨fun ε => (isOpen_lt (hτ.sub continuous_const).abs continuous_const).inter
      (isOpen_isNearVertex hev _ _ _ ε),
    fun hε hle a ha => ⟨lt_of_lt_of_le ha.1 hle, IsNearVertex.mono ha.2 hε hle⟩,
    fun p => (exists_eventually_not_isNearVertex hev (hlim p) hne₁ hne₂).imp
      fun ε h => ⟨h.1, h.2.mono fun a ha hn => ha hn.2⟩,
    L, e, he, hcont.mono fun a ha => ha.2,
    fun T => (hnear 1 one_pos T).imp fun ε h => ⟨h.1, fun a ha => (h.2 a ha.2).1⟩,
    fun ε hε => ?_, ?_⟩
  · have hε' : 0 < min (ε / 2) (e / 2) := by positivity
    obtain ⟨T₀, hT₀⟩ := hex _ hε'
    refine ⟨T₀, fun g hg => ?_⟩
    obtain ⟨a, haτ, ha, ha0⟩ := hT₀ g hg
    have hlt : min (ε / 2) (e / 2) < ε := by linarith [min_le_left (ε / 2) (e / 2)]
    exact ⟨a, ⟨haτ.trans_lt hlt, isNearVertex_of_isSplicedAt ha hε' hlt⟩,
      heq _ a g hε' (by linarith [min_le_right (ε / 2) (e / 2)]) ha ha0⟩
  · obtain ⟨εU, hεU, TU, hU⟩ := huniq
    obtain ⟨ε, hε, h⟩ := hnear εU hεU TU
    refine ⟨min ε εU, lt_min hε hεU, fun a ha a' ha' hL => ?_⟩
    have hle := min_le_right ε εU
    obtain ⟨hT, hs, h0⟩ := h a (ha.2.mono (lt_min hε hεU) (min_le_left _ _))
    obtain ⟨-, hs', h0'⟩ := h a' (ha'.2.mono (lt_min hε hεU) (min_le_left _ _))
    rw [← hL] at hs' h0'
    exact hU _ hT a a' (ha.1.le.trans hle) (ha'.1.le.trans hle) hs h0 hs' h0'

/-- **A pair at a degeneration of the domain gives an end**, with the modulus as length. -/
theorem isGluedEnd_of_modulus_gluing [TopologicalSpace σ] [CompactSpace σ] {ev : A → C(K, X)}
    (hev : Continuous ev) {ℓ : A → ℝ} (hℓ : Continuous ℓ) {f₁ f₂ : σ → ℝ → X} {x y z : X}
    (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z)
    (hc₁ : Continuous fun p : σ × ℝ => f₁ p.1 p.2) (hc₂ : Continuous fun p : σ × ℝ => f₂ p.1 p.2)
    (hex : ∀ ε > 0, ∃ T : ℝ, ∀ g > T, ∃ a,
      ℓ a = g ∧ IsSplicedAt f₁ f₂ ε 0 g fun s t => ev a (π s t))
    (huniq : ∃ ε > 0, ∃ T : ℝ, ∀ a a', T < ℓ a → ℓ a = ℓ a' →
      IsSplicedAt f₁ f₂ ε 0 (ℓ a) (fun s t => ev a (π s t)) →
      IsSplicedAt f₁ f₂ ε 0 (ℓ a) (fun s t => ev a' (π s t)) → a = a') :
    IsGluedEnd fun ε => {a | IsNearSplit f₁ f₂ ε (ℓ a) fun s t => ev a (π s t)} := by
  obtain ⟨hlarge, hglue, hinj, hno⟩ := exists_modulus_end hℓ h₁ h₂ hc₁ hc₂ hex huniq
  exact ⟨fun ε => isOpen_isNearSplit hev hℓ π f₁ f₂ ε, fun hε hle _ ha => ha.mono hε hle,
    fun p => hno p, ℓ, 1, one_pos, hℓ.continuousOn, hlarge, hglue, hinj⟩

omit [TopologicalSpace A] [CompactSpace K] in
/-- **Pieces that differ.**  Configurations at one vertex with different first pieces, or with
discs that are no translates of one another, have disjoint neighbourhoods. -/
theorem exists_forall_not_isNearVertex_pieces {f₁ f₂ f₁' f₂' : σ → ℝ → X} {x y y' z : X}
    (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z) (h₁' : HasLimits f₁' x y')
    (h₂' : HasLimits f₂' y' z) (hne₁ : ∃ s t, f₁ s t ≠ x) (hne₁' : ∃ s t, f₁' s t ≠ x)
    (hne₂ : ∃ s t, f₂ s t ≠ z) (hne₂' : ∃ s t, f₂' s t ≠ z) (hc₁ : ∀ s, Continuous (f₁' s))
    (hc₂ : ∀ s, Continuous (f₂' s))
    (hdiff : (∃ s t, f₁ s t ≠ f₁' s t) ∨ ¬ ∃ r : ℝ, ∀ s t, f₂ s t = f₂' s (t - r)) :
    ∃ ε > 0, ∀ w : σ → ℝ → X,
      ¬ (IsNearVertex f₁ f₂ ε w ∧ IsNearVertex f₁' f₂' ε w) := by
  rcases hdiff with hne | hr
  · exact exists_forall_not_isNearVertex_of_ne hne
  · obtain ⟨ε, hε, h⟩ := exists_forall_not_isNearBroken h₁ h₂ h₁' h₂' hne₁ hne₁' hne₂ hne₂'
      hc₁ hc₂ fun h => hr h.2
    exact ⟨ε, hε, fun w hw => h ε hε le_rfl w ⟨hw.1.isNearBroken, hw.2.isNearBroken⟩⟩

omit [TopologicalSpace A] in
/-- **Readings at different points.**  When polygons are read at two vertices through coordinates
`g τ` and `g' τ` that move with the parameter, the neighbourhoods of a configuration at the first
and of one at the second, for the same value of the parameter, are disjoint: near the second
vertex the polygons converge to the limit polygon of the first. -/
theorem exists_forall_not_isNearVertex_readings [FirstCountableTopology K] [T2Space K]
    {u : A → C(K, X)} {τ : A → ℝ} {τ₀ : ℝ} {g g' : ℝ → C(K, K)} (hg : ContinuousAt g τ₀)
    (hg' : ContinuousAt g' τ₀) (hsurj : ∀ᶠ r in 𝓝 τ₀, Function.Surjective (g r)) {top : K}
    (htop : Tendsto (fun p : σ × ℝ => π p.1 p.2) (⊤ ×ˢ atTop) (𝓝 top))
    (hdense : DenseRange fun p : σ × ℝ => π p.1 p.2)
    (hdiff : g τ₀ top ≠ g' τ₀ top) (U : C(K, X)) {f₁' f₂ f₂' : σ → ℝ → X}
    (hne : ∃ s t, f₂' s t ≠ U (g' τ₀ top)) :
    ∃ ε > 0, ∀ a, |τ a - τ₀| < ε →
      ¬ (IsNearVertex (fun s t => U (g τ₀ (π s t))) f₂ ε (fun s t => u a (g (τ a) (π s t))) ∧
        IsNearVertex f₁' f₂' ε fun s t => u a (g' (τ a) (π s t))) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, t, hne⟩ := hne
  choose a haτ ha ha' using fun n : ℕ => hcon (1 / (n + 1 : ℝ)) (by positivity)
  choose b δ hδ hb hd using ha
  choose b' δ' hδ' hb' hd' using ha'
  have h0 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hnat : ∀ {c : ℕ → ℝ}, (∀ n : ℕ, (1 / (n + 1 : ℝ))⁻¹ < c n) → Tendsto c atTop atTop :=
    fun hc => tendsto_atTop_mono (fun n => by
      have := (hc n).le
      rw [one_div, inv_inv] at this
      linarith) tendsto_natCast_atTop_atTop
  have hbtop := hnat hb
  have hbtop' := hnat hb'
  have hτn : Tendsto (fun n => τ (a n)) atTop (𝓝 τ₀) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0)
    exact (haτ n).le
  -- the points of the second reading
  set p : ℕ → K := fun n => g' (τ (a n)) (π s (b' n + t))
  have hp : Tendsto p atTop (𝓝 (g' τ₀ top)) := by
    refine ((continuous_eval.tendsto (g' τ₀, top)).comp ((hg'.tendsto.comp hτn).prodMk_nhds ?_))
    exact htop.comp ((tendsto_top (l := atTop) (f := fun _ : ℕ => s)).prodMk
      (hbtop'.atTop_add tendsto_const_nhds))
  -- their points in the first reading
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hτn.eventually hsurj)
  choose q hq using fun n => hm (n + m) (Nat.le_add_left m n) (p (n + m))
  obtain ⟨q₀, k, hk, hq₀⟩ := CompactSpace.tendsto_subseq q
  set c : ℕ → ℕ := fun n => k n + m
  have hc : Tendsto c atTop atTop := (tendsto_add_atTop_nat m).comp hk.tendsto_atTop
  have hgq : g τ₀ q₀ = g' τ₀ top := tendsto_nhds_unique
    ((continuous_eval.tendsto (g τ₀, q₀)).comp
      ((hg.tendsto.comp (hτn.comp hc)).prodMk_nhds hq₀))
    ((hp.comp hc).congr fun n => (hq (k n)).symm)
  obtain ⟨O, W, hO, hW, hqO, htW, hOW⟩ :=
    t2_separation (show q₀ ≠ top from fun h => hdiff (h ▸ hgq))
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_prod_iff.1 (htop (hW.mem_nhds htW))
  obtain ⟨R, hQR⟩ := mem_atTop_sets.1 hQ
  rw [Filter.mem_top] at hP
  have hR : closure {p | ∃ s, ∃ t ≤ R, π s t = p} ∈ 𝓝 q₀ := by
    refine mem_of_superset (hO.mem_nhds hqO)
      ((hdense.open_subset_closure_inter hO).trans (closure_mono ?_))
    rintro _ ⟨hx, ⟨s', t'⟩, rfl⟩
    refine ⟨s', t', not_lt.1 fun hlt => disjoint_left.1 hOW hx ?_, rfl⟩
    exact hPQ ⟨hP ▸ mem_univ s', hQR t' hlt.le⟩
  -- the polygons there are near the limit polygon and near the second disc
  have hclose : ∀ᶠ n in atTop,
      dist (u (a (c n)) (p (c n))) (U (g τ₀ (q (k n)))) ≤ 1 / (c n + 1 : ℝ) ∧
      dist (u (a (c n)) (p (c n))) (f₂' s t) ≤ 1 / (c n + 1 : ℝ) := by
    filter_upwards [hq₀.eventually hR, (hbtop.comp hc).eventually_gt_atTop (2 * R),
      (hbtop'.comp hc).eventually_gt_atTop (-(2 * t))] with n hn hn₁ hn₂
    simp only [Function.comp_apply] at hn hn₁ hn₂
    refine ⟨?_, ?_⟩
    · have hcl : IsClosed {r | dist (u (a (c n)) (g (τ (a (c n))) r)) (U (g τ₀ r)) ≤
          1 / (c n + 1 : ℝ)} := isClosed_le (Continuous.dist
        ((u (a (c n))).continuous.comp (g (τ (a (c n)))).continuous)
        (U.continuous.comp (g τ₀).continuous)) continuous_const
      have := closure_minimal ?_ hcl hn
      · rw [mem_ofPred_eq, hq (k n)] at this
        exact this
      rintro _ ⟨s', t', ht', rfl⟩
      have h1 := hd (c n) s' t'
      rw [← zero_add t', splice_add_left _ _ (show t' < (b (c n) - 0) / 2 by linarith)] at h1
      simp only [zero_add] at h1
      exact h1.trans (hδ _).le
    · have h2 := hd' (c n) s (b' (c n) + t)
      rw [splice_add_right f₁' f₂' (show -((b' (c n) - 0) / 2) < t by linarith)] at h2
      exact h2.trans (hδ' _).le
  refine hne (dist_le_zero.1 (le_of_tendsto_of_tendsto (b := atTop)
    (f := fun _ : ℕ => dist (f₂' s t) (U (g' τ₀ top)))
    (g := fun n => 2 * (1 / (c n + 1 : ℝ)) + dist (U (g τ₀ (q (k n)))) (U (g' τ₀ top)))
    tendsto_const_nhds ?_ (hclose.mono fun n hn => ?_)))
  · have h1 : Tendsto (fun n => U (g τ₀ (q (k n)))) atTop (𝓝 (U (g' τ₀ top))) := hgq ▸
      ((U.continuous.comp (g τ₀).continuous).tendsto q₀).comp hq₀
    simpa using ((h0.comp hc).const_mul 2).add (tendsto_iff_dist_tendsto_zero.1 h1)
  · linarith [dist_triangle4 (f₂' s t) (u (a (c n)) (p (c n))) (U (g τ₀ (q (k n))))
      (U (g' τ₀ top)), dist_comm (f₂' s t) (u (a (c n)) (p (c n)))]

omit [TopologicalSpace A] [CompactSpace K] in
/-- **Any translate of the disc serves.** -/
theorem exists_isNearVertex_of_shift {f₁ f₂ : σ → ℝ → X} {x y z : X} (h₁ : HasLimits f₁ x y)
    (h₂ : HasLimits f₂ y z) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ∀ w : σ → ℝ → X, IsNearVertex f₁ (fun s t => f₂ s (t + r)) ε' w →
      IsNearVertex f₁ f₂ ε w := by
  obtain ⟨R₁, hR₁⟩ := h₁.atTop (ε / 8) (by positivity)
  obtain ⟨R₂, hR₂⟩ := h₂.atBot (ε / 8) (by positivity)
  set G : ℝ := ε⁻¹ + 4 * |r| + 2 * (|R₁| + |R₂|)
  refine ⟨min (ε / 4) G⁻¹, by positivity, ?_⟩
  rintro w ⟨b, δ, hδ, hb, hd⟩
  have hG : G ≤ (min (ε / 4) G⁻¹)⁻¹ :=
    (inv_inv G).symm.trans_le (inv_anti₀ (by positivity) (min_le_right _ _))
  have hδ4 : δ ≤ ε / 4 := hδ.le.trans (min_le_left _ _)
  have hGdef : G = ε⁻¹ + 4 * |r| + 2 * (|R₁| + |R₂|) := rfl
  have := neg_abs_le r
  have := le_abs_self r
  have := le_abs_self R₁
  have := neg_abs_le R₂
  have := abs_nonneg R₁
  have := abs_nonneg R₂
  have := inv_pos.2 hε
  refine ⟨b - r, δ + ε / 4, by linarith, by linarith, fun s t => ?_⟩
  refine (dist_triangle _ _ _).trans (add_le_add (hd s t) ?_)
  have key : ∀ {P Q : X}, dist P y < ε / 8 → dist Q y < ε / 8 → dist P Q ≤ ε / 4 :=
    fun hP hQ => (dist_triangle_right _ _ y).trans (by linarith)
  simp only [splice, sub_zero, zero_add]
  split_ifs with hl hl' hl'
  · rw [dist_self]
    positivity
  · exact key (hR₁ s t (by linarith [not_le.1 hl'])) (hR₂ s (t - (b - r)) (by linarith))
  · rw [dist_comm]
    exact key (hR₁ s t (by linarith [not_le.1 hl])) (hR₂ s (t - b + r) (by linarith))
  · rw [show t - b + r = t - (b - r) by ring, dist_self]
    positivity

end FloerAnalysis
