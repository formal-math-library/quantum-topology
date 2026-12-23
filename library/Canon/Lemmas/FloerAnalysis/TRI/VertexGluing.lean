/-
The ends of a space of polygons from gluing discs at the vertices.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Gap
import Canon.Lemmas.FloerAnalysis.TRI.EndGluing

/-!
# Discs glued at a vertex

A polygon has no translations, so it is close to a broken configuration when, read in the strip
coordinates at a vertex, it is uniformly close to the polygon `f₁` at the time zero followed by
the disc `f₂` at a late time.  The centre of the disc is then the neck length, and gluing stated
for polygons spliced at a given time with centred disc gives an end of the space of polygons.
Configurations at different vertices have disjoint neighbourhoods because a polygon that breaks
at one vertex converges to the limit polygon near all others.

## Main results

* `FloerAnalysis.IsNearVertex`: the neighbourhoods.
* `FloerAnalysis.exists_centred_length`, `FloerAnalysis.exists_vertex_length`: the neck length
  of one configuration.
* `FloerAnalysis.exists_eventually_not_isNearVertex`: no polygon is a broken configuration.
* `FloerAnalysis.exists_forall_not_isNearVertex`: disjointness at different vertices.
* `FloerAnalysis.natCast_card_eq_zero_of_vertex_gluing`: finitely many glued configurations that
  account for all sequences without limit are evenly many.
-/

open Set Filter Topology

noncomputable section

namespace FloerAnalysis

open GLUB

variable {σ X : Type*} [MetricSpace X]

/-- The map `u` is within less than `ε` of `f₁` followed by `f₂` moved to a time greater than
`1/ε`. -/
def IsNearVertex (f₁ f₂ : σ → ℝ → X) (ε : ℝ) (u : σ → ℝ → X) : Prop :=
  ∃ b δ : ℝ, δ < ε ∧ ε⁻¹ < b ∧ ∀ s t, dist (u s t) (GLUB.splice f₁ f₂ 0 b s t) ≤ δ

variable {f₁ f₂ u : σ → ℝ → X} {ε ε' : ℝ}

/-- A smaller neighbourhood lies in a larger one. -/
theorem IsNearVertex.mono (h : IsNearVertex f₁ f₂ ε u) (hε : 0 < ε) (hle : ε ≤ ε') :
    IsNearVertex f₁ f₂ ε' u := by
  obtain ⟨b, δ, hδ, hb, hd⟩ := h
  exact ⟨b, δ, hδ.trans_le hle, (inv_anti₀ hε hle).trans_lt hb, hd⟩

/-- These maps are near the broken pair. -/
theorem IsNearVertex.isNearBroken (h : IsNearVertex f₁ f₂ ε u) : IsNearBroken f₁ f₂ ε u :=
  let ⟨b, δ, hδ, hb, hd⟩ := h
  ⟨0, b, δ, hδ, by simpa using hb, hd⟩

/-- They are spliced at the time zero and a late one. -/
theorem IsNearVertex.exists_isSplicedAt (h : IsNearVertex f₁ f₂ ε u) :
    ∃ b, IsSplicedAt f₁ f₂ ε 0 b u :=
  let ⟨b, _, hδ, hb, hd⟩ := h
  ⟨b, by simpa using hb, fun s t => (hd s t).trans hδ.le⟩

/-- A map spliced at the time zero and a late one is near the configuration. -/
theorem isNearVertex_of_isSplicedAt {b : ℝ} (h : IsSplicedAt f₁ f₂ ε 0 b u) (hε : 0 < ε)
    (hlt : ε < ε') : IsNearVertex f₁ f₂ ε' u :=
  ⟨b, ε, hlt, (inv_anti₀ hε hlt.le).trans_lt (by simpa using h.1), h.2⟩

variable {A K : Type*} [TopologicalSpace A] [TopologicalSpace K] [CompactSpace K]
  {ev : A → C(K, X)} {π : σ → ℝ → K}

/-- The neighbourhoods are open. -/
theorem isOpen_isNearVertex (hev : Continuous ev) (π : σ → ℝ → K) (f₁ f₂ : σ → ℝ → X) (ε : ℝ) :
    IsOpen {a : A | IsNearVertex f₁ f₂ ε fun s t => ev a (π s t)} := by
  refine isOpen_iff_eventually.2 fun a ⟨b, δ, hδ, hb, hd⟩ => ?_
  filter_upwards [(hev.tendsto a).eventually (Metric.ball_mem_nhds _ (show 0 < (ε - δ) / 2 by
    linarith))] with a' ha'
  refine ⟨b, (ε + δ) / 2, by linarith, hb, fun s t => ?_⟩
  have h1 := (ContinuousMap.dist_apply_le_dist (f := ev a') (g := ev a) (π s t)).trans_lt ha'
  linarith [dist_triangle (ev a' (π s t)) (ev a (π s t)) (GLUB.splice f₁ f₂ 0 b s t), hd s t]

/-- **The centre at a vertex.**  A centre functional of the disc gives a neck length that is
continuous, large very near the configuration, equal to the time of a centred splice, and such
that very near the configuration the polygon is spliced with centred disc at this time. -/
theorem exists_centred_length [TopologicalSpace σ] [CompactSpace σ] (hev : Continuous ev)
    {x y z : X} (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z) (hne₁ : ∃ s t, f₁ s t ≠ x)
    (hne₂ : ∃ s t, f₂ s t ≠ z) (hc₁ : Continuous fun p : σ × ℝ => f₁ p.1 p.2)
    (hc₂ : Continuous fun p : σ × ℝ => f₂ p.1 p.2) {Φ : A → ℝ → ℝ}
    (hΦ : IsCentre (fun a s t => ev a (π s t)) f₁ f₂ (fun _ b => b) Φ) :
    ∃ (L : A → ℝ) (e : ℝ), 0 < e ∧
      ContinuousOn L {a | IsNearVertex f₁ f₂ e fun s t => ev a (π s t)} ∧
      (∀ ε a b, 0 < ε → ε < e → IsSplicedAt f₁ f₂ ε 0 b (fun s t => ev a (π s t)) →
        Φ a b = 0 → L a = b) ∧
      ∀ εU > 0, ∀ T, ∃ ε > 0, ∀ a, IsNearVertex f₁ f₂ ε (fun s t => ev a (π s t)) →
        T < L a ∧ IsSplicedAt f₁ f₂ εU 0 (L a) (fun s t => ev a (π s t)) ∧ Φ a (L a) = 0 := by
  obtain ⟨e, he, c, hcont, -, ρ, hρ, hc⟩ := exists_centre hev h₁ h₂ hne₁ hne₂
    (fun s => hc₁.comp (continuous_const.prodMk continuous_id))
    (fun s => hc₂.comp (continuous_const.prodMk continuous_id)) (pick := fun _ b => b)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ => rfl) hΦ one_pos
  -- a finer centre, to control the error of moving the time
  refine ⟨c, e, he, hcont.mono fun a ha => IsNearVertex.isNearBroken ha,
    fun ε a b hε hlt hab h0 => ((hc a 0 b (hab.mono hε hlt.le)
      (isNearVertex_of_isSplicedAt hab hε hlt).isNearBroken).2.2 b (by simpa using hρ.le) h0).symm,
    fun εU hεU T => ?_⟩
  obtain ⟨ηS, hηS, G, hS⟩ := exists_dist_splice_le h₁ h₂ hc₁ hc₂ (half_pos hεU)
  obtain ⟨e', he', c', -, -, ρ', hρ', hc'⟩ := exists_centre hev h₁ h₂ hne₁ hne₂
    (fun s => hc₁.comp (continuous_const.prodMk continuous_id))
    (fun s => hc₂.comp (continuous_const.prodMk continuous_id)) (pick := fun _ b => b)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ => rfl) hΦ (show 0 < min (min ηS 1) ρ by positivity)
  set ε := min (min (εU / 2) (min e e')) (|T| + |G| + εU⁻¹ + 2)⁻¹
  have hε : 0 < ε := by positivity
  have hεU' : ε ≤ εU / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεe : ε ≤ e := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεe' : ε ≤ e' := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hinv : |T| + |G| + εU⁻¹ + 2 ≤ ε⁻¹ :=
    (inv_inv _).symm.trans_le (inv_anti₀ hε (min_le_right _ _))
  refine ⟨ε, hε, fun a ha => ?_⟩
  obtain ⟨b, hb⟩ := ha.exists_isSplicedAt
  obtain ⟨h', h0', -⟩ := hc' a 0 b (hb.mono hε hεe') (ha.mono hε hεe').isNearBroken
  have hcc : c' a = c a := (hc a 0 b (hb.mono hε hεe) (ha.mono hε hεe).isNearBroken).2.2 _
    (h'.trans (min_le_right _ _)) h0'
  rw [hcc] at h' h0'
  replace h' := h'.trans (min_le_left (min ηS 1) ρ)
  have hgap : ε⁻¹ < b := by simpa using hb.1
  have hlow := (abs_le.1 (h'.trans (min_le_right ηS 1))).1
  have := le_abs_self G
  have := le_abs_self T
  have := abs_nonneg G
  have := abs_nonneg T
  have : 0 < εU⁻¹ := inv_pos.2 hεU
  refine ⟨by linarith, ⟨by linarith, fun s t => ?_⟩, h0'⟩
  have h3 := hS 0 b 0 (c a) (by linarith) (by simpa using hηS.le)
    (h'.trans (min_le_left _ _)) s t
  have h4 := hb.2 s t
  linarith [dist_triangle (ev a (π s t)) (GLUB.splice f₁ f₂ 0 b s t)
    (GLUB.splice f₁ f₂ 0 (c a) s t)]

/-- **No polygon is a broken configuration.**  Each polygon has a neighbourhood away from small
neighbourhoods of the configuration. -/
theorem exists_eventually_not_isNearVertex (hev : Continuous ev) {x z : X} {p : A}
    (hlim : HasLimits (fun s t => ev p (π s t)) x z) (hne₁ : ∃ s t, f₁ s t ≠ x)
    (hne₂ : ∃ s t, f₂ s t ≠ z) :
    ∃ ε > 0, ∀ᶠ a in 𝓝 p, ¬ IsNearVertex f₁ f₂ ε fun s t => ev a (π s t) := by
  by_contra hno
  push Not at hno
  obtain ⟨s₁, t₁, hd₁⟩ := hne₁
  obtain ⟨s₂, t₂, hd₂⟩ := hne₂
  set δ := min (dist (f₁ s₁ t₁) x) (dist (f₂ s₂ t₂) z) / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min (dist_pos.2 hd₁) (dist_pos.2 hd₂))
  have hex' : ∀ n : ℕ, ∃ a, IsNearVertex f₁ f₂ (1 / (n + 1 : ℝ)) (fun s t => ev a (π s t)) ∧
      dist (ev a) (ev p) < 1 / (n + 1 : ℝ) := fun n =>
    ((hno _ (by positivity : (0 : ℝ) < 1 / (n + 1))).and_eventually
      ((hev.tendsto p).eventually (Metric.ball_mem_nhds _ (by positivity)))).exists
  choose a ha hclose using hex'
  choose b d hd hb hab using ha
  have hlt₁ : δ < dist (f₁ s₁ t₁) x := by
    linarith [hδdef, min_le_left (dist (f₁ s₁ t₁) x) (dist (f₂ s₂ t₂) z), dist_pos.2 hd₁]
  have hlt₂ : δ < dist (f₂ s₂ t₂) z := by
    linarith [hδdef, min_le_right (dist (f₁ s₁ t₁) x) (dist (f₂ s₂ t₂) z), dist_pos.2 hd₂]
  refine not_tendstoUniformly_splice hlim ⟨s₁, t₁, hlt₁⟩ ⟨s₂, t₂, hlt₂⟩
    (u := fun n s t => ev (a n) (π s t)) (a := fun _ => 0) (b := b) ?_ ?_ fun η hη => ?_
  · refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have := hb n
    rw [one_div, inv_inv] at this
    show (n : ℝ) ≤ b n - 0
    linarith
  · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with n hn
    exact fun s t => (hab n s t).trans (by linarith [hd n])
  · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hη] with n hn
    exact fun s t => (ContinuousMap.dist_apply_le_dist _).trans_lt ((hclose n).trans hn)

/-- **The neck length at a vertex.**  With a centre functional of the disc, existence of one
polygon spliced with centred disc at every late time and uniqueness of such polygons, there is a
neck length with the properties that an end needs; the polygons that realise the lengths may be
taken in a set `S` that contains the given ones. -/
theorem exists_vertex_length [TopologicalSpace σ] [CompactSpace σ] (hev : Continuous ev)
    {x y z : X} (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z)
    (hlim : ∀ a, HasLimits (fun s t => ev a (π s t)) x z) (hne₁ : ∃ s t, f₁ s t ≠ x)
    (hne₂ : ∃ s t, f₂ s t ≠ z) (hc₁ : Continuous fun p : σ × ℝ => f₁ p.1 p.2)
    (hc₂ : Continuous fun p : σ × ℝ => f₂ p.1 p.2) {Φ : A → ℝ → ℝ} {S : Set A}
    (hΦ : IsCentre (fun a s t => ev a (π s t)) f₁ f₂ (fun _ b => b) Φ)
    (hex : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a ∈ S,
      IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) ∧ Φ a T = 0)
    (huniq : ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a',
      IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) → Φ a T = 0 →
      IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a' (π s t)) → Φ a' T = 0 → a = a') :
    ∃ (L : A → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      ContinuousOn L {a | IsNearVertex f₁ f₂ ε₀ fun s t => ev a (π s t)} ∧
      (∀ T, ∃ ε > 0, ∀ a, IsNearVertex f₁ f₂ ε (fun s t => ev a (π s t)) → T < L a) ∧
      (∀ ε > 0, ∃ T, ∀ g > T, ∃ a ∈ S, IsNearVertex f₁ f₂ ε (fun s t => ev a (π s t)) ∧ L a = g) ∧
      (∃ ε > 0, InjOn L {a | IsNearVertex f₁ f₂ ε fun s t => ev a (π s t)}) ∧
      ∀ p, ∃ ε > 0, ∀ᶠ a in 𝓝 p, ¬ IsNearVertex f₁ f₂ ε fun s t => ev a (π s t) := by
  obtain ⟨L, e, he, hcont, heq, hnear⟩ :=
    exists_centred_length hev h₁ h₂ hne₁ hne₂ hc₁ hc₂ hΦ
  refine ⟨L, e, he, hcont, fun T => (hnear 1 one_pos T).imp fun ε h => ⟨h.1, fun a ha => (h.2 a ha).1⟩,
    fun ε hε => ?_, ?_, fun p => exists_eventually_not_isNearVertex hev (hlim p) hne₁ hne₂⟩
  · have hε' : 0 < min (ε / 2) (e / 2) := by positivity
    obtain ⟨T₀, hT₀⟩ := hex _ hε'
    refine ⟨T₀, fun g hg => ?_⟩
    obtain ⟨a, haS, ha, ha0⟩ := hT₀ g hg
    exact ⟨a, haS, isNearVertex_of_isSplicedAt ha hε' (by linarith [min_le_left (ε / 2) (e / 2)]),
      heq _ a g hε' (by linarith [min_le_right (ε / 2) (e / 2)]) ha ha0⟩
  · obtain ⟨εU, hεU, TU, hU⟩ := huniq
    obtain ⟨ε, hε, h⟩ := hnear εU hεU TU
    refine ⟨ε, hε, fun a ha a' ha' hL => ?_⟩
    obtain ⟨hT, hs, h0⟩ := h a ha
    obtain ⟨-, hs', h0'⟩ := h a' ha'
    rw [← hL] at hs' h0'
    exact hU _ hT a a' hs h0 hs' h0'

omit [TopologicalSpace A] [CompactSpace K] in
/-- **Different vertices.**  If the far end of the second coordinates lies in a lower part of
the first, where the limit polygon tends to the vertex of the second disc, the neighbourhoods
are disjoint. -/
theorem exists_forall_not_isNearVertex {π' : σ → ℝ → K} {f₁' f₂' : σ → ℝ → X} (U : C(K, X))
    (hU : ∀ s t, f₁ s t = U (π s t)) {R R₀ : ℝ}
    (hsep : ∀ s t, R ≤ t → ∃ s' t', t' ≤ R₀ ∧ π s' t' = π' s t) {z : X}
    (hz : ∀ η > 0, ∃ R' : ℝ, ∀ s t, R' ≤ t → dist (U (π' s t)) z < η)
    (hne : ∃ s t, f₂' s t ≠ z) :
    ∃ ε > 0, ∀ a : A, ¬ (IsNearVertex f₁ f₂ ε (fun s t => ev a (π s t)) ∧
      IsNearVertex f₁' f₂' ε fun s t => ev a (π' s t)) := by
  obtain ⟨s, t, hne⟩ := hne
  have hd : 0 < dist (f₂' s t) z := dist_pos.2 hne
  obtain ⟨R', hR'⟩ := hz (dist (f₂' s t) z / 4) (by positivity)
  set D := 2 * |R₀| + 2 * |t| + |R| + |R'| + 1
  refine ⟨min (dist (f₂' s t) z / 4) D⁻¹, by positivity, ?_⟩
  rintro a ⟨⟨b, δ, hδ, hb, hab⟩, b', δ', hδ', hb', hab'⟩
  have hpos : 0 < min (dist (f₂' s t) z / 4) D⁻¹ := by positivity
  have hinv : D ≤ (min (dist (f₂' s t) z / 4) D⁻¹)⁻¹ :=
    (inv_inv D).symm.trans_le (inv_anti₀ hpos (min_le_right _ _))
  have hDdef : D = 2 * |R₀| + 2 * |t| + |R| + |R'| + 1 := rfl
  have := le_abs_self R₀
  have := neg_abs_le t
  have := le_abs_self R
  have := le_abs_self R'
  have := abs_nonneg R₀
  have := abs_nonneg t
  have := abs_nonneg R
  have := abs_nonneg R'
  obtain ⟨s', t', ht', hk⟩ := hsep s (b' + t) (by linarith)
  have h1 := hab s' t'
  rw [← zero_add t', splice_add_left f₁ f₂ (show t' < (b - 0) / 2 by linarith)] at h1
  simp only [zero_add, hk, hU] at h1
  have h2 := hab' s (b' + t)
  rw [splice_add_right f₁' f₂' (show -((b' - 0) / 2) < t by linarith)] at h2
  have h3 := hR' s (b' + t) (by linarith)
  have h4 := dist_triangle4 (f₂' s t) (ev a (π' s (b' + t))) (U (π' s (b' + t))) z
  rw [dist_comm] at h2
  linarith [min_le_left (dist (f₂' s t) z / 4) D⁻¹]

/-- **Parity from gluing at the vertices.**  Finitely many configurations with neck lengths and
disjoint neighbourhoods, one of which every sequence without limit approaches, are evenly
many. -/
theorem natCast_card_eq_zero_of_vertex_gluing {ι : Type*} [Finite ι] [T2Space A]
    [SecondCountableTopology A] (hA : ∀ a : A, ∃ Φ : OpenPartialHomeomorph A ℝ, a ∈ Φ.source)
    [TopologicalSpace σ] [CompactSpace σ] (hev : Continuous ev) {π : ι → σ → ℝ → K}
    {f₁ f₂ : ι → σ → ℝ → X} {x y z : ι → X} (h₁ : ∀ i, HasLimits (f₁ i) (x i) (y i))
    (h₂ : ∀ i, HasLimits (f₂ i) (y i) (z i))
    (hlim : ∀ i a, HasLimits (fun s t => ev a (π i s t)) (x i) (z i))
    (hne₁ : ∀ i, ∃ s t, f₁ i s t ≠ x i) (hne₂ : ∀ i, ∃ s t, f₂ i s t ≠ z i)
    (hc₁ : ∀ i, Continuous fun p : σ × ℝ => f₁ i p.1 p.2)
    (hc₂ : ∀ i, Continuous fun p : σ × ℝ => f₂ i p.1 p.2) {Φ : ι → A → ℝ → ℝ}
    (hΦ : ∀ i, IsCentre (fun a s t => ev a (π i s t)) (f₁ i) (f₂ i) (fun _ b => b) (Φ i))
    (hex : ∀ i, ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a,
      IsSplicedAt (f₁ i) (f₂ i) ε 0 T (fun s t => ev a (π i s t)) ∧ Φ i a T = 0)
    (huniq : ∀ i, ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a',
      IsSplicedAt (f₁ i) (f₂ i) ε 0 T (fun s t => ev a (π i s t)) → Φ i a T = 0 →
      IsSplicedAt (f₁ i) (f₂ i) ε 0 T (fun s t => ev a' (π i s t)) → Φ i a' T = 0 → a = a')
    (hdiff : ∀ i j, i ≠ j → ∃ ε > 0, ∀ a,
      ¬ (IsNearVertex (f₁ i) (f₂ i) ε (fun s t => ev a (π i s t)) ∧
        IsNearVertex (f₁ j) (f₂ j) ε fun s t => ev a (π j s t)))
    (hbreak : ∀ w : ℕ → A, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (w ∘ k) atTop (𝓝 p)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        IsNearVertex (f₁ i) (f₂ i) ε fun s t => ev (w (k n)) (π i s t)) :
    (Nat.card ι : ZMod 2) = 0 := by
  choose L e he hcont hlarge hglue hinj hlimit using fun i => exists_vertex_length (S := univ) hev
    (h₁ i) (h₂ i) (hlim i) (hne₁ i) (hne₂ i) (hc₁ i) (hc₂ i) (hΦ i)
    (by simpa only [mem_univ, true_and] using hex i) (huniq i)
  choose d hd hdisj using hdiff
  obtain ⟨ε₀, hε₀, hle, hled⟩ : ∃ ε > 0, (∀ i, ε ≤ e i) ∧ ∀ i j (h : i ≠ j), ε ≤ d i j h := by
    have hev' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ (∀ i, ε ≤ e i) ∧
        ∀ i j (h : i ≠ j), ε ≤ d i j h :=
      eventually_mem_nhdsWithin.and ((eventually_all.2 fun i =>
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (he i))).and
          (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h =>
            eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hd i j h))))
    exact hev'.exists.imp fun ε h => ⟨h.1, h.2⟩
  refine GluedEnds.natCast_card_eq_zero (N := fun i ε => {a | IsNearVertex (f₁ i) (f₂ i) ε
    fun s t => ev a (π i s t)}) (L := L) (ε₀ := ε₀)
    ⟨hε₀, fun i ε => isOpen_isNearVertex hev _ _ _ ε,
      fun i ε ε' hε hεε' a ha => IsNearVertex.mono ha hε hεε', fun i j hij => ?_,
      fun i => (hcont i).mono fun a ha => IsNearVertex.mono ha hε₀ (hle i),
      hlarge, fun i ε hε => ?_, hinj, hlimit, hbreak⟩ hA
  · exact disjoint_left.2 fun a hi hj => hdisj i j hij a
      ⟨IsNearVertex.mono hi hε₀ (hled i j hij), IsNearVertex.mono hj hε₀ (hled i j hij)⟩
  · obtain ⟨T, hT⟩ := hglue i ε hε
    exact ⟨T, fun g hg => (hT g hg).imp fun a ha => ha.2⟩

end FloerAnalysis
