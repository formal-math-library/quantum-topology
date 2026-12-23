/-
Signs of the ends that come from gluing at the vertices of a polygon.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds
import Canon.Lemmas.FloerAnalysis.TRI.VertexParity

/-!
# Oriented necks

A space of polygons of dimension one with an orienting family of coordinates has as ends the
configurations glued at the vertices.  Give each configuration a sign such that near it the sign
times a coordinate grows with the neck length.  Then the signs add up to zero: this is the
oriented form of the parity of the configurations, and the source of the signs in the proof that
triangle counts commute with the differentials (Ozsváth and Szabó, proof of Theorem 8.12).

## Main results

* `FarFloer.Signs.sum_sign_eq_zero_of_gluedEnds`: the signs of glued ends with oriented lengths.
* `FarFloer.Signs.exists_gluedEnds_of_vertex_gluing`: configurations glued at the vertices are
  glued ends, with centred neck lengths.
* `FarFloer.Signs.sum_sign_eq_zero_of_configurations`: the signs of the configurations of a
  triangle and a disc.
-/

open Set Filter Topology FloerAnalysis

noncomputable section

namespace FarFloer.Signs

/-- **The signs of glued ends add up to zero.**  In a one-manifold oriented by coordinates let
finitely many configurations be glued ends with neck lengths.  If near each configuration its sign
times some coordinate grows with its length, the signs add up to zero. -/
theorem sum_sign_eq_zero_of_gluedEnds {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] {ι : Type*} [Finite ι] {N : ι → ℝ → Set M} {L : ι → M → ℝ}
    {ε₀ : ℝ} (h : GluedEnds N L ε₀) (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
    {C : Set (Set M × (M → ℝ))} (hC : GLUB.IsOrientingFamily C) {σ : ι → ℤ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hdir : ∀ i, ∃ ε > 0, ∀ u ∈ N i ε, ∃ c ∈ C, u ∈ c.1 ∧ ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V,
      L i a < L i b → (σ i : ℝ) * c.2 a < σ i * c.2 b) :
    ∑ᶠ i, σ i = 0 := by
  choose εu hεu hinj using h.unique
  choose εd hεd hord using hdir
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ i, ε ≤ ε₀ ∧ ε ≤ εu i ∧ ε ≤ εd i := by
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ ∀ i, ε ≤ ε₀ ∧ ε ≤ εu i ∧ ε ≤ εd i :=
      eventually_mem_nhdsWithin.and (eventually_all.2 fun i =>
        (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds h.pos)).and
          ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hεu i))).and
            (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hεd i)))))
    exact he.exists.imp fun ε hε => ⟨hε.1, hε.2⟩
  choose T hT using fun i => h.exists_glued i ε hε
  obtain ⟨T₀, hT₀⟩ := Finite.bddAbove_range T
  replace hT₀ : ∀ i, T i ≤ T₀ := fun i => hT₀ (mem_range_self i)
  have hsub : ∀ i, N i ε ⊆ N i ε₀ := fun i => h.mono i hε (hεle i).1
  have hinj' : ∀ i, InjOn (L i) (N i ε) := fun i => (hinj i).mono (h.mono i hε (hεle i).2.1)
  have hcont : ∀ i, ContinuousOn (L i) (N i ε ∩ L i ⁻¹' Ioi T₀) := fun i =>
    (h.continuousOn i).mono (inter_subset_left.trans (hsub i))
  have himg : ∀ i, L i '' (N i ε ∩ L i ⁻¹' Ioi T₀) = Ioi T₀ := fun i => by
    refine Subset.antisymm (image_subset_iff.2 fun u hu => hu.2) fun g hg => ?_
    obtain ⟨u, hu, rfl⟩ := hT i g ((hT₀ i).trans_lt hg)
    exact mem_image_of_mem _ ⟨hu, hg⟩
  have hleave : ∀ i (x : ℕ → M) (p : M), (∀ n, x n ∈ N i ε ∩ L i ⁻¹' Ioi T₀) →
      Tendsto (fun n => L i (x n)) atTop atTop → ¬ Tendsto x atTop (𝓝 p) :=
    fun i x p hx hL hp => by
      -- by uniqueness a long neck is very near the configuration
      obtain ⟨δ, hδ, hev⟩ := h.no_limit i p
      obtain ⟨T', hT'⟩ := h.exists_glued i (min δ ε) (lt_min hδ hε)
      obtain ⟨n, hn₁, hn₂⟩ := ((hp.eventually hev).and (hL.eventually_gt_atTop T')).exists
      obtain ⟨u, hu, hLu⟩ := hT' _ hn₂
      have hux : u = x n := hinj' i (h.mono i (lt_min hδ hε) (min_le_right _ _) hu) (hx n).1 hLu
      exact hn₁ (h.mono i (lt_min hδ hε) (min_le_left _ _) (hux ▸ hu))
  have hseq : ∀ x : ℕ → M, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 p)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ n, x (k n) ∈ N i ε ∩ L i ⁻¹' Ioi T₀) ∧
        Tendsto (fun n => L i (x (k n))) atTop atTop := fun x => by
    rcases h.breaking x with hconv | ⟨i, k, hk, hnear⟩
    · exact Or.inl hconv
    · right
      obtain ⟨δ, hδ, hlarge⟩ := h.large i T₀
      obtain ⟨m, hm⟩ := eventually_atTop.1 ((hnear ε hε).and (hnear δ hδ))
      refine ⟨i, fun n => k (n + m), hk.comp (fun a b hab => Nat.add_lt_add_right hab m),
        fun n => ⟨(hm (n + m) (Nat.le_add_left m n)).1,
          hlarge _ (hm (n + m) (Nat.le_add_left m n)).2⟩,
        tendsto_atTop.2 fun T' => ?_⟩
      obtain ⟨η, hη, hlarge'⟩ := h.large i T'
      filter_upwards [(tendsto_add_atTop_nat m).eventually (hnear η hη)] with n hn
      exact (hlarge' _ hn).le
  obtain ⟨e, he, heL, -⟩ := GLUB.exists_isEndSystem_of_lengths hM
    (fun i => ((h.continuousOn i).mono (hsub i)).isOpen_inter_preimage (h.isOpen i ε) isOpen_Ioi)
    (fun i j hij => (h.disjoint i j hij).mono
      (inter_subset_left.trans (hsub i)) (inter_subset_left.trans (hsub j)))
    hcont (fun i => (hinj' i).mono inter_subset_left) himg hleave hseq
  -- each half line runs with its sign
  refine he.sum_sign_eq_zero hM hC hσ fun i => (eventually_gt_atTop 0).mono fun t ht => ?_
  obtain ⟨hmem, -⟩ := heL i t ht
  obtain ⟨c, hc, htc, V, hV, hlt⟩ :=
    hord i _ (h.mono i hε (hεle i).2.2 hmem.1)
  have hγ : ContinuousAt (e i) t := (he.continuousOn i).continuousAt (Ioi_mem_nhds ht)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.1 ((hγ.eventually hV).and (eventually_gt_nhds ht))
  refine hC.isDirectedAt hc htc hγ (hσ i) hδ fun a ha b hb hab => ?_
  have hin : ∀ {s}, s ∈ Ioo (t - δ) (t + δ) → e i s ∈ V ∧ 0 < s := fun {s} hs => hball (by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hs.1, hs.2])
  refine hlt _ (hin ha).1 _ (hin hb).1 ?_
  rw [(heL i a (hin ha).2).2, (heL i b (hin hb).2).2]
  linarith

/-- **Configurations glued at the vertices are glued ends.**  The neck length of each is the
centred one: a map near enough is spliced with centred disc at the time of its length. -/
theorem exists_gluedEnds_of_vertex_gluing {σ X A K : Type*} [MetricSpace X] [TopologicalSpace A]
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace σ] [CompactSpace σ] {ι : Type*}
    [Finite ι] {ev : A → C(K, X)} (hev : Continuous ev) {π : ι → σ → ℝ → K}
    {f₁ f₂ : ι → σ → ℝ → X} {x y z : ι → X} (h₁ : ∀ i, GLUB.HasLimits (f₁ i) (x i) (y i))
    (h₂ : ∀ i, GLUB.HasLimits (f₂ i) (y i) (z i))
    (hlim : ∀ i a, GLUB.HasLimits (fun s t => ev a (π i s t)) (x i) (z i))
    (hne₁ : ∀ i, ∃ s t, f₁ i s t ≠ x i) (hne₂ : ∀ i, ∃ s t, f₂ i s t ≠ z i)
    (hc₁ : ∀ i, Continuous fun p : σ × ℝ => f₁ i p.1 p.2)
    (hc₂ : ∀ i, Continuous fun p : σ × ℝ => f₂ i p.1 p.2) {Φ : ι → A → ℝ → ℝ}
    (hΦ : ∀ i, GLUB.IsCentre (fun a s t => ev a (π i s t)) (f₁ i) (f₂ i) (fun _ b => b) (Φ i))
    (hex : ∀ i, ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a,
      GLUB.IsSplicedAt (f₁ i) (f₂ i) ε 0 T (fun s t => ev a (π i s t)) ∧ Φ i a T = 0)
    (huniq : ∀ i, ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a',
      GLUB.IsSplicedAt (f₁ i) (f₂ i) ε 0 T (fun s t => ev a (π i s t)) → Φ i a T = 0 →
      GLUB.IsSplicedAt (f₁ i) (f₂ i) ε 0 T (fun s t => ev a' (π i s t)) → Φ i a' T = 0 → a = a')
    (hdiff : ∀ i j, i ≠ j → ∃ ε > 0, ∀ a,
      ¬ (IsNearVertex (f₁ i) (f₂ i) ε (fun s t => ev a (π i s t)) ∧
        IsNearVertex (f₁ j) (f₂ j) ε fun s t => ev a (π j s t)))
    (hbreak : ∀ w : ℕ → A, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (w ∘ k) atTop (𝓝 p)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        IsNearVertex (f₁ i) (f₂ i) ε fun s t => ev (w (k n)) (π i s t)) :
    ∃ (L : ι → A → ℝ) (ε₀ : ℝ),
      GluedEnds (fun i ε => {a | IsNearVertex (f₁ i) (f₂ i) ε fun s t => ev a (π i s t)}) L ε₀ ∧
      ∀ i, ∀ εU > 0, ∃ ε > 0, ∀ a,
        IsNearVertex (f₁ i) (f₂ i) ε (fun s t => ev a (π i s t)) →
          GLUB.IsSplicedAt (f₁ i) (f₂ i) εU 0 (L i a) (fun s t => ev a (π i s t)) ∧
            Φ i a (L i a) = 0 := by
  choose L e he hcont heq hnear using fun i =>
    exists_centred_length hev (h₁ i) (h₂ i) (hne₁ i) (hne₂ i) (hc₁ i) (hc₂ i) (hΦ i)
  choose d hd hdisj using hdiff
  obtain ⟨ε₀, hε₀, hle, hled⟩ : ∃ ε > 0, (∀ i, ε ≤ e i) ∧ ∀ i j (h : i ≠ j), ε ≤ d i j h := by
    have hev' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ (∀ i, ε ≤ e i) ∧
        ∀ i j (h : i ≠ j), ε ≤ d i j h :=
      eventually_mem_nhdsWithin.and ((eventually_all.2 fun i =>
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (he i))).and
          (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h =>
            eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hd i j h))))
    exact hev'.exists.imp fun ε h => ⟨h.1, h.2⟩
  refine ⟨L, ε₀, ⟨hε₀, fun i ε => isOpen_isNearVertex hev _ _ _ ε,
    fun i ε ε' hε hεε' a ha => IsNearVertex.mono ha hε hεε', fun i j hij => ?_,
    fun i => (hcont i).mono fun a ha => IsNearVertex.mono ha hε₀ (hle i),
    fun i T => ?_, fun i ε hε => ?_, fun i => ?_,
    fun i p => exists_eventually_not_isNearVertex hev (hlim i p) (hne₁ i) (hne₂ i), hbreak⟩,
    fun i εU hεU => (hnear i εU hεU 0).imp fun ε h => ⟨h.1, fun a ha => (h.2 a ha).2⟩⟩
  · exact disjoint_left.2 fun a hi hj => hdisj i j hij a
      ⟨IsNearVertex.mono hi hε₀ (hled i j hij), IsNearVertex.mono hj hε₀ (hled i j hij)⟩
  · obtain ⟨ε, hε, h⟩ := hnear i 1 one_pos T
    exact ⟨ε, hε, fun a ha => (h a ha).1⟩
  · have hε' : 0 < min (ε / 2) (e i / 2) := lt_min (half_pos hε) (half_pos (he i))
    obtain ⟨T, hT⟩ := hex i _ hε'
    refine ⟨T, fun g hg => ?_⟩
    obtain ⟨a, ha, ha0⟩ := hT g hg
    exact ⟨a, isNearVertex_of_isSplicedAt ha hε' (by linarith [min_le_left (ε / 2) (e i / 2)]),
      heq i _ a g hε' (by linarith [min_le_right (ε / 2) (e i / 2), he i]) ha ha0⟩
  · obtain ⟨εU, hεU, TU, hU⟩ := huniq i
    obtain ⟨ε, hε, h⟩ := hnear i εU hεU TU
    refine ⟨ε, hε, fun a ha a' ha' hL => ?_⟩
    obtain ⟨hT, hs, h0⟩ := h a ha
    obtain ⟨-, hs', h0'⟩ := h a' ha'
    rw [← hL] at hs' h0'
    exact hU _ hT a a' hs h0 hs' h0'

/-- **The signs of the configurations add up to zero.**  Let finitely many configurations of a
triangle and a disc, no two alike, account for the sequences without limit and be glued with the
centres `Φ`.  If near each its sign times some coordinate grows with the time at which a map is
spliced with centred disc, the signs add up to zero. -/
theorem sum_sign_eq_zero_of_configurations {X A : Type*} [MetricSpace X] [TopologicalSpace A]
    {ι : Type*} [Finite ι] [T2Space A] [SecondCountableTopology A]
    (hA : ∀ a : A, ∃ Φ : OpenPartialHomeomorph A ℝ, a ∈ Φ.source)
    {ev : A → C(Metric.closedBall (0 : ℂ) 1, X)} (hev : Continuous ev) {k : ι → Fin 3}
    {U D : ι → C(Metric.closedBall (0 : ℂ) 1, X)}
    (hU : ∀ i, ∃ s t, U i (vertexReading (k i) s t) ≠ U i (vertexPoint (k i - 1)))
    (hfirst : ∀ i a, ev a (vertexPoint (k i - 1)) = U i (vertexPoint (k i - 1)))
    (hnode : ∀ i, D i (vertexPoint 2) = U i (vertexPoint (k i)))
    (hlast : ∀ i a, ev a (vertexPoint (k i)) = D i (vertexPoint 0))
    (hD : ∀ i, ∃ z z', D i z ≠ D i z')
    (hinj : ∀ i j, k i = k j → U i = U j → D i (vertexPoint 0) = D j (vertexPoint 0) →
      (∃ τ : ℝ, ∀ s t, D i (GLUB.stripPointIn s t) = D j (GLUB.stripPointIn s (t - τ))) → i = j)
    {Φ : ι → A → ℝ → ℝ}
    (hΦ : ∀ i, GLUB.IsCentre (fun a s t => ev a (vertexReading (k i) s t))
      (fun s t => U i (vertexReading (k i) s t)) (fun s t => D i (GLUB.stripPointIn s t))
      (fun _ b => b) (Φ i))
    (hex : ∀ i, ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a,
      GLUB.IsSplicedAt (fun s t => U i (vertexReading (k i) s t))
        (fun s t => D i (GLUB.stripPointIn s t)) ε 0 T
        (fun s t => ev a (vertexReading (k i) s t)) ∧ Φ i a T = 0)
    (huniq : ∀ i, ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a',
      GLUB.IsSplicedAt (fun s t => U i (vertexReading (k i) s t))
        (fun s t => D i (GLUB.stripPointIn s t)) ε 0 T
        (fun s t => ev a (vertexReading (k i) s t)) → Φ i a T = 0 →
      GLUB.IsSplicedAt (fun s t => U i (vertexReading (k i) s t))
        (fun s t => D i (GLUB.stripPointIn s t)) ε 0 T
        (fun s t => ev a' (vertexReading (k i) s t)) → Φ i a' T = 0 → a = a')
    (hbreak : ∀ w : ℕ → A, (∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 p)) ∨
      ∃ i, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        IsNearVertex (fun s t => U i (vertexReading (k i) s t))
          (fun s t => D i (GLUB.stripPointIn s t)) ε
          fun s t => ev (w (φ n)) (vertexReading (k i) s t))
    {C : Set (Set A × (A → ℝ))} (hC : GLUB.IsOrientingFamily C) {σ : ι → ℤ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hdir : ∀ i, ∃ ε > 0, ∀ u,
      IsNearVertex (fun s t => U i (vertexReading (k i) s t))
        (fun s t => D i (GLUB.stripPointIn s t)) ε (fun s t => ev u (vertexReading (k i) s t)) →
      ∃ c ∈ C, u ∈ c.1 ∧ ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V, ∀ T T', T < T' →
        GLUB.IsSplicedAt (fun s t => U i (vertexReading (k i) s t))
          (fun s t => D i (GLUB.stripPointIn s t)) ε 0 T
          (fun s t => ev a (vertexReading (k i) s t)) → Φ i a T = 0 →
        GLUB.IsSplicedAt (fun s t => U i (vertexReading (k i) s t))
          (fun s t => D i (GLUB.stripPointIn s t)) ε 0 T'
          (fun s t => ev b (vertexReading (k i) s t)) → Φ i b T' = 0 →
        (σ i : ℝ) * c.2 a < σ i * c.2 b) :
    ∑ᶠ i, σ i = 0 := by
  obtain ⟨L, ε₀, h, hcentred⟩ := exists_gluedEnds_of_vertex_gluing hev
    (π := fun i => vertexReading (k i))
    (f₁ := fun i s t => U i (vertexReading (k i) s t))
    (f₂ := fun i s t => D i (GLUB.stripPointIn s t))
    (fun i => hasLimits_vertexReading (U i) (k i))
    (fun i => hnode i ▸ hasLimits_stripPointIn (D i))
    (fun i a => by
      rw [← hfirst i a, ← hlast i a]
      exact hasLimits_vertexReading (ev a) (k i))
    hU (fun i => GLUB.exists_stripCurve_ne (e := id) Function.injective_id (hD i) _)
    (fun i => (U i).continuous.comp (continuous_vertexReading _))
    (fun i => (D i).continuous.comp GLUB.continuous_stripPointIn) hΦ hex huniq
    (fun i j hij => exists_forall_not_isNearVertex_configuration (hU i) (hnode i) (hnode j)
      (hlast i) (hlast j) (hD i) (hD j) fun hk hUU hends hτ => hij (hinj i j hk hUU hends hτ))
    hbreak
  refine sum_sign_eq_zero_of_gluedEnds h hA hC hσ fun i => ?_
  obtain ⟨ε, hε, hd⟩ := hdir i
  obtain ⟨ε', hε', hc⟩ := hcentred i ε hε
  refine ⟨min ε ε', lt_min hε hε', fun u hu => ?_⟩
  obtain ⟨c, hcC, huc, V, hV, hlt⟩ := hd u (hu.mono (lt_min hε hε') (min_le_left _ _))
  refine ⟨c, hcC, huc, V ∩ _, inter_mem hV ((h.isOpen i ε').mem_nhds
    (hu.mono (lt_min hε hε') (min_le_right _ _))), fun a ha b hb hab => ?_⟩
  exact hlt a ha.1 b hb.1 _ _ hab (hc a ha.2).1 (hc a ha.2).2 (hc b hb.2).1 (hc b hb.2).2

end FarFloer.Signs
