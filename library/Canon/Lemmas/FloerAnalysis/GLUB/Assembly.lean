/-
The compactification of a space of orbits from gluing and breaking.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.EndsCompactification
import Canon.Lemmas.FloerAnalysis.GLUB.Neighbourhood
import Canon.Lemmas.TopManifold.Basic.Basic

/-!
# The ends of a space of orbits

Let `A` be a space of trajectories, read as a space of continuous maps of a compact space `K`,
and `q : A → M` an open surjection to a one-manifold, the orbit map.  Suppose that finitely many
broken pairs are given with, for each, a gap function on the trajectories near it, that every
large gap occurs for exactly one orbit near the pair, and that every sequence of trajectories
either subconverges in `M` or comes arbitrarily near one of the pairs.  Then `M` has one half
line for each pair, parametrised by the gap, as its ends, and so it is the interior of a compact
one-manifold whose boundary points are the pairs.

## Main results

* `FloerAnalysis.GLUB.exists_isEndSystem_of_gluing`: the half lines.
* `FloerAnalysis.GLUB.IsEndSystem.exists_chartedSpace`: the compact one-manifold with these ends.
* `FloerAnalysis.GLUB.exists_chartedSpace_of_compactification`: a compactification in terms of
  the topological boundary, in terms of Mathlib's interior and boundary.
-/

open Set Filter Topology
open scoped Manifold

namespace FloerAnalysis.GLUB

variable {M ι : Type} [TopologicalSpace M]

/-- A compact one-manifold that has `M` as the complement of its boundary and `ι` as its boundary
is charted over the half line, with interior homeomorphic to `M` and boundary in bijection
with `ι`. -/
theorem exists_chartedSpace_of_compactification {P : Type} [TopologicalSpace P] [CompactSpace P]
    (hP : TopManifold.IsTopologicalManifold 1 P) {j : M → P} {b : ι → P}
    (hj : IsOpenEmbedding j) (hrange : range j = (TopManifold.boundary 1 P)ᶜ)
    (hb : Function.Injective b) (hbrange : range b = TopManifold.boundary 1 P) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanHalfSpace 1) W),
      Nonempty (M ≃ₜ ↥((𝓡∂ 1).interior W)) ∧ Nonempty (↥((𝓡∂ 1).boundary W) ≃ ι) := by
  obtain ⟨-, ht2, ⟨hc⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hP
  have hbd : TopManifold.boundary 1 P = (𝓡∂ 1).boundary P := TopManifold.boundary_eq_modelBoundary
  refine ⟨P, inferInstance, inferInstance, ht2, hc, ⟨?_⟩, ⟨?_⟩⟩
  · exact hj.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
      rw [hrange, hbd, ModelWithCorners.compl_boundary]))
  · exact ((Equiv.ofInjective b hb).trans (Equiv.setCongr (hbrange.trans hbd))).symm

/-- A one-manifold with a finite system of ends is the interior of a compact one-manifold charted
over the half line, with boundary in bijection with the ends. -/
theorem IsEndSystem.exists_chartedSpace [T2Space M] [SecondCountableTopology M] [Finite ι]
    {e : ι → ℝ → M} (h : IsEndSystem e)
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanHalfSpace 1) W),
      Nonempty (M ≃ₜ ↥((𝓡∂ 1).interior W)) ∧ Nonempty (↥((𝓡∂ 1).boundary W) ≃ ι) := by
  obtain ⟨P, _, j, b, hPc, hP, hj, hrange, hb, hbrange, -⟩ := h.exists_compactification hM
  exact exists_chartedSpace_of_compactification hP hj hrange hb hbrange

/-- **The ends of a space of orbits.**  For an open surjection `q : A → M` onto a one-manifold,
finitely many broken pairs with neighbourhoods, gap functions, one orbit for each large gap and
breaking of non-compact sequences, `M` has a system of ends, one for each pair.  The orbit of a
trajectory near a pair with a large gap is the point of the half line of the pair at that gap, less
a constant; so far out the half line consists of trajectories arbitrarily near the pair. -/
theorem exists_isEndSystem_of_gluing [T2Space M] [SecondCountableTopology M] [Finite ι]
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
    {A K : Type*} [TopologicalSpace A] [FirstCountableTopology A] [TopologicalSpace K]
    [CompactSpace K] {X : Type*} [MetricSpace X] {σ : Type*}
    {ev : A → C(K, X)} (hev : Continuous ev) (π : σ → ℝ → K) {q : A → M} (hq : IsOpenMap q)
    (hqs : Function.Surjective q)
    -- orbits are translates
    (htrans : ∀ u v, q u = q v → ∃ c : ℝ, ∀ s t, ev u (π s t) = ev v (π s (t + c)))
    {x z : X} (hlim : ∀ u, HasLimits (fun s t => ev u (π s t)) x z)
    -- the pairs
    {y : ι → X} {f₁ f₂ : ι → σ → ℝ → X} (h₁ : ∀ i, HasLimits (f₁ i) x (y i))
    (h₂ : ∀ i, HasLimits (f₂ i) (y i) z) (hc₁ : ∀ i s, Continuous (f₁ i s))
    (hc₂ : ∀ i s, Continuous (f₂ i s)) (hne₁ : ∀ i, ∃ s t, f₁ i s t ≠ x)
    (hne₂ : ∀ i, ∃ s t, f₂ i s t ≠ z)
    (hdiff : Pairwise fun i j => ¬((∃ τ : ℝ, ∀ s t, f₁ i s t = f₁ j s (t - τ)) ∧
      ∃ τ : ℝ, ∀ s t, f₂ i s t = f₂ j s (t - τ)))
    -- the gap near a pair
    {gap : ι → A → ℝ} {ε₀ : ι → ℝ} {C : ℝ} (hε₀ : ∀ i, 0 < ε₀ i)
    (hgapc : ∀ i, ContinuousOn (gap i)
      {u | IsNearBroken (f₁ i) (f₂ i) (ε₀ i) fun s t => ev u (π s t)})
    (hgapq : ∀ i u v, IsNearBroken (f₁ i) (f₂ i) (ε₀ i) (fun s t => ev u (π s t)) →
      q u = q v → gap i u = gap i v)
    (hgap : ∀ i u a b δ, δ < ε₀ i → (ε₀ i)⁻¹ < b - a →
      (∀ s t, dist (ev u (π s t)) (splice (f₁ i) (f₂ i) a b s t) ≤ δ) →
      |gap i u - (b - a)| ≤ C)
    -- gluing
    (hex : ∀ i, ∀ ε > 0, ∃ T : ℝ, ∀ g > T,
      ∃ u, IsNearBroken (f₁ i) (f₂ i) ε (fun s t => ev u (π s t)) ∧ gap i u = g)
    (huniq : ∀ i, ∃ ε > 0, ∀ u v, IsNearBroken (f₁ i) (f₂ i) ε (fun s t => ev u (π s t)) →
      IsNearBroken (f₁ i) (f₂ i) ε (fun s t => ev v (π s t)) → gap i u = gap i v → q u = q v)
    -- breaking
    (hbreak : ∀ w : ℕ → A, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => q (w (k n))) atTop (𝓝 p)) ∨
      ∃ i, ∃ (k : ℕ → ℕ) (ε : ℕ → ℝ), StrictMono k ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n, 0 < ε n ∧ IsNearBroken (f₁ i) (f₂ i) (ε n) fun s t => ev (w (k n)) (π s t)) :
    ∃ (e : ι → ℝ → M) (T₀ : ℝ), IsEndSystem e ∧
      (∃ ε > 0, ∀ i u, IsNearBroken (f₁ i) (f₂ i) ε (fun s t => ev u (π s t)) → T₀ < gap i u →
        q u = e i (gap i u - T₀)) ∧
      ∀ i, ∀ ε > 0, ∀ᶠ t in atTop, ∃ u, q u = e i t ∧
        IsNearBroken (f₁ i) (f₂ i) ε (fun s r => ev u (π s r)) ∧ gap i u = T₀ + t := by
  -- the neighbourhoods in `A`
  let N : ι → ℝ → Set A := fun i ε => {u | IsNearBroken (f₁ i) (f₂ i) ε fun s t => ev u (π s t)}
  have hNo : ∀ i ε, IsOpen (N i ε) := fun i ε =>
    (isOpen_isNearBroken π (f₁ i) (f₂ i) ε).preimage hev
  have hNq : ∀ i ε u v, q u = q v → u ∈ N i ε → v ∈ N i ε := fun i ε u v he hu => by
    obtain ⟨c, hc⟩ := htrans v u he.symm
    simpa only [N, mem_ofPred_eq, hc] using IsNearBroken.shift hu c
  -- one small radius for all pairs
  choose εu hεu hu' using huniq
  choose s₁ t₁ hd₁ using hne₁
  choose s₂ t₂ hd₂ using hne₂
  have hev0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧
      (∀ i, ε ≤ ε₀ i ∧ ε ≤ εu i ∧ ε < dist (f₁ i (s₁ i) (t₁ i)) x ∧
        ε < dist (f₂ i (s₂ i) (t₂ i)) z) ∧
      ∀ i j, i ≠ j → ∀ u, ¬(u ∈ N i ε ∧ u ∈ N j ε) := by
    have hsmall : ∀ c > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := fun c hc =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc)
    refine (eventually_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0).and
      ((eventually_all.2 fun i => ((hsmall _ (hε₀ i)).mono fun _ h => h.le).and
        (((hsmall _ (hεu i)).mono fun _ h => h.le).and
          ((hsmall _ (dist_pos.2 (hd₁ i))).and (hsmall _ (dist_pos.2 (hd₂ i)))))).and
        (eventually_all.2 fun i => eventually_all.2 fun j => ?_))
    rcases eq_or_ne i j with rfl | hij
    · exact Eventually.of_forall fun _ h => absurd rfl h
    obtain ⟨e, he, hno⟩ := exists_forall_not_isNearBroken (h₁ i) (h₂ i) (h₁ j) (h₂ j)
      ⟨s₁ i, t₁ i, hd₁ i⟩ ⟨s₁ j, t₁ j, hd₁ j⟩ ⟨s₂ i, t₂ i, hd₂ i⟩ ⟨s₂ j, t₂ j, hd₂ j⟩
      (hc₁ j) (hc₂ j) (hdiff hij)
    filter_upwards [hsmall e he, eventually_mem_nhdsWithin] with ε hlt hpos _ u
    exact hno ε hpos hlt.le _
  obtain ⟨ε, hε, hεi, hεd⟩ := hev0.exists
  have hmono : ∀ i, N i ε ⊆ N i (ε₀ i) := fun i u hu => IsNearBroken.mono hu hε (hεi i).1
  -- the lengths and their lower bound
  choose T hT using fun i => hex i ε hε
  obtain ⟨T₀, hT₀⟩ := (Set.finite_range T).bddAbove
  let S : ι → Set A := fun i => N i ε ∩ gap i ⁻¹' Ioi T₀
  have hcont : ∀ i, ContinuousOn (gap i) (N i ε) := fun i => (hgapc i).mono (hmono i)
  have hSo : ∀ i, IsOpen (S i) := fun i =>
    (hcont i).isOpen_inter_preimage (hNo i ε) isOpen_Ioi
  obtain ⟨sec, hsec⟩ := hqs.hasRightInverse
  let L : ι → M → ℝ := fun i p => gap i (sec p)
  have hL : ∀ i, ∀ u ∈ N i ε, L i (q u) = gap i u := fun i u hu =>
    (hgapq i u _ (hmono i hu) (hsec (q u)).symm).symm
  have hLU : ∀ i, ∀ u ∈ S i, L i (q u) = gap i u := fun i u hu => hL i u hu.1
  -- the times of a trajectory in a neighbourhood
  have htimes : ∀ i ε', ε' ≤ ε₀ i → 0 < ε' → ∀ u ∈ N i ε', ∃ a b δ, δ < ε' ∧ ε'⁻¹ < b - a ∧
      |gap i u - (b - a)| ≤ C ∧
        ∀ s t, dist (ev u (π s t)) (splice (f₁ i) (f₂ i) a b s t) ≤ δ := by
    rintro i ε' hle hpos u ⟨a, b, δ, hδ, hab, hd⟩
    exact ⟨a, b, δ, hδ, hab, hgap i u a b δ (hδ.trans_le hle)
      ((inv_anti₀ hpos hle).trans_lt hab) hd, hd⟩
  obtain ⟨e, he, -, heq⟩ :=
    exists_isEndSystem_of_lengths (M := M) (ι := ι) hM (U := fun i => q '' S i) (L := L)
      (T₀ := T₀) (fun i => hq _ (hSo i))
      (fun i j hij => by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
        exact hεd i j hij u ⟨hu.1, hNq j ε v u hvu hv.1⟩)
      (fun i => by
        refine (continuousOn_open_iff (hq _ (hSo i))).2 fun V hV => ?_
        have : q '' S i ∩ L i ⁻¹' V = q '' (S i ∩ gap i ⁻¹' V) := by
          ext p
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hp⟩
            exact ⟨u, ⟨hu, by simpa only [mem_preimage, hLU i u hu] using hp⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hp⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, by simpa only [mem_preimage, hLU i u hu] using hp⟩
        rw [this]
        exact hq _ (((hcont i).mono inter_subset_left).isOpen_inter_preimage (hSo i) hV))
      (fun i => by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ he
        rw [hLU i u hu, hLU i v hv] at he
        exact hu' i u v (IsNearBroken.mono hu.1 hε (hεi i).2.1)
          (IsNearBroken.mono hv.1 hε (hεi i).2.1) he)
      (fun i => by
        refine Set.Subset.antisymm ?_ fun g hg => ?_
        · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          rw [hLU i u hu]
          exact hu.2
        · obtain ⟨u, hu, hgu⟩ := hT i g ((hT₀ ⟨i, rfl⟩).trans_lt hg)
          have huS : u ∈ S i := ⟨hu, by simpa only [mem_preimage, hgu] using hg⟩
          exact ⟨q u, ⟨u, huS, rfl⟩, by rw [hLU i u huS, hgu]⟩)
      (fun i w p hw hlen hwp => by
        obtain ⟨v, rfl⟩ := hqs p
        obtain ⟨k, w', hk, hw'v, hqw'⟩ := exists_lift_subseq hq hwp
        have hmem : ∀ n, w' n ∈ N i ε ∧ gap i (w' n) = L i (w (k n)) := fun n => by
          obtain ⟨u, hu, hqu⟩ := hw (k n)
          have hN := hNq i ε u (w' n) (by rw [hqu, hqw']) hu.1
          exact ⟨hN, by rw [← hqw', hL i _ hN]⟩
        choose a b δ hδ hab hgd hd using fun n => htimes i ε (hεi i).1 hε (w' n) (hmem n).1
        refine not_tendstoUniformly_splice (u := fun n s t => ev (w' n) (π s t)) (hlim v)
          ⟨s₁ i, t₁ i, (hεi i).2.2.1⟩ ⟨s₂ i, t₂ i, (hεi i).2.2.2⟩ (a := a) (b := b) ?_
          (Eventually.of_forall fun n s t => (hd n s t).trans (hδ n).le) fun η hη => ?_
        · refine tendsto_atTop_mono (fun n => ?_)
            (tendsto_atTop_add_const_right atTop (-C) (hlen.comp hk.tendsto_atTop))
          have := abs_le.1 (hgd n)
          simp only [Function.comp_apply, ← (hmem n).2]
          linarith
        · filter_upwards [((hev.tendsto v).comp hw'v).eventually (Metric.ball_mem_nhds _ hη)]
            with n hn s t
          exact (ContinuousMap.dist_apply_le_dist (π s t)).trans_lt hn)
      (fun w => by
        rcases hbreak (sec ∘ w) with ⟨p, k, hk, hp⟩ | ⟨i, k, e, hk, he, hnear⟩
        · exact Or.inl ⟨p, k, hk, by simpa only [Function.comp_def, hsec _] using hp⟩
        refine Or.inr ⟨i, ?_⟩
        have hinv : Tendsto (fun n => (e n)⁻¹) atTop atTop :=
          (tendsto_nhdsWithin_iff.2 ⟨he, .of_forall fun n => (hnear n).1⟩).inv_tendsto_nhdsGT_zero
        have hlen : Tendsto (fun n => L i (w (k n))) atTop atTop := by
          refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-C) hinv)
          filter_upwards [he.eventually (eventually_le_nhds hε)] with n hn
          obtain ⟨a, b, δ, -, hab, hgd, -⟩ := htimes i (e n) (hn.trans (hεi i).1) (hnear n).1 _
            (hnear n).2
          have := abs_le.1 hgd
          simp only [L, Function.comp_apply] at this ⊢
          linarith
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
          ((he.eventually (eventually_le_nhds hε)).and (hlen.eventually_gt_atTop T₀))
        refine ⟨fun n => k (n + N₀), hk.comp fun _ _ h => Nat.add_lt_add_right h _, fun n => ?_,
          hlen.comp (tendsto_add_atTop_nat N₀)⟩
        obtain ⟨hn, hnT⟩ := hN₀ (n + N₀) (Nat.le_add_left _ _)
        exact ⟨sec (w (k (n + N₀))), ⟨IsNearBroken.mono (hnear _).2 (hnear _).1 hn, hnT⟩,
          hsec _⟩)
  refine ⟨e, T₀, he, ⟨ε, hε, fun i u hu hgu => ?_⟩, fun i ε' hε' => ?_⟩
  · rw [← hLU i u ⟨hu, hgu⟩]
    exact (heq i _ ⟨u, ⟨hu, hgu⟩, rfl⟩).symm
  · obtain ⟨G, hG⟩ := hex i (min ε' ε) (lt_min hε' hε)
    filter_upwards [eventually_gt_atTop (G - T₀), eventually_gt_atTop 0] with t ht ht0
    obtain ⟨u, hu, hgu⟩ := hG (T₀ + t) (by linarith)
    have huS : u ∈ S i := ⟨IsNearBroken.mono hu (lt_min hε' hε) (min_le_right _ _),
      by rw [mem_preimage, hgu]; exact mem_Ioi.2 (by linarith)⟩
    refine ⟨u, ?_, IsNearBroken.mono hu (lt_min hε' hε) (min_le_left _ _), hgu⟩
    have := heq i _ ⟨u, huS, rfl⟩
    rw [hLU i u huS, hgu, add_sub_cancel_left] at this
    exact this.symm

end FloerAnalysis.GLUB
