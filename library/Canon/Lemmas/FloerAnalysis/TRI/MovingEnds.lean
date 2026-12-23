/-
Subsequences of maps with ends that move.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSubsequence
import Mathlib.Topology.CompactOpen

/-!
# Polygons whose ends move

Maps `f n` of a compact space with ends: continuous parametrisations `Φ n k (s, t)` that tend to
the points `p n k` for `t → ∞` and converge, with their points, as `n → ∞`, as happens for
rectangles whose modulus varies.  Off a finite set `V` that contains the limits of the points the
maps are equicontinuous.  A subsequence converges uniformly on the compact sets avoiding `V` and
breaks into a chain in each end; when no end breaks the convergence is uniform.

## Main definitions

* `FloerAnalysis.arcSlice`: the slice of a map at a time of an end.

## Main results

* `FloerAnalysis.equicontinuous_of_eventually`: finitely many maps do not spoil equicontinuity.
* `FloerAnalysis.exists_subseq_moving_ends`: the subsequence.
* `FloerAnalysis.tendstoUniformly_of_moving_ends`: uniform convergence without breaking.
-/

open Filter Set Topology
open FloerAnalysis.CornerBreaking

noncomputable section

namespace FloerAnalysis

variable {Z X : Type*} [MetricSpace Z] [CompactSpace Z] [MetricSpace X]

omit [CompactSpace Z] in
/-- Continuous maps that are equicontinuous at each point from some index on are
equicontinuous. -/
theorem equicontinuous_of_eventually {f : ℕ → Z → X} (hc : ∀ n, Continuous (f n))
    (h : ∀ z, ∀ ε > (0 : ℝ), ∃ O ∈ 𝓝 z, ∀ᶠ n in atTop, ∀ y ∈ O, dist (f n z) (f n y) < ε) :
    Equicontinuous f := by
  intro z
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨O, hO, hn⟩ := h z ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hn
  filter_upwards [hO, (Set.finite_lt_nat N).eventually_all.2 fun n _ =>
    Metric.tendsto_nhds.1 (hc n).continuousAt ε hε] with y hy hy' n
  rcases lt_or_ge n N with hn' | hn'
  · rw [dist_comm]
    exact hy' n hn'
  · exact hN n hn' y hy

/-- The arc of the points of an end at the time `t`, mapped by `f`. -/
def arcSlice (Φ : C(Icc (0 : ℝ) 1 × ℝ, Z)) (f : C(Z, X)) (t : ℝ) : C(Icc (0 : ℝ) 1, X) :=
  f.comp (Φ.comp ⟨fun s => (s, t), by fun_prop⟩)

omit [CompactSpace Z] in
/-- The slices depend continuously on the time. -/
theorem continuous_arcSlice (Φ : C(Icc (0 : ℝ) 1 × ℝ, Z)) (f : C(Z, X)) :
    Continuous (arcSlice Φ f) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (f.continuous.comp (Φ.continuous.comp (continuous_snd.prodMk continuous_fst)))

omit [CompactSpace Z] in
/-- An end that tends to a point has slices that tend to the constant arc at the value there. -/
theorem tendsto_arcSlice {Φ : C(Icc (0 : ℝ) 1 × ℝ, Z)} {p : Z}
    (hΦ : ∀ ε > 0, ∃ T : ℝ, ∀ s t, T ≤ t → dist (Φ (s, t)) p < ε) (f : C(Z, X)) :
    Tendsto (arcSlice Φ f) atTop (𝓝 (ContinuousMap.const _ (f p))) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hf⟩ := Metric.continuousAt_iff.1 f.continuous.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨T, hT⟩ := hΦ δ hδ
  filter_upwards [eventually_ge_atTop T] with t ht
  exact lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun s => (hf (hT s t ht)).le)
    (half_lt_self hε)

variable {κ : Type*} {f : ℕ → C(Z, X)} {U : C(Z, X)} {V : Set Z}
  {Φ : ℕ → κ → C(Icc (0 : ℝ) 1 × ℝ, Z)} {Φlim : κ → C(Icc (0 : ℝ) 1 × ℝ, Z)}

/-- Maps that converge uniformly on compact sets off `V` have, read in moving ends whose limit
avoids `V` at positive times, slices that converge uniformly on bounded intervals of them. -/
theorem eventually_dist_arcSlice_le (hV : IsClosed V)
    (hloc : ∀ K : Set Z, IsCompact K → Disjoint K V → TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    {k : κ} (hΦ : Tendsto (fun n => Φ n k) atTop (𝓝 (Φlim k)))
    (havoid : ∀ s : Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < t → Φlim k (s, t) ∉ V) {a : ℝ} (ha : 0 < a)
    (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) L,
      dist (arcSlice (Φ n k) (f n) (a + t)) (arcSlice (Φlim k) U (a + t)) ≤ δ := by
  set K : Set (Icc (0 : ℝ) 1 × ℝ) := univ ×ˢ Icc a (a + L) with hK
  have hKc : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hdisj : Disjoint (Φlim k '' K) V := disjoint_left.2 fun z ⟨⟨s, t⟩, ht, hz⟩ hzV =>
    havoid s t (ha.trans_le ht.2.1) (hz ▸ hzV)
  obtain ⟨r, hr, hrV⟩ := hdisj.exists_cthickenings (hKc.image (Φlim k).continuous) hV
  obtain ⟨η, hη, hUη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous U.continuous) (δ / 2) (half_pos hδ)
  have hconv := Metric.tendstoUniformlyOn_iff.1
    ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hΦ) K hKc) (min r η)
    (lt_min hr hη)
  have hlim := Metric.tendstoUniformlyOn_iff.1 (hloc (Metric.cthickening r (Φlim k '' K))
    Metric.isClosed_cthickening.isCompact (hrV.mono_right (Metric.self_subset_cthickening V)))
    (δ / 2) (half_pos hδ)
  filter_upwards [hconv, hlim] with n h1 h2 t ht
  refine (ContinuousMap.dist_le hδ.le).2 fun s => ?_
  have hsK : ((s, a + t) : Icc (0 : ℝ) 1 × ℝ) ∈ K :=
    ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩
  have hd := h1 _ hsK
  have hmem : Φ n k (s, a + t) ∈ Metric.cthickening r (Φlim k '' K) :=
    Metric.mem_cthickening_of_dist_le _ _ r _ (mem_image_of_mem _ hsK)
      (by rw [dist_comm]; exact (hd.trans_le (min_le_left _ _)).le)
  have h3 := h2 _ hmem
  have h4 := hUη ((dist_comm _ _).trans_lt (hd.trans_le (min_le_right _ _)))
  rw [dist_comm] at h3
  show dist (f n (Φ n k (s, a + t))) (U (Φlim k (s, a + t))) ≤ δ
  linarith [dist_triangle (f n (Φ n k (s, a + t))) (U (Φ n k (s, a + t))) (U (Φlim k (s, a + t)))]

variable [CompactSpace X] {p : ℕ → κ → Z} {plim : κ → Z} {val : κ → X} {G : Set X}

/-- **A subsequence of maps with moving ends.**  Maps with fixed values at the points of their
ends, equicontinuous off the finite set `V`, whose limits extend to `V` with values in `G` and
whose ends have the input of breaking with bounded energy, have a subsequence that converges on
the compact sets off `V` and breaks in each end into a chain. -/
theorem exists_subseq_moving_ends [Fintype κ] (hV : V.Finite)
    (hval : ∀ n k, f n (p n k) = val k)
    (heq : ∀ z ∉ V, ∀ ε > (0 : ℝ), ∃ O ∈ 𝓝 z, ∀ᶠ n in atTop, ∀ y ∈ O, dist (f n z) (f n y) < ε)
    (hext : ∀ (φ : ℕ → ℕ) (g : Z → X), StrictMono φ → ContinuousOn g Vᶜ →
      TendstoLocallyUniformlyOn (fun n => ⇑(f (φ n))) g atTop Vᶜ →
      ∀ z ∈ V, ∃ y ∈ G, Tendsto g (𝓝[≠] z) (𝓝 y))
    (hplim : ∀ k, plim k ∈ V)
    (hΦ : ∀ k, Tendsto (fun n => Φ n k) atTop (𝓝 (Φlim k)))
    (hΦp : ∀ n k, ∀ ε > 0, ∃ T : ℝ, ∀ s t, T ≤ t → dist (Φ n k (s, t)) (p n k) < ε)
    (hΦplim : ∀ k, ∀ ε > 0, ∃ T : ℝ, ∀ s t, T ≤ t → dist (Φlim k (s, t)) (plim k) < ε)
    (havoid : ∀ k, ∀ s : Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < t → Φlim k (s, t) ∉ V)
    {a C ε κ₀ : ℝ} (ha : 0 < a) {Line : κ → (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop}
    {E : κ → ℕ → ℝ → ℝ}
    (hI : ∀ k, Input (Line k) (ContinuousMap.const _ '' G) ε κ₀
      (fun n => arcSlice (Φ n k) (f n)) (fun _ => a) (E k) ∧ ∀ n, E k n a ≤ C) :
    ∃ (φ : ℕ → ℕ) (U : C(Z, X)), StrictMono φ ∧
      (∀ K : Set Z, IsCompact K → Disjoint K V →
        TendstoUniformlyOn (fun n => ⇑(f (φ n))) U atTop K) ∧
      (∀ z ∈ V, U z ∈ G) ∧
      ∀ k, Chain (Line k) (fun n => arcSlice (Φ (φ n) k) (f (φ n))) (fun _ => a)
        (ContinuousMap.const _ (U (plim k))) (ContinuousMap.const _ (val k)) := by
  classical
  have hΩo : IsOpen Vᶜ := hV.isClosed.isOpen_compl
  have heq' : Equicontinuous fun n (z : (Vᶜ : Set Z)) => f n z.1 :=
    equicontinuous_of_eventually (fun n => (f n).continuous.comp continuous_subtype_val)
      fun z ε hε => by
        obtain ⟨O, hO, hn⟩ := heq z.1 z.2 ε hε
        exact ⟨_, continuous_subtype_val.continuousAt hO, hn.mono fun n h y hy => h _ hy⟩
  obtain ⟨φ₀, g₀, hφ₀, hg₀, hlim₀⟩ := exists_subseq_tendstoLocallyUniformly heq'
  set g : Z → X := fun z => if h : z ∈ Vᶜ then g₀ ⟨z, h⟩ else f 0 z with hgdef
  have hgres : (Vᶜ).domRestrict g = g₀ := funext fun z => by
    simp only [hgdef, Set.domRestrict_apply, dif_pos z.2]
  have hgc : ContinuousOn g Vᶜ := continuousOn_iff_continuous_domRestrict.2 (hgres ▸ hg₀)
  have hlim : TendstoLocallyUniformlyOn (fun n => ⇑(f (φ₀ n))) g atTop Vᶜ := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    show TendstoLocallyUniformly _ ((Vᶜ).domRestrict g) atTop
    rw [hgres]
    exact hlim₀
  have hlimit : ∀ z : Z, ∃ y : X, z ∈ V → y ∈ G ∧ Tendsto g (𝓝[≠] z) (𝓝 y) := fun z => by
    by_cases hz : z ∈ V
    · obtain ⟨y, hy⟩ := hext φ₀ g hφ₀ hgc hlim z hz
      exact ⟨y, fun _ => hy⟩
    · exact ⟨g z, fun h => absurd h hz⟩
  choose y hy using hlimit
  set G₁ : Z → X := fun z => if z ∈ V then y z else g z with hG₁
  have hG₁c : Continuous G₁ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ V
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt,
        show G₁ z = y z from if_pos hz]
      refine (hy z hz).2.congr' ?_
      have hc := (hV.sdiff (t := {z})).isClosed.isOpen_compl
      filter_upwards [nhdsWithin_le_nhds (hc.mem_nhds (by simp)), self_mem_nhdsWithin]
        with z' h1 h2
      exact (if_neg fun h3 => h1 ⟨h3, h2⟩).symm
    · exact (hgc.continuousAt (hΩo.mem_nhds hz)).congr
        (eventually_of_mem (hΩo.mem_nhds hz) fun z' hz' => (if_neg hz').symm)
  set U : C(Z, X) := ⟨G₁, hG₁c⟩ with hU
  have hloc : ∀ K : Set Z, IsCompact K → Disjoint K V →
      TendstoUniformlyOn (fun n => ⇑(f (φ₀ n))) U atTop K := fun K hK hdisj => by
    have hKΩ : K ⊆ Vᶜ := fun z hz => disjoint_left.1 hdisj hz
    refine ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      (hlim.mono hKΩ)).congr_right fun z hz => (if_neg (hKΩ hz)).symm
  have hUG : ∀ z ∈ V, U z ∈ G := fun z hz => by
    simp only [hU, hG₁, ContinuousMap.coe_mk, if_pos hz]
    exact (hy z hz).1
  -- one more subsequence in each end
  suffices hall : ∀ T : Finset κ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k ∈ T,
      Chain (Line k) (fun n => arcSlice (Φ (φ₀ (φ n)) k) (f (φ₀ (φ n)))) (fun _ => a)
        (ContinuousMap.const _ (U (plim k))) (ContinuousMap.const _ (val k)) by
    obtain ⟨φ, hφ, h⟩ := hall Finset.univ
    exact ⟨φ₀ ∘ φ, U, hφ₀.comp hφ, fun K hK hd u hu => hφ.tendsto_atTop.eventually
      (hloc K hK hd u hu), hUG, fun k => h k (Finset.mem_univ k)⟩
  intro T
  induction T using Finset.induction with
  | empty => exact ⟨id, strictMono_id, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | @insert k T _ ih =>
    obtain ⟨φ, hφ, hold⟩ := ih
    obtain ⟨N, hN⟩ := exists_nat_ge (C / κ₀)
    have hφφ := hφ₀.comp hφ
    obtain ⟨ψ, hψ, g', -, hch⟩ := ((hI k).1.comp hφφ).exists_chain N id strictMono_id
      (fun _ => a) _ (fun t => arcSlice (Φlim k) U (a + t))
      (mem_image_of_mem _ (hUG _ (hplim k))) (Eventually.of_forall fun _ => le_rfl)
      (fun L δ hδ => eventually_dist_arcSlice_le (Φ := fun n => Φ ((φ₀ ∘ φ) n)) hV.isClosed
        (fun K hK hd u hu => hφ.tendsto_atTop.eventually (hloc K hK hd u hu))
        ((hΦ k).comp hφφ.tendsto_atTop) (havoid k) ha L hδ)
      ((tendsto_arcSlice (hΦplim k) U).comp (tendsto_atTop_add_const_left _ a tendsto_id))
      (Eventually.of_forall fun n =>
        ((hI k).2 _).trans ((div_le_iff₀ (hI k).1.pos_quantum).1 hN))
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun k' hk' => ?_⟩
    rcases Finset.mem_insert.1 hk' with rfl | hk'
    · have hg := hch.end_eq (y := ContinuousMap.const _ (val k')) fun n => by
        have h := tendsto_arcSlice (hΦp (φ₀ (φ (ψ n))) k') (f (φ₀ (φ (ψ n))))
        rwa [hval] at h
      rw [hg] at hch
      exact hch
    · exact (hold k' hk').comp hψ

omit [CompactSpace X] in
/-- **Without breaking the convergence is uniform**, also at the moving points. -/
theorem tendstoUniformly_of_moving_ends (hV : V.Finite)
    (hloc : ∀ K : Set Z, IsCompact K → Disjoint K V → TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    (hnear : ∀ z ∈ V, ∃ k, plim k = z ∧ ∀ T : ℝ, ∃ O ∈ 𝓝 z, ∀ᶠ n in atTop,
      ∀ y ∈ O, y = p n k ∨ ∃ s t, T ≤ t ∧ Φ n k (s, t) = y)
    (hval : ∀ n k, f n (p n k) = U (plim k))
    (hnil : ∀ k, ∀ δ > 0, ∃ T, ∀ᶠ n in atTop, ∀ t, T ≤ t →
      dist (arcSlice (Φ n k) (f n) t) (ContinuousMap.const _ (U (plim k))) ≤ δ) :
    TendstoUniformly (fun n => ⇑(f n)) U atTop := by
  refine tendstoUniformly_of_compl_finite (P := V) U.continuous hV hloc fun z hz u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨k, rfl, hk⟩ := hnear z hz
  obtain ⟨T, hT⟩ := hnil k (ε / 2) (half_pos hε)
  obtain ⟨O, hO, hOn⟩ := hk T
  refine ⟨O, hO, (hT.and hOn).mono fun n ⟨hn, hn'⟩ y hy => hεu ?_⟩
  rcases hn' y hy with rfl | ⟨s, t, ht, rfl⟩
  · rw [hval, dist_self]
    exact hε
  · rw [dist_comm]
    exact lt_of_le_of_lt ((ContinuousMap.dist_apply_le_dist s).trans (hn t ht)) (half_lt_self hε)

end FloerAnalysis
