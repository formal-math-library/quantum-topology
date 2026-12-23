/-
The space of smooth paths of endomorphisms on a compact manifold is a Baire space.
-/
import Canon.Lemmas.FloerAnalysis.CPT.SmoothAscoli
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Chart
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Completeness of the space of smooth paths

Charts, finitely many on a compact manifold and countably many on a Lindelöf one, each on a
compact ball of coordinates, determine the
`C^∞` topology of the smooth paths of endomorphisms, and a sequence of smooth paths that is
Cauchy there converges to a smooth path.  So the smooth paths with values in given closed sets
form a completely metrisable space up to indistinguishable paths, and in particular a Baire
space.

## Main results

* `FloerAnalysis.PathSpace.exists_finite_cover`: the finitely many charts.
* `FloerAnalysis.PathSpace.tendsto_nhds_of_cover`: convergence is tested on them.
* `FloerAnalysis.PathSpace.exists_limit_of_cauchy`: completeness.
* `FloerAnalysis.PathSpace.baireSpace_smoothPaths`: the Baire property.
* `FloerAnalysis.PathSpace.baireSpace_smoothPaths_of_lindelof`: the same without compactness.
* `FloerAnalysis.PathSpace.firstCountableTopology_smoothPaths`: first countability.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis.PathSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

variable (E) in
/-- The coefficient domain `[0, 1] × T` of the chart at `x₀`. -/
abbrev chartDomain (x₀ : X) : Set (ℝ × E) :=
  Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target

/-- The derivative of order `k` of the coefficients in the chart at `x₀`. -/
noncomputable abbrev coeffDeriv (J : Family E X) (x₀ : X) (k : ℕ) :
    ℝ × E → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E) :=
  iteratedFDerivWithin ℝ k (coefficients J x₀) (chartDomain E x₀)

variable (E) in
/-- The smooth paths with values in the sets `A s x`, for `0 ≤ s ≤ 1`. -/
def smoothPaths (A : ℝ → X → Set (E →L[ℝ] E)) : Set (Family E X) :=
  {J | (∀ x₀, ContDiffOn ℝ ∞ (coefficients J x₀) (chartDomain E x₀)) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (J s x : E →L[ℝ] E) ∈ A s x}

/-- Convergence of paths is uniform convergence of all derivatives of the coefficients on
compact sets. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {F : ι → Family E X} {J : Family E X} :
    Tendsto F l (𝓝 J) ↔ ∀ (x₀ : X) (k : ℕ) (K : Set (ℝ × E)), IsCompact K →
      K ⊆ chartDomain E x₀ →
      TendstoUniformlyOn (fun i => coeffDeriv (F i) x₀ k) (coeffDeriv J x₀ k) l K := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  refine forall₂_congr fun x₀ k => ?_
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  simp only [Function.comp_def, UniformOnFun.toFun_ofFun, pathInChart_eq_coefficients]
  exact ⟨fun h K hK hKs => h K ⟨hK, hKs⟩, fun h K hK => h K hK.1 hK.2⟩

omit [TopologicalSpace X] [ChartedSpace E X] in
/-- Uniform convergence of derivatives of order `k` in terms of their distances. -/
theorem tendstoUniformlyOn_deriv_iff {ι : Type*} {k : ℕ}
    {F : ι → ℝ × E → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E)}
    {f : ℝ × E → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E)}
    {l : Filter ι} {K : Set (ℝ × E)} :
    TendstoUniformlyOn F f l K ↔ ∀ ε > 0, ∀ᶠ i in l, ∀ p ∈ K, dist (f p) (F i p) < ε :=
  Metric.tendstoUniformlyOn_iff
    (α := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E))

omit [TopologicalSpace X] [ChartedSpace E X] in
/-- Uniform Cauchy sequences of derivatives of order `k` in terms of their distances. -/
theorem uniformCauchySeqOn_deriv_iff {k : ℕ}
    {F : ℕ → ℝ × E → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E)}
    {K : Set (ℝ × E)} :
    UniformCauchySeqOn F atTop K ↔
      ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ K, dist (F m p) (F n p) < ε :=
  Metric.uniformCauchySeqOn_iff
    (α := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E))

omit [TopologicalSpace X] [ChartedSpace E X] in
/-- Composition with fixed maps on both sides is continuous. -/
theorem tendsto_comp_comp {ι : Type*} {l : Filter ι} {f : ι → E →L[ℝ] E} {c : E →L[ℝ] E}
    (h : Tendsto f l (𝓝 c)) (a b : E →L[ℝ] E) :
    Tendsto (fun i => a.comp ((f i).comp b)) l (𝓝 (a.comp (c.comp b))) :=
  ((continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).tendsto c).comp h

/-- On a compact manifold finitely many closed coordinate balls have interiors that cover. -/
theorem exists_finite_cover [CompactSpace X] :
    ∃ (t : Finset X) (r : X → ℝ),
      (∀ x ∈ t, closedBall (extChartAt 𝓘(ℝ, E) x x) (r x) ⊆ (extChartAt 𝓘(ℝ, E) x).target) ∧
      ∀ z : X, ∃ x ∈ t, z ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
        extChartAt 𝓘(ℝ, E) x z ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x) := by
  have h : ∀ x : X, ∃ r > 0,
      closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target := fun x =>
    nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  choose r hr0 hr using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (extChartAt 𝓘(ℝ, E) x).source ∩
      extChartAt 𝓘(ℝ, E) x ⁻¹' ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    (fun x => isOpen_extChartAt_preimage' x isOpen_ball)
    (fun z _ => mem_iUnion.2 ⟨z, mem_extChartAt_source z, mem_ball_self (hr0 z)⟩)
  refine ⟨t, r, fun x _ => hr x, fun z => ?_⟩
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
  exact ⟨x, hx, hz.1, hz.2⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] {A : ℝ → X → Set (E →L[ℝ] E)}

/-- On a compact piece of the overlap of two charts, the distance of two paths in one chart is
bounded by their distance in the other. -/
theorem exists_bound_dist_coeffDeriv (x₁ x₀ : X) {L : Set (ℝ × E)} (hL : IsCompact L)
    (hLs : L ⊆ Icc (0 : ℝ) 1 ×ˢ changeDomain E x₁ x₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J J' : Family E X,
      (∀ x, ContDiffOn ℝ ∞ (coefficients J x) (chartDomain E x)) →
      (∀ x, ContDiffOn ℝ ∞ (coefficients J' x) (chartDomain E x)) →
      ∀ p ∈ L, ∀ η : ℝ, (∀ j ≤ k, dist (coeffDeriv J x₀ j (p.1, change x₁ x₀ p.2))
          (coeffDeriv J' x₀ j (p.1, change x₁ x₀ p.2)) ≤ η) →
        dist (coeffDeriv J x₁ k p) (coeffDeriv J' x₁ k p) ≤ C * η := by
  obtain ⟨C, hC, hb⟩ := exists_bound_iteratedFDerivWithin_change x₁ x₀ hL hLs k
  refine ⟨C, hC, fun J J' hJ hJ' p hp η hη => ?_⟩
  have hk : ((k : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have hu₁ : UniqueDiffOn ℝ (chartDomain E x₁) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₁).uniqueDiffOn
  have hu₀ : UniqueDiffOn ℝ (chartDomain E x₀) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hp1 : p ∈ chartDomain E x₁ := ⟨(hLs hp).1, (hLs hp).2.1⟩
  have hp0 : (p.1, change x₁ x₀ p.2) ∈ chartDomain E x₀ :=
    ⟨(hLs hp).1, (change_mem (hLs hp).2).1⟩
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ changeDomain E x₁ x₀) :=
    isOpen_univ.prod (isOpen_changeDomain x₁ x₀)
  have hset : Icc (0 : ℝ) 1 ×ˢ changeDomain E x₁ x₀ =
      chartDomain E x₁ ∩ (univ : Set ℝ) ×ˢ changeDomain E x₁ x₀ := by
    rw [prod_inter_prod, inter_univ, inter_eq_right.2 fun y hy => hy.1]
  have hsub : iteratedFDerivWithin ℝ k
      (fun q => conjugation x₁ x₀ q.2
        ((coefficients J x₀ - coefficients J' x₀) (q.1, change x₁ x₀ q.2)))
      (Icc (0 : ℝ) 1 ×ˢ changeDomain E x₁ x₀) p = coeffDeriv J x₁ k p - coeffDeriv J' x₁ k p := by
    refine (iteratedFDerivWithin_congr (f := coefficients J x₁ - coefficients J' x₁)
      (fun q hq => ?_) (hLs hp) k).trans ?_
    · simp only [Pi.sub_apply, map_sub]
      exact congrArg₂ (· - ·) (coefficients_change J q.1 hq.2).symm
        (coefficients_change J' q.1 hq.2).symm
    · rw [hset, iteratedFDerivWithin_inter_open hopen ⟨mem_univ _, (hLs hp).2⟩]
      exact iteratedFDerivWithin_sub_apply ((hJ x₁ p hp1).of_le hk) ((hJ' x₁ p hp1).of_le hk)
        hu₁ hp1
  refine (le_of_eq ((dist_eq_norm _ _).trans (congrArg norm hsub.symm))).trans ?_
  refine hb _ ((hJ x₀).sub (hJ' x₀)) p hp η fun j hj => ?_
  have hj' : ((j : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  refine (le_of_eq ?_).trans (hη j hj)
  exact ((congrArg norm (iteratedFDerivWithin_sub_apply ((hJ x₀ _ hp0).of_le hj')
    ((hJ' x₀ _ hp0).of_le hj') hu₀ hp0)).trans (dist_eq_norm _ _).symm)

/-- If two families of smooth paths come together on the coordinate balls of a cover, they do
so on every compact set of every chart. -/
theorem eventually_dist_lt_of_cover [FiniteDimensional ℝ E] {τ : Type*} [Membership X τ] {t : τ}
    {r : X → ℝ}
    (hcov : ∀ z : X, ∃ x ∈ t, z ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x z ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {ι : Type*} {l : Filter ι} {F F' : ι → Family E X}
    (hF : ∀ i x, ContDiffOn ℝ ∞ (coefficients (F i) x) (chartDomain E x))
    (hF' : ∀ i x, ContDiffOn ℝ ∞ (coefficients (F' i) x) (chartDomain E x))
    (h : ∀ x ∈ t, ∀ j : ℕ, ∀ ε > 0, ∀ᶠ i in l,
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x),
        dist (coeffDeriv (F i) x j p) (coeffDeriv (F' i) x j p) < ε)
    (x₁ : X) (k : ℕ) {K : Set (ℝ × E)} (hK : IsCompact K) (hKs : K ⊆ chartDomain E x₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ K, dist (coeffDeriv (F i) x₁ k p) (coeffDeriv (F' i) x₁ k p) < ε := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ p ∈ s,
    dist (coeffDeriv (F i) x₁ k p) (coeffDeriv (F' i) x₁ k p) < ε)
    (by simp) (fun s s' hs h' => h'.mono fun i hi p hp => hi p (hs hp))
    (fun s s' hs hs' => (hs.and hs').mono fun i hi p hp => hp.elim (hi.1 p) (hi.2 p))
    fun p hp => ?_
  obtain ⟨x, hxt, hxs, hxb⟩ := hcov ((extChartAt 𝓘(ℝ, E) x₁).symm p.2)
  have hW : changeDomain E x₁ x ∩
      change x₁ x ⁻¹' ball (extChartAt 𝓘(ℝ, E) x x) (r x) ∈ 𝓝 p.2 :=
    ((contDiffOn_change x₁ x).continuousOn.isOpen_inter_preimage (isOpen_changeDomain x₁ x)
      isOpen_ball).mem_nhds ⟨⟨(hKs hp).2, hxs⟩, hxb⟩
  obtain ⟨ρ, hρ, hρW⟩ := nhds_basis_closedBall.mem_iff.1 hW
  obtain ⟨C, hC, hb⟩ := exists_bound_dist_coeffDeriv x₁ x
    (isCompact_Icc.prod (isCompact_closedBall p.2 ρ))
    (prod_mono Subset.rfl fun y hy => (hρW hy).1) k
  refine ⟨Icc (0 : ℝ) 1 ×ˢ closedBall p.2 ρ, ?_, ?_⟩
  · have hnb : Icc (0 : ℝ) 1 ×ˢ closedBall p.2 ρ ∈ 𝓝[chartDomain E x₁] p :=
      mem_of_superset (inter_mem_nhdsWithin _
        ((continuous_snd.continuousAt (x := p)).preimage_mem_nhds (closedBall_mem_nhds p.2 hρ)))
        fun q hq => ⟨hq.1.1, hq.2⟩
    exact nhdsWithin_mono p hKs hnb
  · have hsmall : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    filter_upwards [(Finset.range (k + 1)).eventually_all.2
      fun j _ => h x hxt j (ε / (C + 1)) (by positivity)] with i hi q hq
    exact (hb _ _ (hF i) (hF' i) q hq _ fun j hj => (hi j (Finset.mem_range.2 (by omega))
      (q.1, change x₁ x q.2) ⟨hq.1, ball_subset_closedBall (hρW hq.2).2⟩).le).trans_lt hsmall

/-- Convergence of smooth paths is tested on the coordinate balls of a cover. -/
theorem tendsto_nhds_of_cover [FiniteDimensional ℝ E] {τ : Type*} [Membership X τ] {t : τ}
    {r : X → ℝ}
    (hcov : ∀ z : X, ∃ x ∈ t, z ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x z ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {ι : Type*} {l : Filter ι} {F : ι → Family E X} {J : Family E X}
    (hF : ∀ i x, ContDiffOn ℝ ∞ (coefficients (F i) x) (chartDomain E x))
    (hJ : ∀ x, ContDiffOn ℝ ∞ (coefficients J x) (chartDomain E x))
    (h : ∀ x ∈ t, ∀ j : ℕ, TendstoUniformlyOn (fun i => coeffDeriv (F i) x j) (coeffDeriv J x j)
      l (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x))) :
    Tendsto F l (𝓝 J) := by
  refine tendsto_nhds_iff.2 fun x₁ k K hK hKs => tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
  exact eventually_dist_lt_of_cover hcov (fun _ => hJ) hF
    (fun x hx j => tendstoUniformlyOn_deriv_iff.1 (h x hx j)) x₁ k hK hKs hε

/-- **Completeness.**  A sequence of smooth paths that is uniformly Cauchy with all derivatives
on the coordinate balls of a cover converges to a smooth path, also at every point. -/
theorem exists_limit_of_cauchy [FiniteDimensional ℝ E] {τ : Type*} [Membership X τ] {t : τ}
    {r : X → ℝ}
    (hcov : ∀ z : X, ∃ x ∈ t, z ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x z ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {F : ℕ → Family E X} (hF : ∀ n x, ContDiffOn ℝ ∞ (coefficients (F n) x) (chartDomain E x))
    (h : ∀ x ∈ t, ∀ j : ℕ, UniformCauchySeqOn (fun n => coeffDeriv (F n) x j) atTop
      (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x))) :
    ∃ J : Family E X, (∀ x, ContDiffOn ℝ ∞ (coefficients J x) (chartDomain E x)) ∧
      Tendsto F atTop (𝓝 J) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Tendsto (fun n => (F n s x : E →L[ℝ] E)) atTop
        (𝓝 (J s x : E →L[ℝ] E)) := by
  classical
  have hproper : ProperSpace E := FiniteDimensional.proper_real E
  have hC : ∀ (x₀ : X) (k : ℕ) (K : Set (ℝ × E)), IsCompact K → K ⊆ chartDomain E x₀ →
      UniformCauchySeqOn (fun n => coeffDeriv (F n) x₀ k) atTop K := by
    intro x₀ k K hK hKs
    rw [uniformCauchySeqOn_deriv_iff]
    intro ε hε
    have hev := eventually_dist_lt_of_cover (l := (atTop : Filter ℕ) ×ˢ atTop)
      (F := fun i => F i.1) (F' := fun i => F i.2) hcov (fun i => hF i.1) (fun i => hF i.2)
      (fun x hx j ε' hε' => by
        obtain ⟨N, hN⟩ := uniformCauchySeqOn_deriv_iff.1 (h x hx j) ε' hε'
        filter_upwards [(eventually_ge_atTop N).prod_mk (eventually_ge_atTop N)] with i hi p hp
        exact hN _ hi.1 _ hi.2 p hp) x₀ k hK hKs hε
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hP.and hQ)
    exact ⟨N, fun m hm n hn p hp => hPQ (hN m hm).1 (hN n hn).2 p hp⟩
  have h0 : ∀ (J : Family E X) (x₀ : X) (p : ℝ × E),
      coeffDeriv J x₀ 0 p 0 = coefficients J x₀ p := fun J x₀ p =>
    iteratedFDerivWithin_zero_apply 0
  have hpt : ∀ (x₀ : X) (k : ℕ) (p : ℝ × E), p ∈ chartDomain E x₀ →
      ∃ c, Tendsto (fun n => coeffDeriv (F n) x₀ k p) atTop (𝓝 c) := fun x₀ k p hp =>
    cauchySeq_tendsto_of_complete ((hC x₀ k {p} isCompact_singleton
      (singleton_subset_iff.2 hp)).cauchySeq (mem_singleton p))
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : X, ∃ c : E →L[ℝ] E,
      Tendsto (fun n => (F n s x : E →L[ℝ] E)) atTop (𝓝 c) := by
    intro s hs x
    obtain ⟨c, hc⟩ := hpt x 0 (s, extChartAt 𝓘(ℝ, E) x x) ⟨hs, mem_extChartAt_target x⟩
    refine ⟨c 0, (((continuous_eval_const (F := ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => ℝ × E) (E →L[ℝ] E)) 0).tendsto c).comp hc).congr fun n => ?_⟩
    exact (h0 (F n) x _).trans (coefficients_self (F n) s x)
  choose c hc using hval
  let J : Family E X := fun s x => if hs : s ∈ Icc (0 : ℝ) 1 then c s hs x else (0 : E →L[ℝ] E)
  have hJpt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Tendsto (fun n => (F n s x : E →L[ℝ] E)) atTop
      (𝓝 (J s x : E →L[ℝ] E)) := fun s hs x => by
    have he : (J s x : E →L[ℝ] E) = c s hs x := dif_pos hs
    exact (hc s hs x).mono_right (le_of_eq (congrArg 𝓝 he.symm))
  have hcoef : ∀ (x₀ : X) (p : ℝ × E), p ∈ chartDomain E x₀ →
      Tendsto (fun n => coefficients (F n) x₀ p) atTop (𝓝 (coefficients J x₀ p)) :=
    fun x₀ p hp => tendsto_comp_comp (E := E)
      (hJpt p.1 hp.1 ((extChartAt 𝓘(ℝ, E) x₀).symm p.2))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm p.2))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm p.2)
  have hkey : ∀ (x₀ : X) (p : ℝ × E), p ∈ chartDomain E x₀ →
      ContDiffWithinAt ℝ ∞ (coefficients J x₀) (chartDomain E x₀) p ∧
      ∀ k, Tendsto (fun n => coeffDeriv (F n) x₀ k p) atTop (𝓝 (coeffDeriv J x₀ k p)) := by
    intro x₀ p hp
    obtain ⟨ρ, hρ, hρT⟩ :=
      nhds_basis_closedBall.mem_iff.1 ((isOpen_extChartAt_target x₀).mem_nhds hp.2)
    set s : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ ball p.2 ρ with hs
    have hsC : s ⊆ Icc (0 : ℝ) 1 ×ˢ closedBall p.2 ρ := prod_mono Subset.rfl ball_subset_closedBall
    have hCs : Icc (0 : ℝ) 1 ×ˢ closedBall p.2 ρ ⊆ chartDomain E x₀ := prod_mono Subset.rfl hρT
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ ball p.2 ρ) := isOpen_univ.prod isOpen_ball
    have hset : s = chartDomain E x₀ ∩ (univ : Set ℝ) ×ˢ ball p.2 ρ := by
      rw [hs, prod_inter_prod, inter_univ,
        inter_eq_right.2 fun y hy => hρT (ball_subset_closedBall hy)]
    have hsu : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc zero_lt_one).prod isOpen_ball.uniqueDiffOn
    have hD : ∀ (f : ℝ × E → E →L[ℝ] E) (k : ℕ), ∀ q ∈ s,
        iteratedFDerivWithin ℝ k f s q = iteratedFDerivWithin ℝ k f (chartDomain E x₀) q := by
      intro f k q hq
      rw [hset, iteratedFDerivWithin_inter_open hopen ⟨mem_univ _, hq.2⟩]
    obtain ⟨φ, g, hφ, hg, hg0, hgk⟩ := exists_subseq_contDiffOn_tendsto (f := fun n =>
        coefficients (F n) x₀) ((convex_Icc 0 1).prod (convex_ball p.2 ρ)) hsu fun q hq => by
      refine ⟨1, one_pos, Eventually.of_forall fun n =>
        (hF n x₀).mono fun y hy => hCs (hsC hy.1), fun k => ?_⟩
      obtain ⟨N, hN⟩ := uniformCauchySeqOn_deriv_iff.1
        (hC x₀ k _ (isCompact_Icc.prod (isCompact_closedBall p.2 ρ)) hCs) 1 one_pos
      obtain ⟨b, hb⟩ := (isCompact_Icc.prod (isCompact_closedBall p.2
          ρ)).exists_bound_of_continuousOn
        (((hF N x₀).continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
          ((uniqueDiffOn_Icc zero_lt_one).prod
            (isOpen_extChartAt_target x₀).uniqueDiffOn)).mono hCs)
      refine ⟨b + 1, eventually_atTop.2 ⟨N, fun n hn y hy => ?_⟩⟩
      rw [hD _ k y hy.1]
      have h1 := (dist_eq_norm (coeffDeriv (F n) x₀ k y) (coeffDeriv (F N) x₀ k y)).symm.trans_lt
        (hN n hn N le_rfl y (hsC hy.1))
      exact (norm_le_norm_add_norm_sub' _ (coeffDeriv (F N) x₀ k y)).trans
        (add_le_add (hb y (hsC hy.1)) h1.le)
    have hps : p ∈ s := ⟨hp.1, mem_ball_self hρ⟩
    have hgc : EqOn (coefficients J x₀) g s := fun q hq =>
      tendsto_nhds_unique ((hcoef x₀ q (hCs (hsC hq))).comp hφ.tendsto_atTop) (hg0.tendsto_at hq)
    refine ⟨(((hg.congr hgc) p hps).mono_of_mem_nhdsWithin ?_), fun k => ?_⟩
    · rw [hset]
      exact inter_mem_nhdsWithin _ (hopen.mem_nhds ⟨mem_univ _, mem_ball_self hρ⟩)
    · obtain ⟨c', hc'⟩ := hpt x₀ k p hp
      have h1 := (hgk k).tendsto_at hps
      simp only [hD _ k p hps] at h1
      have he : coeffDeriv J x₀ k p = iteratedFDerivWithin ℝ k g (chartDomain E x₀) p :=
        ((hD _ k p hps).symm.trans (iteratedFDerivWithin_congr hgc hps k)).trans (hD g k p hps)
      exact (hc'.mono_right (le_of_eq (congrArg 𝓝
        ((tendsto_nhds_unique (hc'.comp hφ.tendsto_atTop) h1).trans he.symm))))
  refine ⟨J, fun x₀ p hp => (hkey x₀ p hp).1, tendsto_nhds_iff.2 fun x₀ k K hK hKs =>
    (hC x₀ k K hK hKs).tendstoUniformlyOn_of_tendsto fun p hp => (hkey x₀ p (hKs hp)).2 k, hJpt⟩

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace X] [ChartedSpace E X] in
/-- A space whose topology is induced from countably many spaces of continuous functions on
compact spaces, with sequentially closed image, is a Baire space. -/
theorem baireSpace_of_isInducing_pi {Q ι : Type*} [TopologicalSpace Q] [Countable ι]
    {B : ι → Type*} [∀ i, TopologicalSpace (B i)] [∀ i, CompactSpace (B i)] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, CompleteSpace (G i)]
    (Φ : Q → ∀ i, C(B i, G i)) (hΦ : Topology.IsInducing Φ)
    (hlim : ∀ (F : ℕ → Q) (g : ∀ i, C(B i, G i)),
      Tendsto (fun n => Φ (F n)) atTop (𝓝 g) → ∃ J, Φ J = g) : BaireSpace Q := by
  have hclosed : IsClosed (range Φ) := isClosed_of_closure_subset fun g hg => by
    obtain ⟨u, hu, hug⟩ := mem_closure_iff_seq_limit.1 hg
    choose F hF using hu
    exact hlim F g (hug.congr fun n => (hF n).symm)
  have := hclosed.isCompletelyPseudoMetrizableSpace
  have hind : Topology.IsInducing (rangeFactorization Φ) := hΦ.codRestrict mem_range_self
  have hopen : IsOpenMap (rangeFactorization Φ) := hind.isOpenMap
    (by rw [rangeFactorization_surjective.range_eq]; exact isOpen_univ)
  refine ⟨fun f ho hd => ?_⟩
  have hd' : ∀ n, Dense (rangeFactorization Φ '' f n) := fun n =>
    rangeFactorization_surjective.denseRange.dense_image hind.continuous (hd n)
  refine ((dense_iInter_of_isOpen (fun n => hopen _ (ho n)) hd').preimage hopen).mono
    fun J hJ => mem_iInter.2 fun n => ?_
  obtain ⟨J', hJ', he⟩ := mem_iInter.1 hJ n
  exact ((hind.inseparable_iff).1 (Inseparable.of_eq he)).mem_open_iff (ho n) |>.1 hJ'

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace X] [ChartedSpace E X] in
/-- Convergence in a product of spaces of continuous functions on compact spaces is uniform
convergence in each factor. -/
theorem tendsto_pi_iff_tendstoUniformly {κ ι : Type*} {B : ι → Type*}
    [∀ i, TopologicalSpace (B i)] [∀ i, CompactSpace (B i)] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] {l : Filter κ} {F : κ → ∀ i, C(B i, G i)}
    {g : ∀ i, C(B i, G i)} :
    Tendsto F l (𝓝 g) ↔ ∀ i, TendstoUniformly (fun k => (F k i : B i → G i)) (g i) l :=
  tendsto_pi_nhds.trans (forall_congr' fun _ => ContinuousMap.tendsto_iff_tendstoUniformly)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- On coordinate balls the derivatives of the coefficients of a smooth path are
continuous. -/
theorem continuousOn_coeffDeriv (J : smoothPaths E A) {x : X} {r : ℝ}
    (hr : closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target) (k : ℕ) :
    ContinuousOn (coeffDeriv J.1 x k)
      (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) r) :=
  ((J.2.1 x).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
    ((uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target _).uniqueDiffOn)).mono
    (prod_mono Subset.rfl hr)

/-- The derivatives of the coefficients on the balls of a cover, as continuous functions,
induce the topology of the smooth paths. -/
theorem isInducing_coeffDeriv [FiniteDimensional ℝ E] {t : Set X} {r : X → ℝ}
    (hr : ∀ x ∈ t, closedBall (extChartAt 𝓘(ℝ, E) x x) (r x) ⊆ (extChartAt 𝓘(ℝ, E) x).target)
    (hcov : ∀ z : X, ∃ x ∈ t, z ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x z ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x)) :
    Topology.IsInducing fun (J : smoothPaths E A) (i : t × ℕ) =>
      (⟨_, continuousOn_iff_continuous_domRestrict.1
        (continuousOn_coeffDeriv J (hr i.1 i.1.2) i.2)⟩ :
        C(Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X) i.1) (r i.1),
          ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E))) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hBc : ∀ x, IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x)) :=
    fun x => isCompact_Icc.prod (isCompact_closedBall _ _)
  have : ∀ i : t × ℕ, CompactSpace
      (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X) i.1) (r i.1) : Set _) :=
    fun i => isCompact_iff_compactSpace.1 (hBc i.1)
  refine Topology.isInducing_iff_nhds.2 fun J => le_antisymm ?_ ?_
  · refine tendsto_iff_comap.1 ((tendsto_pi_iff_tendstoUniformly (B := fun i : t × ℕ =>
      (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X) i.1) (r i.1) : Set _))
      (G := fun i : t × ℕ =>
        ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E))).2 fun i => ?_)
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1
      (tendsto_nhds_iff.1 continuous_subtype_val.continuousAt (i.1 : X) i.2 _ (hBc _)
        (prod_mono Subset.rfl (hr i.1 i.1.2)))
  · rw [nhds_subtype_eq_comap, ← tendsto_iff_comap]
    refine tendsto_nhds_of_cover hcov (fun i => i.2.1) J.2.1 fun x hx j => ?_
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2
      ((tendsto_pi_iff_tendstoUniformly (B := fun i : t × ℕ =>
      (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X) i.1) (r i.1) : Set _))
      (G := fun i : t × ℕ =>
        ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E))).1
          tendsto_comap (⟨x, hx⟩, j))

/-- Countably many closed coordinate balls with interiors that cover make the smooth paths with
values in closed sets a Baire space. -/
theorem baireSpace_smoothPaths_of_cover [FiniteDimensional ℝ E] {t : Set X} (ht : t.Countable)
    {r : X → ℝ}
    (hr : ∀ x ∈ t, closedBall (extChartAt 𝓘(ℝ, E) x x) (r x) ⊆ (extChartAt 𝓘(ℝ, E) x).target)
    (hcov : ∀ z : X, ∃ x ∈ t, z ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x z ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsClosed (A s x)) :
    BaireSpace (smoothPaths E A) := by
  have := ht.to_subtype
  have hproper : ProperSpace E := FiniteDimensional.proper_real E
  set B : X → Set (ℝ × E) :=
    fun x => Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x) with hB
  have hBc : ∀ x, IsCompact (B x) := fun x => isCompact_Icc.prod (isCompact_closedBall _ _)
  have : ∀ i : t × ℕ, CompactSpace (B i.1) :=
    fun i => isCompact_iff_compactSpace.1 (hBc i.1)
  let Φ : smoothPaths E A → ∀ i : t × ℕ,
      C(B i.1, ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E)) := fun J i =>
          ⟨_, continuousOn_iff_continuous_domRestrict.1
            (continuousOn_coeffDeriv J (hr i.1 i.1.2) i.2)⟩
  have hiff : ∀ (l : Filter (smoothPaths E A)) (J : smoothPaths E A),
      Tendsto Φ l (𝓝 (Φ J)) ↔ ∀ x ∈ t, ∀ j : ℕ, TendstoUniformlyOn
        (fun i : smoothPaths E A => coeffDeriv i.1 x j) (coeffDeriv J.1 x j) l (B x) := by
    intro l J
    refine (tendsto_pi_iff_tendstoUniformly (B := fun i : t × ℕ => B i.1)
      (G := fun i : t × ℕ => ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E)
          (E →L[ℝ] E))).trans ?_
    simp only [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact ⟨fun h x hx j => h (⟨x, hx⟩, j), fun h i => h i.1 i.1.2 i.2⟩
  refine baireSpace_of_isInducing_pi (B := fun i : t × ℕ => B i.1)
    (G := fun i : t × ℕ => ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E))
    Φ (isInducing_coeffDeriv hr hcov) fun F G hG => ?_
  obtain ⟨J, hJs, hJ, hJp⟩ := exists_limit_of_cauchy hcov (F := fun n => (F n).1)
    (fun n => (F n).2.1) fun x hx j u hu => by
      have h1 := (tendsto_pi_iff_tendstoUniformly.1 hG (⟨x, hx⟩, j)).tendstoUniformlyOn
        (s := univ) |>.uniformCauchySeqOn u hu
      exact h1.mono fun m hm p hp => hm ⟨p, hp⟩ (mem_univ _)
  let J' : smoothPaths E A := ⟨J, hJs, fun s hs x => (hA s hs x).mem_of_tendsto (hJp s hs x)
    (Eventually.of_forall fun n => (F n).2.2 s hs x)⟩
  exact ⟨J', tendsto_nhds_unique (tendsto_map'_iff.1 ((hiff (map F atTop) J').2 fun x hx j u hu =>
    eventually_map.2 (tendsto_nhds_iff.1 hJ x j _ (hBc x) (prod_mono Subset.rfl (hr x hx)) u hu)))
    hG⟩

/-- On a compact manifold the smooth paths form a first countable space: finitely many charts
and countably many bounds on the derivatives generate the neighbourhoods. -/
theorem firstCountableTopology_smoothPaths [FiniteDimensional ℝ E] [CompactSpace X] :
    FirstCountableTopology (smoothPaths E A) := by
  obtain ⟨t, r, hr, hcov⟩ := exists_finite_cover (E := E) (X := X)
  have : ProperSpace E := FiniteDimensional.proper_real E
  set B : X → Set (ℝ × E) :=
    fun x => Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x) with hB
  refine ⟨fun J => ?_⟩
  let N : t × ℕ × ℕ → Set (smoothPaths E A) := fun i =>
    {J' | ∀ p ∈ B i.1, dist (coeffDeriv J.1 i.1 i.2.1 p) (coeffDeriv J'.1 i.1 i.2.1 p) <
      1 / (i.2.2 + 1)}
  have hN : 𝓝 J = ⨅ i, 𝓟 (N i) := by
    refine le_antisymm (le_iInf fun i => le_principal_iff.2 ?_) ?_
    · have h : B i.1 ⊆ chartDomain E (i.1 : X) := prod_mono Subset.rfl (hr i.1 i.1.2)
      have hε : (0 : ℝ) < 1 / (i.2.2 + 1) := by positivity
      have hu : TendstoUniformlyOn (fun J' : smoothPaths E A => coeffDeriv J'.1 i.1 i.2.1)
          (coeffDeriv J.1 i.1 i.2.1) (𝓝 J) (B i.1) :=
        tendsto_nhds_iff.1 (continuous_subtype_val.tendsto J) (i.1 : X) i.2.1 (B i.1)
          (isCompact_Icc.prod (isCompact_closedBall _ _)) h
      exact tendstoUniformlyOn_deriv_iff.1 hu _ hε
    · rw [nhds_subtype_eq_comap, ← tendsto_iff_comap]
      refine tendsto_nhds_of_cover hcov (fun i => i.2.1) J.2.1 fun x hx j =>
        tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      filter_upwards [mem_iInf_of_mem (f := fun i => 𝓟 (N i)) (⟨x, hx⟩, j, n)
        (mem_principal_self _)] with J' hJ' p hp using (hJ' p hp).trans hn
  rw [hN]
  infer_instance

/-- On a compact manifold the smooth paths with values in closed sets form a Baire space. -/
theorem baireSpace_smoothPaths [FiniteDimensional ℝ E] [CompactSpace X]
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsClosed (A s x)) :
    BaireSpace (smoothPaths E A) :=
  let ⟨t, _, hr, hcov⟩ := exists_finite_cover (E := E) (X := X)
  baireSpace_smoothPaths_of_cover t.countable_toSet hr hcov hA

/-- On a Lindelöf manifold the smooth paths with values in closed sets form a Baire space. -/
theorem baireSpace_smoothPaths_of_lindelof [FiniteDimensional ℝ E] [LindelofSpace X]
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsClosed (A s x)) :
    BaireSpace (smoothPaths E A) := by
  have h : ∀ x : X, ∃ r > 0,
      closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target := fun x =>
    nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  choose r hr0 hr using h
  obtain ⟨t, ht, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : X => (extChartAt 𝓘(ℝ, E) x).source ∩
      extChartAt 𝓘(ℝ, E) x ⁻¹' ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    fun x => (isOpen_extChartAt_preimage' x isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source x, mem_ball_self (hr0 x)⟩
  refine baireSpace_smoothPaths_of_cover ht (fun x _ => hr x) (fun z => ?_) hA
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (hcov.symm ▸ mem_univ z)
  exact ⟨x, hx, hz.1, hz.2⟩

/-- On a compact manifold the smooth paths form a second countable space. -/
theorem secondCountableTopology_smoothPaths [FiniteDimensional ℝ E] [CompactSpace X] :
    SecondCountableTopology (smoothPaths E A) := by
  obtain ⟨t, r, hr, hcov⟩ := exists_finite_cover (E := E) (X := X)
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ∀ i : t × ℕ, CompactSpace
      (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X) i.1) (r i.1) : Set _) :=
    fun i => isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_closedBall _ _))
  have : ∀ k : ℕ, SecondCountableTopology
      (ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E)) := fun k =>
    have : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E)) :=
      Module.Finite.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
        ContinuousMultilinearMap.toMultilinearMap_injective
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E))
      (F := Fin (Module.finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E)))
        → ℝ) (by simp)).toHomeomorph.secondCountableTopology
  exact (isInducing_coeffDeriv (t := (t : Set X)) hr hcov).secondCountableTopology

end FloerAnalysis.PathSpace
