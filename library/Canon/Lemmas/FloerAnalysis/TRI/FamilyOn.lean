/-
The space of smooth families of endomorphisms over a compact convex body is a Baire space.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.TRI.FamilySpace

/-!
# Smooth families over a compact convex body

Let `K` be a compact convex body of a finite-dimensional space of parameters.  On a compact
manifold the smooth families over `K` of endomorphisms, with values in given closed sets, form a
first countable Baire space in the topology of uniform convergence of all derivatives of the
coefficients, and they act continuously on tangent vectors.  These are the spaces in which
families over rectangles are perturbed.

## Main definitions and results

* `FloerAnalysis.FamilyOn.Family`: families over `K`, with their topology.
* `FloerAnalysis.FamilyOn.smoothFamilies`: the smooth ones with values in given sets.
* `FloerAnalysis.FamilyOn.baireSpace_smoothFamilies`,
  `FloerAnalysis.FamilyOn.firstCountableTopology_smoothFamilies`: the two properties.
* `FloerAnalysis.FamilyOn.continuous_action`: the action on tangent vectors.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.FamilyOn

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {K : Set W}

variable (E X) in
/-- Families of endomorphisms of the tangent spaces of `X` over `K`. -/
def Family (_K : Set W) : Type _ :=
  W → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x

variable (E K) in
/-- The coefficient domain of a family in the chart at `x₀`. -/
abbrev domain (x₀ : X) : Set (W × E) :=
  K ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target

/-- The coefficients of a family in the chart at `x₀`. -/
abbrev coeff (J : Family E X K) (x₀ : X) : W × E → E →L[ℝ] E :=
  fun p => coefficients (fun _ => J p.1) x₀ (0, p.2)

/-- The derivative of order `k` of the coefficients in the chart at `x₀`. -/
abbrev coeffDeriv (J : Family E X K) (x₀ : X) (k : ℕ) :
    W × E → ContinuousMultilinearMap ℝ (fun _ : Fin k => W × E) (E →L[ℝ] E) :=
  iteratedFDerivWithin ℝ k (coeff J x₀) (domain E K x₀)

/-- Uniform convergence of all derivatives of the coefficients on compact sets. -/
instance : TopologicalSpace (Family E X K) :=
  ⨅ (x₀ : X) (k : ℕ), TopologicalSpace.induced
    (fun J : Family E X K => UniformOnFun.ofFun {L | IsCompact L ∧ L ⊆ domain E K x₀}
      (coeffDeriv J x₀ k)) inferInstance

variable (E K) in
/-- The smooth families with values in the sets `A z x`, for `z` in `K`. -/
def smoothFamilies (A : W → X → Set (E →L[ℝ] E)) : Set (Family E X K) :=
  {J | (∀ x₀, ContDiffOn ℝ ∞ (coeff J x₀) (domain E K x₀)) ∧
    ∀ z ∈ K, ∀ x, (J z x : E →L[ℝ] E) ∈ A z x}

/-- Convergence of families is uniform convergence of all derivatives of the coefficients on
compact sets. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {F : ι → Family E X K} {J : Family E X K} :
    Tendsto F l (𝓝 J) ↔ ∀ (x₀ : X) (k : ℕ) (L : Set (W × E)), IsCompact L →
      L ⊆ domain E K x₀ →
      TendstoUniformlyOn (fun i => coeffDeriv (F i) x₀ k) (coeffDeriv J x₀ k) l L := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  refine forall₂_congr fun x₀ k => ?_
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  simp only [Function.comp_def, UniformOnFun.toFun_ofFun]
  exact ⟨fun h L hL hLs => h L ⟨hL, hLs⟩, fun h L hL => h L hL.1 hL.2⟩

omit [TopologicalSpace X] [ChartedSpace E X] in
/-- Uniform convergence of derivatives in terms of their distances. -/
theorem tendstoUniformlyOn_coeffDeriv_iff {ι : Type*} {k : ℕ}
    {F : ι → W × E → ContinuousMultilinearMap ℝ (fun _ : Fin k => W × E) (E →L[ℝ] E)}
    {f : W × E → ContinuousMultilinearMap ℝ (fun _ : Fin k => W × E) (E →L[ℝ] E)}
    {l : Filter ι} {L : Set (W × E)} :
    TendstoUniformlyOn F f l L ↔ ∀ ε > 0, ∀ᶠ i in l, ∀ p ∈ L, dist (f p) (F i p) < ε :=
  Metric.tendstoUniformlyOn_iff
    (α := ContinuousMultilinearMap ℝ (fun _ : Fin k => W × E) (E →L[ℝ] E))

/-- A family of families with smooth coefficients in every chart depends continuously on its
parameter. -/
theorem continuousOn_of_contDiffOn (hu : UniqueDiffOn ℝ K) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {U : Set P} (hU : IsOpen U) {J : P → Family E X K}
    (hJ : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun a : P × (W × E) => coefficients (fun _ => J a.1 a.2.1) x₀ (0, a.2.2))
      (U ×ˢ domain E K x₀)) :
    ContinuousOn J U := fun _ ha =>
  tendsto_nhds_iff.2 fun x₀ k _ hL hLs =>
    tendstoUniformlyOn_iteratedFDerivWithin_section hU
      (hu.prod (isOpen_extChartAt_target x₀).uniqueDiffOn) (hJ x₀) k ha hL hLs

variable [IsManifold 𝓘(ℝ, E) ∞ X] {A : W → X → Set (E →L[ℝ] E)}

/-- On a compact piece of the overlap of two charts, the distance of two families in one chart is
bounded by their distance in the other. -/
theorem exists_bound_dist_coeffDeriv (hu : UniqueDiffOn ℝ K) (x₁ x₀ : X) {L : Set (W × E)}
    (hL : IsCompact L) (hLs : L ⊆ K ×ˢ PathSpace.changeDomain E x₁ x₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J J' : Family E X K,
      (∀ x, ContDiffOn ℝ ∞ (coeff J x) (domain E K x)) →
      (∀ x, ContDiffOn ℝ ∞ (coeff J' x) (domain E K x)) →
      ∀ p ∈ L, ∀ η : ℝ, (∀ j ≤ k, dist (coeffDeriv J x₀ j (p.1, PathSpace.change x₁ x₀ p.2))
          (coeffDeriv J' x₀ j (p.1, PathSpace.change x₁ x₀ p.2)) ≤ η) →
        dist (coeffDeriv J x₁ k p) (coeffDeriv J' x₁ k p) ≤ C * η := by
  have hud : ∀ x : X, UniqueDiffOn ℝ (domain E K x) := fun x =>
    hu.prod (isOpen_extChartAt_target x).uniqueDiffOn
  have huc : UniqueDiffOn ℝ (K ×ˢ PathSpace.changeDomain E x₁ x₀) :=
    hu.prod (PathSpace.isOpen_changeDomain x₁ x₀).uniqueDiffOn
  obtain ⟨C, hC, hb⟩ := PathSpace.exists_bound_iteratedFDerivWithin_clm_comp (G := E →L[ℝ] E)
    (f := fun q : W × E => (q.1, PathSpace.change x₁ x₀ q.2))
    (Λ := fun q : W × E => PathSpace.conjugation x₁ x₀ q.2) huc (hud x₀)
    (contDiff_fst.contDiffOn.prodMk
      ((PathSpace.contDiffOn_change x₁ x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2))
    ((PathSpace.contDiffOn_conjugation x₁ x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2)
    (fun _ hq => ⟨hq.1, (PathSpace.change_mem hq.2).1⟩) hL hLs k
  refine ⟨C, hC, fun J J' hJ hJ' p hp η hη => ?_⟩
  have hk : ∀ j : ℕ, ((j : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := fun j => by exact_mod_cast le_top
  have hp₁ : p ∈ domain E K x₁ := ⟨(hLs hp).1, (hLs hp).2.1⟩
  have hopen : IsOpen ((univ : Set W) ×ˢ PathSpace.changeDomain E x₁ x₀) :=
    isOpen_univ.prod (PathSpace.isOpen_changeDomain x₁ x₀)
  have hset : K ×ˢ PathSpace.changeDomain E x₁ x₀ =
      domain E K x₁ ∩ (univ : Set W) ×ˢ PathSpace.changeDomain E x₁ x₀ := by
    rw [prod_inter_prod, inter_univ, inter_eq_right.2 fun y hy => hy.1]
  have hsub : iteratedFDerivWithin ℝ k
      (fun q => PathSpace.conjugation x₁ x₀ q.2
        ((coeff J x₀ - coeff J' x₀) (q.1, PathSpace.change x₁ x₀ q.2)))
      (K ×ˢ PathSpace.changeDomain E x₁ x₀) p = coeffDeriv J x₁ k p - coeffDeriv J' x₁ k p := by
    rw [iteratedFDerivWithin_congr (f := coeff J x₁ - coeff J' x₁) (fun q hq => ?_) (hLs hp) k,
      hset, iteratedFDerivWithin_inter_open hopen ⟨mem_univ _, (hLs hp).2⟩]
    · exact iteratedFDerivWithin_sub_apply ((hJ x₁ p hp₁).of_le (hk k))
        ((hJ' x₁ p hp₁).of_le (hk k)) (hud x₁) hp₁
    · simp only [Pi.sub_apply, map_sub]
      exact congrArg₂ (· - ·) (PathSpace.coefficients_change (fun _ => J q.1) 0 hq.2).symm
        (PathSpace.coefficients_change (fun _ => J' q.1) 0 hq.2).symm
  refine (le_of_eq ((dist_eq_norm _ _).trans (congrArg norm hsub.symm))).trans ?_
  refine hb _ ((hJ x₀).sub (hJ' x₀)) p hp η fun j hj => (le_of_eq ?_).trans (hη j hj)
  have hp₀ : (p.1, PathSpace.change x₁ x₀ p.2) ∈ domain E K x₀ :=
    ⟨(hLs hp).1, (PathSpace.change_mem (hLs hp).2).1⟩
  exact (congrArg norm (iteratedFDerivWithin_sub_apply ((hJ x₀ _ hp₀).of_le (hk j))
    ((hJ' x₀ _ hp₀).of_le (hk j)) (hud x₀) hp₀)).trans (dist_eq_norm _ _).symm

/-- If two sequences of smooth families come together on finitely many coordinate balls, they do
so on every compact set of every chart. -/
theorem eventually_dist_lt_of_cover [FiniteDimensional ℝ E] (hK : IsCompact K)
    (hu : UniqueDiffOn ℝ K) {t : Finset X} {r : X → ℝ}
    (hcov : ∀ w : X, ∃ x ∈ t, w ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x w ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {ι : Type*} {l : Filter ι} {F F' : ι → Family E X K}
    (hF : ∀ i x, ContDiffOn ℝ ∞ (coeff (F i) x) (domain E K x))
    (hF' : ∀ i x, ContDiffOn ℝ ∞ (coeff (F' i) x) (domain E K x))
    (h : ∀ x ∈ t, ∀ j : ℕ, ∀ ε > 0, ∀ᶠ i in l,
      ∀ p ∈ K ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x),
        dist (coeffDeriv (F i) x j p) (coeffDeriv (F' i) x j p) < ε)
    (x₁ : X) (k : ℕ) {L : Set (W × E)} (hL : IsCompact L) (hLs : L ⊆ domain E K x₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ L, dist (coeffDeriv (F i) x₁ k p) (coeffDeriv (F' i) x₁ k p) < ε := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine hL.induction_on (p := fun s => ∀ᶠ i in l, ∀ p ∈ s,
    dist (coeffDeriv (F i) x₁ k p) (coeffDeriv (F' i) x₁ k p) < ε)
    (by simp) (fun s s' hs h' => h'.mono fun i hi p hp => hi p (hs hp))
    (fun s s' hs hs' => (hs.and hs').mono fun i hi p hp => hp.elim (hi.1 p) (hi.2 p))
    fun p hp => ?_
  obtain ⟨x, hxt, hxs, hxb⟩ := hcov ((extChartAt 𝓘(ℝ, E) x₁).symm p.2)
  have hU : PathSpace.changeDomain E x₁ x ∩
      PathSpace.change x₁ x ⁻¹' ball (extChartAt 𝓘(ℝ, E) x x) (r x) ∈ 𝓝 p.2 :=
    ((PathSpace.contDiffOn_change x₁ x).continuousOn.isOpen_inter_preimage
      (PathSpace.isOpen_changeDomain x₁ x) isOpen_ball).mem_nhds ⟨⟨(hLs hp).2, hxs⟩, hxb⟩
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨C, hC, hb⟩ := exists_bound_dist_coeffDeriv hu x₁ x
    (hK.prod (isCompact_closedBall p.2 ρ)) (prod_mono subset_rfl fun y hy => (hρU hy).1) k
  refine ⟨K ×ˢ closedBall p.2 ρ, ?_, ?_⟩
  · refine nhdsWithin_mono p hLs ?_
    rw [← Prod.mk.eta (p := p), nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds p.2 hρ))
  · have hsmall : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    filter_upwards [(Finset.range (k + 1)).eventually_all.2
      fun j _ => h x hxt j (ε / (C + 1)) (by positivity)] with i hi q hq
    exact (hb _ _ (hF i) (hF' i) q hq _ fun j hj => (hi j (Finset.mem_range.2 (by omega))
      (q.1, PathSpace.change x₁ x q.2) ⟨hq.1, ball_subset_closedBall (hρU hq.2).2⟩).le).trans_lt
        hsmall

/-- Convergence of smooth families is tested on finitely many coordinate balls. -/
theorem tendsto_nhds_of_cover [FiniteDimensional ℝ E] (hK : IsCompact K) (hu : UniqueDiffOn ℝ K)
    {t : Finset X} {r : X → ℝ}
    (hcov : ∀ w : X, ∃ x ∈ t, w ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x w ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {ι : Type*} {l : Filter ι} {F : ι → Family E X K} {J : Family E X K}
    (hF : ∀ i x, ContDiffOn ℝ ∞ (coeff (F i) x) (domain E K x))
    (hJ : ∀ x, ContDiffOn ℝ ∞ (coeff J x) (domain E K x))
    (h : ∀ x ∈ t, ∀ j : ℕ, TendstoUniformlyOn (fun i => coeffDeriv (F i) x j)
      (coeffDeriv J x j) l (K ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x))) :
    Tendsto F l (𝓝 J) :=
  tendsto_nhds_iff.2 fun x₁ k _ hL hLs => tendstoUniformlyOn_coeffDeriv_iff.2 fun _ hε =>
    eventually_dist_lt_of_cover hK hu hcov (fun _ => hJ) hF
      (fun x hx j => tendstoUniformlyOn_coeffDeriv_iff.1 (h x hx j)) x₁ k hL hLs hε

/-- **Completeness.**  A sequence of smooth families that is uniformly Cauchy with all
derivatives on the test sets converges to a smooth family, also at every point. -/
theorem exists_limit_of_cauchy [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] (hK : IsCompact K)
    (hconv : Convex ℝ K) (hint : (interior K).Nonempty) {t : Finset X} {r : X → ℝ}
    (hcov : ∀ w : X, ∃ x ∈ t, w ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x w ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {F : ℕ → Family E X K} (hF : ∀ n x, ContDiffOn ℝ ∞ (coeff (F n) x) (domain E K x))
    (h : ∀ x ∈ t, ∀ j : ℕ, UniformCauchySeqOn (fun n => coeffDeriv (F n) x j) atTop
      (K ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x))) :
    ∃ J : Family E X K, (∀ x, ContDiffOn ℝ ∞ (coeff J x) (domain E K x)) ∧
      Tendsto F atTop (𝓝 J) ∧
      ∀ z ∈ K, ∀ x, Tendsto (fun n => (F n z x : E →L[ℝ] E)) atTop (𝓝 (J z x : E →L[ℝ] E)) := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace W := FiniteDimensional.proper_real W
  have hu : UniqueDiffOn ℝ K := uniqueDiffOn_convex hconv hint
  have hud : ∀ x : X, UniqueDiffOn ℝ (domain E K x) := fun x =>
    hu.prod (isOpen_extChartAt_target x).uniqueDiffOn
  have hC : ∀ (x₀ : X) (k : ℕ) (L : Set (W × E)), IsCompact L → L ⊆ domain E K x₀ →
      UniformCauchySeqOn (fun n => coeffDeriv (F n) x₀ k) atTop L := by
    intro x₀ k L hL hLs
    refine (Metric.uniformCauchySeqOn_iff
      (α := ContinuousMultilinearMap ℝ (fun _ : Fin k => W × E) (E →L[ℝ] E))).2 fun ε hε => ?_
    have hev := eventually_dist_lt_of_cover (l := (atTop : Filter ℕ) ×ˢ atTop)
      (F := fun i => F i.1) (F' := fun i => F i.2) hK hu hcov (fun i => hF i.1)
      (fun i => hF i.2) (fun x hx j ε' hε' => by
        obtain ⟨N, hN⟩ := (Metric.uniformCauchySeqOn_iff
          (α := ContinuousMultilinearMap ℝ (fun _ : Fin j => W × E) (E →L[ℝ] E))).1 (h x hx j)
            ε' hε'
        filter_upwards [(eventually_ge_atTop N).prod_mk (eventually_ge_atTop N)] with a ha p hp
        exact hN _ ha.1 _ ha.2 p hp) x₀ k hL hLs hε
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hP.and hQ)
    exact ⟨N, fun m hm n hn p hp => hPQ (hN m hm).1 (hN n hn).2 p hp⟩
  have hval : ∀ z ∈ K, ∀ x : X, ∃ c : E →L[ℝ] E,
      Tendsto (fun n => (F n z x : E →L[ℝ] E)) atTop (𝓝 c) := by
    intro z hz x
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete ((hC x 0 {(z, extChartAt 𝓘(ℝ, E) x x)}
      isCompact_singleton (singleton_subset_iff.2
        ⟨hz, mem_extChartAt_target x⟩)).cauchySeq (mem_singleton _))
    refine ⟨c 0, (((continuous_eval_const (F := ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => W × E) (E →L[ℝ] E)) 0).tendsto c).comp hc).congr fun n => ?_⟩
    have h0 : coeffDeriv (F n) x 0 (z, extChartAt 𝓘(ℝ, E) x x) 0 =
        coeff (F n) x (z, extChartAt 𝓘(ℝ, E) x x) := iteratedFDerivWithin_zero_apply 0
    exact h0.trans (coefficients_self (fun _ => F n z) 0 x)
  choose c hc using hval
  let J : Family E X K := fun z x => if hz : z ∈ K then c z hz x else (0 : E →L[ℝ] E)
  have hJpt : ∀ z ∈ K, ∀ x, Tendsto (fun n => (F n z x : E →L[ℝ] E)) atTop
      (𝓝 (J z x : E →L[ℝ] E)) := fun z hz x => by
    have he : (J z x : E →L[ℝ] E) = c z hz x := dif_pos hz
    exact (hc z hz x).mono_right (le_of_eq (congrArg 𝓝 he.symm))
  have hcoef : ∀ (x₀ : X) (p : W × E), p ∈ domain E K x₀ →
      Tendsto (fun n => coeff (F n) x₀ p) atTop (𝓝 (coeff J x₀ p)) := fun x₀ p hp =>
    PathSpace.tendsto_comp_comp (E := E) (hJpt p.1 hp.1 ((extChartAt 𝓘(ℝ, E) x₀).symm p.2))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm p.2))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm p.2)
  have hkey : ∀ (x₀ : X) (p : W × E), p ∈ domain E K x₀ →
      ContDiffWithinAt ℝ ∞ (coeff J x₀) (domain E K x₀) p ∧
      ∀ k, Tendsto (fun n => coeffDeriv (F n) x₀ k p) atTop (𝓝 (coeffDeriv J x₀ k p)) :=
    fun x₀ p hp => by
    obtain ⟨ρ, hρ, hρT⟩ :=
      nhds_basis_closedBall.mem_iff.1 ((isOpen_extChartAt_target x₀).mem_nhds hp.2)
    have hcb : domain E K x₀ ∩ closedBall p ρ = (K ∩ closedBall p.1 ρ) ×ˢ closedBall p.2 ρ := by
      rw [← Prod.mk.eta (p := p), ← closedBall_prod_same, prod_inter_prod,
        inter_eq_right.2 hρT]
    have hb : domain E K x₀ ∩ ball p ρ = (K ∩ ball p.1 ρ) ×ˢ ball p.2 ρ := by
      rw [← Prod.mk.eta (p := p), ← ball_prod_same, prod_inter_prod,
        inter_eq_right.2 (ball_subset_closedBall.trans hρT)]
    have hcbc : IsCompact (domain E K x₀ ∩ closedBall p ρ) :=
      hcb ▸ (hK.inter_right isClosed_closedBall).prod (isCompact_closedBall _ _)
    exact FamilySpace.contDiffWithinAt_limit_of_cauchy (hud x₀) (fun n => hF n x₀) hp hρ
      (hb ▸ (hconv.inter (convex_ball _ _)).prod (convex_ball _ _)) hcbc
      (fun k => hC x₀ k _ hcbc inter_subset_left) (hcoef x₀)
  refine ⟨J, fun x₀ p hp => (hkey x₀ p hp).1, tendsto_nhds_iff.2 fun x₀ k L hL hLs =>
    (hC x₀ k L hL hLs).tendstoUniformlyOn_of_tendsto fun p hp => (hkey x₀ p (hLs hp)).2 k, hJpt⟩

/-- On a compact manifold the smooth families over a compact convex body with values in closed
sets form a Baire space. -/
theorem baireSpace_smoothFamilies [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [CompactSpace X]
    (hK : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hA : ∀ z ∈ K, ∀ x, IsClosed (A z x)) : BaireSpace (smoothFamilies E K A) := by
  have hu : UniqueDiffOn ℝ K := uniqueDiffOn_convex hconv hint
  obtain ⟨t, r, hr, hcov⟩ := PathSpace.exists_finite_cover (E := E) (X := X)
  have : ProperSpace E := FiniteDimensional.proper_real E
  set B : X → Set (W × E) :=
    fun x => K ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x)
  have hBc : ∀ x, IsCompact (B x) := fun x => hK.prod (isCompact_closedBall _ _)
  have hBs : ∀ x ∈ t, B x ⊆ domain E K x := fun x hx => prod_mono subset_rfl (hr x hx)
  have : ∀ i : t × ℕ, CompactSpace (B i.1) := fun i => isCompact_iff_compactSpace.1 (hBc i.1)
  have hcont : ∀ (J : smoothFamilies E K A) (i : t × ℕ),
      ContinuousOn (coeffDeriv J.1 i.1 i.2) (B i.1) := fun J i =>
    ((J.2.1 i.1).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      (hu.prod (isOpen_extChartAt_target _).uniqueDiffOn)).mono (hBs i.1 i.1.2)
  let Φ : smoothFamilies E K A → ∀ i : t × ℕ,
      C(B i.1, ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => W × E) (E →L[ℝ] E)) :=
    fun J i => ⟨_, continuousOn_iff_continuous_domRestrict.1 (hcont J i)⟩
  have hiff : ∀ (l : Filter (smoothFamilies E K A)) (J : smoothFamilies E K A),
      Tendsto Φ l (𝓝 (Φ J)) ↔ ∀ x ∈ t, ∀ j : ℕ, TendstoUniformlyOn
        (fun i : smoothFamilies E K A => coeffDeriv i.1 x j) (coeffDeriv J.1 x j) l (B x) := by
    intro l J
    refine (PathSpace.tendsto_pi_iff_tendstoUniformly (B := fun i : t × ℕ => B i.1)
      (G := fun i : t × ℕ =>
        ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => W × E) (E →L[ℝ] E))).trans ?_
    simp only [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact ⟨fun h x hx j => h (⟨x, hx⟩, j), fun h i => h i.1 i.1.2 i.2⟩
  refine PathSpace.baireSpace_of_isInducing_pi (B := fun i : t × ℕ => B i.1)
    (G := fun i : t × ℕ => ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => W × E) (E →L[ℝ] E))
    Φ ?_ fun F g hg => ?_
  · refine Topology.isInducing_iff_nhds.2 fun J => le_antisymm ?_ ?_
    · refine tendsto_iff_comap.1 ((hiff (𝓝 J) J).2 fun x hx j => ?_)
      exact tendsto_nhds_iff.1 continuous_subtype_val.continuousAt x j _ (hBc x) (hBs x hx)
    · rw [nhds_subtype_eq_comap, ← tendsto_iff_comap]
      exact tendsto_nhds_of_cover hK hu hcov (fun i => i.2.1) J.2.1 ((hiff _ J).1 tendsto_comap)
  · obtain ⟨J, hJs, hJ, hJp⟩ := exists_limit_of_cauchy hK hconv hint hcov
      (F := fun n => (F n).1) (fun n => (F n).2.1) fun x hx j u hu => by
        have h1 := (PathSpace.tendsto_pi_iff_tendstoUniformly.1 hg
          (⟨x, hx⟩, j)).tendstoUniformlyOn (s := univ) |>.uniformCauchySeqOn u hu
        exact h1.mono fun m hm p hp => hm ⟨p, hp⟩ (mem_univ _)
    let J' : smoothFamilies E K A := ⟨J, hJs, fun z hz x => (hA z hz x).mem_of_tendsto
      (hJp z hz x) (Eventually.of_forall fun n => (F n).2.2 z hz x)⟩
    exact ⟨J', tendsto_nhds_unique (tendsto_map'_iff.1 ((hiff (map F atTop) J').2
      fun x hx j u hu => eventually_map.2
        (tendsto_nhds_iff.1 hJ x j _ (hBc x) (hBs x hx) u hu))) hg⟩

/-- On a compact manifold the smooth families over a compact body form a first countable space. -/
theorem firstCountableTopology_smoothFamilies [FiniteDimensional ℝ E] [CompactSpace X]
    (hK : IsCompact K) (hu : UniqueDiffOn ℝ K) :
    FirstCountableTopology (smoothFamilies E K A) := by
  obtain ⟨t, r, hr, hcov⟩ := PathSpace.exists_finite_cover (E := E) (X := X)
  have : ProperSpace E := FiniteDimensional.proper_real E
  set B : X → Set (W × E) := fun x => K ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x)
  refine ⟨fun J => ?_⟩
  let N : t × ℕ × ℕ → Set (smoothFamilies E K A) := fun i =>
    {J' | ∀ p ∈ B i.1, dist (coeffDeriv J.1 i.1 i.2.1 p) (coeffDeriv J'.1 i.1 i.2.1 p) <
      1 / (i.2.2 + 1)}
  have hN : 𝓝 J = ⨅ i, 𝓟 (N i) := by
    refine le_antisymm (le_iInf fun i => le_principal_iff.2 ?_) ?_
    · exact tendstoUniformlyOn_coeffDeriv_iff.1 (tendsto_nhds_iff.1
        (continuous_subtype_val.tendsto J) (i.1 : X) i.2.1 (B i.1)
        (hK.prod (isCompact_closedBall _ _)) (prod_mono subset_rfl (hr i.1 i.1.2))) _
        (by positivity)
    · rw [nhds_subtype_eq_comap, ← tendsto_iff_comap]
      refine tendsto_nhds_of_cover hK hu hcov (fun i => i.2.1) J.2.1 fun x hx j =>
        tendstoUniformlyOn_coeffDeriv_iff.2 fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      filter_upwards [mem_iInf_of_mem (f := fun i => 𝓟 (N i)) (⟨x, hx⟩, j, n)
        (mem_principal_self _)] with J' hJ' p hp using (hJ' p hp).trans hn
  rw [hN]
  infer_instance

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivatives of the coefficients are continuous in the family, the parameter and the point
together. -/
theorem continuousOn_coeffDeriv [FiniteDimensional ℝ E] (hK : IsCompact K) (hu : UniqueDiffOn ℝ K)
    {Q : Set (Family E X K)} (hQ : ∀ J ∈ Q, ∀ x, ContDiffOn ℝ ∞ (coeff J x) (domain E K x))
    (x₀ : X) (k : ℕ) :
    ContinuousOn (fun a : Q × (W × E) => coeffDeriv a.1.1 x₀ k a.2) (univ ×ˢ domain E K x₀) := by
  rintro ⟨J₀, q₀⟩ ⟨-, hq⟩
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨ρ, hρ, hρT⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target x₀).mem_nhds hq.2)
  set L : Set (W × E) := K ×ˢ closedBall q₀.2 ρ with hL
  have hunif := tendsto_nhds_iff.1 (continuous_subtype_val.continuousAt (x := J₀)) x₀ k L
    (hK.prod (isCompact_closedBall _ _)) (prod_mono subset_rfl hρT)
  have h0 : Tendsto (fun a : Q × (W × E) => coeffDeriv J₀.1 x₀ k a.2)
      (𝓝[univ ×ˢ domain E K x₀] (J₀, q₀)) (𝓝 (coeffDeriv J₀.1 x₀ k q₀)) :=
    ((hQ _ J₀.2 x₀).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      (hu.prod (isOpen_extChartAt_target x₀).uniqueDiffOn) q₀ hq).tendsto.comp
      (continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun a ha => ha.2)
  refine (Metric.tendsto_nhds (α := ContinuousMultilinearMap ℝ (fun _ : Fin k => W × E)
    (E →L[ℝ] E))).2 fun ε hε => ?_
  have hpre : L ∈ 𝓝[domain E K x₀] q₀ := by
    rw [hL, nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds q₀.2 hρ))
  filter_upwards [(continuous_snd.continuousWithinAt.tendsto_nhdsWithin
      fun (a : Q × (W × E)) (ha : a ∈ univ ×ˢ domain E K x₀) => ha.2).eventually hpre,
    (continuous_fst.continuousWithinAt (x := (J₀, q₀))).eventually
      ((tendstoUniformlyOn_coeffDeriv_iff.1 hunif) (ε / 2) (half_pos hε)),
    (Metric.tendsto_nhds (α := ContinuousMultilinearMap ℝ (fun _ : Fin k => W × E)
      (E →L[ℝ] E))).1 h0 (ε / 2) (half_pos hε)] with a ha h1 h2
  exact (dist_triangle _ (coeffDeriv J₀.1 x₀ k a.2) _).trans_lt
    ((add_lt_add ((dist_comm _ _).trans_lt (h1 a.2 ha)) h2).trans_le (add_halves ε).le)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coefficients of smooth families are continuous in the family and the point. -/
theorem continuousOn_coeff [FiniteDimensional ℝ E] (hK : IsCompact K) (hu : UniqueDiffOn ℝ K)
    {Q : Set (Family E X K)} (hQ : ∀ J ∈ Q, ∀ x, ContDiffOn ℝ ∞ (coeff J x) (domain E K x))
    (x₀ : X) :
    ContinuousOn (fun a : Q × (W × E) => coeff a.1.1 x₀ a.2) (univ ×ˢ domain E K x₀) := by
  have h := (continuous_eval_const (F := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => W × E)
    (E →L[ℝ] E)) 0).comp_continuousOn (continuousOn_coeffDeriv hK hu hQ x₀ 0)
  exact h.congr fun a _ => (iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (f := coeff a.1.1 x₀) _).symm

/-- Smooth families act on tangent vectors continuously in the family, the parameter and the
vector. -/
theorem continuous_action [FiniteDimensional ℝ E] (hK : IsCompact K) (hu : UniqueDiffOn ℝ K)
    {Q : Set (Family E X K)} (hQ : ∀ J ∈ Q, ∀ x, ContDiffOn ℝ ∞ (coeff J x) (domain E K x)) :
    Continuous fun a : (Q × K) × TangentBundle 𝓘(ℝ, E) X =>
      (⟨a.2.1, a.1.1.1 a.1.2 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  refine continuous_iff_continuousAt.2 fun a₀ => ?_
  set x₀ := a₀.2.1
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) x₀
  rw [FiberBundle.continuousAt_totalSpace]
  have hproj : Continuous fun a : (Q × K) × TangentBundle 𝓘(ℝ, E) X => a.2.1 :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).comp continuous_snd
  refine ⟨hproj.continuousAt, ?_⟩
  have hO : {a : (Q × K) × TangentBundle 𝓘(ℝ, E) X | a.2.1 ∈ (chartAt E x₀).source} ∈ 𝓝 a₀ :=
    ((chartAt E x₀).open_source.preimage hproj).mem_nhds (mem_chart_source E x₀)
  have hv : ContinuousAt (fun a : (Q × K) × TangentBundle 𝓘(ℝ, E) X => (e a.2).2) a₀ :=
    ((e.toOpenPartialHomeomorph.continuousAt (e.mem_source.2 (mem_chart_source E x₀))).comp_of_eq
      continuous_snd.continuousAt rfl).snd
  have hc : ContinuousAt (fun a : (Q × K) × TangentBundle 𝓘(ℝ, E) X =>
      coeff a.1.1.1 x₀ ((a.1.2 : W), extChartAt 𝓘(ℝ, E) x₀ a.2.1)) a₀ := by
    refine PathSpace.continuousAt_comp_of_continuousOn
      (f := fun b : Q × (W × E) => coeff b.1.1 x₀ b.2)
      (a := fun a : (Q × K) × TangentBundle 𝓘(ℝ, E) X => a.1.1)
      (continuousOn_coeff hK hu hQ x₀) continuous_fst.fst.continuousAt
      ((continuous_subtype_val.comp continuous_fst.snd).continuousAt.prodMk
        ((continuousAt_extChartAt x₀).comp_of_eq hproj.continuousAt rfl)) ?_
    filter_upwards [hO] with a ha
    exact ⟨a.1.2.2, (extChartAt 𝓘(ℝ, E) x₀).map_source (by rwa [extChartAt_source])⟩
  refine (hc.clm_apply hv).congr ?_
  filter_upwards [hO] with a ha
  exact PathSpace.trivializationAt_action (fun _ => a.1.1.1 a.1.2) 0 ha a.2.2

end FloerAnalysis.FamilyOn
