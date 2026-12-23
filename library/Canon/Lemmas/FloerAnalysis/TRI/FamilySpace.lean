/-
The space of smooth families over the triangle, with closed conditions on values, is a Baire space.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete

/-!
# Completeness of the space of smooth families over the triangle

The punctured triangle is exhausted by the compact sets `triangleCore n`.  On a compact manifold
these, times finitely many coordinate balls, test the convergence of smooth families of
endomorphisms, and a sequence that is uniformly Cauchy there with all derivatives has a smooth
limit.  So the smooth families with values in given closed sets form a Baire space.

## Main results

* `FloerAnalysis.FamilySpace.tendsto_nhds_of_cover`: convergence is tested on countably many
  compact sets.
* `FloerAnalysis.FamilySpace.exists_limit_of_cauchy`: completeness.
* `FloerAnalysis.FamilySpace.baireSpace_smoothFamilies`: the Baire property.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis.FamilySpace

/-- The points of the closed disc at distance at least `1 / (n + 1)` from the three vertices. -/
def triangleCore (n : ℕ) : Set ℂ :=
  closedBall 0 1 ∩ ⋂ v ∈ ({-Complex.I, -1, Complex.I} : Set ℂ), (ball v (1 / (n + 1)))ᶜ

/-- The cores are compact. -/
theorem isCompact_triangleCore (n : ℕ) : IsCompact (triangleCore n) :=
  (isCompact_closedBall _ _).inter_right (isClosed_biInter fun _ _ => isOpen_ball.isClosed_compl)

/-- The cores avoid the vertices. -/
theorem triangleCore_subset (n : ℕ) : triangleCore n ⊆ puncturedTriangle := fun z hz =>
  ⟨hz.1, fun hv => (mem_iInter₂.1 hz.2 z hv) (mem_ball_self Nat.one_div_pos_of_nat)⟩

/-- Every point of the punctured triangle has a core as a neighbourhood in it. -/
theorem exists_triangleCore_mem_nhdsWithin {z : ℂ} (hz : z ∈ puncturedTriangle) :
    ∃ n, triangleCore n ∈ 𝓝[puncturedTriangle] z := by
  have hfin : ({-Complex.I, -1, Complex.I} : Set ℂ).Finite := toFinite _
  have h : ∀ᶠ n : ℕ in atTop, ∀ v ∈ ({-Complex.I, -1, Complex.I} : Set ℂ),
      (1 : ℝ) / (n + 1) < dist z v :=
    hfin.eventually_all.2 fun v hv => tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
      (dist_pos.2 fun h => hz.2 (h ▸ hv))
  obtain ⟨n, hn⟩ := h.exists
  refine ⟨n, mem_of_superset (inter_mem_nhdsWithin _
    ((hfin.eventually_all (l := 𝓝 z)).2 fun v hv =>
      (continuous_id.dist continuous_const).continuousAt.eventually_const_lt (hn v hv))) ?_⟩
  exact fun y hy => ⟨hy.1.1, mem_iInter₂.2 fun v hv hball =>
    lt_asymm (hy.2 v hv) (mem_ball.1 hball)⟩

/-- Derivatives are unique in the punctured triangle. -/
theorem uniqueDiffOn_puncturedTriangle : UniqueDiffOn ℝ puncturedTriangle :=
  UniqueDiffOn.inter (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩)
    (toFinite ({-Complex.I, -1, Complex.I} : Set ℂ)).isClosed.isOpen_compl

/-- A small closed ball about a point of the punctured triangle meets the disc only there. -/
theorem exists_closedBall_inter_subset {z : ℂ} (hz : z ∈ puncturedTriangle) :
    ∃ δ > 0, closedBall (0 : ℂ) 1 ∩ closedBall z δ ⊆ puncturedTriangle := by
  obtain ⟨δ, hδ, hδ'⟩ := nhds_basis_closedBall.mem_iff.1
    ((toFinite ({-Complex.I, -1, Complex.I} : Set ℂ)).isClosed.isOpen_compl.mem_nhds hz.2)
  exact ⟨δ, hδ, fun y hy => ⟨hy.1, hδ' hy.2⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

variable (E) in
/-- Families of endomorphisms of the tangent spaces of `X` over the triangle. -/
abbrev Family (X : Type*) [TopologicalSpace X] [ChartedSpace E X] : Type _ :=
  EndomorphismFamily 𝓘(ℝ, E) X

variable (E) in
/-- The coefficient domain of a family in the chart at `x₀`. -/
abbrev familyDomain (x₀ : X) : Set (ℂ × E) :=
  puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target

/-- The coefficients of a family in the chart at `x₀`. -/
noncomputable abbrev familyCoefficients (J : Family E X) (x₀ : X) : ℂ × E → E →L[ℝ] E :=
  fun p => coefficients (fun _ => J p.1) x₀ (0, p.2)

/-- The derivative of order `k` of the coefficients in the chart at `x₀`. -/
noncomputable abbrev familyDeriv (J : Family E X) (x₀ : X) (k : ℕ) :
    ℂ × E → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ × E) (E →L[ℝ] E) :=
  iteratedFDerivWithin ℝ k (familyCoefficients J x₀) (familyDomain E x₀)

variable (E) in
/-- The smooth families with values in the sets `A z x`, for `z` in the punctured triangle. -/
def smoothFamilies (A : ℂ → X → Set (E →L[ℝ] E)) : Set (Family E X) :=
  {J | (∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients J x₀) (familyDomain E x₀)) ∧
    ∀ z ∈ puncturedTriangle, ∀ x, (J z x : E →L[ℝ] E) ∈ A z x}

/-- In a model without boundary the chart expression of a family is given by its coefficients. -/
theorem familyInChart_eq_familyCoefficients (J : Family E X) (x₀ : X) :
    familyInChart 𝓘(ℝ, E) J x₀ = familyCoefficients J x₀ :=
  funext fun p => congrFun (pathInChart_eq_coefficients (fun _ => J p.1) x₀) (0, p.2)

/-- Convergence of families is uniform convergence of all derivatives of the coefficients on
compact sets. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {F : ι → Family E X} {J : Family E X} :
    Tendsto F l (𝓝 J) ↔ ∀ (x₀ : X) (k : ℕ) (K : Set (ℂ × E)), IsCompact K →
      K ⊆ familyDomain E x₀ →
      TendstoUniformlyOn (fun i => familyDeriv (F i) x₀ k) (familyDeriv J x₀ k) l K := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  refine forall₂_congr fun x₀ k => ?_
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  simp only [Function.comp_def, UniformOnFun.toFun_ofFun, familyInChart_eq_familyCoefficients]
  exact ⟨fun h K hK hKs => h K ⟨hK, hKs⟩, fun h K hK => h K hK.1 hK.2⟩

omit [TopologicalSpace X] [ChartedSpace E X] in
/-- Uniform convergence of derivatives of order `k` in terms of their distances. -/
theorem tendstoUniformlyOn_familyDeriv_iff {ι : Type*} {k : ℕ}
    {F : ι → ℂ × E → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ × E) (E →L[ℝ] E)}
    {f : ℂ × E → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ × E) (E →L[ℝ] E)}
    {l : Filter ι} {K : Set (ℂ × E)} :
    TendstoUniformlyOn F f l K ↔ ∀ ε > 0, ∀ᶠ i in l, ∀ p ∈ K, dist (f p) (F i p) < ε :=
  Metric.tendstoUniformlyOn_iff
    (α := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ × E) (E →L[ℝ] E))

omit [TopologicalSpace X] [ChartedSpace E X] in
/-- Uniform Cauchy sequences of derivatives of order `k` in terms of their distances. -/
theorem uniformCauchySeqOn_familyDeriv_iff {k : ℕ}
    {F : ℕ → ℂ × E → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ × E) (E →L[ℝ] E)}
    {K : Set (ℂ × E)} :
    UniformCauchySeqOn F atTop K ↔
      ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ K, dist (F m p) (F n p) < ε :=
  Metric.uniformCauchySeqOn_iff
    (α := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ × E) (E →L[ℝ] E))

variable [IsManifold 𝓘(ℝ, E) ∞ X] {A : ℂ → X → Set (E →L[ℝ] E)}

/-- On a compact piece of the overlap of two charts, the distance of two families in one chart is
bounded by their distance in the other. -/
theorem exists_bound_dist_familyDeriv (x₁ x₀ : X) {L : Set (ℂ × E)} (hL : IsCompact L)
    (hLs : L ⊆ puncturedTriangle ×ˢ PathSpace.changeDomain E x₁ x₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J J' : Family E X,
      (∀ x, ContDiffOn ℝ ∞ (familyCoefficients J x) (familyDomain E x)) →
      (∀ x, ContDiffOn ℝ ∞ (familyCoefficients J' x) (familyDomain E x)) →
      ∀ p ∈ L, ∀ η : ℝ, (∀ j ≤ k, dist (familyDeriv J x₀ j (p.1, PathSpace.change x₁ x₀ p.2))
          (familyDeriv J' x₀ j (p.1, PathSpace.change x₁ x₀ p.2)) ≤ η) →
        dist (familyDeriv J x₁ k p) (familyDeriv J' x₁ k p) ≤ C * η := by
  have hu₁ : UniqueDiffOn ℝ (familyDomain E x₁) :=
    uniqueDiffOn_puncturedTriangle.prod (isOpen_extChartAt_target x₁).uniqueDiffOn
  have hu₀ : UniqueDiffOn ℝ (familyDomain E x₀) :=
    uniqueDiffOn_puncturedTriangle.prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  obtain ⟨C, hC, hb⟩ := PathSpace.exists_bound_iteratedFDerivWithin_clm_comp (G := E →L[ℝ] E)
    (f := fun q : ℂ × E => (q.1, PathSpace.change x₁ x₀ q.2))
    (Λ := fun q : ℂ × E => PathSpace.conjugation x₁ x₀ q.2)
    (uniqueDiffOn_puncturedTriangle.prod (PathSpace.isOpen_changeDomain x₁ x₀).uniqueDiffOn) hu₀
    (contDiff_fst.contDiffOn.prodMk
      ((PathSpace.contDiffOn_change x₁ x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2))
    ((PathSpace.contDiffOn_conjugation x₁ x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2)
    (fun _ hq => ⟨hq.1, (PathSpace.change_mem hq.2).1⟩) hL hLs k
  refine ⟨C, hC, fun J J' hJ hJ' p hp η hη => ?_⟩
  have hk : ((k : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have hp1 : p ∈ familyDomain E x₁ := ⟨(hLs hp).1, (hLs hp).2.1⟩
  have hp0 : (p.1, PathSpace.change x₁ x₀ p.2) ∈ familyDomain E x₀ :=
    ⟨(hLs hp).1, (PathSpace.change_mem (hLs hp).2).1⟩
  have hopen : IsOpen ((univ : Set ℂ) ×ˢ PathSpace.changeDomain E x₁ x₀) :=
    isOpen_univ.prod (PathSpace.isOpen_changeDomain x₁ x₀)
  have hset : puncturedTriangle ×ˢ PathSpace.changeDomain E x₁ x₀ =
      familyDomain E x₁ ∩ (univ : Set ℂ) ×ˢ PathSpace.changeDomain E x₁ x₀ := by
    rw [prod_inter_prod, inter_univ, inter_eq_right.2 fun y hy => hy.1]
  have hsub : iteratedFDerivWithin ℝ k
      (fun q => PathSpace.conjugation x₁ x₀ q.2
        ((familyCoefficients J x₀ - familyCoefficients J' x₀) (q.1, PathSpace.change x₁ x₀ q.2)))
      (puncturedTriangle ×ˢ PathSpace.changeDomain E x₁ x₀) p =
        familyDeriv J x₁ k p - familyDeriv J' x₁ k p := by
    refine (iteratedFDerivWithin_congr
      (f := familyCoefficients J x₁ - familyCoefficients J' x₁) (fun q hq => ?_) (hLs hp) k).trans ?_
    · simp only [Pi.sub_apply, map_sub]
      exact congrArg₂ (· - ·) (PathSpace.coefficients_change (fun _ => J q.1) 0 hq.2).symm
        (PathSpace.coefficients_change (fun _ => J' q.1) 0 hq.2).symm
    · rw [hset, iteratedFDerivWithin_inter_open hopen ⟨mem_univ _, (hLs hp).2⟩]
      exact iteratedFDerivWithin_sub_apply ((hJ x₁ p hp1).of_le hk) ((hJ' x₁ p hp1).of_le hk)
        hu₁ hp1
  refine (le_of_eq ((dist_eq_norm _ _).trans (congrArg norm hsub.symm))).trans ?_
  refine hb _ ((hJ x₀).sub (hJ' x₀)) p hp η fun j hj => ?_
  have hj' : ((j : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  refine (le_of_eq ?_).trans (hη j hj)
  exact ((congrArg norm (iteratedFDerivWithin_sub_apply ((hJ x₀ _ hp0).of_le hj')
    ((hJ' x₀ _ hp0).of_le hj') hu₀ hp0)).trans (dist_eq_norm _ _).symm)

/-- If two sequences of smooth families come together on the countably many test sets, they do so
on every compact set of every chart. -/
theorem eventually_dist_lt_of_cover [FiniteDimensional ℝ E] {t : Finset X} {r : X → ℝ}
    (hcov : ∀ w : X, ∃ x ∈ t, w ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x w ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {ι : Type*} {l : Filter ι} {F F' : ι → Family E X}
    (hF : ∀ i x, ContDiffOn ℝ ∞ (familyCoefficients (F i) x) (familyDomain E x))
    (hF' : ∀ i x, ContDiffOn ℝ ∞ (familyCoefficients (F' i) x) (familyDomain E x))
    (h : ∀ x ∈ t, ∀ n j : ℕ, ∀ ε > 0, ∀ᶠ i in l,
      ∀ p ∈ triangleCore n ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x),
        dist (familyDeriv (F i) x j p) (familyDeriv (F' i) x j p) < ε)
    (x₁ : X) (k : ℕ) {K : Set (ℂ × E)} (hK : IsCompact K) (hKs : K ⊆ familyDomain E x₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ K, dist (familyDeriv (F i) x₁ k p) (familyDeriv (F' i) x₁ k p) < ε := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ p ∈ s,
    dist (familyDeriv (F i) x₁ k p) (familyDeriv (F' i) x₁ k p) < ε)
    (by simp) (fun s s' hs h' => h'.mono fun i hi p hp => hi p (hs hp))
    (fun s s' hs hs' => (hs.and hs').mono fun i hi p hp => hp.elim (hi.1 p) (hi.2 p))
    fun p hp => ?_
  obtain ⟨x, hxt, hxs, hxb⟩ := hcov ((extChartAt 𝓘(ℝ, E) x₁).symm p.2)
  have hW : PathSpace.changeDomain E x₁ x ∩
      PathSpace.change x₁ x ⁻¹' ball (extChartAt 𝓘(ℝ, E) x x) (r x) ∈ 𝓝 p.2 :=
    ((PathSpace.contDiffOn_change x₁ x).continuousOn.isOpen_inter_preimage
      (PathSpace.isOpen_changeDomain x₁ x) isOpen_ball).mem_nhds ⟨⟨(hKs hp).2, hxs⟩, hxb⟩
  obtain ⟨ρ, hρ, hρW⟩ := nhds_basis_closedBall.mem_iff.1 hW
  obtain ⟨n, hn⟩ := exists_triangleCore_mem_nhdsWithin (hKs hp).1
  obtain ⟨C, hC, hb⟩ := exists_bound_dist_familyDeriv x₁ x
    ((isCompact_triangleCore n).prod (isCompact_closedBall p.2 ρ))
    (prod_mono (triangleCore_subset n) fun y hy => (hρW hy).1) k
  refine ⟨triangleCore n ×ˢ closedBall p.2 ρ, ?_, ?_⟩
  · have hnb : triangleCore n ×ˢ closedBall p.2 ρ ∈ 𝓝[familyDomain E x₁] p := by
      rw [nhdsWithin_prod_eq]
      exact prod_mem_prod hn (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds p.2 hρ))
    exact nhdsWithin_mono p hKs hnb
  · have hsmall : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    filter_upwards [(Finset.range (k + 1)).eventually_all.2
      fun j _ => h x hxt n j (ε / (C + 1)) (by positivity)] with i hi q hq
    exact (hb _ _ (hF i) (hF' i) q hq _ fun j hj => (hi j (Finset.mem_range.2 (by omega))
      (q.1, PathSpace.change x₁ x q.2) ⟨hq.1, ball_subset_closedBall (hρW hq.2).2⟩).le).trans_lt
        hsmall

/-- Convergence of smooth families is tested on the cores times finitely many coordinate
balls. -/
theorem tendsto_nhds_of_cover [FiniteDimensional ℝ E] {t : Finset X} {r : X → ℝ}
    (hcov : ∀ w : X, ∃ x ∈ t, w ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x w ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {ι : Type*} {l : Filter ι} {F : ι → Family E X} {J : Family E X}
    (hF : ∀ i x, ContDiffOn ℝ ∞ (familyCoefficients (F i) x) (familyDomain E x))
    (hJ : ∀ x, ContDiffOn ℝ ∞ (familyCoefficients J x) (familyDomain E x))
    (h : ∀ x ∈ t, ∀ n j : ℕ, TendstoUniformlyOn (fun i => familyDeriv (F i) x j)
      (familyDeriv J x j) l (triangleCore n ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x))) :
    Tendsto F l (𝓝 J) :=
  tendsto_nhds_iff.2 fun x₁ k _ hK hKs => tendstoUniformlyOn_familyDeriv_iff.2 fun _ hε =>
    eventually_dist_lt_of_cover hcov (fun _ => hJ) hF
      (fun x hx n j => tendstoUniformlyOn_familyDeriv_iff.1 (h x hx n j)) x₁ k hK hKs hε

omit [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A pointwise limit of smooth maps that are uniformly Cauchy with all derivatives near a point,
on a convex relatively compact piece of their domain, is smooth there, and the derivatives
converge to its derivatives. -/
theorem contDiffWithinAt_limit_of_cauchy {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {D : Set W} (hu : UniqueDiffOn ℝ D) {f : ℕ → W → G} {g : W → G}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) D) {p : W} (hp : p ∈ D) {r : ℝ} (hr : 0 < r)
    (hconv : Convex ℝ (D ∩ ball p r)) (hK : IsCompact (D ∩ closedBall p r))
    (hC : ∀ k : ℕ, UniformCauchySeqOn (fun n => iteratedFDerivWithin ℝ k (f n) D) atTop
      (D ∩ closedBall p r))
    (hlim : ∀ q ∈ D, Tendsto (fun n => f n q) atTop (𝓝 (g q))) :
    ContDiffWithinAt ℝ ∞ g D p ∧ ∀ k, Tendsto (fun n => iteratedFDerivWithin ℝ k (f n) D p) atTop
      (𝓝 (iteratedFDerivWithin ℝ k g D p)) := by
  have hsu : UniqueDiffOn ℝ (D ∩ ball p r) := hu.inter isOpen_ball
  obtain ⟨φ, h, hφ, hh, hh0, hhk⟩ := exists_subseq_contDiffOn_tendsto (f := f) hconv hsu
      fun q hq => by
    refine ⟨1, one_pos, Eventually.of_forall fun n => (hf n).mono fun y hy => hy.1.1, fun k => ?_⟩
    obtain ⟨N, hN⟩ := (Metric.uniformCauchySeqOn_iff.1 (hC k)) 1 one_pos
    obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn
      (((hf N).continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top) hu).mono
        inter_subset_left)
    refine ⟨b + 1, eventually_atTop.2 ⟨N, fun n hn y hy => ?_⟩⟩
    have hyC : y ∈ D ∩ closedBall p r := ⟨hy.1.1, ball_subset_closedBall hy.1.2⟩
    rw [iteratedFDerivWithin_inter_open isOpen_ball hy.1.2]
    have h1 := hN n hn N le_rfl y hyC
    rw [dist_eq_norm] at h1
    exact (norm_le_norm_add_norm_sub' _ (iteratedFDerivWithin ℝ k (f N) D y)).trans
      (add_le_add (hb y hyC) h1.le)
  have hps : p ∈ D ∩ ball p r := ⟨hp, mem_ball_self hr⟩
  have hgh : EqOn g h (D ∩ ball p r) := fun q hq =>
    tendsto_nhds_unique ((hlim q hq.1).comp hφ.tendsto_atTop) (hh0.tendsto_at hq)
  refine ⟨((hh.congr hgh) p hps).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (ball_mem_nhds p hr)), fun k => ?_⟩
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete ((hC k).cauchySeq
    (⟨hp, mem_closedBall_self hr.le⟩ : p ∈ D ∩ closedBall p r))
  have h1 := (hhk k).tendsto_at hps
  simp only [iteratedFDerivWithin_inter_open isOpen_ball (mem_ball_self hr)] at h1
  have he : iteratedFDerivWithin ℝ k g D p = iteratedFDerivWithin ℝ k h D p := by
    rw [← iteratedFDerivWithin_inter_open (s := D) isOpen_ball (mem_ball_self hr),
      iteratedFDerivWithin_congr hgh hps k,
      iteratedFDerivWithin_inter_open isOpen_ball (mem_ball_self hr)]
  rw [he, ← tendsto_nhds_unique (hc.comp hφ.tendsto_atTop) h1]
  exact hc

/-- **Completeness.**  A sequence of smooth families that is uniformly Cauchy with all
derivatives on the test sets converges to a smooth family, also at every point. -/
theorem exists_limit_of_cauchy [FiniteDimensional ℝ E] {t : Finset X} {r : X → ℝ}
    (hcov : ∀ w : X, ∃ x ∈ t, w ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x w ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {F : ℕ → Family E X}
    (hF : ∀ n x, ContDiffOn ℝ ∞ (familyCoefficients (F n) x) (familyDomain E x))
    (h : ∀ x ∈ t, ∀ i j : ℕ, UniformCauchySeqOn (fun n => familyDeriv (F n) x j) atTop
      (triangleCore i ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x))) :
    ∃ J : Family E X, (∀ x, ContDiffOn ℝ ∞ (familyCoefficients J x) (familyDomain E x)) ∧
      Tendsto F atTop (𝓝 J) ∧
      ∀ z ∈ puncturedTriangle, ∀ x, Tendsto (fun n => (F n z x : E →L[ℝ] E)) atTop
        (𝓝 (J z x : E →L[ℝ] E)) := by
  classical
  have hproper : ProperSpace E := FiniteDimensional.proper_real E
  have hu : ∀ x : X, UniqueDiffOn ℝ (familyDomain E x) := fun x =>
    uniqueDiffOn_puncturedTriangle.prod (isOpen_extChartAt_target x).uniqueDiffOn
  have hC : ∀ (x₀ : X) (k : ℕ) (K : Set (ℂ × E)), IsCompact K → K ⊆ familyDomain E x₀ →
      UniformCauchySeqOn (fun n => familyDeriv (F n) x₀ k) atTop K := by
    intro x₀ k K hK hKs
    rw [uniformCauchySeqOn_familyDeriv_iff]
    intro ε hε
    have hev := eventually_dist_lt_of_cover (l := (atTop : Filter ℕ) ×ˢ atTop)
      (F := fun i => F i.1) (F' := fun i => F i.2) hcov (fun i => hF i.1) (fun i => hF i.2)
      (fun x hx i j ε' hε' => by
        obtain ⟨N, hN⟩ := uniformCauchySeqOn_familyDeriv_iff.1 (h x hx i j) ε' hε'
        filter_upwards [(eventually_ge_atTop N).prod_mk (eventually_ge_atTop N)] with a ha p hp
        exact hN _ ha.1 _ ha.2 p hp) x₀ k hK hKs hε
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hP.and hQ)
    exact ⟨N, fun m hm n hn p hp => hPQ (hN m hm).1 (hN n hn).2 p hp⟩
  have h0 : ∀ (J : Family E X) (x₀ : X) (p : ℂ × E),
      familyDeriv J x₀ 0 p 0 = familyCoefficients J x₀ p := fun J x₀ p =>
    iteratedFDerivWithin_zero_apply 0
  have hpt : ∀ (x₀ : X) (k : ℕ) (p : ℂ × E), p ∈ familyDomain E x₀ →
      ∃ c, Tendsto (fun n => familyDeriv (F n) x₀ k p) atTop (𝓝 c) := fun x₀ k p hp =>
    cauchySeq_tendsto_of_complete ((hC x₀ k {p} isCompact_singleton
      (singleton_subset_iff.2 hp)).cauchySeq (mem_singleton p))
  have hval : ∀ z ∈ puncturedTriangle, ∀ x : X, ∃ c : E →L[ℝ] E,
      Tendsto (fun n => (F n z x : E →L[ℝ] E)) atTop (𝓝 c) := by
    intro z hz x
    obtain ⟨c, hc⟩ := hpt x 0 (z, extChartAt 𝓘(ℝ, E) x x) ⟨hz, mem_extChartAt_target x⟩
    refine ⟨c 0, (((continuous_eval_const (F := ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => ℂ × E) (E →L[ℝ] E)) 0).tendsto c).comp hc).congr fun n => ?_⟩
    exact (h0 (F n) x _).trans (coefficients_self (fun _ => F n z) 0 x)
  choose c hc using hval
  let J : Family E X := fun z x =>
    if hz : z ∈ puncturedTriangle then c z hz x else (0 : E →L[ℝ] E)
  have hJpt : ∀ z ∈ puncturedTriangle, ∀ x, Tendsto (fun n => (F n z x : E →L[ℝ] E)) atTop
      (𝓝 (J z x : E →L[ℝ] E)) := fun z hz x => by
    have he : (J z x : E →L[ℝ] E) = c z hz x := dif_pos hz
    exact (hc z hz x).mono_right (le_of_eq (congrArg 𝓝 he.symm))
  have hcoef : ∀ (x₀ : X) (p : ℂ × E), p ∈ familyDomain E x₀ →
      Tendsto (fun n => familyCoefficients (F n) x₀ p) atTop
        (𝓝 (familyCoefficients J x₀ p)) :=
    fun x₀ p hp => PathSpace.tendsto_comp_comp (E := E)
      (hJpt p.1 hp.1 ((extChartAt 𝓘(ℝ, E) x₀).symm p.2))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm p.2))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm p.2)
  have hkey : ∀ (x₀ : X) (p : ℂ × E), p ∈ familyDomain E x₀ →
      ContDiffWithinAt ℝ ∞ (familyCoefficients J x₀) (familyDomain E x₀) p ∧
      ∀ k, Tendsto (fun n => familyDeriv (F n) x₀ k p) atTop (𝓝 (familyDeriv J x₀ k p)) :=
    fun x₀ p hp => by
    obtain ⟨ρ, hρ, hρT⟩ :=
      nhds_basis_closedBall.mem_iff.1 ((isOpen_extChartAt_target x₀).mem_nhds hp.2)
    obtain ⟨δ, hδ, hδT⟩ := exists_closedBall_inter_subset hp.1
    have hK : familyDomain E x₀ ∩ closedBall p (min δ ρ) =
        (closedBall 0 1 ∩ closedBall p.1 (min δ ρ)) ×ˢ closedBall p.2 (min δ ρ) := by
      rw [← Prod.mk.eta (p := p), ← closedBall_prod_same, prod_inter_prod]
      refine congrArg₂ _ ?_ (inter_eq_right.2
        ((closedBall_subset_closedBall (min_le_right _ _)).trans hρT))
      exact Subset.antisymm (inter_subset_inter_left _ fun y hy => hy.1) fun y hy =>
        ⟨hδT ⟨hy.1, closedBall_subset_closedBall (min_le_left _ _) hy.2⟩, hy.2⟩
    have hball : familyDomain E x₀ ∩ ball p (min δ ρ) =
        (closedBall 0 1 ∩ ball p.1 (min δ ρ)) ×ˢ ball p.2 (min δ ρ) := by
      rw [← Prod.mk.eta (p := p), ← ball_prod_same, prod_inter_prod]
      refine congrArg₂ _ ?_ (inter_eq_right.2 ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (min_le_right _ _))).trans hρT))
      exact Subset.antisymm (inter_subset_inter_left _ fun y hy => hy.1) fun y hy =>
        ⟨hδT ⟨hy.1, closedBall_subset_closedBall (min_le_left _ _) (ball_subset_closedBall hy.2)⟩,
          hy.2⟩
    have hKc : IsCompact (familyDomain E x₀ ∩ closedBall p (min δ ρ)) := hK ▸
      ((isCompact_closedBall _ _).inter (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
    exact contDiffWithinAt_limit_of_cauchy (hu x₀) (fun n => hF n x₀) hp (lt_min hδ hρ)
      (hball ▸ ((convex_closedBall 0 1).inter (convex_ball _ _)).prod (convex_ball _ _)) hKc
      (fun k => hC x₀ k _ hKc inter_subset_left) (hcoef x₀)
  refine ⟨J, fun x₀ p hp => (hkey x₀ p hp).1, tendsto_nhds_iff.2 fun x₀ k K hK hKs =>
    (hC x₀ k K hK hKs).tendstoUniformlyOn_of_tendsto fun p hp => (hkey x₀ p (hKs hp)).2 k, hJpt⟩

/-- On a compact manifold the smooth families with values in closed sets form a Baire space. -/
theorem baireSpace_smoothFamilies [FiniteDimensional ℝ E] [CompactSpace X]
    (hA : ∀ z ∈ puncturedTriangle, ∀ x, IsClosed (A z x)) :
    BaireSpace (smoothFamilies E A) := by
  obtain ⟨t, r, hr, hcov⟩ := PathSpace.exists_finite_cover (E := E) (X := X)
  have hproper : ProperSpace E := FiniteDimensional.proper_real E
  set B : X → ℕ → Set (ℂ × E) :=
    fun x n => triangleCore n ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x) with hB
  have hBc : ∀ x n, IsCompact (B x n) := fun x n =>
    (isCompact_triangleCore n).prod (isCompact_closedBall _ _)
  have hBs : ∀ x ∈ t, ∀ n, B x n ⊆ familyDomain E x := fun x hx n =>
    prod_mono (triangleCore_subset n) (hr x hx)
  have : ∀ i : t × ℕ × ℕ, CompactSpace (B i.1 i.2.1) :=
    fun i => isCompact_iff_compactSpace.1 (hBc i.1 i.2.1)
  have hcont : ∀ (J : smoothFamilies E A) (i : t × ℕ × ℕ),
      ContinuousOn (familyDeriv J.1 i.1 i.2.2) (B i.1 i.2.1) := fun J i =>
    ((J.2.1 i.1).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      (uniqueDiffOn_puncturedTriangle.prod (isOpen_extChartAt_target _).uniqueDiffOn)).mono
      (hBs i.1 i.1.2 i.2.1)
  let Φ : smoothFamilies E A → ∀ i : t × ℕ × ℕ,
      C(B i.1 i.2.1, ContinuousMultilinearMap ℝ (fun _ : Fin i.2.2 => ℂ × E) (E →L[ℝ] E)) :=
    fun J i => ⟨_, continuousOn_iff_continuous_domRestrict.1 (hcont J i)⟩
  have hiff : ∀ (l : Filter (smoothFamilies E A)) (J : smoothFamilies E A),
      Tendsto Φ l (𝓝 (Φ J)) ↔ ∀ x ∈ t, ∀ n j : ℕ, TendstoUniformlyOn
        (fun i : smoothFamilies E A => familyDeriv i.1 x j) (familyDeriv J.1 x j) l (B x n) := by
    intro l J
    refine (PathSpace.tendsto_pi_iff_tendstoUniformly (B := fun i : t × ℕ × ℕ => B i.1 i.2.1)
      (G := fun i : t × ℕ × ℕ =>
        ContinuousMultilinearMap ℝ (fun _ : Fin i.2.2 => ℂ × E) (E →L[ℝ] E))).trans ?_
    simp only [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact ⟨fun h x hx n j => h (⟨x, hx⟩, n, j), fun h i => h i.1 i.1.2 i.2.1 i.2.2⟩
  refine PathSpace.baireSpace_of_isInducing_pi (B := fun i : t × ℕ × ℕ => B i.1 i.2.1)
    (G := fun i : t × ℕ × ℕ =>
      ContinuousMultilinearMap ℝ (fun _ : Fin i.2.2 => ℂ × E) (E →L[ℝ] E))
    Φ ?_ fun F G hG => ?_
  · refine Topology.isInducing_iff_nhds.2 fun J => le_antisymm ?_ ?_
    · refine tendsto_iff_comap.1 ((hiff (𝓝 J) J).2 fun x hx n j => ?_)
      exact tendsto_nhds_iff.1 continuous_subtype_val.continuousAt x j _ (hBc x n) (hBs x hx n)
    · rw [nhds_subtype_eq_comap, ← tendsto_iff_comap]
      exact tendsto_nhds_of_cover hcov (fun i => i.2.1) J.2.1 ((hiff _ J).1 tendsto_comap)
  · obtain ⟨J, hJs, hJ, hJp⟩ := exists_limit_of_cauchy hcov (F := fun n => (F n).1)
      (fun n => (F n).2.1) fun x hx i j u hu => by
        have h1 := (PathSpace.tendsto_pi_iff_tendstoUniformly.1 hG
          (⟨x, hx⟩, i, j)).tendstoUniformlyOn (s := univ) |>.uniformCauchySeqOn u hu
        exact h1.mono fun m hm p hp => hm ⟨p, hp⟩ (mem_univ _)
    let J' : smoothFamilies E A := ⟨J, hJs, fun z hz x => (hA z hz x).mem_of_tendsto (hJp z hz x)
      (Eventually.of_forall fun n => (F n).2.2 z hz x)⟩
    exact ⟨J', tendsto_nhds_unique (tendsto_map'_iff.1 ((hiff (map F atTop) J').2
      fun x hx n j u hu => eventually_map.2
        (tendsto_nhds_iff.1 hJ x j _ (hBc x n) (hBs x hx n) u hu))) hG⟩

end FloerAnalysis.FamilySpace
