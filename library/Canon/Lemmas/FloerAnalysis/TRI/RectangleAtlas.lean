/-
Charts and weights along a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiscCoordinates
import Canon.Lemmas.FloerAnalysis.GLUA.Flattened
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartData
import Canon.Lemmas.FloerAnalysis.TRI.TriangleAtlas

/-!
# Atlases along a rectangle

A map of the strip that is continuous, has limits at both ends and has its four edges in sets
that charts flatten has finitely many charts with weights summing to one, so that far out and
near the punctures `0` and `(0, h)` only the chart of the vertex counts and a chart that counts
at a point of an edge flattens the set over it.  The vertices are numbered below, `0`, `(0, h)`,
above; the edges right, lower left, middle left, upper left.

## Main definitions

* `FloerAnalysis.rectangleOpenEdge`, `FloerAnalysis.rectangleClosedEdge`: the edges.
* `FloerAnalysis.rectangleVertexEdges`: the two edges at a vertex.
* `FloerAnalysis.rectangleRegion`: the parts of the plane near the four vertices.
* `FloerAnalysis.IsRectangleAtlas`: charts and weights.

## Main results

* `FloerAnalysis.exists_rectangleAtlas`: they exist.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

/-- The open edges of the rectangle in the strip. -/
def rectangleOpenEdge (h : ℝ) : Fin 4 → Set (ℝ × ℝ) :=
  ![{1} ×ˢ univ, {0} ×ˢ Iio 0, {0} ×ˢ Ioo 0 h, {0} ×ˢ Ioi h]

/-- The edges with the punctures added. -/
def rectangleClosedEdge (h : ℝ) : Fin 4 → Set (ℝ × ℝ) :=
  ![{1} ×ˢ univ, {0} ×ˢ Iic 0, {0} ×ˢ Icc 0 h, {0} ×ˢ Ici h]

/-- The two edges at a vertex. -/
def rectangleVertexEdges : Fin 4 → Finset (Fin 4) :=
  ![{0, 1}, {1, 2}, {2, 3}, {0, 3}]

/-- The parts of the plane near the vertices: low, near the two punctures, high. -/
def rectangleRegion (h R ε : ℝ) : Fin 4 → Set (ℝ × ℝ) :=
  ![{p | p.2 ≤ -R}, closedBall 0 ε, closedBall (0, h) ε, {p | R ≤ p.2}]

variable {h : ℝ}

/-- The edges lie in the strip. -/
theorem rectangleClosedEdge_subset (a : Fin 4) : rectangleClosedEdge h a ⊆ strip := by
  rintro ⟨s, t⟩ hp
  refine ⟨?_, mem_univ _⟩
  fin_cases a <;> simp [rectangleClosedEdge] at hp <;> simp [hp]

/-- An open edge lies in the closed one and avoids the punctures. -/
theorem rectangleOpenEdge_subset (hh : 0 < h) (a : Fin 4) :
    rectangleOpenEdge h a ⊆ rectangleClosedEdge h a ∩ rectangleStrip h := by
  intro p hp
  have hc : p ∈ rectangleClosedEdge h a := by
    obtain ⟨s, t⟩ := p
    fin_cases a <;> simp [rectangleOpenEdge, rectangleClosedEdge] at hp ⊢ <;> grind
  refine ⟨hc, rectangleClosedEdge_subset a hc, fun h0 => ?_⟩
  obtain ⟨s, t⟩ := p
  simp only [mem_insert_iff, mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
  fin_cases a <;> simp [rectangleOpenEdge] at hp <;> grind

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {ι : Type}
  [Fintype ι]

/-- Charts `c` and weights `w`, supported in the closed sets `C`, along the map `g` of the strip:
the weights sum to one on the strip, within `R` and `ε` of a vertex only the last chart of that
vertex counts, and a chart that counts at a point of an edge flattens `T` over it to `S`. -/
structure IsRectangleAtlas (h : ℝ) (T : Fin 4 → Set X) (g : ℝ × ℝ → X)
    (c : ι ⊕ Fin 4 → OpenPartialHomeomorph X (Fin d → ℂ)) (w : ι ⊕ Fin 4 → ℝ × ℝ → ℝ)
    (C : ι ⊕ Fin 4 → Set (ℝ × ℝ)) (S : Fin 4 → ι ⊕ Fin 4 → Submodule ℝ (Fin d → ℂ))
    (R ε : ℝ) : Prop where
  one_le_time : 1 ≤ R
  height_lt_time : h < R
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 2
  eps_le_height : ε ≤ h / 4
  smooth_charts : GLUA.AreSmoothCharts c
  contDiff_weight : ∀ i, ContDiff ℝ ∞ (w i)
  isClosed_support : ∀ i, IsClosed (C i)
  tsupport_subset : ∀ i, tsupport (w i) ⊆ C i
  graph_mem : ∀ i, ∀ p ∈ C i ∩ strip, g p ∈ (c i).source
  sum_eq_one : ∀ p ∈ strip, ∑ i, w i p = 1
  region : ∀ k, ∀ p ∈ rectangleRegion h R ε k,
    w (Sum.inr k) p = 1 ∧ ∀ i, p ∈ C i ↔ i = Sum.inr k
  flattened : ∀ i a, ∀ p ∈ rectangleClosedEdge h a, w i p ≠ 0 →
    ∀ z ∈ (c i).source, z ∈ T a ↔ c i z ∈ S a i

omit [ChartedSpace (Fin d → ℂ) X] in
/-- Near a vertex the weights of the other charts vanish. -/
theorem IsRectangleAtlas.weight_eq_zero [ChartedSpace (Fin d → ℂ) X] {T : Fin 4 → Set X}
    {g : ℝ × ℝ → X} {c : ι ⊕ Fin 4 → OpenPartialHomeomorph X (Fin d → ℂ)}
    {w : ι ⊕ Fin 4 → ℝ × ℝ → ℝ} {C : ι ⊕ Fin 4 → Set (ℝ × ℝ)}
    {S : Fin 4 → ι ⊕ Fin 4 → Submodule ℝ (Fin d → ℂ)} {R ε : ℝ}
    (H : IsRectangleAtlas h T g c w C S R ε) {k : Fin 4} {p : ℝ × ℝ}
    (hp : p ∈ rectangleRegion h R ε k) {i : ι ⊕ Fin 4} (hi : i ≠ Sum.inr k) : w i p = 0 :=
  by_contra fun hne =>
    hi (((H.region k p hp).2 i).1 (H.tsupport_subset i (subset_tsupport _ hne)))

/-- The closed neighbourhoods of the vertices outside which their charts do not count. -/
def rectangleCap (h R r : ℝ) : Fin 4 → Set (ℝ × ℝ) :=
  ![{p | p.2 ≤ -R}, closedBall 0 r, closedBall (0, h) r, {p | R ≤ p.2}]

/-- The distance to a puncture dominates both coordinates. -/
theorem abs_le_dist_puncture (c : ℝ) (p : ℝ × ℝ) :
    |p.1| ≤ dist p (0, c) ∧ |p.2 - c| ≤ dist p (0, c) := by
  simp [Prod.dist_eq, Real.dist_eq]

/-- The neighbourhoods of two vertices are disjoint. -/
theorem eq_of_mem_rectangleCap {R r : ℝ} (hh : 0 < h) (hr : r ≤ h / 4) (hr' : r < 1)
    (hR : h + 1 ≤ R)
    {j k : Fin 4} {p : ℝ × ℝ} (hj : p ∈ rectangleCap h R r j) (hk : p ∈ rectangleCap h R r k) :
    j = k := by
  have h0 := abs_le_dist_puncture 0 p
  have h1 := abs_le_dist_puncture h p
  obtain ⟨s, t⟩ := p
  simp only [sub_zero, abs_le, Prod.mk_zero_zero] at h0 h1
  fin_cases j <;> fin_cases k <;>
    simp only [rectangleCap, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, mem_ofPred_eq, mem_closedBall] at hj hk ⊢ <;>
    first
      | rfl
      | (exfalso; linarith [h0.2.1, h0.2.2, h1.2.1, h1.2.2])

/-- On an edge away from a vertex the chart of the vertex does not count. -/
theorem mem_rectangleVertexEdges {R r : ℝ} (hh : 0 < h) (hr : r ≤ h / 4) (hr' : r < 1)
    (hR : h + 1 ≤ R) {k a : Fin 4} {p : ℝ × ℝ} (hp : p ∈ rectangleClosedEdge h a)
    (hk : p ∈ rectangleCap h R r k) : a ∈ rectangleVertexEdges k := by
  have h0 := abs_le_dist_puncture 0 p
  have h1 := abs_le_dist_puncture h p
  obtain ⟨s, t⟩ := p
  simp only [sub_zero, abs_le, Prod.mk_zero_zero] at h0 h1
  fin_cases a <;> fin_cases k <;>
    simp only [rectangleClosedEdge, rectangleVertexEdges, rectangleCap, Fin.isValue,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mem_ofPred_eq, mem_closedBall,
      mem_prod, mem_singleton_iff, mem_univ, and_true, mem_Iic, mem_Icc, mem_Ici] at hp hk ⊢ <;>
    first
      | decide
      | (exfalso; linarith [h0.1.2, h0.2.1, h0.2.2, h1.1.2, h1.2.1, h1.2.2])

/-- A smooth cutoff at a puncture: zero outside radius `r`, one within `r / 2`. -/
theorem exists_puncture_cut (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ p, θ p ≠ 0 → dist p (0, c) ≤ r) ∧
      (∀ p, dist p (0, c) ≤ r / 2 → θ p = 1) ∧ ∀ p, θ p ∈ Icc (0 : ℝ) 1 := by
  have hab : r ^ 2 / 2 < r ^ 2 := half_lt_self (pow_pos hr _)
  refine ⟨fun p => profile (r ^ 2 / 2) (r ^ 2) (p.1 ^ 2 + (p.2 - c) ^ 2),
    (contDiff_profile _ _).comp ((contDiff_fst.pow 2).add
      ((contDiff_snd.sub contDiff_const).pow 2)), fun p hp => ?_, fun p hp => ?_,
    fun p => profile_mem_Icc _ _ _⟩
  · by_contra h'
    refine hp (profile_of_ge hab ?_)
    have h'' := not_le.1 h'
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero] at h''
    rcases lt_max_iff.1 h'' with h' | h' <;>
      nlinarith [sq_abs p.1, sq_abs (p.2 - c), sq_nonneg p.1, sq_nonneg (p.2 - c)]
  · obtain ⟨h1, h2⟩ := abs_le_dist_puncture c p
    exact profile_of_le hab (by
      nlinarith [sq_abs p.1, sq_abs (p.2 - c), abs_nonneg p.1, abs_nonneg (p.2 - c)])

/-- **Weights at the four vertices**: each supported in its neighbourhood and one well inside. -/
theorem exists_rectangleCuts {R r : ℝ} (hr : 0 < r) :
    ∃ θ : Fin 4 → ℝ × ℝ → ℝ, (∀ k, ContDiff ℝ ∞ (θ k)) ∧
      (∀ k p, θ k p ≠ 0 → p ∈ rectangleCap h R r k) ∧
      ∀ k p, p ∈ rectangleCap h (R + 1) (r / 2) k → θ k p = 1 := by
  obtain ⟨θy, hys, hy0, hy1, -⟩ := exists_puncture_cut 0 hr
  obtain ⟨θz, hzs, hz0, hz1, -⟩ := exists_puncture_cut h hr
  refine ⟨![fun p => GLUA.stepAfter R (-p.2), θy, θz, fun p => GLUA.stepAfter R p.2],
    fun k => ?_, fun k p => ?_, fun k p => ?_⟩ <;> fin_cases k
  exacts [(GLUA.contDiff_stepAfter _).comp contDiff_snd.neg, hys, hzs,
    (GLUA.contDiff_stepAfter _).comp contDiff_snd,
    fun hp => le_neg.1 (not_lt.1 fun hlt => hp (GLUA.stepAfter_eq_zero hlt.le)),
    fun hp => hy0 p hp, fun hp => hz0 p hp,
    fun hp => not_lt.1 fun hlt => hp (GLUA.stepAfter_eq_zero hlt.le),
    fun hp => GLUA.stepAfter_eq_one (le_neg.1 hp), fun hp => hy1 p hp, fun hp => hz1 p hp,
    fun hp => GLUA.stepAfter_eq_one hp]

omit [Fintype ι] in
/-- **Atlases along a rectangle exist**, with given charts at the vertices that flatten the two
sets there to given subspaces. -/
theorem exists_rectangleAtlas [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hh : 0 < h)
    {T : Fin 4 → Set X} {vert : Fin 4 → X} {g : ℝ × ℝ → X} (hg : ContinuousOn g strip)
    (hg₁ : g 0 = vert 1) (hg₂ : g (0, h) = vert 2)
    (hgT : ∀ a, ∀ p ∈ rectangleOpenEdge h a, g p ∈ T a)
    (hx : ∀ U ∈ 𝓝 (vert 0), ∃ M, ∀ p ∈ strip, p.2 ≤ -M → g p ∈ U)
    (hv : ∀ U ∈ 𝓝 (vert 3), ∃ M, ∀ p ∈ strip, M ≤ p.2 → g p ∈ U)
    (hflat : ∀ a, GLUB.IsFlattened (d := d) (T a))
    {e : Fin 4 → OpenPartialHomeomorph X (Fin d → ℂ)} (he : GLUA.AreSmoothCharts e)
    (hev : ∀ k, vert k ∈ (e k).source) {S : Fin 4 → Fin 4 → Submodule ℝ (Fin d → ℂ)}
    (hS : ∀ k, ∀ a ∈ rectangleVertexEdges k, ∀ z ∈ (e k).source, z ∈ T a ↔ e k z ∈ S k a) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → OpenPartialHomeomorph X (Fin d → ℂ))
      (w : ι ⊕ Fin 4 → ℝ × ℝ → ℝ) (C : ι ⊕ Fin 4 → Set (ℝ × ℝ)) (R ε : ℝ),
      IsRectangleAtlas h T g (Sum.elim c e) w C
        (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) R ε := by
  classical
  obtain ⟨Mv, hMv⟩ := hv _ ((e 3).open_source.mem_nhds (hev 3))
  obtain ⟨Mx, hMx⟩ := hx _ ((e 0).open_source.mem_nhds (hev 0))
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.1
    ((hg 0 ⟨by simp, mem_univ _⟩).preimage_mem_nhdsWithin
      ((e 1).open_source.mem_nhds (by rw [hg₁]; exact hev 1)))
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.1
    ((hg (0, h) ⟨by simp, mem_univ _⟩).preimage_mem_nhdsWithin
      ((e 2).open_source.mem_nhds (by rw [hg₂]; exact hev 2)))
  obtain ⟨R₁, hR₁h, hRv, hRx⟩ : ∃ R₁, h + 1 ≤ R₁ ∧ Mv ≤ R₁ ∧ Mx ≤ R₁ :=
    ⟨max (h + 1) (max Mv Mx), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨r, hr0, hr1, hrh, hrρ₁, hrρ₂⟩ : ∃ r, 0 < r ∧ r ≤ 1 / 2 ∧ r ≤ h / 4 ∧ r < ρ₁ ∧ r < ρ₂ := by
    have hm := lt_min hρ₁ (lt_min hρ₂ (lt_min one_pos hh))
    have h1 := min_le_left ρ₁ (min ρ₂ (min 1 h))
    have h2 := (min_le_right ρ₁ (min ρ₂ (min 1 h))).trans (min_le_left _ _)
    have h3 := (min_le_right ρ₁ (min ρ₂ (min 1 h))).trans (min_le_right _ _)
    exact ⟨min ρ₁ (min ρ₂ (min 1 h)) / 4, by linarith, by linarith [h3.trans (min_le_left _ _)],
      by linarith [h3.trans (min_le_right _ _)], by linarith, by linarith⟩
  have hsrc : ∀ k, ∀ p ∈ rectangleCap h R₁ r k, p ∈ strip → g p ∈ (e k).source := by
    intro k p hpk hp
    fin_cases k
    exacts [hMx p hp (le_trans (hpk : p.2 ≤ -R₁) (by linarith)),
      hball₁ ⟨lt_of_le_of_lt (hpk : dist p 0 ≤ r) hrρ₁, hp⟩,
      hball₂ ⟨lt_of_le_of_lt (hpk : dist p (0, h) ≤ r) hrρ₂, hp⟩,
      hMv p hp (hRv.trans hpk)]
  obtain ⟨θ, hθs, hθ0, hθ1⟩ := exists_rectangleCuts (h := h) (R := R₁) hr0
  -- the charts in the middle
  set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-(R₁ + 1)) (R₁ + 1)) \
    (ball 0 (r / 2) ∪ ball (0, h) (r / 2)) with hKdef
  set E : Fin 4 → Set (ℝ × ℝ) :=
    ![{1} ×ˢ univ, {0} ×ˢ Iic (-(r / 4)), {0} ×ˢ Icc (r / 4) (h - r / 4),
      {0} ×ˢ Ici (h + r / 4)] with hEdef
  have hEsub : ∀ a, E a ⊆ rectangleOpenEdge h a := by
    rintro a ⟨s, t⟩ hp
    fin_cases a <;> simp [E, rectangleOpenEdge] at hp ⊢ <;> grind
  obtain ⟨ι, _, c₀, w₀, hc₀, hw₀, hsum₀, hsrc₀, hedge₀⟩ := GLUA.exists_adapted_charts hg
    ((isCompact_Icc.prod isCompact_Icc).diff (isOpen_ball.union isOpen_ball) : IsCompact K)
    (fun p hp => ⟨hp.1.1, mem_univ _⟩) T E
    (fun a => by
      fin_cases a
      exacts [isClosed_singleton.prod isClosed_univ, isClosed_singleton.prod isClosed_Iic,
        isClosed_singleton.prod isClosed_Icc, isClosed_singleton.prod isClosed_Ici])
    (fun a b hab => by
      rw [disjoint_left]
      rintro ⟨s, t⟩ ha hb
      fin_cases a <;> fin_cases b <;> simp [E] at ha hb hab ⊢ <;> grind)
    (fun a q hq => hgT a q (hEsub a hq.2))
    (fun a z hz => by
      obtain ⟨φ, hφ, hzφ, hφT⟩ := hflat a z hz
      exact ⟨φ, hzφ, contMDiffOn_of_mem_maximalAtlas hφ,
        contMDiffOn_symm_of_mem_maximalAtlas hφ, hφT⟩)
  -- the middle does not count well inside a cap
  set Out : Set (ℝ × ℝ) := {p | p.2 ∈ Icc (-(R₁ + 1)) (R₁ + 1) ∧ r / 2 ≤ dist p 0 ∧
    r / 2 ≤ dist p (0, h)}
  have hin : ∀ p ∉ Out, ∃ k, p ∈ rectangleCap h (R₁ + 1) (r / 2) k := fun p hp => by
    simp only [Out, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hp
    rcases hp with (h' | h') | h' | h'
    exacts [⟨0, h'.le⟩, ⟨3, h'.le⟩, ⟨1, mem_closedBall.2 h'.le⟩, ⟨2, mem_closedBall.2 h'.le⟩]
  have hmono : ∀ k, rectangleCap h (R₁ + 1) (r / 2) k ⊆ rectangleCap h R₁ r k := fun k p hp => by
    have := hθ0 k p (by rw [hθ1 k p hp]; exact one_ne_zero)
    exact this
  have hsum : ∀ k, ∀ p ∈ rectangleCap h (R₁ + 1) (r / 2) k, ∑ j, θ j p = 1 := fun k p hp => by
    rw [Finset.sum_eq_single k (fun j _ hj => by_contra fun hne =>
      hj (eq_of_mem_rectangleCap hh hrh (by linarith) hR₁h (hθ0 j p hne) (hmono k hp))) (by simp)]
    exact hθ1 k p hp
  let w : ι ⊕ Fin 4 → ℝ × ℝ → ℝ := Sum.elim (fun i p => w₀ i p * (1 - ∑ j, θ j p)) θ
  let C : ι ⊕ Fin 4 → Set (ℝ × ℝ) :=
    Sum.elim (fun i => tsupport (w₀ i) ∩ Out) (rectangleCap h R₁ r)
  have hCcl : ∀ i, IsClosed (C i) := by
    rintro (i | k)
    · exact (isClosed_tsupport _).inter ((isClosed_Icc.preimage continuous_snd).inter
        ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
          (isClosed_le continuous_const (continuous_id.dist continuous_const))))
    · fin_cases k
      exacts [isClosed_le continuous_snd continuous_const, isClosed_closedBall,
        isClosed_closedBall, isClosed_le continuous_const continuous_snd]
  have hout : ∀ i p, w (Sum.inl i) p ≠ 0 → p ∈ Out := fun i p hp => by_contra fun h' => by
    obtain ⟨k, hk⟩ := hin p h'
    exact hp (mul_eq_zero_of_right _ (by rw [hsum k p hk, sub_self]))
  have hwC : ∀ i, tsupport (w i) ⊆ C i := by
    intro i
    refine closure_minimal (fun p hp => ?_) (hCcl i)
    rcases i with i | k
    exacts [⟨subset_tsupport _ (left_ne_zero_of_mul hp), hout i p hp⟩, hθ0 k p hp]
  refine ⟨ι, inferInstance, c₀, w, C, R₁ + 2, r / 4,
    { one_le_time := by linarith
      height_lt_time := by linarith
      eps_pos := by linarith
      eps_le := by linarith
      eps_le_height := by linarith
      smooth_charts := ?_
      contDiff_weight := ?_
      isClosed_support := hCcl
      tsupport_subset := hwC
      graph_mem := ?_
      sum_eq_one := fun p hp => ?_
      region := fun k p hp => ?_
      flattened := fun i a p hp hne => ?_ }⟩
  · rintro (i | k)
    exacts [hc₀ i, he k]
  · rintro (i | k)
    exacts [(hw₀ i).mul (contDiff_const.sub (ContDiff.sum fun j _ => hθs j)), hθs k]
  · rintro (i | k) p ⟨hpC, hp⟩
    exacts [hsrc₀ i p ⟨hpC.1, hp⟩, hsrc k p hpC hp]
  · rw [Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_mul]
    by_cases hK : p ∈ K
    · rw [hsum₀ p hK]; ring
    · obtain ⟨k, hk⟩ : ∃ k, p ∈ rectangleCap h (R₁ + 1) (r / 2) k := by
        by_cases hO : p ∈ Out
        · rcases not_not.1 (fun hb => hK ⟨⟨hp.1, hO.1⟩, hb⟩) with hb | hb
          exacts [⟨1, ball_subset_closedBall hb⟩, ⟨2, ball_subset_closedBall hb⟩]
        · exact hin p hO
      rw [hsum k p hk, sub_self, mul_zero, zero_add]
  · -- near a vertex
    obtain ⟨hp₂, hnot⟩ : p ∈ rectangleCap h (R₁ + 1) (r / 2) k ∧ p ∉ Out := by
      fin_cases k
      · have h' : p.2 ≤ -(R₁ + 2) := hp
        exact ⟨show p.2 ≤ -(R₁ + 1) by linarith, fun ho => by linarith [ho.1.1]⟩
      · have h' : dist p 0 ≤ r / 4 := hp
        exact ⟨show dist p 0 ≤ r / 2 by linarith, fun ho => by linarith [ho.2.1]⟩
      · have h' : dist p (0, h) ≤ r / 4 := hp
        exact ⟨show dist p (0, h) ≤ r / 2 by linarith, fun ho => by linarith [ho.2.2]⟩
      · have h' : R₁ + 2 ≤ p.2 := hp
        exact ⟨show R₁ + 1 ≤ p.2 by linarith, fun ho => by linarith [ho.1.2]⟩
    refine ⟨hθ1 k p hp₂, ?_⟩
    rintro (i | j)
    · exact ⟨fun h' => absurd h'.2 hnot, fun h' => by cases h'⟩
    · exact ⟨fun h' => congrArg Sum.inr (eq_of_mem_rectangleCap hh hrh (by linarith) hR₁h h' (hmono k hp₂)),
        fun h' => by cases h'; exact hmono _ hp₂⟩
  · rcases i with i | k
    · refine hedge₀ i a p ?_ (left_ne_zero_of_mul hne)
      obtain ⟨-, h0, h1⟩ := hout i p hne
      obtain ⟨s, t⟩ := p
      simp only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at h0 h1
      fin_cases a <;> simp [rectangleClosedEdge, E] at hp ⊢
      · exact hp
      · obtain ⟨rfl, ht⟩ := hp
        rw [abs_zero, abs_of_nonpos ht, max_eq_right (by linarith)] at h0
        exact ⟨rfl, by linarith⟩
      · obtain ⟨rfl, ht, ht'⟩ := hp
        rw [abs_zero, abs_of_nonneg ht, max_eq_right ht] at h0
        rw [abs_zero, abs_of_nonpos (sub_nonpos.2 ht'), max_eq_right (by linarith)] at h1
        exact ⟨rfl, by linarith, by linarith⟩
      · obtain ⟨rfl, ht⟩ := hp
        rw [abs_zero, abs_of_nonneg (sub_nonneg.2 ht), max_eq_right (sub_nonneg.2 ht)] at h1
        exact ⟨rfl, by linarith⟩
    · exact hS k a (mem_rectangleVertexEdges hh hrh (by linarith) hR₁h hp (hθ0 k p hne))

end FloerAnalysis
