/-
Charts and weights along a triangle.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiscCoordinates
import Canon.Lemmas.FloerAnalysis.GLUA.Flattened
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedMeasure
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart

/-!
# Atlases along a triangle

A map of the strip that is continuous, smooth off the origin, has limits at both ends and whose
three edges lie in three sets that charts flatten has finitely many charts with weights summing
to one, so that far out and near the origin only the chart at the vertex counts and a chart that
counts at a point of an edge flattens the set over it.  The vertices are numbered below, origin,
above; the edges right, lower left, upper left; the edge opposite a vertex misses it.

## Main definitions

* `FloerAnalysis.openEdge`, `FloerAnalysis.closedEdge`: the edges.
* `FloerAnalysis.oppositeEdge`: the edge that misses a vertex.
* `FloerAnalysis.vertexRegion`: the parts of the plane near the three vertices.
* `FloerAnalysis.IsTriangleAtlas`: charts and weights.

## Main results

* `FloerAnalysis.exists_triangleAtlas`: they exist.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

/-- The open edges of the triangle in the strip: right, lower left, upper left. -/
def openEdge : Fin 3 → Set (ℝ × ℝ) :=
  ![{1} ×ˢ univ, {0} ×ˢ Iio 0, {0} ×ˢ Ioi 0]

/-- The edges with the origin added to the two left ones. -/
def closedEdge : Fin 3 → Set (ℝ × ℝ) :=
  ![{1} ×ˢ univ, {0} ×ˢ Iic 0, {0} ×ˢ Ici 0]

/-- The edge that does not contain a vertex: upper left, right, lower left. -/
def oppositeEdge : Fin 3 → Fin 3 :=
  ![2, 0, 1]

/-- The parts of the plane near the vertices: low, near the origin, high. -/
def vertexRegion (R ε : ℝ) : Fin 3 → Set (ℝ × ℝ) :=
  ![{p | p.2 ≤ -R}, closedBall 0 ε, {p | R ≤ p.2}]

/-- The edges lie in the strip. -/
theorem closedEdge_subset (a : Fin 3) : closedEdge a ⊆ strip := by
  rintro ⟨s, t⟩ h
  refine ⟨?_, mem_univ _⟩
  fin_cases a <;> simp [closedEdge] at h <;> simp [h]

/-- An open edge lies in the closed one and avoids the origin. -/
theorem openEdge_subset (a : Fin 3) : openEdge a ⊆ closedEdge a ∩ triangleStrip := by
  intro p hp
  have hc : p ∈ closedEdge a := by
    obtain ⟨s, t⟩ := p
    fin_cases a <;> simp [openEdge, closedEdge] at hp ⊢ <;> grind
  refine ⟨hc, closedEdge_subset a hc, fun h0 => ?_⟩
  rw [mem_singleton_iff.1 h0] at hp
  fin_cases a <;> simp [openEdge] at hp

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {ι : Type}
  [Fintype ι]

/-- Charts `c` and weights `w`, supported in the closed sets `C`, along the map `g` of the strip:
the weights sum to one on the strip, within `R` and `ε` of a vertex only the last chart of that
vertex counts, and a chart that counts at a point of an edge flattens `T` over it to `S`. -/
structure IsTriangleAtlas (T : Fin 3 → Set X) (g : ℝ × ℝ → X)
    (c : ι ⊕ Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)) (w : ι ⊕ Fin 3 → ℝ × ℝ → ℝ)
    (C : ι ⊕ Fin 3 → Set (ℝ × ℝ)) (S : Fin 3 → ι ⊕ Fin 3 → Submodule ℝ (Fin d → ℂ))
    (R ε : ℝ) : Prop where
  one_le_time : 1 ≤ R
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 2
  smooth_charts : GLUA.AreSmoothCharts c
  contDiff_weight : ∀ i, ContDiff ℝ ∞ (w i)
  isClosed_support : ∀ i, IsClosed (C i)
  tsupport_subset : ∀ i, tsupport (w i) ⊆ C i
  graph_mem : ∀ i, ∀ p ∈ C i ∩ strip, g p ∈ (c i).source
  sum_eq_one : ∀ p ∈ strip, ∑ i, w i p = 1
  region : ∀ k, ∀ p ∈ vertexRegion R ε k,
    w (Sum.inr k) p = 1 ∧ ∀ i, p ∈ C i ↔ i = Sum.inr k
  flattened : ∀ i a, ∀ p ∈ closedEdge a, w i p ≠ 0 →
    ∀ z ∈ (c i).source, z ∈ T a ↔ c i z ∈ S a i

omit [ChartedSpace (Fin d → ℂ) X] in
/-- Near a vertex the weights of the other charts vanish. -/
theorem IsTriangleAtlas.weight_eq_zero {T : Fin 3 → Set X} {g : ℝ × ℝ → X}
    {c : ι ⊕ Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)} {w : ι ⊕ Fin 3 → ℝ × ℝ → ℝ}
    {C : ι ⊕ Fin 3 → Set (ℝ × ℝ)} {S : Fin 3 → ι ⊕ Fin 3 → Submodule ℝ (Fin d → ℂ)} {R ε : ℝ}
    [ChartedSpace (Fin d → ℂ) X] (h : IsTriangleAtlas T g c w C S R ε) {k : Fin 3} {p : ℝ × ℝ}
    (hp : p ∈ vertexRegion R ε k) {i : ι ⊕ Fin 3} (hi : i ≠ Sum.inr k) : w i p = 0 :=
  by_contra fun hne =>
    hi (((h.region k p hp).2 i).1 (h.tsupport_subset i (subset_tsupport _ hne)))

omit [Fintype ι] in
/-- **Atlases along a triangle exist**, with given charts at the vertices that flatten the two
sets there to given subspaces. -/
theorem exists_triangleAtlas [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {T : Fin 3 → Set X}
    {vert : Fin 3 → X} {g : ℝ × ℝ → X} (hg : ContinuousOn g strip) (hg₀ : g 0 = vert 1)
    (hgT : ∀ a, ∀ p ∈ openEdge a, g p ∈ T a)
    (hx : ∀ U ∈ 𝓝 (vert 0), ∃ M, ∀ p ∈ strip, p.2 ≤ -M → g p ∈ U)
    (hv : ∀ U ∈ 𝓝 (vert 2), ∃ M, ∀ p ∈ strip, M ≤ p.2 → g p ∈ U)
    (hflat : ∀ a, GLUB.IsFlattened (d := d) (T a))
    {e : Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)} (he : GLUA.AreSmoothCharts e)
    (hev : ∀ k, vert k ∈ (e k).source) {S : Fin 3 → Fin 3 → Submodule ℝ (Fin d → ℂ)}
    (hS : ∀ k a, a ≠ oppositeEdge k → ∀ z ∈ (e k).source, z ∈ T a ↔ e k z ∈ S k a) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → OpenPartialHomeomorph X (Fin d → ℂ))
      (w : ι ⊕ Fin 3 → ℝ × ℝ → ℝ) (C : ι ⊕ Fin 3 → Set (ℝ × ℝ)) (R ε : ℝ),
      IsTriangleAtlas T g (Sum.elim c e) w C
        (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) R ε := by
  classical
  obtain ⟨Mv, hMv⟩ := hv _ ((e 2).open_source.mem_nhds (hev 2))
  obtain ⟨Mx, hMx⟩ := hx _ ((e 0).open_source.mem_nhds (hev 0))
  set R₁ : ℝ := max 1 (max Mv Mx) with hR₁
  have hR₁1 : 1 ≤ R₁ := le_max_left _ _
  have hMv' : Mv ≤ R₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hMx' : Mx ≤ R₁ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hg 0 ⟨by simp, mem_univ _⟩).preimage_mem_nhdsWithin
      ((e 1).open_source.mem_nhds (by rw [hg₀]; exact hev 1)))
  set r : ℝ := min (ρ / 2) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (half_pos hρ) (by norm_num)
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  have hry : ∀ p ∈ strip, ‖p‖ ≤ r → g p ∈ (e 1).source := fun p hp hn =>
    hball ⟨mem_ball_zero_iff.2 (by linarith [min_le_left (ρ / 2) (1 / 2 : ℝ)]), hp⟩
  -- the charts in the middle
  set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-(R₁ + 2)) (R₁ + 2)) \ ball 0 (r / 2) with hKdef
  set E : Fin 3 → Set (ℝ × ℝ) :=
    ![{1} ×ˢ univ, {0} ×ˢ Iic (-(r / 4)), {0} ×ˢ Ici (r / 4)] with hEdef
  have hEsub : ∀ a, E a ⊆ openEdge a := by
    rintro a ⟨s, t⟩ hp
    fin_cases a <;> simp [E, openEdge] at hp ⊢ <;> grind
  obtain ⟨ι, _, c₀, w₀, hc₀, hw₀, hsum₀, hsrc₀, hedge₀⟩ := GLUA.exists_adapted_charts hg
    ((isCompact_Icc.prod isCompact_Icc).diff isOpen_ball : IsCompact K)
    (fun p hp => ⟨hp.1.1, mem_univ _⟩) T E
    (fun a => by
      fin_cases a <;>
        simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        exact isClosed_singleton.prod (by first | exact isClosed_univ | exact isClosed_Iic |
          exact isClosed_Ici))
    (fun a b hab => by
      rw [disjoint_left]
      rintro ⟨s, t⟩ ha hb
      fin_cases a <;> fin_cases b <;> simp [E] at ha hb hab ⊢ <;> grind)
    (fun a q hq => hgT a q (hEsub a hq.2))
    (fun a z hz => by
      obtain ⟨φ, hφ, hzφ, hφT⟩ := hflat a z hz
      exact ⟨φ, hzφ, contMDiffOn_of_mem_maximalAtlas hφ,
        contMDiffOn_symm_of_mem_maximalAtlas hφ, hφT⟩)
  -- the weights at the vertices
  let θx : ℝ × ℝ → ℝ := fun p => GLUA.stepAfter (R₁ + 1) (-p.2)
  let θv : ℝ × ℝ → ℝ := fun p => GLUA.stepAfter (R₁ + 1) p.2
  let θy : ℝ × ℝ → ℝ := fun p => profile (r ^ 2 / 2) (r ^ 2) (p.1 ^ 2 + p.2 ^ 2)
  let w : ι ⊕ Fin 3 → ℝ × ℝ → ℝ :=
    Sum.elim (fun i p => w₀ i p * (1 - θx p - θy p - θv p)) ![θx, θy, θv]
  let C : ι ⊕ Fin 3 → Set (ℝ × ℝ) := Sum.elim
    (fun i => tsupport (w₀ i) ∩ {p | |p.2| ≤ R₁ + 2 ∧ r ^ 2 / 2 ≤ p.1 ^ 2 + p.2 ^ 2})
    ![{p | p.2 ≤ -(R₁ + 1)}, closedBall 0 r, {p | R₁ + 1 ≤ p.2}]
  have hab : r ^ 2 / 2 < r ^ 2 := by nlinarith
  have hθx : ∀ p : ℝ × ℝ, (-(R₁ + 1) ≤ p.2 → θx p = 0) ∧ (p.2 ≤ -(R₁ + 2) → θx p = 1) :=
    fun p => ⟨fun h => GLUA.stepAfter_eq_zero (by linarith),
      fun h => GLUA.stepAfter_eq_one (by linarith)⟩
  have hθv : ∀ p : ℝ × ℝ, (p.2 ≤ R₁ + 1 → θv p = 0) ∧ (R₁ + 2 ≤ p.2 → θv p = 1) :=
    fun p => ⟨GLUA.stepAfter_eq_zero, fun h => GLUA.stepAfter_eq_one (by linarith)⟩
  have hnorm : ∀ p : ℝ × ℝ, |p.1| ≤ ‖p‖ ∧ |p.2| ≤ ‖p‖ := fun p =>
    ⟨norm_fst_le p, norm_snd_le p⟩
  have hθy : ∀ p : ℝ × ℝ, (r ≤ ‖p‖ → θy p = 0) ∧ (‖p‖ ≤ r / 2 → θy p = 1) := fun p => by
    refine ⟨fun h => profile_of_ge hab ?_, fun h => profile_of_le hab ?_⟩
    · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
      rcases le_max_iff.1 h with h | h <;>
        nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg p.1, sq_nonneg p.2]
    · obtain ⟨h1, h2⟩ := hnorm p
      nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]
  have hsupp : ∀ p : ℝ × ℝ,
      (θx p ≠ 0 → p.2 < -(R₁ + 1)) ∧ (θy p ≠ 0 → ‖p‖ < r) ∧ (θv p ≠ 0 → R₁ + 1 < p.2) :=
    fun p => ⟨fun h => not_le.1 fun h' => h ((hθx p).1 h'),
      fun h => not_le.1 fun h' => h ((hθy p).1 h'),
      fun h => not_le.1 fun h' => h ((hθv p).1 h')⟩
  have hθs : ContDiff ℝ ∞ θx ∧ ContDiff ℝ ∞ θy ∧ ContDiff ℝ ∞ θv :=
    ⟨(GLUA.contDiff_stepAfter _).comp contDiff_snd.neg,
      (contDiff_profile _ _).comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)),
      (GLUA.contDiff_stepAfter _).comp contDiff_snd⟩
  have hCcl : ∀ i, IsClosed (C i) := by
    rintro (i | k)
    · exact (isClosed_tsupport _).inter ((isClosed_le continuous_snd.abs continuous_const).inter
        (isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))))
    · fin_cases k
      exacts [isClosed_le continuous_snd continuous_const, isClosed_closedBall,
        isClosed_le continuous_const continuous_snd]
  have hwC : ∀ i, tsupport (w i) ⊆ C i := by
    intro i
    refine closure_minimal (fun p hp => ?_) (hCcl i)
    rcases i with i | k
    · have hne : 1 - θx p - θy p - θv p ≠ 0 := right_ne_zero_of_mul hp
      refine ⟨subset_tsupport _ (left_ne_zero_of_mul hp), ?_, ?_⟩
      · by_contra h
        apply hne
        have h0 := (hθy p).1 (by linarith [(hnorm p).2, not_le.1 h])
        rcases lt_abs.1 (not_le.1 h) with h' | h'
        · rw [(hθv p).2 h'.le, (hθx p).1 (by linarith), h0]; ring
        · rw [(hθx p).2 (by linarith), (hθv p).1 (by linarith), h0]; ring
      · by_contra h
        apply hne
        have hsq := not_le.1 h
        have ht : |p.2| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.1]) zero_le_one
        rw [abs_lt] at ht
        rw [show θy p = 1 from profile_of_le hab hsq.le, (hθx p).1 (by linarith),
          (hθv p).1 (by linarith)]
        ring
    · fin_cases k
      exacts [((hsupp p).1 hp).le, mem_closedBall_zero_iff.2 ((hsupp p).2.1 hp).le,
        ((hsupp p).2.2 hp).le]
  refine ⟨ι, inferInstance, c₀, w, C, R₁ + 3, r / 4,
    { one_le_time := by linarith
      eps_pos := by linarith
      eps_le := by linarith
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
    · exact (hw₀ i).mul (((contDiff_const.sub hθs.1).sub hθs.2.1).sub hθs.2.2)
    · fin_cases k
      exacts [hθs.1, hθs.2.1, hθs.2.2]
  · rintro (i | k) p ⟨hpC, hp⟩
    · exact hsrc₀ i p ⟨hpC.1, hp⟩
    · fin_cases k
      exacts [hMx p hp (le_trans (hpC : p.2 ≤ -(R₁ + 1)) (by linarith)),
        hry p hp (mem_closedBall_zero_iff.1 hpC),
        hMv p hp (le_trans (by linarith) (hpC : R₁ + 1 ≤ p.2))]
  · rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    simp only [w, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    by_cases hK : p ∈ K
    · rw [hsum₀ p hK]; ring
    · have h1 : 1 - θx p - θy p - θv p = 0 := by
        by_cases ht : |p.2| ≤ R₁ + 2
        · have hn : ‖p‖ < r / 2 := by
            by_contra hn
            exact hK ⟨⟨hp.1, abs_le.1 ht⟩, fun hb => hn (mem_ball_zero_iff.1 hb)⟩
          have ht' := abs_le.1 ((hnorm p).2.trans hn.le)
          rw [(hθy p).2 hn.le, (hθx p).1 (by linarith), (hθv p).1 (by linarith)]
          ring
        · have h0 := (hθy p).1 (by linarith [(hnorm p).2, not_le.1 ht])
          rcases lt_abs.1 (not_le.1 ht) with h' | h'
          · rw [(hθv p).2 h'.le, (hθx p).1 (by linarith), h0]; ring
          · rw [(hθx p).2 (by linarith), (hθv p).1 (by linarith), h0]; ring
      rw [h1, mul_zero, zero_add]
      linarith
  · fin_cases k
    · have hp' : p.2 ≤ -(R₁ + 3) := hp
      refine ⟨(hθx p).2 (by linarith), fun i => ?_⟩
      rcases i with i | j
      · refine ⟨fun h => ?_, fun h => by cases h⟩
        have h2 : |p.2| ≤ R₁ + 2 := h.2.1
        linarith [abs_le.1 h2]
      · fin_cases j <;> simp [C]
        · linarith
        · linarith [(abs_le.1 ((hnorm p).2)).1]
        · linarith
    · have hp' : ‖p‖ ≤ r / 4 := mem_closedBall_zero_iff.1 hp
      have ht := abs_le.1 ((hnorm p).2.trans hp')
      refine ⟨(hθy p).2 (by linarith), fun i => ?_⟩
      rcases i with i | j
      · refine ⟨fun h => ?_, fun h => by cases h⟩
        have h2 : r ^ 2 / 2 ≤ p.1 ^ 2 + p.2 ^ 2 := h.2.2
        obtain ⟨ha, hb⟩ := hnorm p
        nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]
      · fin_cases j <;> simp [C] <;> linarith
    · have hp' : R₁ + 3 ≤ p.2 := hp
      refine ⟨(hθv p).2 (by linarith), fun i => ?_⟩
      rcases i with i | j
      · refine ⟨fun h => ?_, fun h => by cases h⟩
        have h2 : |p.2| ≤ R₁ + 2 := h.2.1
        linarith [abs_le.1 h2]
      · fin_cases j <;> simp [C]
        · linarith
        · linarith [(abs_le.1 ((hnorm p).2)).2]
        · linarith
  · rcases i with i | k
    · refine hedge₀ i a p ?_ (left_ne_zero_of_mul hne)
      -- the cutoff leaves the neighbourhood of the origin to the chart there
      have hout : r / 2 < ‖p‖ := by
        by_contra h
        have hle := not_lt.1 h
        have ht := abs_le.1 ((hnorm p).2.trans hle)
        refine right_ne_zero_of_mul hne ?_
        rw [(hθy p).2 hle, (hθx p).1 (by linarith), (hθv p).1 (by linarith)]
        ring
      obtain ⟨s, t⟩ := p
      fin_cases a <;> simp [closedEdge, E, Prod.norm_def] at hp hout ⊢
      · exact hp
      · obtain ⟨rfl, ht⟩ := hp
        simp [abs_of_nonpos ht] at hout
        exact ⟨rfl, by rcases hout with h | h <;> linarith⟩
      · obtain ⟨rfl, ht⟩ := hp
        simp [abs_of_nonneg ht] at hout
        exact ⟨rfl, by rcases hout with h | h <;> linarith⟩
    · refine hS k a fun hopp => hne ?_
      subst hopp
      obtain ⟨s, t⟩ := p
      fin_cases k <;> simp [closedEdge, oppositeEdge] at hp
      · exact (hθx (s, t)).1 (show -(R₁ + 1) ≤ t by linarith)
      · refine (hθy (s, t)).1 (le_trans ?_ (norm_fst_le ((s, t) : ℝ × ℝ)))
        rw [hp]
        norm_num
        linarith
      · exact (hθv (s, t)).1 (show t ≤ R₁ + 1 by linarith)

end FloerAnalysis
