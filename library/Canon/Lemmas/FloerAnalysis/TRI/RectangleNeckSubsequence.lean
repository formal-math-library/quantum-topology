/-
The limit triangles and the five chains of plumbed rectangles of growing height.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSubsequence

/-!
# Rectangles of growing height converge to two triangles

Holomorphic rectangles of plumbed families with bounded energy, little of it on small squares,
and heights tending to infinity have a subsequence that converges on compact sets to a
holomorphic triangle of the first family and, moved back to the second middle vertex, to one of
the second family, and breaks into chains of strips at the four vertices and in the neck between
the triangles (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_neck_chains`: the subsequence.
* `FloerAnalysis.MultiAnalyticData.hasSmallRectangleSquares_of_neck`: small squares carry little
  without winding about the basepoints.
-/

open Bundle Set Filter Metric MeasureTheory Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

open CornerBreaking
open FamilySpace (Family)

/-- The translations keep the vertices `±i` and carry `-1` to the vertex of the height. -/
theorem diskShift_endVertex (c : ℝ) :
    diskShift c (endVertex 1 (-1) (Or.inr rfl)) = endVertex 1 (-1) (Or.inr rfl) ∧
      diskShift c (endVertex 1 1 (Or.inl rfl)) = endVertex 1 1 (Or.inl rfl) ∧
      diskShift c (endVertex circleNegI (-1) (Or.inr rfl)) = heightPoint c := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · rw [coe_diskShift_eq_stripShift]
    simp [endVertex, stripShift_neg_I]
  · rw [coe_diskShift_eq_stripShift]
    simp [endVertex, stripShift_I]
  · rw [← heightPoint_zero, diskShift_heightPoint, zero_add]

/-- Without a translation the form at a vertex is the turned chart moved to it. -/
theorem vertexForm_zero {X : Type*} (c : ℝ) (f : ℂ → X) :
    vertexForm c 0 f = fun p => f (stripShift c (discChart (-I) (p.1 + p.2 * I))) :=
  funext fun _ => congrArg f (vertexChart_zero _ _)

/-- The time of a point of the strip. -/
theorem im_stripInv_discChart_one {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    (stripInv (discChart 1 (p.1 + p.2 * I))).im = p.2 := by
  rw [discChart, one_mul, stripInv_stripMap (re_coord_mem hp), im_coord]

/-- Small squares in the chart of the strip moved by `c n`. -/
theorem HasSmallRectangleSquares.strip_shift {X : Type*} [TopologicalSpace X] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W} {h δ : ℕ → ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} (hsq : HasSmallRectangleSquares e h δ u) (c : ℕ → ℝ)
    {V : ℕ → Set (ℝ × ℝ)} (hV : ∀ n, ∀ p ∈ V n, p + (0, c n) ∈ rectangleTimes (h n)) :
    HasSmallSquares e V
      fun n p => diskExtension (u n) (stripShift (c n) (discChart 1 (p.1 + p.2 * I))) :=
  ((hsq.strip.translate c).mono hV).congr fun n _ hp =>
    congrArg (diskExtension (u n)) (stripShift_discChart_one (c n) hp)

/-- The charts send the open strip into the open disc. -/
theorem discChart_mem_ball (r : Circle) {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    discChart r (p.1 + p.2 * I) ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (norm_discChart_lt (Circle.norm_coe r) (by rw [re_coord]; exact hp.1))

/-- Pointwise convergence off the vertices, read in a chart. -/
theorem tendsto_cornerForm_of_tendsto {X : Type*} [TopologicalSpace X]
    {g : ℕ → C(closedBall (0 : ℂ) 1, X)} {f : ℂ → X}
    (hf : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices →
      Tendsto (fun n => g n z) atTop (𝓝 (f z)))
    (r : Circle) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hv : discChart r (p.1 + p.2 * I) ∉ triangleVertices) :
    Tendsto (fun n => cornerForm (r : ℂ) (diskExtension (g n)) p) atTop
      (𝓝 (cornerForm (r : ℂ) f p)) := by
  have hz := mem_closedBall_zero_iff.2
    (norm_discChart_le (Circle.norm_coe r) (re_coord_mem hp))
  refine (hf ⟨_, hz⟩ hv).congr fun n => ?_
  rw [cornerForm, StripDisc.diskExtension_apply hz]

/-- Off the time zero the strip avoids the vertices, and so does the chart at `-1` below it. -/
theorem discChart_notMem_of_time {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    (p.2 ≠ 0 → discChart (1 : Circle) (p.1 + p.2 * I) ∉ triangleVertices) ∧
      (p.2 < 0 → discChart circleNegI (p.1 + p.2 * I) ∉ triangleVertices) := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [Circle.coe_one, discChart, one_mul]
    exact stripMap_notMem_vertices (re_coord_mem hp) fun e0 =>
      h0 (by simpa using congrArg Complex.im e0)
  · rw [show ((circleNegI : Circle) : ℂ) = -I by simp [circleNegI]]
    exact discChart_notMem_vertices (re_coord_mem hp) (by rw [im_coord]; exact h0)

/-- The left edge in the coordinates of the two middle vertices. -/
theorem IsHolomorphicRectangle.left_edges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {Ta Tb Tc Td : Set X} {h : ℝ}
    {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : ℂ → X}
    (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f) (t : ℝ) :
    ((t < 0 → t + 0 ≠ 0 ∧ t + 0 ≠ h ∧ f (stripMap (((t + 0 : ℝ) : ℂ) * I)) ∈ Tb) ∧
      (0 < t → t < h → t + 0 ≠ 0 ∧ t + 0 ≠ h ∧ f (stripMap (((t + 0 : ℝ) : ℂ) * I)) ∈ Tc)) ∧
    (0 < t → t + h ≠ 0 ∧ t + h ≠ h ∧ f (stripMap (((t + h : ℝ) : ℂ) * I)) ∈ Td) ∧
      (-h < t → t < 0 → t + h ≠ 0 ∧ t + h ≠ h ∧ f (stripMap (((t + h : ℝ) : ℂ) * I)) ∈ Tc) := by
  have h0 := hf.height_nonneg
  rw [add_zero]
  exact ⟨⟨fun ht => ⟨ht.ne, (ht.trans_le h0).ne, hf.edge_lower t ht.le⟩,
      fun ht ht' => ⟨ht.ne', ht'.ne, hf.edge_middle t ht.le ht'.le⟩⟩,
    fun ht => ⟨(by linarith : 0 < t + h).ne', (by linarith : h < t + h).ne',
      hf.edge_upper _ (by linarith)⟩,
    fun ht ht' => ⟨(by linarith : 0 < t + h).ne', (by linarith : t + h < h).ne,
      hf.edge_middle _ (by linarith) (by linarith)⟩⟩

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {P : Fin 4 → D.PathOn}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {Pm : D.PathOn}
  (hPm : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Pm) {T : ℝ}
  {F₁ F₂ : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (P 0) (P 1) Pm T F₁)
  (hF₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric Pm (P 2) (P 3) T F₂)
  {h : ℕ → ℝ} (hbig : ∀ n, 2 * |T| + 10 ≤ h n)
  {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

include hP hPm hF₁ hF₂ hbig hu he in
/-- Taming, the structures in the two moved coordinates, and bounds on the Dirichlet integrals. -/
theorem exists_neck_estimates (hij : i ≠ j)
    (hJ : ∀ n z, (h n, z) ∈ rectangleDomain → J n z = rectangleFamily (h n / 2) F₁ F₂ z)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) :
    ∃ C A' : ℝ, 0 ≤ C ∧
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1, IsTamedField Δ.metric G Δ.nearDiagonal C (J n z) ∧
        ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J n z x a = I • a) ∧
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1, (stripInv z).im < h n - T → J n (stripShift 0 z) = F₁ z) ∧
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1, T - h n < (stripInv z).im →
        J n (stripShift (h n) z) = F₂ z) ∧
      (∀ c n, dirichletIntegral (e ∘ fun p : ℝ × ℝ => diskExtension (u n)
        (stripShift c (discChart (1 : Circle) (p.1 + p.2 * I)))) univ ≤ ENNReal.ofReal A') ∧
      ∀ c n, dirichletIntegral (e ∘ fun p : ℝ × ℝ => diskExtension (u n)
        (stripShift c (discChart circleNegI (p.1 + p.2 * I)))) univ ≤ ENNReal.ofReal A' := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  have hT : T ≤ |T| := le_abs_self T
  have h0 : 0 ≤ |T| := abs_nonneg T
  have hdom : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, (h n, z) ∈ rectangleDomain := fun n z hz =>
    ⟨by linarith [hbig n], ball_subset_closedBall hz,
      disjoint_left.1 (disjoint_ball_rectangleCorners _) hz⟩
  have hplumb := isPlumbable_firstPair hF₁ hF₂
  have hagree₁ : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, (stripInv z).im < h n - T →
      J n (stripShift 0 z) = F₁ z := fun n z hz ht => by
    rw [stripShift_zero, hJ n z (hdom n z hz),
      rectangleFamily_eq_left (by linarith [hbig n]) hplumb (hdom n z hz) ht]
  have hagree₂ : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, T - h n < (stripInv z).im →
      J n (stripShift (h n) z) = F₂ z := fun n z hz ht => by
    have hz' : stripShift (h n) z ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 (norm_stripShift_lt _ (mem_ball_zero_iff.1 hz))
    rw [hJ n _ (hdom n _ hz'), rectangleFamily_eq_right (by linarith [hbig n]) hplumb
      (mem_ball_zero_iff.1 hz).le (hdom n _ hz') ht]
  -- taming
  obtain ⟨K₁, hK₁⟩ := hF₁.exists_isTamedField (G := G) hg (hP 0) (hP 1) hPm hV hdiag
  obtain ⟨K₂, hK₂⟩ := hF₂.exists_isTamedField (G := G) hg hPm (hP 2) (hP 3) hV hdiag
  have htame : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      IsTamedField Δ.metric G Δ.nearDiagonal ((K₁ + K₂ : ℝ≥0) : ℝ) (J n z) ∧
        ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J n z x a = I • a := fun n z hz => by
    rw [hJ n z (hdom n z hz)]
    exact rectangleFamily_induction (q := (h n, z)) (T := T)
      (p := fun L => IsTamedField Δ.metric G Δ.nearDiagonal ((K₁ + K₂ : ℝ≥0) : ℝ) L ∧
        ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, L x a = I • a)
      (show T < h n / 2 by linarith [hbig n])
      (fun ζ hζ => ⟨(hK₁ ζ hζ).mono (by exact_mod_cast le_self_add),
        (hF₁.2.1 ζ hζ).1.2.2.1 0 (left_mem_Icc.2 zero_le_one)⟩)
      (fun ζ hζ => ⟨(hK₂ ζ hζ).mono (by exact_mod_cast le_add_self),
        (hF₂.2.1 ζ hζ).1.2.2.1 0 (left_mem_Icc.2 zero_le_one)⟩) (hdom n z hz)
  have hC : (0 : ℝ) ≤ ((K₁ + K₂ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  -- Dirichlet integrals
  obtain ⟨B₁, hB₁⟩ := exists_forall_dirichletIntegral_cornerForm_le G (he i j hij).contMDiff
  obtain ⟨B₂, hB₂⟩ := exists_forall_dirichletIntegral_vertexForm_le G (he i j hij).contMDiff
  set A' : ℝ := (((B₁ + B₂) * A : ℝ≥0) : ℝ) with hA'
  have hsm : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension (u n)) (ball 0 1) :=
    fun n => (hu n).smooth.mono fun z hz =>
      ⟨ball_subset_closedBall hz, disjoint_left.1 (disjoint_ball_rectangleCorners _) hz⟩
  have hen₁ : ∀ c n, dirichletIntegral (e ∘ fun p : ℝ × ℝ => diskExtension (u n)
      (stripShift c (discChart (1 : Circle) (p.1 + p.2 * I)))) univ ≤ ENNReal.ofReal A' := by
    intro c n
    rw [dirichletIntegral_congr (g := fun z => (e ∘ cornerForm 1 (diskExtension (u n)))
      (z.1, z.2 + c)) (fun p hp => ?_) MeasurableSet.univ]
    · refine ((le_of_eq (dirichletIntegral_shift _ c univ)).trans
        (lintegral_mono_set (prod_mono subset_rfl (subset_univ _)))).trans ?_
      refine (le_trans (le_of_eq ?_) (hB₁ 1 (u n) (hsm n))).trans ?_
      · rw [Circle.coe_one]
        rfl
      rw [hA', ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_add]
      gcongr
      · exact le_self_add
      · exact hA n
    · simp only [Function.comp_apply, cornerForm, Circle.coe_one]
      rw [stripShift_discChart_one c ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩]
      simp
  have hen₂ : ∀ c n, dirichletIntegral (e ∘ fun p : ℝ × ℝ => diskExtension (u n)
      (stripShift c (discChart circleNegI (p.1 + p.2 * I)))) univ ≤ ENNReal.ofReal A' := by
    intro c n
    refine le_trans (le_of_eq ?_) ((hB₂ c 0 (u n) (hsm n)).trans ?_)
    · rw [vertexForm_zero, show (circleNegI : ℂ) = -I by simp [circleNegI]]
    rw [hA', ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_add]
    gcongr
    · exact le_add_self
    · exact hA n
  exact ⟨_, A', hC, htame, hagree₁, hagree₂, hen₁, hen₂⟩

variable (hagree₁ : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, (stripInv z).im < h n - T →
    J n (stripShift 0 z) = F₁ z)
  (hagree₂ : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, T - h n < (stripInv z).im →
    J n (stripShift (h n) z) = F₂ z)
  {A' : ℝ}
  (hen₁ : ∀ c n, dirichletIntegral (e ∘ fun p : ℝ × ℝ => diskExtension (u n)
    (stripShift c (discChart (1 : Circle) (p.1 + p.2 * I)))) univ ≤ ENNReal.ofReal A')
  (hen₂ : ∀ c n, dirichletIntegral (e ∘ fun p : ℝ × ℝ => diskExtension (u n)
    (stripShift c (discChart circleNegI (p.1 + p.2 * I)))) univ ≤ ENNReal.ofReal A')
  (hsq : HasSmallRectangleSquares e h (fun _ => 0) u)

include hP hF₁ hF₂ hbig hu he hagree₁ hagree₂ hen₁ hen₂ hsq in
/-- The ends at the four vertices. -/
theorem isBoundedEnd_neck_vertices (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e
        {p | |T| + 3 < -1 * p.2} (-1) (|T| + 3 + 2) A' (fun _ p => P 0 p.1) (fun p => P 0 p.1)
        (P 0) (fun n => cornerForm ((1 : Circle) : ℂ)
          (diskExtension ((u n).comp (diskShift 0)))) ∧
      IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e
        {p | |T| + 3 < -1 * p.2} (-1) (|T| + 3 + 2) A' (fun _ p => P 1 p.1) (fun p => P 1 p.1)
        (P 1) (fun n => cornerForm (circleNegI : ℂ)
          (diskExtension ((u n).comp (diskShift 0)))) ∧
      IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve o)) (torus (range ∘ D.curve l)) e
        {p | |T| + 3 < -1 * p.2} (-1) (|T| + 3 + 2) A' (fun _ p => P 2 p.1) (fun p => P 2 p.1)
        (P 2) (fun n => cornerForm (circleNegI : ℂ)
          (diskExtension ((u n).comp (diskShift (h n))))) ∧
      IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) e
        {p | |T| + 3 < 1 * p.2} 1 (|T| + 3 + 2) A' (fun _ p => P 3 p.1) (fun p => P 3 p.1)
        (P 3) (fun n => cornerForm ((1 : Circle) : ℂ)
          (diskExtension ((u n).comp (diskShift (h n))))) := by
  intro inst
  set T' : ℝ := |T| + 3 with hT'def
  have hT' : 3 ≤ T' ∧ T + 3 ≤ T' ∧ -T + 3 ≤ T' :=
    ⟨by linarith [abs_nonneg T], by linarith [le_abs_self T], by linarith [neg_abs_le T]⟩
  have hb : ∀ n, 2 * T' + 4 ≤ h n := fun n => by linarith [hbig n]
  have hIcc : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  -- the ends
  have hopen : ∀ σ : ℝ, IsOpen {p : ℝ × ℝ | T' < σ * p.2} := fun σ =>
    isOpen_lt continuous_const (continuous_const.mul continuous_snd)
  have hE₁ := Δ.isBoundedEnd_shift he (J := J) (u := u) (c₀ := i) (c₁ := j) hij (σ := -1)
    (Or.inr rfl) (r := 1) (T := T') (s := fun _ => 0) (Q := P 0) (A := A')
    (by simpa only [Circle.coe_one] using hsq.strip_shift (fun _ => 0)
          (V := fun _ => {p | T' < -1 * p.2}) fun n p hp => Or.inr ⟨by
            have : T' < -1 * p.2 := hp
            simp; linarith, by
            have : T' < -1 * p.2 := hp
            simp; linarith [hb n]⟩)
    (hP 0)
    (fun n => by
      simpa only [Circle.coe_one] using (hu n).isStripSolution_shift 0 (hopen (-1))
        fun t ht => ((hu n).left_edges t).1.1 (by linarith [show T' < -1 * t from ht]))
    (fun n p hp => by
      have ht : T' < -1 * p.2 := hp.1
      rw [hagree₁ n _ (discChart_mem_ball 1 hp.2) (by
        rw [Circle.coe_one, im_stripInv_discChart_one (hIcc hp.2)];
          linarith [hb n]), Circle.coe_one]
      exact (Δ.eq_path_of_mem_ends hF₁ (hIcc hp.2)).1 (by linarith) (by linarith))
    (fun n => hen₁ 0 n)
  have hE₄ := Δ.isBoundedEnd_shift he (J := J) (u := u) (c₀ := i) (c₁ := o) hio (σ := 1)
    (Or.inl rfl) (r := 1) (T := T') (s := h) (Q := P 3) (A := A')
    (by simpa only [Circle.coe_one] using hsq.strip_shift h
          (V := fun _ => {p | T' < 1 * p.2}) fun n p hp => Or.inr ⟨by
            have : T' < 1 * p.2 := hp
            simp; linarith [hb n], by
            have : T' < 1 * p.2 := hp
            simp; linarith⟩)
    (hP 3)
    (fun n => by
      simpa only [Circle.coe_one] using (hu n).isStripSolution_shift (h n) (hopen 1)
        fun t ht => ((hu n).left_edges t).2.1 (by linarith [show T' < 1 * t from ht]))
    (fun n p hp => by
      have ht : T' < 1 * p.2 := hp.1
      rw [hagree₂ n _ (discChart_mem_ball 1 hp.2) (by
        rw [Circle.coe_one, im_stripInv_discChart_one (hIcc hp.2)];
          linarith [hb n]), Circle.coe_one]
      exact (Δ.eq_path_of_mem_ends hF₂ (hIcc hp.2)).2.2 (by linarith) (by linarith))
    (fun n => hen₁ (h n) n)
  have hτ : ∀ n, |(0 : ℝ)| + 2 / (1 - Real.exp (-(π * h n))) ≤ Real.exp (π * T') := fun n => by
    have h1 : Real.exp (-(π * h n)) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) one_half_pos]
      have := Real.add_one_le_exp (π * h n)
      nlinarith [Real.pi_gt_three, hb n]
    have h2 : 2 / (1 - Real.exp (-(π * h n))) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h3 := Real.add_one_le_exp (π * T')
    rw [abs_zero]
    nlinarith [Real.pi_gt_three]
  have hend : endDomain T' = {p : ℝ × ℝ | T' < -1 * p.2} := by
    ext p
    simp [endDomain, lt_neg]
  have hcoe : (circleNegI : ℂ) = -I := by simp [circleNegI]
  have hbd : ∀ {p : ℝ × ℝ}, p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → T' < -1 * p.2 →
      |(stripInv (discChart (-I) (p.1 + p.2 * I))).im| < 1 := fun hp ht =>
    abs_im_stripInv_negI_mul_stripMap_lt (re_coord_mem hp) (by rw [im_coord]; linarith)
  have hE₂ := Δ.isBoundedEnd_shift he (J := J) (u := u) (c₀ := j) (c₁ := l) hjl (σ := -1)
    (Or.inr rfl) (r := circleNegI) (T := T') (s := fun _ => 0) (Q := P 1) (A := A')
    (by
      have h' := hsq.first.mono (D' := fun _ => endDomain T') fun n =>
        endDomain_subset_vertexTimes (hτ n)
      simp only [vertexForm_zero, hend] at h'
      simp only [hcoe]
      exact h')
    (hP 1)
    (fun n => by
      have h' := (hu n).isStripSolution_vertex_first (by linarith [hb n]) (hτ n)
      simp only [vertexForm_zero, vertexChart_zero, hend] at h'
      simp only [hcoe]
      exact h')
    (fun n p hp => by
      have ht : T' < -1 * p.2 := hp.1
      rw [hagree₁ n _ (discChart_mem_ball circleNegI hp.2) (by
        rw [hcoe]; linarith [hb n, (abs_lt.1 (hbd (hIcc hp.2) ht)).2]), hcoe]
      exact (Δ.eq_path_of_mem_ends hF₁ (hIcc hp.2)).2.1 (by linarith) (by linarith))
    (fun n => hen₂ 0 n)
  have hE₃ := Δ.isBoundedEnd_shift he (J := J) (u := u) (c₀ := l) (c₁ := o) hlo (σ := -1)
    (Or.inr rfl) (r := circleNegI) (T := T') (s := h) (Q := P 2) (A := A')
    (by
      have h' := hsq.second.mono (D' := fun _ => endDomain T') fun n =>
        endDomain_subset_vertexTimes (hτ n)
      simp only [vertexForm_zero, hend] at h'
      simp only [hcoe]
      exact h')
    (hP 2)
    (fun n => by
      have h' := (hu n).isStripSolution_vertex_second (by linarith [hb n]) (hτ n)
      simp only [vertexForm_zero, vertexChart_zero, hend] at h'
      simp only [hcoe]
      exact h')
    (fun n p hp => by
      have ht : T' < -1 * p.2 := hp.1
      rw [hagree₂ n _ (discChart_mem_ball circleNegI hp.2) (by
        rw [hcoe]; linarith [hb n, (abs_lt.1 (hbd (hIcc hp.2) ht)).1]), hcoe]
      exact (Δ.eq_path_of_mem_ends hF₂ (hIcc hp.2)).2.1 (by linarith) (by linarith))
    (fun n => hen₂ (h n) n)
  exact ⟨hE₁, hE₂, hE₃, hE₄⟩

include hF₁ hF₂ hbig hu he hagree₁ hagree₂ hen₁ hPm hsq in
/-- The neck in the two coordinates. -/
theorem isBoundedNeck_middle (hil : i ≠ l) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i l hil).isClosedEmbedding.isEmbedding.comapMetricSpace e
    (∀ ψ : ℕ → ℕ, IsBoundedNeck (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e A' (fun _ => |T| + 3 + 2)
      (fun n => h (ψ n) - (|T| + 3 + 2)) Pm
      fun n => cornerForm 1 (diskExtension ((u (ψ n)).comp (diskShift 0)))) ∧
    ∀ ψ : ℕ → ℕ, IsBoundedNeck (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e A' (fun n => |T| + 3 + 2 - h (ψ n))
      (fun _ => -(|T| + 3 + 2)) Pm
      fun n => cornerForm 1 (diskExtension ((u (ψ n)).comp (diskShift (h (ψ n))))) := by
  intro inst
  set T' : ℝ := |T| + 3 with hT'def
  have hT' : 3 ≤ T' ∧ T + 3 ≤ T' ∧ -T + 3 ≤ T' :=
    ⟨by linarith [abs_nonneg T], by linarith [le_abs_self T], by linarith [neg_abs_le T]⟩
  have hb : ∀ n, 2 * T' + 4 ≤ h n := fun n => by linarith [hbig n]
  have hIcc : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hband : ∀ a b : ℝ, IsOpen (neckDomain a b) := fun a b =>
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  have hN₁ := fun ψ : ℕ → ℕ => Δ.isBoundedNeck_shift he (J := fun n => J (ψ n))
    (u := fun n => u (ψ n)) (c₀ := i) (c₁ := l) hil (s := fun _ => 0) (Q := Pm) (A := A')
    (b := fun _ => T' + 2) (c := fun n => h (ψ n) - (T' + 2))
    (fun n => by linarith [hb (ψ n)])
    ((hsq.comp ψ).strip_shift (fun _ => 0) fun n p hp => Or.inr
      ⟨by simp; linarith [hp.1], by simp; linarith [hp.2]⟩) hPm
    (fun n => (hu (ψ n)).isStripSolution_shift 0 (hband _ _) fun t ht =>
      ((hu (ψ n)).left_edges t).1.2 (by linarith [ht.1]) (by linarith [ht.2]))
    (fun n p hp => by
      rw [hagree₁ (ψ n) _ (by simpa using discChart_mem_ball 1 hp.2)
        (by rw [im_stripInv_discChart_one (hIcc hp.2)]; linarith [hp.1.2])]
      exact (Δ.eq_path_of_mem_ends hF₁ (hIcc hp.2)).2.2 (by linarith [hp.1.1])
        (by linarith [hp.1.1]))
    (fun n => by simpa only [Circle.coe_one] using hen₁ 0 (ψ n))
  have hN₂ := fun ψ : ℕ → ℕ => Δ.isBoundedNeck_shift he (J := fun n => J (ψ n))
    (u := fun n => u (ψ n)) (c₀ := i) (c₁ := l) hil (s := fun n => h (ψ n)) (Q := Pm) (A := A')
    (b := fun n => T' + 2 - h (ψ n)) (c := fun _ => -(T' + 2))
    (fun n => by linarith [hb (ψ n)])
    ((hsq.comp ψ).strip_shift (fun n => h (ψ n)) fun n p hp => Or.inr
      ⟨by simp; linarith [hp.1], by simp; linarith [hp.2]⟩) hPm
    (fun n => (hu (ψ n)).isStripSolution_shift (h (ψ n)) (hband _ _) fun t ht =>
      ((hu (ψ n)).left_edges t).2.2 (by linarith [ht.1]) (by linarith [ht.2]))
    (fun n p hp => by
      rw [hagree₂ (ψ n) _ (by simpa using discChart_mem_ball 1 hp.2)
        (by rw [im_stripInv_discChart_one (hIcc hp.2)]; linarith [hp.1.1])]
      exact (Δ.eq_path_of_mem_ends hF₂ (hIcc hp.2)).1 (by linarith [hp.1.2])
        (by linarith [hp.1.2]))
    (fun n => by simpa only [Circle.coe_one] using hen₁ (h (ψ n)) (ψ n))
  exact ⟨hN₁, hN₂⟩

variable [FiniteDimensional ℝ W]

include hP hPm hF₁ hF₂ hbig hu he hagree₁ hagree₂ hen₁ hen₂ hsq in
/-- The two limit triangles. -/
theorem exists_subseq_neck_triangles (hh : Tendsto h atTop atTop) (hij : i ≠ j) (hjl : j ≠ l)
    (hlo : l ≠ o) (hio : i ≠ o) (hil : i ≠ l) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ (φ : ℕ → ℕ) (U₁ U₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (x' y' w₁ w₂ z' v' : SymmetricProductSpace D.Surface D.d), StrictMono φ ∧
      x' ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j) ∧
      y' ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l) ∧
      w₁ ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l) ∧
      w₂ ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l) ∧
      z' ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o) ∧
      v' ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o) ∧
      (∃ hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x' y' w₁ U₁, U₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₁
          (Quot.mk _ ⟨U₁, hW⟩ : TriangleClass (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x' y' w₁)) ∧
      (∃ hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
          (torus (range ∘ D.curve o)) w₂ z' v' U₂, U₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₂
          (Quot.mk _ ⟨U₂, hW⟩ : TriangleClass (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) w₂ z' v')) ∧
      (∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑(u (φ n))) U₁ atTop K) ∧
      ∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑((u (φ n)).comp (diskShift (h (φ n))))) U₂ atTop K := by
  intro inst
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨hE₁, hE₂, hE₃, hE₄⟩ := Δ.isBoundedEnd_neck_vertices hP hF₁ hF₂ hbig hu he
    hagree₁ hagree₂ hen₁ hen₂ hsq hij hjl hlo hio
  obtain ⟨hN₁, hN₂⟩ := Δ.isBoundedNeck_middle hPm hF₁ hF₂ hbig hu he hagree₁ hagree₂
    hen₁ hsq hil
  set T' : ℝ := |T| + 3 with hT'def
  have hT' : 3 ≤ T' ∧ T + 3 ≤ T' ∧ -T + 3 ≤ T' :=
    ⟨by linarith [abs_nonneg T], by linarith [le_abs_self T], by linarith [neg_abs_le T]⟩
  have hIcc : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  -- the first triangle
  obtain ⟨hup₁, hlow₁⟩ := Δ.exists_isBoundedPiece_cores hF₁ he (J := J)
    (A := fun _ => stripShift 0)
    (hsq.strip_shift (fun _ => 0) (V := fun n => {p | p + (0, 0) ∈ rectangleTimes (h n)})
      fun n p hp => hp)
    (fun β hβ => (hh.eventually_ge_atTop β).mono fun n hn => by
      rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        [refine h1.imp ?_ ?_; refine h1.imp ?_ ?_] <;> intro h4 <;>
          have : (0 : ℝ) < β⁻¹ := inv_pos.2 (by linarith)
      · simp; linarith
      · exact ⟨by simp; linarith, by simp; linarith⟩
      · simp; linarith
      · exact ⟨by simp; linarith, by simp; linarith⟩)
    (g := fun n => (u n).comp (diskShift 0))
    (fun n z => by
      rw [StripDisc.diskExtension_apply (mem_closedBall_zero_iff.2 (norm_stripShift_le 0
        (mem_closedBall_zero_iff.1 z.2))), ContinuousMap.comp_apply]
      exact congrArg (u n) (Subtype.ext (coe_diskShift_eq_stripShift 0 z)))
    hij hil
    (fun β hβ => (hh.eventually_ge_atTop (β + T' + 4)).mono fun n hn =>
      ⟨(hu n).isStripSolution_shift 0 (isOpen_cores β).1 fun t ht => ((hu n).left_edges t).1.2
        ((inv_pos.2 (by linarith)).trans (ht.1.resolve_left (not_lt.2 (inv_nonneg.2
          (by linarith))))) (by linarith [ht.2.2]),
      fun p hp => hagree₁ n _ (by simpa using discChart_mem_ball 1 hp.2)
        (by rw [im_stripInv_discChart_one (hIcc hp.2)]; linarith [hp.1.2.2])⟩)
    (fun β hβ => (hh.eventually_ge_atTop (β + T' + 4)).mono fun n hn =>
      ⟨(hu n).isStripSolution_shift 0 (isOpen_cores β).2 fun t ht => ((hu n).left_edges t).1.1
        ((ht.1.resolve_left (not_lt.2 (inv_nonneg.2 (by linarith)))).trans
          (neg_neg_of_pos (inv_pos.2 (by linarith)))),
      fun p hp => hagree₁ n _ (by simpa using discChart_mem_ball 1 hp.2)
        (by rw [im_stripInv_discChart_one (hIcc hp.2)]; linarith [hp.1.2.2])⟩)
  obtain ⟨φ₁, U₁, x', y', w₁, hφ₁, hx', hy', hw₁, hU₁, -, hloc₁⟩ :=
    exists_subseq_triangle_of_cores (g := fun n => (u n).comp (diskShift 0)) hup₁ hlow₁
      (fun z hz => (hF₁.2.1 z ⟨ball_subset_closedBall hz, fun hv => by
        rcases hv with rfl | rfl | rfl <;> simp at hz⟩).1.2.1.1 0 (left_mem_Icc.2 zero_le_one))
      (fun φ hφ f hf => by
        simpa only [Circle.coe_one] using hE₁.exists_end hφ.tendsto_atTop fun p hp =>
          tendsto_cornerForm_of_tendsto hf 1 hp.2 ((discChart_notMem_of_time hp.2).1 fun h0 => by
            have := show T' < -1 * p.2 from hp.1
            rw [h0] at this; linarith))
      (fun φ hφ f hf => hE₂.exists_end hφ.tendsto_atTop fun p hp =>
        tendsto_cornerForm_of_tendsto hf circleNegI hp.2
          ((discChart_notMem_of_time hp.2).2
            (by linarith [show T' < -1 * p.2 from hp.1])))
      (fun φ hφ f hf => by
        obtain ⟨Cd, hCd⟩ := (hN₁ id).exists_bounds
        refine exists_end_of_tendsto_bands (hN₁ id).target (hN₁ id).path_continuous
          (fun n => (hN₁ id).solution (φ n)) (fun r hr k n => hCd r hr k (φ n))
          (fun n => (hN₁ id).energy (φ n)) (σ := 1) (Or.inl rfl) (R := T' + 3)
          (fun B => ((hh.comp hφ.tendsto_atTop).eventually_ge_atTop (B + T' + 1)).mono
            fun n hn z h1 h2 => ?_) fun p hp hR => ?_
        · have hn' : B + T' + 1 ≤ h (φ n) := hn
          exact ⟨by linarith, by show z.2 < h (φ n) - (T' + 2) + 1; linarith⟩
        · simpa only [Circle.coe_one, id_eq] using
            tendsto_cornerForm_of_tendsto hf 1 hp ((discChart_notMem_of_time hp).1
              fun h0 => absurd (h0 ▸ hR) (by linarith [hT'.1])))
  -- the second triangle
  obtain ⟨hup₂, hlow₂⟩ := Δ.exists_isBoundedPiece_cores hF₂ he
    (J := fun n => J (φ₁ n)) (u := fun n => u (φ₁ n))
    (A := fun n => stripShift (h (φ₁ n)))
    ((hsq.comp φ₁).strip_shift (fun n => h (φ₁ n))
      (V := fun n => {p | p + (0, h (φ₁ n)) ∈ rectangleTimes (h (φ₁ n))}) fun n p hp => hp)
    (fun β hβ => ((hh.comp hφ₁.tendsto_atTop).eventually_ge_atTop β).mono fun n hn => by
      have hn' : β ≤ h (φ₁ n) := hn
      rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        [refine h1.imp ?_ ?_; refine h1.imp ?_ ?_] <;> intro h4 <;>
          have : (0 : ℝ) < β⁻¹ := inv_pos.2 (by linarith)
      · simp; linarith
      · exact ⟨by simp; linarith, by simp; linarith⟩
      · simp; linarith
      · exact ⟨by simp; linarith, by simp; linarith⟩)
    (g := fun n => (u (φ₁ n)).comp (diskShift (h (φ₁ n))))
    (fun n z => by
      rw [StripDisc.diskExtension_apply (mem_closedBall_zero_iff.2 (norm_stripShift_le _
        (mem_closedBall_zero_iff.1 z.2))), ContinuousMap.comp_apply]
      exact congrArg (u (φ₁ n)) (Subtype.ext (coe_diskShift_eq_stripShift _ z)))
    hil hio
    (fun β hβ => ((hh.comp hφ₁.tendsto_atTop).eventually_ge_atTop (β + T' + 4)).mono fun n hn =>
      ⟨(hu _).isStripSolution_shift _ (isOpen_cores β).1 fun t ht => ((hu _).left_edges t).2.1
        ((inv_pos.2 (by linarith)).trans (ht.1.resolve_left (not_lt.2 (inv_nonneg.2
          (by linarith))))),
      fun p hp => hagree₂ _ _ (by simpa using discChart_mem_ball 1 hp.2) (by
        rw [im_stripInv_discChart_one (hIcc hp.2)]
        linarith [hp.1.2.1, show β + T' + 4 ≤ h (φ₁ n) from hn])⟩)
    (fun β hβ => ((hh.comp hφ₁.tendsto_atTop).eventually_ge_atTop (β + T' + 4)).mono fun n hn =>
      ⟨(hu _).isStripSolution_shift _ (isOpen_cores β).2 fun t ht => ((hu _).left_edges t).2.2
        (by linarith [ht.2.1, show β + T' + 4 ≤ h (φ₁ n) from hn])
        ((ht.1.resolve_left (not_lt.2 (inv_nonneg.2 (by linarith)))).trans
          (neg_neg_of_pos (inv_pos.2 (by linarith)))),
      fun p hp => hagree₂ _ _ (by simpa using discChart_mem_ball 1 hp.2) (by
        rw [im_stripInv_discChart_one (hIcc hp.2)]
        linarith [hp.1.2.1, show β + T' + 4 ≤ h (φ₁ n) from hn])⟩)
  obtain ⟨φ₂, U₂, w₂, z', v', hφ₂, hw₂, hz', hv', hU₂, -, hloc₂⟩ :=
    exists_subseq_triangle_of_cores (g := fun n => (u (φ₁ n)).comp (diskShift (h (φ₁ n))))
      hup₂ hlow₂
      (fun z hz => (hF₂.2.1 z ⟨ball_subset_closedBall hz, fun hv => by
        rcases hv with rfl | rfl | rfl <;> simp at hz⟩).1.2.1.1 0 (left_mem_Icc.2 zero_le_one))
      (fun φ hφ f hf => by
        obtain ⟨Cd, hCd⟩ := (hN₂ φ₁).exists_bounds
        refine exists_end_of_tendsto_bands (hN₂ φ₁).target (hN₂ φ₁).path_continuous
          (fun n => (hN₂ φ₁).solution (φ n)) (fun r hr k n => hCd r hr k (φ n))
          (fun n => (hN₂ φ₁).energy (φ n)) (σ := -1) (Or.inr rfl) (R := T' + 3)
          (fun B => (((hh.comp hφ₁.tendsto_atTop).comp hφ.tendsto_atTop).eventually_ge_atTop
            (B + T' + 1)).mono fun n hn z h1 h2 => ?_) fun p hp hR => ?_
        · have hn' : B + T' + 1 ≤ h (φ₁ (φ n)) := hn
          exact ⟨by show T' + 2 - h (φ₁ (φ n)) - 1 < z.2; linarith, by linarith⟩
        · simpa only [Circle.coe_one, id_eq] using
            tendsto_cornerForm_of_tendsto hf 1 hp ((discChart_notMem_of_time hp).1
              fun h0 => absurd (h0 ▸ hR) (by linarith [hT'.1])))
      (fun φ hφ f hf => hE₃.exists_end (φ := φ₁ ∘ φ) (hφ₁.comp hφ).tendsto_atTop fun p hp =>
        tendsto_cornerForm_of_tendsto hf circleNegI hp.2
          ((discChart_notMem_of_time hp.2).2
            (by linarith [show T' < -1 * p.2 from hp.1])))
      (fun φ hφ f hf => by
        simpa only [Circle.coe_one] using hE₄.exists_end (φ := φ₁ ∘ φ)
          (hφ₁.comp hφ).tendsto_atTop fun p hp => tendsto_cornerForm_of_tendsto hf 1 hp.2
            ((discChart_notMem_of_time hp.2).1 fun h0 => by
            have := show T' < 1 * p.2 from hp.1
            rw [h0] at this; linarith))
  refine ⟨φ₁ ∘ φ₂, U₁, U₂, x', y', w₁, w₂, z', v', hφ₁.comp hφ₂, hx', hy', hw₁, hw₂, hz', hv',
    hU₁, hU₂, fun K hK hd u' hu' => ?_, hloc₂⟩
  have h' := hφ₂.tendsto_atTop.eventually (hloc₁ K hK hd u' hu')
  simpa [diskShift_zero] using h'

end MultiAnalyticData

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

/-- **Rectangles of growing height.**  A subsequence converges in the two parts to triangles of
the two families and breaks into five chains. -/
theorem exists_subseq_rectangle_neck_chains (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) (hil : i ≠ l) {P : Fin 4 → D.PathOn}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {Pm : D.PathOn}
    (hPm : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Pm) {T : ℝ}
    {F₁ F₂ : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (P 0) (P 1) Pm T F₁)
    (hF₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric Pm (P 2) (P 3) T F₂)
    {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hbig : ∀ n, 2 * |T| + 10 ≤ h n)
    {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : ∀ n z, (h n, z) ∈ rectangleDomain → J n z = rectangleFamily (h n / 2) F₁ F₂ z)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
    {val : Fin 4 → SymmetricProductSpace D.Surface D.d}
    (hval : ∀ n m, u n (rectangleVertex (h n) m) = val m)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    (hsq : HasSmallRectangleSquares e h (fun _ => 0) u) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ (φ : ℕ → ℕ) (U₁ U₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (x' y' w₁ w₂ z' v' : SymmetricProductSpace D.Surface D.d) (A' a : ℝ)
      (C₁ C₂ C₃ C₄ C₅ : ℕ → ℝ) (d : ℕ → ℝ), StrictMono φ ∧ 0 < a ∧
      x' ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j) ∧
      y' ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l) ∧
      w₁ ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l) ∧
      w₂ ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l) ∧
      z' ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o) ∧
      v' ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o) ∧
      (∃ hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x' y' w₁ U₁, U₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₁
          (Quot.mk _ ⟨U₁, hW⟩ : TriangleClass (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x' y' w₁)) ∧
      (∃ hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
          (torus (range ∘ D.curve o)) w₂ z' v' U₂, U₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₂
          (Quot.mk _ ⟨U₂, hW⟩ : TriangleClass (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) w₂ z' v')) ∧
      (∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑(u (φ n))) U₁ atTop K) ∧
      (∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑((u (φ n)).comp (diskShift (h (φ n))))) U₂ atTop K) ∧
      Tendsto d atTop atTop ∧ Tendsto (fun n => h (φ n) - d n) atTop atTop ∧
      (∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t ∈ Icc (d n) (h (φ n) - L),
        dist (endSlice 1 1 (u (φ n)) t) (ContinuousMap.const _ w₂) ≤ δ) ∧
      Chain (IsEndLine (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e (P 0) A' C₁ (-1))
        (fun n => endSlice 1 (-1) (u (φ n))) (fun _ => a)
        (ContinuousMap.const _ x') (ContinuousMap.const _ (val 0)) ∧
      Chain (IsEndLine (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e (P 1) A' C₂ (-1))
        (fun n => endSlice circleNegI (-1) (u (φ n))) (fun _ => a)
        (ContinuousMap.const _ y') (ContinuousMap.const _ (val 1)) ∧
      Chain (IsEndLine (torus (range ∘ D.curve o)) (torus (range ∘ D.curve l)) e (P 2) A' C₃ (-1))
        (fun n => endSlice circleNegI (-1) ((u (φ n)).comp (diskShift (h (φ n))))) (fun _ => a)
        (ContinuousMap.const _ z') (ContinuousMap.const _ (val 2)) ∧
      Chain (IsEndLine (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) e (P 3) A' C₄ 1)
        (fun n => endSlice 1 1 ((u (φ n)).comp (diskShift (h (φ n))))) (fun _ => a)
        (ContinuousMap.const _ v') (ContinuousMap.const _ (val 3)) ∧
      Chain (IsEndLine (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e Pm A' C₅ 1)
        (fun n t => endSlice 1 1 (u (φ n)) (min t (d n))) (fun _ => a)
        (ContinuousMap.const _ w₁) (ContinuousMap.const _ w₂) := by
  intro inst
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨-, A', -, -, hagree₁, hagree₂, hen₁, hen₂⟩ :=
    Δ.exists_neck_estimates G hP hPm hF₁ hF₂ hbig hu he hij hJ hA
  obtain ⟨φ, U₁, U₂, x', y', w₁, w₂, z', v', hφ, hx', hy', hw₁, hw₂, hz', hv', hU₁, hU₂, hl₁,
      hloc₂⟩ := Δ.exists_subseq_neck_triangles hP hPm hF₁ hF₂ hbig hu he hagree₁
    hagree₂ hen₁ hen₂ hsq hh hij hjl hlo hio hil
  obtain ⟨hE₁, hE₂, hE₃, hE₄⟩ := Δ.isBoundedEnd_neck_vertices hP hF₁ hF₂ hbig hu he
    hagree₁ hagree₂ hen₁ hen₂ hsq hij hjl hlo hio
  obtain ⟨hN₁, -⟩ := Δ.isBoundedNeck_middle hPm hF₁ hF₂ hbig hu he hagree₁ hagree₂
    hen₁ hsq hil
  set T' : ℝ := |T| + 3 with hT'def
  have hT' : 3 ≤ T' := by linarith [abs_nonneg T]
  set f₁ : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun n => (u n).comp (diskShift 0) with hf₁
  have hid : ∀ n, f₁ n = u n := fun n => by rw [hf₁]; simp [diskShift_zero]
  set g : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun n => (u n).comp (diskShift (h n)) with hgdef
  -- the chains at the vertices
  set a : ℝ := T' + 2 with hadef
  have ha : 0 < a := by linarith
  obtain ⟨C₁, ε₁, κ₁, hI₁⟩ := hE₁.exists_input (le_refl a)
    (γ := fun n => endSlice 1 (-1) (f₁ n)) (fun n t q => endSlice_apply 1 (-1) (f₁ n) t q)
    fun n => continuous_endSlice _ _ _
  obtain ⟨C₂, ε₂, κ₂, hI₂⟩ := hE₂.exists_input (le_refl a)
    (γ := fun n => endSlice circleNegI (-1) (f₁ n))
    (fun n t q => endSlice_apply circleNegI (-1) (f₁ n) t q)
    fun n => continuous_endSlice _ _ _
  obtain ⟨C₃, ε₃, κ₃, hI₃⟩ := hE₃.exists_input (le_refl a)
    (γ := fun n => endSlice circleNegI (-1) (g n))
    (fun n t q => endSlice_apply circleNegI (-1) (g n) t q)
    fun n => continuous_endSlice _ _ _
  obtain ⟨C₄, ε₄, κ₄, hI₄⟩ := hE₄.exists_input (le_refl a)
    (γ := fun n => endSlice 1 1 (g n)) (fun n t q => endSlice_apply 1 1 (g n) t q)
    fun n => continuous_endSlice _ _ _
  obtain ⟨hW₁, hU₁mem⟩ := hU₁
  obtain ⟨hW₂, hU₂mem⟩ := hU₂
  have hx : U₁ (endVertex 1 (-1) (Or.inr rfl)) = x' := hW₁.1 _ (by simp [endVertex])
  have hy : U₁ (endVertex circleNegI (-1) (Or.inr rfl)) = y' :=
    hW₁.2.1 _ (by simp [endVertex, circleNegI])
  have hw1 : U₁ (endVertex 1 1 (Or.inl rfl)) = w₁ := hW₁.2.2.1 _ (by simp [endVertex])
  have hw2 : U₂ (endVertex 1 (-1) (Or.inr rfl)) = w₂ := hW₂.1 _ (by simp [endVertex])
  have hz : U₂ (endVertex circleNegI (-1) (Or.inr rfl)) = z' :=
    hW₂.2.1 _ (by simp [endVertex, circleNegI])
  have hv : U₂ (endVertex 1 1 (Or.inl rfl)) = v' := hW₂.2.2.1 _ (by simp [endVertex])
  have hsub : ∀ {F : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {ψ : ℕ → ℕ},
      StrictMono ψ → (∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑(F n)) U atTop K) →
      ∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑(F (ψ n))) U atTop K :=
    fun hψ hl K hK hd u' hu' => hψ.tendsto_atTop.eventually (hl K hK hd u' hu')
  have hshift := fun n => diskShift_endVertex (h n)
  have hl₁' : ∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
        TendstoUniformlyOn (fun n => ⇑(f₁ (φ n))) U₁ atTop K := by simpa only [hid] using hl₁
  obtain ⟨ψ₁, hψ₁, hc₁⟩ := exists_subseq_chain (f := fun n => f₁ (φ n)) hl₁'
    (Or.inl Circle.coe_one)
    (Or.inr rfl) (G := ContinuousMap.const _ ''
      (torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve i)))
    (mem_image_of_mem _ (by rw [hx]; exact ⟨hx'.2, hx'.1⟩)) (v := val 0)
    (fun n => by rw [hid, ← hval (φ n) 0]; rfl) ha (hI₁.comp hφ)
    (fun n => hE₁.endEnergy_le (φ n) a)
  set φa := φ ∘ ψ₁ with hφadef
  have hφa : StrictMono φa := hφ.comp hψ₁
  obtain ⟨ψ₂, hψ₂, hc₂⟩ := exists_subseq_chain (f := fun n => f₁ (φa n))
    (hsub (F := fun n => f₁ (φ n)) (ψ := ψ₁) hψ₁ hl₁') (Or.inr (by simp [circleNegI]))
    (Or.inr rfl) (G := ContinuousMap.const _ ''
      (torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve j)))
    (mem_image_of_mem _ (by rw [hy]; exact ⟨hy'.2, hy'.1⟩)) (v := val 1)
    (fun n => by rw [hid, ← hval (φa n) 1, ← heightPoint_zero]; rfl) ha (hI₂.comp hφa)
    (fun n => hE₂.endEnergy_le (φa n) a)
  set φb := φa ∘ ψ₂ with hφbdef
  have hφb : StrictMono φb := hφa.comp hψ₂
  obtain ⟨ψ₃, hψ₃, hc₃⟩ := exists_subseq_chain (f := fun n => g (φb n))
    (hsub (ψ := ψ₁ ∘ ψ₂) (hψ₁.comp hψ₂) hloc₂) (Or.inr (by simp [circleNegI]))
    (Or.inr rfl) (G := ContinuousMap.const _ ''
      (torus (range ∘ D.curve o) ∩ torus (range ∘ D.curve l)))
    (mem_image_of_mem _ (by rw [hz]; exact ⟨hz'.2, hz'.1⟩)) (v := val 2)
    (fun n => by
      rw [hgdef, ContinuousMap.comp_apply, (hshift _).2.2, ← hval (φb n) 2]; rfl)
    ha (hI₃.comp hφb) (fun n => hE₃.endEnergy_le (φb n) a)
  set φc := φb ∘ ψ₃ with hφcdef
  have hφc : StrictMono φc := hφb.comp hψ₃
  obtain ⟨ψ₄, hψ₄, hc₄⟩ := exists_subseq_chain (f := fun n => g (φc n))
    (hsub (ψ := ψ₁ ∘ ψ₂ ∘ ψ₃) (hψ₁.comp (hψ₂.comp hψ₃)) hloc₂) (Or.inl Circle.coe_one)
    (Or.inl rfl) (G := ContinuousMap.const _ ''
      (torus (range ∘ D.curve o) ∩ torus (range ∘ D.curve i)))
    (mem_image_of_mem _ (by rw [hv]; exact ⟨hv'.2, hv'.1⟩)) (v := val 3)
    (fun n => by
      rw [hgdef, ContinuousMap.comp_apply, (hshift _).2.1, ← hval (φc n) 3]; rfl)
    ha (hI₄.comp hφc) (fun n => hE₄.endEnergy_le (φc n) a)
  set φd := φc ∘ ψ₄ with hφddef
  have hφd : StrictMono φd := hφc.comp hψ₄
  -- the neck
  obtain ⟨C₅, ε₅, κ₅, hI₅⟩ := (hN₁ φd).exists_input
    (γ := fun n => endSlice 1 1 (f₁ (φd n)))
    (fun n t q => by simpa [hf₁] using endSlice_apply 1 1 (f₁ (φd n)) t q)
    fun n => continuous_endSlice _ _ _
  simp only [hid] at hI₅ hc₁ hc₂ hl₁
  obtain ⟨ψ₅, d, hψ₅, hd, hd', hnear, hc₅⟩ := exists_subseq_rectangle_neck
    (h := fun n => h (φd n)) (f := fun n => u (φd n)) (U₁ := U₁) (U₂ := U₂)
    (hh.comp hφd.tendsto_atTop)
    (hsub (ψ := ψ₁ ∘ ψ₂ ∘ ψ₃ ∘ ψ₄) (hψ₁.comp (hψ₂.comp (hψ₃.comp hψ₄))) hl₁)
    (hsub (ψ := ψ₁ ∘ ψ₂ ∘ ψ₃ ∘ ψ₄) (hψ₁.comp (hψ₂.comp (hψ₃.comp hψ₄))) hloc₂)
    (G := torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve i))
    (by rw [hw1]; exact ⟨hw₁.2, hw₁.1⟩) (by rw [hw2]; exact ⟨hw₂.2, hw₂.1⟩) ha hI₅
    fun n => (hN₁ φd).endEnergy_le n a
  rw [hw1, hw2] at hc₅
  rw [hw2] at hnear
  rw [hx] at hc₁
  rw [hy] at hc₂
  rw [hz] at hc₃
  rw [hv] at hc₄
  exact ⟨φd ∘ ψ₅, U₁, U₂, x', y', w₁, w₂, z', v', A', a, C₁, C₂, C₃, C₄, C₅, d,
    hφd.comp hψ₅, ha, hx', hy', hw₁, hw₂, hz', hv', ⟨hW₁, hU₁mem⟩, ⟨hW₂, hU₂mem⟩,
    hsub (ψ := ψ₁ ∘ ψ₂ ∘ ψ₃ ∘ ψ₄ ∘ ψ₅) (hψ₁.comp (hψ₂.comp (hψ₃.comp (hψ₄.comp hψ₅)))) hl₁,
    hsub (ψ := ψ₁ ∘ ψ₂ ∘ ψ₃ ∘ ψ₄ ∘ ψ₅) (hψ₁.comp (hψ₂.comp (hψ₃.comp (hψ₄.comp hψ₅)))) hloc₂,
    hd, hd', hnear, hc₁.comp (hψ₂.comp (hψ₃.comp (hψ₄.comp hψ₅))),
    hc₂.comp (hψ₃.comp (hψ₄.comp hψ₅)), hc₃.comp (hψ₄.comp hψ₅), hc₄.comp hψ₅, hc₅⟩

/-- Plumbed rectangles of growing height that do not wind about the basepoints carry little
energy on small squares of the three charts. -/
theorem hasSmallRectangleSquares_of_neck (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hil : i ≠ l) {P : Fin 4 → D.PathOn}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {Pm : D.PathOn}
    (hPm : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Pm) {T : ℝ}
    {F₁ F₂ : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (P 0) (P 1) Pm T F₁)
    (hF₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric Pm (P 2) (P 3) T F₂)
    {h : ℕ → ℝ} (hbig : ∀ n, 2 * |T| + 10 ≤ h n)
    {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : ∀ n z, (h n, z) ∈ rectangleDomain → J n z = rectangleFamily (h n / 2) F₁ F₂ z)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
    (hw : ∀ n m, HasDiscWinding SymmetricProductSpace.mk (D.w m) (diskExtension (u n)) 0)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) :
    HasSmallRectangleSquares e h (fun _ => 0) u := by
  obtain ⟨C, -, hC, htame, -⟩ :=
    Δ.exists_neck_estimates G hP hPm hF₁ hF₂ hbig hu he hij hJ hA
  exact Δ.hasSmallRectangleSquares_of_winding G hu hw hC htame he hij hjl hlo hio hil
    (fun n => by linarith [hbig n, abs_nonneg T]) _

end MultiAnalyticData

end FloerAnalysis
