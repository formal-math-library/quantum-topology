/-
Holomorphic rectangles as solutions of the strip equation.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSubsequence
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts

/-!
# The charts of a rectangle

A rectangle of height `h` is the disc with the vertices `-i`, `heightPoint 0`, `heightPoint h`
and `i`.  Read through the map of the strip onto the disc it solves the equation of the strip on
`{s > 0 or t < 0}`, on `{s > 0 or 0 < t < b}` for `b ≤ h` and on `{s > 0 or t > b}` for `b ≥ h`,
with one boundary condition on each line.  The domain `{t < -τ}` is that of the charts at the two
middle vertices.

## Main definitions

* `FloerAnalysis.IsHolomorphicRectangle`: holomorphic rectangles.
* `FloerAnalysis.middleDomain`, `FloerAnalysis.aboveDomain`, `FloerAnalysis.endDomain`: domains.

## Main results

* `FloerAnalysis.IsHolomorphicRectangle.isStripSolution_lower`, `…_middle`, `…_above`:
  the solutions.
-/

open Complex Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- The vertices of the rectangle of height `h` in the plane. -/
def rectangleCorners (h : ℝ) : Set ℂ :=
  {-I, (heightPoint 0 : ℂ), (heightPoint h : ℂ), I}

/-- They are the points of the vertices in the disc. -/
theorem coe_mem_rectangleCorners {h : ℝ} {z : closedBall (0 : ℂ) 1} :
    (z : ℂ) ∈ rectangleCorners h ↔ z ∈ range (rectangleVertex h) := by
  refine ⟨fun hz => ?_, fun hz => by simpa [rectangleCorners, Subtype.ext_iff] using
    coe_mem_of_mem_range_rectangleVertex hz⟩
  rcases hz with e | e | e | e
  · exact ⟨0, Subtype.ext (by simp [rectangleVertex, endVertex, e])⟩
  · exact ⟨1, Subtype.ext (by simp [rectangleVertex, e])⟩
  · exact ⟨2, Subtype.ext (by simp [rectangleVertex, e])⟩
  · exact ⟨3, Subtype.ext (by simp [rectangleVertex, endVertex, mem_singleton_iff.1 e])⟩

/-- The vertices lie on the circle. -/
theorem disjoint_ball_rectangleCorners (h : ℝ) :
    Disjoint (ball (0 : ℂ) 1) (rectangleCorners h) := by
  refine disjoint_right.2 fun z hz hb => ?_
  have hn : ∀ b : ℝ, ‖(heightPoint b : ℂ)‖ = 1 := fun b =>
    norm_stripMap_of_re_eq_zero (by simp)
  rcases hz with rfl | rfl | rfl | rfl <;> simp [hn] at hb

/-- The ends `±i` of the strip are vertices. -/
theorem pair_subset_rectangleCorners (h : ℝ) : ({-I, I} : Set ℂ) ⊆ rectangleCorners h := by
  rintro z (rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- A point of the closed strip off the two punctures is not a vertex of the rectangle. -/
theorem stripMap_notMem_rectangleCorners {h : ℝ} {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1)
    (hne : p.1 = 0 → p.2 ≠ 0 ∧ p.2 ≠ h) : stripMap (p.1 + p.2 * I) ∉ rectangleCorners h := by
  have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := by rwa [re_coord]
  simp only [rectangleCorners, heightPoint, mem_insert_iff, mem_singleton_iff, not_or]
  have key : ∀ b : ℝ, stripMap (p.1 + p.2 * I) = stripMap (b * I) → p.1 = 0 ∧ p.2 = b := by
    intro b e
    have e' := congrArg stripInv e
    rw [stripInv_stripMap hre, stripInv_stripMap (by simp)] at e'
    exact ⟨by simpa using congrArg Complex.re e', by simpa using congrArg Complex.im e'⟩
  exact ⟨stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2),
    fun e => (hne (key 0 e).1).1 (key 0 e).2, fun e => (hne (key h e).1).2 (key h e).2,
    stripMap_ne_I hre⟩

/-- The part `s > 0` or `0 < t < b` of the plane. -/
def middleDomain (b : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∨ (0 < p.2 ∧ p.2 < b)}

/-- The part `s > 0` or `t > b` of the plane. -/
def aboveDomain (b : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∨ b < p.2}

/-- The part `t < -τ` of the plane. -/
def endDomain (τ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 < -τ}

/-- The middle domain is open. -/
theorem isOpen_middleDomain (b : ℝ) : IsOpen (middleDomain b) :=
  (isOpen_lt continuous_const continuous_fst).union
    ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const))

/-- The domain above a height is open. -/
theorem isOpen_aboveDomain (b : ℝ) : IsOpen (aboveDomain b) :=
  (isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_const continuous_snd)

/-- The domain of an end is open. -/
theorem isOpen_endDomain (τ : ℝ) : IsOpen (endDomain τ) :=
  isOpen_lt continuous_snd continuous_const

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A holomorphic rectangle of height `h` with edges in `Ta` (the right side), `Tb`, `Tc` and
`Td` (the left side, from below). -/
structure IsHolomorphicRectangle (Ta Tb Tc Td : Set X) (h : ℝ)
    (J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (f : ℂ → X) :
    Prop where
  height_nonneg : 0 ≤ h
  sq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J z x (J z x v) = -v
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (closedBall 0 1 \ rectangleCorners h)
  holomorphic : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z I =
    J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ))
  edge_right : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ Ta
  edge_lower : ∀ t : ℝ, t ≤ 0 → f (stripMap (t * I)) ∈ Tb
  edge_middle : ∀ t : ℝ, 0 ≤ t → t ≤ h → f (stripMap (t * I)) ∈ Tc
  edge_upper : ∀ t : ℝ, h ≤ t → f (stripMap (t * I)) ∈ Td

namespace IsHolomorphicRectangle

variable {Ta Tb Tc Td : Set X} {h : ℝ}
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : ℂ → X}

/-- A rectangle solves the equation on an open set whose points of the line `s = 0` avoid the two
punctures and carry one boundary condition. -/
theorem isStripSolution (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f) {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) {T₀ : Set X}
    (hleft : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → t ≠ 0 ∧ t ≠ h ∧ f (stripMap (t * I)) ∈ T₀) :
    IsStripSolution T₀ Ta (fun p => J (discChart 1 (p.1 + p.2 * I))) D (cornerForm 1 f) := by
  refine isStripSolution_comp_chart (κ := discChart 1) (disjoint_ball_rectangleCorners h) hf.sq
    hf.smooth hf.holomorphic hD (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
    (fun t ht => ?_) fun t _ => ?_
  · exact (contDiffAt_discChart_coord hp.2.1).contDiffWithinAt
  · have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := by rw [re_coord]; exact hp.2.1
    refine ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one hre), ?_⟩
    rw [discChart, one_mul]
    refine stripMap_notMem_rectangleCorners hp.2.1 fun h0 => ?_
    obtain ⟨n0, nh, -⟩ := hleft p.2 (by rw [← h0, Prod.mk.eta]; exact hp.1)
    exact ⟨n0, nh⟩
  · have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Ioo (0 : ℝ) 1 := by rw [re_coord]; exact hp.2.1
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_discChart norm_one (Ioo_subset_Icc_self hre)
    exact ⟨mem_ball_zero_iff.2 (norm_discChart_lt norm_one hre), hc.differentiableAt⟩
  · have := (hleft t ht).2.2
    simpa [discChart] using this
  · simp only [discChart, one_mul]
    exact hf.edge_right _ (norm_stripMap_of_re_eq_one (by simp))
      (re_stripMap_pos_of_re_eq_one (by simp)).le

/-- Below the first puncture. -/
theorem isStripSolution_lower (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f) :
    IsStripSolution Tb Ta (fun p => J (discChart 1 (p.1 + p.2 * I))) lowerDomain
      (cornerForm 1 f) :=
  hf.isStripSolution isOpen_lowerDomain fun t ht => by
    have ht' : t < 0 := ht.resolve_left (lt_irrefl _)
    exact ⟨ht'.ne, (ht'.trans_le hf.height_nonneg).ne, hf.edge_lower t ht'.le⟩

/-- Between the punctures. -/
theorem isStripSolution_middle (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f) {b : ℝ}
    (hb : b ≤ h) :
    IsStripSolution Tc Ta (fun p => J (discChart 1 (p.1 + p.2 * I))) (middleDomain b)
      (cornerForm 1 f) :=
  hf.isStripSolution (isOpen_middleDomain b) fun t ht => by
    obtain ⟨h0, h1⟩ := ht.resolve_left (lt_irrefl _)
    exact ⟨h0.ne', (h1.trans_le hb).ne, hf.edge_middle t h0.le (h1.trans_le hb).le⟩

/-- Above the second puncture. -/
theorem isStripSolution_above (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f) {b : ℝ}
    (hb : h ≤ b) :
    IsStripSolution Td Ta (fun p => J (discChart 1 (p.1 + p.2 * I))) (aboveDomain b)
      (cornerForm 1 f) :=
  hf.isStripSolution (isOpen_aboveDomain b) fun t ht => by
    have ht' : b < t := ht.resolve_left (lt_irrefl _)
    exact ⟨((hf.height_nonneg.trans hb).trans_lt ht').ne', (hb.trans_lt ht').ne',
      hf.edge_upper t (hb.trans ht'.le)⟩

end IsHolomorphicRectangle

end FloerAnalysis
