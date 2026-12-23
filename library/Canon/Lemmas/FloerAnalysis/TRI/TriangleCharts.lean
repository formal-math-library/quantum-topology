/-
Holomorphic triangles as solutions of the strip equation in three charts.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TRI.PolygonChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# The three charts of a triangle

The triangle is the closed disc with the vertices `-i`, `-1`, `i`.  Read through the map of the
strip onto the disc it is the strip without the origin; on each of the open sets
`{s > 0 or t > 0}` and `{s > 0 or t < 0}` of the plane its two lines carry one boundary condition
each.  Turned by `-i` the same map is a chart near `-1`, on `{t < 0}`.  In these charts a triangle
that is holomorphic and smooth off the vertices solves the equation of the strip, so that the
local theory of strips applies to it.

## Main definitions

* `FloerAnalysis.cornerForm r f`: the map `f` in the coordinates `(s, t)` of the turned strip.
* `FloerAnalysis.upperDomain`, `FloerAnalysis.lowerDomain`, `FloerAnalysis.cornerDomain`: the
  domains of the three charts.

## Main results

* `FloerAnalysis.isStripSolution_upper`, `FloerAnalysis.isStripSolution_lower`,
  `FloerAnalysis.isStripSolution_corner`: the three solutions.
* `FloerAnalysis.mfderiv_cornerForm_equation`: the equation, from smoothness inside alone.
* `FloerAnalysis.exists_mem_upper_or_lower`: the charts cover the disc without the vertices.
-/

open Complex Set HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- The vertices of the triangle. -/
def triangleVertices : Set ℂ :=
  {-I, -1, I}

/-- The map `f` of the disc in the coordinates of the strip turned by `r`. -/
def cornerForm {X : Type*} (r : ℂ) (f : ℂ → X) (p : ℝ × ℝ) : X :=
  f (discChart r (p.1 + p.2 * I))

/-- The part `s > 0` or `t > 0` of the plane. -/
def upperDomain : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∨ 0 < p.2}

/-- The part `s > 0` or `t < 0` of the plane. -/
def lowerDomain : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∨ p.2 < 0}

/-- The part `t < 0` of the plane. -/
def cornerDomain : Set (ℝ × ℝ) :=
  {p | p.2 < 0}

/-- The upper domain is open. -/
theorem isOpen_upperDomain : IsOpen upperDomain :=
  (isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_const continuous_snd)

/-- The lower domain is open. -/
theorem isOpen_lowerDomain : IsOpen lowerDomain :=
  (isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_snd continuous_const)

/-- The domain at the corner is open. -/
theorem isOpen_cornerDomain : IsOpen cornerDomain :=
  isOpen_lt continuous_snd continuous_const

/-- The coordinate of a point of the plane has the first coordinate as real part. -/
theorem re_coord (p : ℝ × ℝ) : ((p.1 : ℂ) + p.2 * I).re = p.1 := by simp

/-- The coordinate of a point of the plane has the second coordinate as imaginary part. -/
theorem im_coord (p : ℝ × ℝ) : ((p.1 : ℂ) + p.2 * I).im = p.2 := by simp

/-- The coordinate of the plane followed by a turned chart is smooth on the closed strip. -/
theorem contDiffAt_discChart_coord {r : ℂ} {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => discChart r (q.1 + q.2 * I)) p := by
  have hE : cexp (π * I * ((p.1 : ℂ) + p.2 * I)) + I ≠ 0 :=
    exp_pi_I_mul_add_I_ne_zero (by rw [re_coord]; exact hp.1) (by rw [re_coord]; exact hp.2)
  refine contDiffAt_const.mul ((StripDisc.contDiffAt_stripMap hE).comp p
    (f := fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I) ?_)
  exact ((ofRealCLM.contDiff.comp contDiff_fst).add
    ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffAt

/-- The strip without the origin avoids the vertices. -/
theorem stripMap_notMem_vertices {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) (h0 : w ≠ 0) :
    stripMap w ∉ triangleVertices := by
  simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2),
    fun h => h0 ((stripMap_eq_neg_one_iff hw).1 h), stripMap_ne_I hw⟩

/-- The lower half of the turned strip avoids the vertices. -/
theorem discChart_notMem_vertices {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) (him : w.im < 0) :
    discChart (-I) w ∉ triangleVertices := by
  have hneg := (im_stripMap_neg_iff hw).2 him
  have h1 := stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)
  simp only [triangleVertices, discChart, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨fun h => ?_, fun h => h1 ?_, fun h => ?_⟩
  · rw [show stripMap w = 1 by linear_combination I * h + (stripMap w - 1) * I_mul_I] at hneg
    simp at hneg
  · linear_combination I * h + stripMap w * I_mul_I
  · rw [show stripMap w = -1 by linear_combination I * h + (stripMap w + 1) * I_mul_I] at hneg
    simp at hneg

/-- The two charts of the strip cover the disc without the vertices. -/
theorem exists_mem_upper_or_lower {z : ℂ} (hz : ‖z‖ ≤ 1) (hv : z ∉ triangleVertices) :
    ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (p ∈ upperDomain ∨ p ∈ lowerDomain) ∧ discChart 1 (p.1 + p.2 * I) = z := by
  simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hv
  have hm := re_stripInv_mem hz hv.1 hv.2.2
  refine ⟨((stripInv z).re, (stripInv z).im), ⟨hm, mem_univ _⟩, ?_, ?_⟩
  · by_contra h
    simp only [upperDomain, lowerDomain, mem_ofPred_eq, not_or, not_lt] at h
    have hw0 : stripInv z = 0 := Complex.ext (le_antisymm h.1.1 hm.1) (le_antisymm h.1.2 h.2.2)
    have := stripMap_stripInv_of_ne hz hv.1 hv.2.2
    rw [hw0, stripMap_zero_eq] at this
    exact hv.2.1 this.symm
  · rw [discChart, one_mul, re_add_im, stripMap_stripInv_of_ne hz hv.1 hv.2.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : ℂ → X}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A map that is smooth inside the disc is smooth in a turned chart on the open strip. -/
theorem contMDiffAt_cornerForm {r : ℂ} (hr : ‖r‖ = 1)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (Metric.ball 0 1)) {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (cornerForm r f) p := by
  have hwre : ((p.1 : ℂ) + p.2 * I).re ∈ Ioo (0 : ℝ) 1 := by rw [re_coord]; exact hp
  have hz : discChart r (p.1 + p.2 * I) ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (norm_discChart_lt hr hwre)
  refine (hsm.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).comp p
    (f := fun q : ℝ × ℝ => discChart r (q.1 + q.2 * I)) (ContDiffAt.contMDiffAt ?_)
  exact contDiffAt_discChart_coord (r := r) (Ioo_subset_Icc_self hp)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **The equation in a turned chart.**  A map that is smooth inside the disc and holomorphic there
satisfies the equation of the strip on the open strip. -/
theorem mfderiv_cornerForm_equation {r : ℂ} (hr : ‖r‖ = 1)
    (hJ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      J z x (J z x v) = -v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (Metric.ball 0 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z I =
      J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)))
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (cornerForm r f) p (1, 0) +
      J (discChart r (p.1 + p.2 * I)) (cornerForm r f p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (cornerForm r f) p (0, 1)) = 0 := by
  have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Ioo (0 : ℝ) 1 := by rw [re_coord]; exact hp
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_discChart hr (Ioo_subset_Icc_self hre)
  exact mfderiv_comp_chart_equation hJ hsm heq (κ := discChart r)
    (mem_ball_zero_iff.2 (norm_discChart_lt hr hre)) hc.differentiableAt

/-- A map that is smooth on the closed disc without the vertices and holomorphic inside solves
the equation of the strip in a turned chart, on an open set of the plane whose part in the strip
avoids the vertices. -/
theorem isStripSolution_cornerForm {r : ℂ} (hr : ‖r‖ = 1)
    (hJ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      J z x (J z x v) = -v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (Metric.closedBall 0 1 \ triangleVertices))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z I =
      J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)))
    {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (havoid : ∀ p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, discChart r (p.1 + p.2 * I) ∉ triangleVertices)
    {T₀ T₁ : Set X} (h0 : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → cornerForm r f (0, t) ∈ T₀)
    (h1 : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ D → cornerForm r f (1, t) ∈ T₁) :
    IsStripSolution T₀ T₁ (fun p => J (discChart r (p.1 + p.2 * I))) D (cornerForm r f) := by
  refine ⟨hD, ?_, fun p hp => ?_, h0, h1⟩
  · refine hsm.comp (fun p hp => ?_) fun p hp => ⟨mem_closedBall_zero_iff.2
      (norm_discChart_le hr (by rw [re_coord]; exact hp.2.1)), havoid p hp⟩
    exact (contDiffAt_discChart_coord hp.2.1).contDiffWithinAt.contMDiffWithinAt
  · exact mfderiv_cornerForm_equation hr hJ (hsm.mono fun y hy => ⟨Metric.ball_subset_closedBall hy,
      fun h => by rcases h with rfl | rfl | rfl <;> simp at hy⟩) heq hp.2.1

variable {Tα Tβ Tγ : Set X}
  (hJ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
    J z x (J z x v) = -v)
  (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (Metric.closedBall 0 1 \ triangleVertices))
  (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z I =
    J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)))
  (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ Tα)
  (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → f z ∈ Tβ)
  (hγ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → f z ∈ Tγ)

include hJ hsm heq hα hγ in
/-- A holomorphic triangle solves the equation on the upper domain, with the boundary conditions
of the third and the first family. -/
theorem isStripSolution_upper :
    IsStripSolution Tγ Tα (fun p => J (discChart 1 (p.1 + p.2 * I))) upperDomain
      (cornerForm 1 f) := by
  refine isStripSolution_cornerForm norm_one hJ hsm heq isOpen_upperDomain (fun p hp => ?_)
    (fun t ht => ?_) fun t _ => ?_
  · rw [discChart, one_mul]
    refine stripMap_notMem_vertices (by rw [re_coord]; exact hp.2.1) fun h => ?_
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [re_coord, zero_re] at hre
    rw [im_coord, zero_im] at him
    rcases hp.1 with h' | h' <;> linarith
  all_goals simp only [cornerForm, discChart, one_mul]
  · have ht' : 0 < t := ht.resolve_left (lt_irrefl _)
    refine hγ _ (norm_stripMap_of_re_eq_zero (by simp))
      (re_stripMap_neg_of_re_eq_zero (by simp)).le ((im_stripMap_pos_iff (by simp)).2 ?_).le
    simpa using ht'
  · exact hα _ (norm_stripMap_of_re_eq_one (by simp)) (re_stripMap_pos_of_re_eq_one (by simp)).le

include hJ hsm heq hα hβ in
/-- A holomorphic triangle solves the equation on the lower domain, with the boundary conditions
of the second and the first family. -/
theorem isStripSolution_lower :
    IsStripSolution Tβ Tα (fun p => J (discChart 1 (p.1 + p.2 * I))) lowerDomain
      (cornerForm 1 f) := by
  refine isStripSolution_cornerForm norm_one hJ hsm heq isOpen_lowerDomain (fun p hp => ?_)
    (fun t ht => ?_) fun t _ => ?_
  · rw [discChart, one_mul]
    refine stripMap_notMem_vertices (by rw [re_coord]; exact hp.2.1) fun h => ?_
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [re_coord, zero_re] at hre
    rw [im_coord, zero_im] at him
    rcases hp.1 with h' | h' <;> linarith
  all_goals simp only [cornerForm, discChart, one_mul]
  · have ht' : t < 0 := ht.resolve_left (lt_irrefl _)
    refine hβ _ (norm_stripMap_of_re_eq_zero (by simp))
      (re_stripMap_neg_of_re_eq_zero (by simp)).le ((im_stripMap_neg_iff (by simp)).2 ?_).le
    simpa using ht'
  · exact hα _ (norm_stripMap_of_re_eq_one (by simp)) (re_stripMap_pos_of_re_eq_one (by simp)).le

include hJ hsm heq hβ hγ in
/-- A holomorphic triangle solves the equation in the chart at `-1`, with the boundary conditions
of the third and the second family. -/
theorem isStripSolution_corner :
    IsStripSolution Tγ Tβ (fun p => J (discChart (-I) (p.1 + p.2 * I))) cornerDomain
      (cornerForm (-I) f) := by
  refine isStripSolution_cornerForm (by simp) hJ hsm heq isOpen_cornerDomain
    (fun p hp => discChart_notMem_vertices (by rw [re_coord]; exact hp.2.1)
      (by rw [im_coord]; exact hp.1)) (fun t ht => ?_) fun t ht => ?_
  all_goals
    replace ht : t < 0 := ht
    simp only [cornerForm, discChart]
    have him : (stripMap (((0 : ℝ) : ℂ) + t * I)).im < 0 ∧
        (stripMap (((1 : ℝ) : ℂ) + t * I)).im < 0 :=
      ⟨(im_stripMap_neg_iff (by simp)).2 (by simpa using ht),
        (im_stripMap_neg_iff (by simp)).2 (by simpa using ht)⟩
  · refine hγ _ (by simp [norm_stripMap_of_re_eq_zero]) (by simp at him ⊢; linarith [him.1]) ?_
    have := re_stripMap_neg_of_re_eq_zero (w := ((0 : ℝ) : ℂ) + t * I) (by simp)
    simp only [neg_mul, neg_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add]
    linarith
  · refine hβ _ (by simp [norm_stripMap_of_re_eq_one]) (by simp at him ⊢; linarith [him.2]) ?_
    have := re_stripMap_pos_of_re_eq_one (w := ((1 : ℝ) : ℂ) + t * I) (by simp)
    simp only [neg_mul, neg_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add]
    linarith

end FloerAnalysis
