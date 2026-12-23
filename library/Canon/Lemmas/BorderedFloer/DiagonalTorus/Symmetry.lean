/-
The half turn of the diagonal diagram of the solid torus.
-/
import Canon.Lemmas.BorderedFloer.DiagonalTorus.Counts
import Canon.Lemmas.BorderedFloer.TriangleCount
import Canon.Lemmas.FloerAnalysis.CONT.Family.DomainTransport

/-!
# The second triangle

The half turn `(u, v) ↦ (u⁻¹, v⁻¹)` of the torus keeps the curves and the generators of the
diagonal diagram and exchanges the two triangles.  It is holomorphic and turns the chart at the
puncture by a half turn, so it exchanges the curves with the first short chord and those with the
last one, and both counts are one.

## Main results

* `BorderedFloer.DiagonalCounts.isCurve_turn`: curves are carried to curves.
* `BorderedFloer.DiagonalCounts.curveCount_lower`: the count of the second triangle.
-/

noncomputable section

namespace BorderedFloer.DiagonalCounts

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer
open BorderedFloer.AnalyticDiagramTest
open BorderedFloer.TriangleCurve (start finish structureFamily)

/-- The half turn of the torus. -/
def turn : diagonalTorus.Surface ≃ₜ diagonalTorus.Surface :=
  (Homeomorph.inv Circle).prodCongr (Homeomorph.inv Circle)

/-- Its values. -/
theorem turn_apply (q : diagonalTorus.Surface) : turn q = AngleTorus.mk q.1⁻¹ q.2⁻¹ := rfl

/-- It is an involution. -/
theorem turn_turn (q : diagonalTorus.Surface) : turn (turn q) = q :=
  Prod.ext (inv_inv q.1) (inv_inv q.2)

/-- It has order two. -/
theorem turn_symm : turn.symm = turn :=
  Homeomorph.ext fun q => turn.injective ((turn.apply_symm_apply q).trans (turn_turn q).symm)

/-- Half a turn of a coordinate is its inverse. -/
theorem exp_pi_inv : (Circle.exp π)⁻¹ = Circle.exp π := by
  rw [inv_eq_iff_mul_eq_one, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]

/-- The curves are kept. -/
theorem turn_mem_iff (q : diagonalTorus.Surface) :
    (turn q ∈ diagonalTorus.alphaSet ↔ q ∈ diagonalTorus.alphaSet) ∧
      (turn q ∈ diagonalTorus.betaSet ↔ q ∈ diagonalTorus.betaSet) ∧
      (∀ j, turn q ∈ range (diagonalTorus.beta j) ↔ q ∈ range (diagonalTorus.beta j)) ∧
      ∀ i, turn q ∈ range (diagonalTorus.arc i) ↔ q ∈ range (diagonalTorus.arc i) := by
  have hb : ∀ j, turn q ∈ range (diagonalTorus.beta j) ↔ q ∈ range (diagonalTorus.beta j) :=
    fun j => by
      refine ((Set.ext_iff.1 range_diagonal _)).trans
        (Iff.trans ?_ ((Set.ext_iff.1 range_diagonal q)).symm)
      show q.2⁻¹ = q.1⁻¹ * Circle.exp π ↔ q.2 = q.1 * Circle.exp π
      rw [← exp_pi_inv, ← mul_inv, inv_inj, exp_pi_inv]
  have ha : ∀ i, turn q ∈ range (diagonalTorus.arc i) ↔ q ∈ range (diagonalTorus.arc i) :=
    fun i => by
      fin_cases i
      · refine ((Set.ext_iff.1 (range_horizontal 1) _)).trans
          (Iff.trans ?_ ((Set.ext_iff.1 (range_horizontal 1) q)).symm)
        exact inv_eq_one
      · refine ((Set.ext_iff.1 (range_vertical 1) _)).trans
          (Iff.trans ?_ ((Set.ext_iff.1 (range_vertical 1) q)).symm)
        exact inv_eq_one
  refine ⟨?_, by simp only [AnalyticBorderedDiagram.betaSet, mem_iUnion, hb], hb, ha⟩
  simp only [AnalyticBorderedDiagram.alphaSet, mem_union, mem_iUnion, ha]
  have hp : turn q ∈ ({diagonalTorus.puncture} : Set diagonalTorus.Surface) ↔
      q ∈ ({diagonalTorus.puncture} : Set diagonalTorus.Surface) := by
    rw [mem_singleton_iff, mem_singleton_iff]
    constructor <;> intro h
    · rw [← turn_turn q, h]; exact Prod.ext inv_one inv_one
    · rw [h]; exact Prod.ext inv_one inv_one
  rw [hp]
  exact ⟨fun h => h.imp (Or.imp id fun ⟨i, _⟩ => i.elim0) id,
    fun h => h.imp (Or.imp id fun ⟨i, _⟩ => i.elim0) id⟩

/-- The puncture and the generators are fixed. -/
theorem turn_fixed :
    turn diagonalTorus.puncture = diagonalTorus.puncture ∧ turn '' start.1 = start.1 ∧
      turn '' finish.1 = finish.1 :=
  ⟨Prod.ext inv_one inv_one,
    (image_singleton).trans (congrArg ({·}) (Prod.ext exp_pi_inv inv_one)),
    (image_singleton).trans (congrArg ({·}) (Prod.ext inv_one exp_pi_inv))⟩

/-- The middle band is kept. -/
theorem turn_band {z : ℂ} (hz : z ∈ middleBand) :
    turn (proj z) ∈ proj '' middleBand := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  refine ⟨⟨2 * π - z.re, 2 * π - z.im⟩, ⟨by simp only; linarith, by simp only; linarith,
    by simp only; linarith, by simp only; linarith, by simp only; linarith,
    by simp only; linarith⟩, Prod.ext ?_ ?_⟩
  · show Circle.exp (2 * π - z.re) = (Circle.exp z.re)⁻¹
    rw [Circle.exp_sub, Circle.exp_two_pi, one_div]
  · show Circle.exp (2 * π - z.im) = (Circle.exp z.im)⁻¹
    rw [Circle.exp_sub, Circle.exp_two_pi, one_div]

/-- The regions are carried to regions. -/
theorem image_component {a : diagonalTorus.Surface}
    (ha : a ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet) :
    turn '' connectedComponentIn (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)ᶜ a =
      connectedComponentIn (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)ᶜ (turn a) := by
  rw [turn.image_connectedComponentIn ha]
  congr 1
  ext b
  constructor
  · rintro ⟨c, hc, rfl⟩
    simpa [(turn_mem_iff c).1, (turn_mem_iff c).2.1] using hc
  · exact fun hb => ⟨turn b, by simpa [(turn_mem_iff b).1, (turn_mem_iff b).2.1] using hb,
      turn_turn b⟩

/-- The region of the basepoint is kept. -/
theorem turn_mem_baseRegion {q : diagonalTorus.Surface}
    (hq : turn q ∈ diagonalTorus.baseRegion) : q ∈ diagonalTorus.baseRegion := by
  obtain ⟨a, ha, hc⟩ := mem_iUnion₂.1 hq
  have hπ := Real.pi_gt_three
  set S := (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)ᶜ with hS
  obtain ⟨hconv, hsub⟩ := pieces_spec (Or.inr (Or.inl rfl) : middleBand = upperTriangle ∨
    middleBand = middleBand ∨ middleBand = lowerTriangle)
  rw [← compl_eq_univ_sdiff] at hsub
  have haB : a ∈ proj '' middleBand := by
    obtain ⟨w, hw | hw, rfl⟩ := baseRay_subset_band ha
    · exact ⟨w, hw, rfl⟩
    · exfalso
      obtain ⟨r, hr, hrw⟩ := ha
      have hb : (0 : ℝ) < r * (√2 / 2) ∧ r * (√2 / 2) < 1 := by
        have h2 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
        exact ⟨mul_pos hr.1 (by positivity), by nlinarith [hr.1, hr.2]⟩
      have e : proj (rotation.symm (r : ℂ)) = proj w := by
        refine Eq.trans ?_ hrw
        change _ = AngleTorus.mk ((1 : Circle) * _) ((1 : Circle) * _)
        rw [one_mul, one_mul]
        rfl
      have hv : (rotation.symm (r : ℂ)).re = r * (√2 / 2) := by
        change ((Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * _).re = _
        rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, neg_neg]
        simp [-Complex.ofReal_div, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        ring
      obtain ⟨h4, h5, h6⟩ := hw
      have e1 := (TriangleCurve.exp_eq_exp_iff (a := (rotation.symm (r : ℂ)).re) (b := w.re)
        (by rw [hv]; exact abs_lt.2 ⟨by linarith, by linarith⟩)).1 (congrArg Prod.fst e)
      linarith
  have hta : turn a ∈ connectedComponentIn S a := by
    obtain ⟨z, hz, rfl⟩ := haB
    exact (hconv.isPreconnected.image _ continuous_proj.continuousOn).subset_connectedComponentIn
      ⟨z, hz, rfl⟩ hsub (turn_band hz)
  obtain ⟨b, hb, e⟩ : turn q ∈ turn '' connectedComponentIn S a := by
    rw [image_component (connectedComponentIn_subset _ _ (mem_connectedComponentIn
      (hsub haB))), ← connectedComponentIn_eq hta]
    exact hc
  exact mem_iUnion₂.2 ⟨a, ha, turn.injective e ▸ hb⟩

/-- The two angles with their signs changed, as a map of the torus. -/
def negAngles (q : AngleTorus) : AngleTorus := AngleTorus.mk q.1⁻¹ q.2⁻¹

/-- The inverse of the angles in the chart at `(1, 1)`, or at any point and its image. -/
theorem chart_negAngles (p : AngleTorus) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      AngleTorus.chart (negAngles p) (negAngles ((AngleTorus.chart p).symm z)) = -z := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos] with z hz
  have hz' : ‖z‖ < π := mem_ball_zero_iff.1 hz
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz')
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz')
  have key : ∀ (u : Circle) (t : ℝ), -π < t → t < π →
      angleChart u⁻¹ (u * Circle.exp t)⁻¹ = -t := fun u t ht ht' => by
    rw [mul_inv, ← Circle.exp_neg]
    exact angleChart_mul_exp _ (by linarith) (by linarith)
  rw [chart_apply, chart_symm_apply]
  show ((angleChart p.1⁻¹ (p.1 * Circle.exp z.re)⁻¹ : ℝ) : ℂ) +
    ((angleChart p.2⁻¹ (p.2 * Circle.exp z.im)⁻¹ : ℝ) : ℂ) * Complex.I = -z
  rw [key _ _ h1.1 h1.2, key _ _ h2.1 h2.2]
  apply Complex.ext <;> simp

/-- The chart at a point has the value zero there. -/
theorem chart_self (p : AngleTorus) : AngleTorus.chart p p = 0 := by
  simp [chart_apply, angleChart_apply]

/-- The derivative is minus one. -/
theorem hasMFDerivAt_negAngles (p : AngleTorus) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) negAngles p (-ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨(continuous_mk AngleTorus.continuous_fst.inv AngleTorus.continuous_snd.inv).continuousAt,
    ?_⟩
  rw [show extChartAt 𝓘(ℝ, ℂ) p p = (0 : ℂ) from chart_self p]
  exact ((hasFDerivAt_id (0 : ℂ)).neg.congr_of_eventuallyEq
    (chart_negAngles p)).hasFDerivWithinAt

/-- The map is smooth. -/
theorem contMDiff_negAngles : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ negAngles := fun p => by
  refine contMDiffAt_iff.2
    ⟨(continuous_mk AngleTorus.continuous_fst.inv AngleTorus.continuous_snd.inv).continuousAt, ?_⟩
  rw [show extChartAt 𝓘(ℝ, ℂ) p p = (0 : ℂ) from chart_self p]
  exact (contDiffAt_id.neg.congr_of_eventuallyEq (chart_negAngles p)).contDiffWithinAt

/-- The half turn is smooth with derivative minus one. -/
theorem hasMFDerivAt_turn (p : diagonalTorus.Surface) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ turn ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) turn p (-ContinuousLinearMap.id ℝ ℂ) :=
  ⟨contMDiff_negAngles, hasMFDerivAt_negAngles p⟩

/-- Near the puncture the chart changes its sign. -/
theorem endChart_negAngles {q : AngleTorus} (hq : q ∈ (endChart (AngleTorus.mk 1 1)).source) :
    negAngles q ∈ (endChart (AngleTorus.mk 1 1)).source ∧
      endChart (AngleTorus.mk 1 1) (negAngles q) = -endChart (AngleTorus.mk 1 1) q := by
  obtain ⟨h1, h2⟩ := (mem_endChart_source _ _).1 hq
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Metric.ball (0 : ℂ) 1,
      (AngleTorus.chart (AngleTorus.mk 1 1)).symm z = q :=
    ⟨_, mem_ball_zero_iff.2 h2, (AngleTorus.chart _).left_inv h1⟩
  have hz' : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have e : negAngles ((AngleTorus.chart (AngleTorus.mk 1 1)).symm z) =
      (AngleTorus.chart (AngleTorus.mk 1 1)).symm (-z) := by
    rw [chart_symm_apply, chart_symm_apply, negAngles]
    simp [AngleTorus.mk, Circle.exp_neg]
    rfl
  have hr := (AngleTorus.chart (AngleTorus.mk 1 1)).right_inv (ball_subset_target _ hz)
  have hr' := (AngleTorus.chart (AngleTorus.mk 1 1)).right_inv (ball_subset_target _ hz')
  refine ⟨(mem_endChart_source _ _).2 ⟨?_, ?_⟩, ?_⟩
  · rw [e]
    exact (AngleTorus.chart _).map_target (ball_subset_target _ hz')
  · rw [e, hr']
    exact mem_ball_zero_iff.1 hz'
  · show rotation (AngleTorus.chart (AngleTorus.mk 1 1) (negAngles _)) =
      -rotation (AngleTorus.chart (AngleTorus.mk 1 1) _)
    rw [e, hr, hr']
    exact mul_neg _ _

/-- The two short chords correspond: their ends are opposite. -/
def Opposite (c c' : Fin 4 × Fin 4) : Prop :=
  (c = (0, 1) ∧ c' = (2, 3)) ∨ (c = (2, 3) ∧ c' = (0, 1))

/-- The directions of opposite chords differ by half a turn. -/
theorem exists_shift {c c' : Fin 4 × Fin 4} (h : Opposite c c') :
    ∃ δ : ℝ, (δ = π ∨ δ = -π) ∧ directions c'.1 = directions c.1 + δ ∧
      directions c'.2 = directions c.2 + δ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨-π, Or.inr rfl, by simp [directions]; ring, by simp [directions]; ring⟩
  · exact ⟨π, Or.inl rfl, by simp [directions]; ring, by simp [directions]; ring⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {c c' : Fin 4 × Fin 4} {Pm Pp E : Set X} {u : X → diagonalTorus.Surface} {v : X → ℂ}

/-- A chord is carried to the opposite one. -/
theorem hasChord_turn (hcc : Opposite c c') {q : X} (h : diagonalTorus.HasChord u q c) :
    diagonalTorus.HasChord (turn ∘ u) q c' := by
  obtain ⟨δ, hδ, e1, e2⟩ := exists_shift hcc
  obtain ⟨-, U, hU, θ, hθc, hθ, hends⟩ := h
  have hexp : Complex.exp ((δ : ℂ) * Complex.I) = -1 := by
    rcases hδ with rfl | rfl
    · exact Complex.exp_pi_mul_I
    · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  refine ⟨by rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide, U, hU, fun r => θ r + δ,
    hθc.add continuousOn_const, fun r hr => ?_, fun U' hU' a ha => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hθ r hr
    obtain ⟨h4, h5⟩ : turn (u r) ∈ diagonalTorus.endChart.source ∧
        diagonalTorus.endChart (turn (u r)) = -diagonalTorus.endChart (u r) :=
      endChart_negAngles h1
    refine ⟨h4, ?_, ?_, ?_⟩
    · show diagonalTorus.endChart (turn (u r)) = _
      rw [Function.comp_apply, h5, norm_neg, Complex.ofReal_add, add_mul, Complex.exp_add, hexp]
      conv_lhs => rw [h2]
      ring
    · show directions c'.2 ≤ θ r + δ
      rw [e2]; exact add_le_add_left h3.1 δ
    · show θ r + δ ≤ directions c'.1
      rw [e1]; exact add_le_add_left h3.2 δ
  · rcases ha with rfl | rfl
    · obtain ⟨r, hr, er⟩ := hends U' hU' c.1 (Or.inl rfl)
      exact ⟨r, hr, by show θ r + δ = directions c'.1; rw [er, e1]; rfl⟩
    · obtain ⟨r, hr, er⟩ := hends U' hU' c.2 (Or.inr rfl)
      exact ⟨r, hr, by show θ r + δ = directions c'.2; rw [er, e2]; rfl⟩

/-- **Curves are carried to curves.** -/
theorem isCurve_turn (hcc : Opposite c c')
    (h : diagonalTorus.IsEmbeddedCurve structureFamily start finish [{c}] Pm Pp E u v) :
    diagonalTorus.IsEmbeddedCurve structureFamily start finish [{c'}] Pm Pp E (turn ∘ u) v where
  source := h.source
  punctures := h.punctures
  continuous := ⟨turn.continuous.comp h.continuous.1, h.continuous.2⟩
  holomorphic e he := by
    intro s U W
    obtain ⟨hsm, hW, heq⟩ := h.holomorphic e he
    refine ⟨(hasMFDerivAt_turn diagonalTorus.puncture).1.comp_contMDiffOn hsm, hW, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := heq z hz
    have hso : IsOpen s := (isOpen_lt continuous_const Complex.continuous_im).inter
      (e.open_target.preimage EuclideanHalfSpace.continuous_ofComplex)
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z :=
      (hsm.contMDiffAt (hso.mem_nhds hz)).mdifferentiableAt (by simp)
    have hU : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z = _ :=
      ((hasMFDerivAt_turn _).2.comp z hd.hasMFDerivAt).mfderiv
    rw [hU]
    refine ⟨?_, h2.imp_left fun hne h0 => hne (neg_eq_zero.1 h0)⟩
    show -_ = (Complex.I * -_ : ℂ)
    rw [mul_neg]
    exact congrArg Neg.neg h1
  strip := h.strip
  boundary q hq := (h.boundary q hq).imp (And.imp_right ((turn_mem_iff _).1.2 ·))
    (And.imp_right ((turn_mem_iff _).2.1.2 ·))
  eq_puncture_iff q := by
    rw [← h.eq_puncture_iff, Function.comp_apply]
    conv_lhs => rw [← turn_fixed.1]
    exact turn.injective.eq_iff
  tendsto := h.tendsto
  asymptotic := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.asymptotic
    exact ⟨⟨turn.injective.comp_injOn h1, by rw [image_comp, h2, turn_fixed.2.1]⟩,
      turn.injective.comp_injOn h3, by rw [image_comp, h4, turn_fixed.2.2]⟩
  branchedCover := h.branchedCover
  monotone t := by
    obtain ⟨hb, -, harc⟩ := h.monotone t
    refine ⟨fun j => ?_, fun i => i.elim0, fun i => ?_⟩
    · simp only [Function.comp_apply, (turn_mem_iff _).2.2.1]
      exact hb j
    · simp only [Function.comp_apply, (turn_mem_iff _).2.2.2]
      exact harc i
  avoids q hq := h.avoids q (turn_mem_baseRegion hq)
  embedded a ha b hb hab := h.embedded ha hb
    (Prod.ext (turn.injective (congrArg Prod.fst hab :)) (congrArg Prod.snd hab :))
  nonempty_chords := by simp
  chords := by
    obtain ⟨t, lab, ht, hlab, hq⟩ := h.chords
    have h1 : ∀ q : E, (lab q).2 = c := fun q => by
      have := hlab.mapsTo (mem_univ q)
      simpa using this
    refine ⟨t, fun q => ((lab q).1, c'), ht, ⟨fun q _ => by simp, fun a _ b _ e =>
      hlab.injOn trivial trivial (Prod.ext (Prod.mk.inj e).1 ((h1 a).trans (h1 b).symm)),
      fun l hl => ?_⟩, fun q => ⟨(hq q).1, hasChord_turn hcc ((h1 q) ▸ (hq q).2)⟩⟩
    obtain ⟨q, -, e⟩ := hlab.surjOn (show ((l.1, c) : _) ∈ {l : Fin [({c} : Finset _)].length ×
      (Fin (4 * 1) × Fin (4 * 1)) | l.2 ∈ [({c} : Finset _)][(l.1 : ℕ)]} by simp)
    refine ⟨q, trivial, Prod.ext (congrArg Prod.fst e :) ?_⟩
    exact (Finset.mem_singleton.1 (by simpa using hl)).symm

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- Domains are carried along. -/
theorem isDomain_turn {n : diagonalTorus.Surface → ℤ} (hn : diagonalTorus.IsDomain u n) :
    diagonalTorus.IsDomain (turn ∘ u) (n ∘ turn) := by
  obtain ⟨hc, B, hB, hn⟩ := hn
  have hoff : ∀ b, b ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet →
      turn b ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet := fun b hb => by
    simpa [(turn_mem_iff b).1, (turn_mem_iff b).2.1] using hb
  refine ⟨fun a ha b hb => hc _ (hoff a ha) _ (image_component ha ▸ mem_image_of_mem turn hb),
    turn '' B, hB.image _, fun b hb => ?_⟩
  have hbB : turn b ∉ B := fun h => hb (Or.inr ⟨_, h, turn_turn b⟩)
  rw [Function.comp_apply, hn _ fun h => h.elim (hoff b fun h' => hb (Or.inl h')) hbB]
  congr 2
  ext q
  simp only [mem_preimage, mem_singleton_iff, Function.comp_apply]
  exact ⟨fun h => h ▸ turn_turn b, fun h => h ▸ (turn_turn _).symm⟩

/-- **The second triangle has embedded index one.** -/
theorem embeddedIndex_lower :
    diagonalTorus.embeddedIndex start finish (TriangleCurve.multiplicity ∘ turn)
      [{((2 : Fin 4), (3 : Fin 4))}] = 1 := by
  classical
  have hn := TriangleCurve.isDomain_triangle
  have hc := isCurve_turn (Or.inl ⟨rfl, rfl⟩) TriangleCurve.isCurve_triangle
  have hn' := isDomain_turn hn
  -- the crossings and the regions
  have hA : (fun _ : Fin 1 => diagonalTorus.alphaSet) =
      fun _ : Fin 1 => turn '' diagonalTorus.alphaSet := funext fun _ =>
    Set.ext fun q => ⟨fun h => ⟨turn q, (turn_mem_iff q).1.2 h, turn_turn q⟩,
      fun ⟨p, hp, e⟩ => e ▸ (turn_mem_iff p).1.2 hp⟩
  have hB : (fun _ : Fin 1 => diagonalTorus.betaSet) =
      fun _ : Fin 1 => turn '' diagonalTorus.betaSet := funext fun _ =>
    Set.ext fun q => ⟨fun h => ⟨turn q, (turn_mem_iff q).2.1.2 h, turn_turn q⟩,
      fun ⟨p, hp, e⟩ => e ▸ (turn_mem_iff p).2.1.2 hp⟩
  have hoff : FloerAnalysis.offCurves (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet) =
        (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)ᶜ := by
    simp only [FloerAnalysis.offCurves, FloerAnalysis.curveUnion, iUnion_const]
  have hR : ∀ R ∈ FloerAnalysis.regions (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet), ∀ s ∈ R,
        (TriangleCurve.multiplicity ∘ turn) s =
          FloerAnalysis.regionValue (TriangleCurve.multiplicity ∘ turn) R := by
    rintro _ ⟨a, ha', rfl⟩ s hs
    rw [hoff] at ha' hs ⊢
    have hne :
        (connectedComponentIn (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)ᶜ a).Nonempty :=
      ⟨a, mem_connectedComponentIn ha'⟩
    rw [FloerAnalysis.regionValue, dif_pos hne, hn'.1 a ha' s hs, hn'.1 a ha' _ hne.some_mem]
  have hp : ∀ p ∈ FloerAnalysis.offCurves (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet),
      ∀ q ∈ connectedComponentIn (FloerAnalysis.offCurves
        (fun _ : Fin 1 => diagonalTorus.alphaSet) fun _ : Fin 1 => diagonalTorus.betaSet) p,
        (TriangleCurve.multiplicity ∘ turn) q = (TriangleCurve.multiplicity ∘ turn) p := by
    rw [hoff]
    exact hn'.1
  rw [hA, hB] at hR hp
  have hcomp : (TriangleCurve.multiplicity ∘ turn) ∘ turn = TriangleCurve.multiplicity :=
    funext fun a => congrArg _ (turn_turn a)
  have he := FloerAnalysis.eulerMeasure_image (h := turn)
    (f := TriangleCurve.multiplicity ∘ turn) hR
  have hq := FloerAnalysis.pointMeasureAt_image (h := turn)
    (f := TriangleCurve.multiplicity ∘ turn) hp
  rw [hcomp] at he hq
  rw [← hA, ← hB] at he hq
  -- the sectors
  have hsector : ∀ j : Fin (4 * 1 + 1),
      (TriangleCurve.multiplicity ∘ turn) (diagonalTorus.sectorPoint j) =
        if (j : ℕ) = 3 then 1 else 0 := by
    intro j
    have hπ := Real.pi_pos
    unfold AnalyticBorderedDiagram.sectorPoint
    rw [show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      EastInfinity.domain_eq_chordCount hc univ_mem
        (split_spec (TriangleCurve.structureFamily_mem univ)).2.2 hn' ⟨by norm_num, by norm_num⟩
        ?_ ?_]
    · simp only [EastInfinity.chordCount, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Finset.filter_singleton, show diagonalTorus.angle = directions
          from rfl]
      obtain ⟨j, hj⟩ := j
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;>
        first
        | (rw [if_pos ⟨by simp [directions]; linarith,
            by simp [directions]; linarith⟩]; simp)
        | (rw [if_neg fun h => by simp [directions] at h; linarith [h.1, h.2]]
           simp)
    · obtain ⟨j, hj⟩ := j
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [directions, diagonalTorus, mem_Ioc] <;> constructor <;> linarith
    · intro p
      obtain ⟨j, hj⟩ := j
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> fin_cases p <;>
        norm_num [directions, diagonalTorus] <;> intro e <;> linarith
  have hU := TriangleCurve.embeddedIndex_triangle
  rw [AnalyticBorderedDiagram.embeddedIndex, TriangleCurve.eulerMeasure_triangle,
    show twiceIotaSequence ([{((0 : Fin 4), (1 : Fin 4))}] : List (Finset (Fin 4 × Fin 4))) =
      -1 by decide] at hU
  have hs := TriangleCurve.eulerMeasure_triangle
  rw [AnalyticBorderedDiagram.eulerMeasure, Fin.sum_univ_four] at hs
  simp only [TriangleCurve.multiplicity_sectorPoint] at hs
  norm_num at hs
  have hpt : ∀ g : diagonalTorus.Generator, turn '' g.1 = g.1 →
      ∑ᶠ a ∈ g.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => diagonalTorus.alphaSet)
          (fun _ : Fin 1 => diagonalTorus.betaSet) (TriangleCurve.multiplicity ∘ turn) a =
        ∑ᶠ a ∈ g.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => diagonalTorus.alphaSet)
          (fun _ : Fin 1 => diagonalTorus.betaSet) TriangleCurve.multiplicity a := fun g hg => by
    conv_lhs => rw [← hg, finsum_mem_image turn.injective.injOn]
    exact finsum_mem_congr rfl fun a _ => hq a
  rw [AnalyticBorderedDiagram.embeddedIndex, hpt _ turn_fixed.2.1, hpt _ turn_fixed.2.2,
    AnalyticBorderedDiagram.eulerMeasure, he, Fin.sum_univ_four,
    show twiceIotaSequence ([{((2 : Fin 4), (3 : Fin 4))}] : List (Finset (Fin 4 × Fin 4))) =
      -1 by decide]
  simp only [hsector]
  norm_num at hU ⊢
  linarith

/-- **The count of the second triangle is one.** -/
theorem curveCount_lower :
    diagonalTorus.curveCount structureFamily start finish [{((2 : Fin 4), (3 : Fin 4))}] = 1 := by
  let Φ : diagonalTorus.Surface × ℂ → diagonalTorus.Surface × ℂ := fun w => (turn w.1, w.2)
  have horb : ∀ C, (fun C' => Φ '' C') '' diagonalTorus.translates C =
      diagonalTorus.translates (Φ '' C) := fun C => by
    simp only [AnalyticBorderedDiagram.translates, ← range_comp, Function.comp_def, image_image,
      Φ]
  set C₀ := (fun z => (TriangleCurve.triangleMap z, TrivialStrip.strip 1 z)) ''
    (TrivialStrip.bottom ∪ TrivialStrip.top ∪ {TriangleCurve.vertex})ᶜ with hC₀
  have key : {O | ∃ n, diagonalTorus.embeddedIndex start finish n
      [{((2 : Fin 4), (3 : Fin 4))}] = 1 ∧ O ∈ diagonalTorus.imageModuliSpace structureFamily start
        finish n [{((2 : Fin 4), (3 : Fin 4))}]} = {diagonalTorus.translates (Φ '' C₀)} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨_, embeddedIndex_lower, mem_image_of_mem _
      ⟨_, _, _, _, _, _, turn ∘ TriangleCurve.triangleMap, TrivialStrip.strip 1,
        isCurve_turn (Or.inl ⟨rfl, rfl⟩) TriangleCurve.isCurve_triangle,
        isDomain_turn TriangleCurve.isDomain_triangle, by rw [hC₀, image_image]; rfl⟩⟩, ?_⟩
    rintro O ⟨n, -, C, ⟨X, _, _, Pm, Pp, E, u, v, hC, hn, rfl⟩, rfl⟩
    have := hC.source.1
    have := hC.source.2
    obtain ⟨r, hr⟩ := TriangleCurve.exists_image_eq_translate
      (isCurve_turn (Or.inr ⟨rfl, rfl⟩) hC) (isDomain_turn hn)
    rw [← TriangleCurve.translates_translate _ r]
    refine congrArg _ ?_
    rw [hC₀, ← hr, image_image, image_image]
    refine image_congr fun q _ => ?_
    simp only [Φ, Function.comp_apply, turn_turn]
  rw [AnalyticBorderedDiagram.curveCount_eq_imageCount
      ⟨univ, univ_mem, TriangleCurve.structureFamily_mem univ⟩,
    AnalyticBorderedDiagram.imageCount, key, ncard_singleton, Nat.cast_one]

end BorderedFloer.DiagonalCounts

end
