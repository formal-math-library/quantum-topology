/-
A height on the surface of a bordered diagram that is adapted to an angular field.
-/
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Branches
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerCrossing
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerPuncture
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Push
import Canon.Lemmas.FloerAnalysis.IND.RegionHeight
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A height adapted to an angular field

Squares of defining functions of the curves, the squares of the products of the coordinates at
the crossings and the model with the rays of the ends at the puncture are put together by a
partition of unity.  The result vanishes exactly on the curves, is one of the models near each
crossing and near the puncture, and near the other points of the curves rises or falls along the
field.  So it has no critical point near the curves, and can be made Morse away from them.

## Main definitions

* `BorderedFloer.Strips.Adjunction.IsAdaptedHeight`: the properties of such a height.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_adaptedHeight`: such a height exists.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter HeegaardFloer BorderedFloer.DomainFiniteness
open FloerAnalysis FloerAnalysis.RegionIndex FloerAnalysis.TransverseField

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The ends of the arcs point in different directions. -/
theorem injective_exp_angle :
    Function.Injective fun q => Complex.exp ((H.angle q : ℂ) * Complex.I) := by
  intro q q' h
  have h' : Circle.exp (H.angle q) = Circle.exp (H.angle q') :=
    Subtype.ext (by simpa [Circle.coe_exp] using h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
  obtain ⟨ha, hb⟩ := H.angle_spec.2 q
  obtain ⟨hc, hd⟩ := H.angle_spec.2 q'
  have h1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h2 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
  obtain rfl : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  refine H.angle_spec.1.injective ?_
  simpa using hm

/-- A function `h` with critical points `C`, quadratic in the charts `ψ`, adapted to the field
`V`. -/
structure IsAdaptedHeight (V : H.Surface → ℂ) (h : H.Surface → ℝ) (C : Finset H.Surface)
    (ψ : H.Surface → OpenPartialHomeomorph H.Surface ℂ) (ε₁ ε₂ : H.Surface → ℝ) : Prop where
  /-- It is smooth. -/
  smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ h
  /-- It is non-negative. -/
  nonneg : ∀ x, 0 ≤ h x
  /-- It vanishes exactly on the curves. -/
  eq_zero : ∀ x, h x = 0 ↔ x ∈ H.alphaSet ∪ H.betaSet
  /-- Its other critical points are those of `C`. -/
  critical : ∀ x ∉ H.alphaSet ∪ H.betaSet, chartGradient h x = 0 ↔ x ∈ C
  /-- These are off the curves. -/
  notMem : ∀ p ∈ C, p ∉ H.alphaSet ∪ H.betaSet
  /-- These are quadratic. -/
  quadratic : ∀ p ∈ C, IsQuadraticAt h p (ψ p) (ε₁ p) (ε₂ p)
  /-- Near the curves, off the crossings and the puncture, it rises or falls along the field. -/
  slope : ∀ x ∈ H.alphaSet ∪ H.betaSet, x ∉ H.alphaSet ∩ H.betaSet → x ≠ H.puncture →
    ∀ᶠ y in 𝓝 x, y ∉ H.alphaSet ∪ H.betaSet → fieldSlope h V y ≠ 0
  /-- At a crossing it is the square of the product of the coordinates of a chart. -/
  crossing : ∀ x ∈ H.alphaSet ∩ H.betaSet, ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ,
    IsStraightening ⊤ x Ψ ∧
    (∀ y ∈ Ψ.source, (y ∈ H.alphaSet ↔ (Ψ y).im = 0) ∧ (y ∈ H.betaSet ↔ (Ψ y).re = 0)) ∧
    fieldSlope (fun y => (Ψ y).re) V x ≠ 0 ∧ fieldSlope (fun y => (Ψ y).im) V x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, h y = (Ψ y).re ^ 2 * (Ψ y).im ^ 2
  /-- At the puncture it is the model. -/
  near_puncture : ∀ᶠ y in 𝓝 H.puncture, h y = endModel H.angle (H.endChart y)

variable {H} {V : H.Surface → ℂ}

/-- A lower curve is smooth near a parameter of a point other than the puncture. -/
theorem eventually_smooth_alphaCurve {i : Fin H.alphaCount ⊕ Fin (2 * k)} {s : Circle}
    (hs : alphaCurve H i s ≠ H.puncture) :
    ∀ᶠ t in 𝓝 s, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (alphaCurve H i) t := by
  obtain ⟨hemb, hsm⟩ := alphaCurve_spec H i
  exact (hemb.continuous.continuousAt.eventually_ne hs).mono fun t ht => (hsm t ht).1

/-- The field crosses every lower curve off the puncture. -/
theorem cross_alphaCurve (hV : IsAngularField H V) {i : Fin H.alphaCount ⊕ Fin (2 * k)} {s : Circle}
    (hs : alphaCurve H i s ≠ H.puncture) :
    (conj (velocity (alphaCurve H i) s) * V (alphaCurve H i s)).im ≠ 0 := by
  rcases i with i | i
  exacts [hV.cross_alpha i s, hV.cross_arc i s fun h => hs (h ▸ (H.arc_spec.1 i).2.1)]

/-- **The chart at a point of one curve.** -/
theorem exists_curveChart (hV : IsAngularField H V) {x : H.Surface}
    (hx : x ∈ H.alphaSet ∪ H.betaSet) (hx2 : x ∉ H.alphaSet ∩ H.betaSet) (hne : x ≠ H.puncture) :
    ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ, Ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface ∧
      x ∈ Ψ.source ∧ (Ψ x).im = 0 ∧
      (∀ y ∈ Ψ.source, y ∈ H.alphaSet ∪ H.betaSet ↔ (Ψ y).im = 0) ∧
      fieldSlope (fun y => (Ψ y).im) V x ≠ 0 := by
  rcases hx with hα | hβ
  · obtain ⟨i, s, rfl⟩ := exists_alphaCurve H hα hne
    have hnb : ∀ᶠ y in 𝓝 (alphaCurve H i s),
        y ∈ H.alphaSet ∪ H.betaSet → y ∈ range (alphaCurve H i) := by
      filter_upwards [eventually_mem_range_alphaCurve H hne (mem_range_self s),
        (isClosed_betaSet H).isOpen_compl.mem_nhds fun h => hx2 ⟨hα, h⟩] with y h1 h2 h3
      exact h1 (h3.resolve_right h2)
    obtain ⟨Ψ, hΨ, hs, hax, -, hslope⟩ := exists_axisChart (V := V) (alphaCurve_spec H i).1
      (eventually_smooth_alphaCurve hne) ((alphaCurve_spec H i).2 s hne).2
      ((IndexAdditivity.range_alphaCurve_subset H i).trans subset_union_left) hnb
    exact ⟨Ψ, hΨ, hs, (hax _ hs).1 (Or.inl hα), hax, hslope (cross_alphaCurve hV hne)⟩
  · obtain ⟨j, t, rfl⟩ : ∃ j t, H.beta j t = x := by
      simpa [AnalyticBorderedDiagram.betaSet] using hβ
    have hnb : ∀ᶠ y in 𝓝 (H.beta j t), y ∈ H.alphaSet ∪ H.betaSet → y ∈ range (H.beta j) := by
      filter_upwards [eventually_mem_range_beta H (mem_range_self t),
        (isClosed_alphaSet H).isOpen_compl.mem_nhds fun h => hx2 ⟨h, hβ⟩] with y h1 h2 h3
      exact h1 (h3.resolve_left h2)
    obtain ⟨Ψ, hΨ, hs, hax, -, hslope⟩ := exists_axisChart (V := V)
      (H.circle_spec.1 j).1.isEmbedding
      (Eventually.of_forall fun s => (H.circle_spec.1 j).1.contMDiff s)
      (DomainFiniteness.velocity_ne_zero (H.circle_spec.1 j).1 t)
      ((subset_iUnion (fun j => range (H.beta j)) j).trans subset_union_right) hnb
    exact ⟨Ψ, hΨ, hs, (hax _ hs).1 (Or.inr hβ), hax, hslope (hV.cross_beta j t)⟩

/-- **The chart at a crossing, with the slopes of its coordinates.** -/
theorem exists_crossModel (hV : IsAngularField H V) {x : H.Surface}
    (hx : x ∈ H.alphaSet ∩ H.betaSet) :
    ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ, IsStraightening ⊤ x Ψ ∧
      (∀ y ∈ Ψ.source, (y ∈ H.alphaSet ↔ (Ψ y).im = 0) ∧ (y ∈ H.betaSet ↔ (Ψ y).re = 0)) ∧
      fieldSlope (fun y => (Ψ y).re) V x ≠ 0 ∧ fieldSlope (fun y => (Ψ y).im) V x ≠ 0 := by
  have hne : x ≠ H.puncture := fun h => puncture_notMem_betaSet (H := H) (h ▸ hx.2)
  obtain ⟨i, s, rfl⟩ := exists_alphaCurve H hx.1 hne
  obtain ⟨j, t, hjt⟩ : ∃ j t, H.beta j t = alphaCurve H i s := by
    simpa [AnalyticBorderedDiagram.betaSet] using hx.2
  have hβm : alphaCurve H i s ∈ range (H.beta j) := ⟨t, hjt⟩
  have hαe := eventually_mem_range_alphaCurve H hne (mem_range_self s)
  have hβe := eventually_mem_range_beta H hβm
  have hbs : ∀ᶠ u in 𝓝 t, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (H.beta j) u :=
    Eventually.of_forall fun u => (H.circle_spec.1 j).1.contMDiff u
  have hbv := DomainFiniteness.velocity_ne_zero (H.circle_spec.1 j).1 t
  have hbsub : range (H.beta j) ⊆ H.betaSet := subset_iUnion (fun j => range (H.beta j)) j
  obtain ⟨Ψ, hΨ, hax⟩ := exists_crossChart (alphaCurve_spec H i).1
    (H.circle_spec.1 j).1.isEmbedding (eventually_smooth_alphaCurve hne) hbs hjt.symm
    (IndexAdditivity.transverse_alphaCurve H i j hjt.symm)
    (IndexAdditivity.range_alphaCurve_subset H i) hbsub hαe hβe
  have hΨa := isStraightening_mem_maximalAtlas hΨ
  obtain ⟨hre, him⟩ := contMDiffOn_coordinates hΨa
  have hsrc : Ψ.source ∈ 𝓝 (alphaCurve H i s) := Ψ.open_source.mem_nhds hΨ.mem_source
  have hind := im_conj_chartGradient_ne_zero hΨa hΨ.mem_source
  obtain ⟨Ψa, hΨaA, hsa, haxa, -, hslopea⟩ := exists_axisChart (V := V) (alphaCurve_spec H i).1
    (eventually_smooth_alphaCurve hne) ((alphaCurve_spec H i).2 s hne).2
    (IndexAdditivity.range_alphaCurve_subset H i) hαe
  obtain ⟨Ψb, hΨbA, hsb, haxb, -, hslopeb⟩ := exists_axisChart (V := V)
    (H.circle_spec.1 j).1.isEmbedding hbs hbv hbsub (by rw [hjt]; exact hβe)
  rw [hjt] at hsb hslopeb
  refine ⟨Ψ, hΨ, hax, ?_, ?_⟩
  · refine fieldSlope_ne_zero hΨbA hsb ((haxb _ hsb).1 hx.2)
      ((hre.contMDiffAt hsrc).of_le (by simp)) ?_ (fun h0 => hind (by simp [h0]))
      (hslopeb (by rw [← hjt]; exact hV.cross_beta j t))
    filter_upwards [hsrc, Ψb.open_source.mem_nhds hsb] with y h1 h2 h3
    exact (hax y h1).2.1 ((haxb y h2).2 h3)
  · refine fieldSlope_ne_zero hΨaA hsa ((haxa _ hsa).1 hx.1)
      ((him.contMDiffAt hsrc).of_le (by simp)) ?_ (fun h0 => hind (by simp [h0]))
      (hslopea (cross_alphaCurve hV hne))
    filter_upwards [hsrc, Ψa.open_source.mem_nhds hsa] with y h1 h2 h3
    exact (hax y h1).1.1 ((haxa y h2).2 h3)

variable (H) in
/-- A piece of a height on the open set `U`: smooth, non-negative, zero exactly on the curves,
and near each of their simple points the square of a function that is regular there. -/
def IsHeightPiece (U : Set H.Surface) (g : H.Surface → ℝ) : Prop :=
  IsOpen U ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g U ∧ (∀ y ∈ U, 0 ≤ g y) ∧
    (∀ y ∈ U, g y = 0 ↔ y ∈ H.alphaSet ∪ H.betaSet) ∧
    ∀ y ∈ U, y ∈ H.alphaSet ∪ H.betaSet → y ∉ H.alphaSet ∩ H.betaSet → y ≠ H.puncture →
      ∃ u : H.Surface → ℝ, (∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u z) ∧
        (∀ᶠ z in 𝓝 y, g z = u z ^ 2) ∧ chartGradient u y ≠ 0

/-- The model is a piece at the puncture. -/
theorem isHeightPiece_puncture :
    IsHeightPiece H H.endChart.source (fun y => endModel H.angle (H.endChart y)) := by
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  set φ := H.endChart
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface := endChart_mem H
  have hφr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source :=
    contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)
  refine ⟨φ.open_source, ((contDiff_endModel H.angle).contMDiff).comp_contMDiffOn hφr,
    fun y _ => endModel_nonneg _ _, fun y hy => ?_, fun y hy hK _ hne => ?_⟩
  · have hz : φ y ∈ Metric.ball (0 : ℂ) 1 := htgt ▸ φ.map_source hy
    rw [endModel_eq_zero]
    by_cases h0 : φ y = 0
    · have : y = H.puncture := φ.injOn hy hsrc (h0.trans hctr.symm)
      exact iff_of_true (Or.inl h0) (this ▸ Or.inl (Or.inl (Or.inl rfl)))
    · have h := symm_mem_curves_iff H hz h0
      rw [φ.left_inv hy] at h
      simp only [h0, false_or, h]
  · have hz : φ y ∈ Metric.ball (0 : ℂ) 1 := htgt ▸ φ.map_source hy
    have h0 : φ y ≠ 0 := fun h0 => hne (φ.injOn hy hsrc (h0.trans hctr.symm))
    have h := symm_mem_curves_iff H hz h0
    rw [φ.left_inv hy] at h
    obtain ⟨q, hq⟩ := h.1 hK
    obtain ⟨u, hu, hsq, hreg⟩ := exists_endModel_sq (injective_exp_angle H) q h0 hq
    have hc := (φ.continuousAt hy).tendsto
    have hum : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (fun w => u (φ w)) z := by
      filter_upwards [hc.eventually hu, φ.open_source.mem_nhds hy] with z hz hzs
      exact (hz.contMDiffAt.of_le (by simp)).comp z
        ((hφr.contMDiffAt (φ.open_source.mem_nhds hzs)).of_le (by simp))
    refine ⟨fun w => u (φ w), hum, hc.eventually hsq, fun hz => hreg ?_⟩
    rw [chartGradient_eq hφ hy (differentiableAt_comp_symm hum.self_of_nhds hφ hy),
      mul_eq_zero, map_eq_zero, or_iff_right (toChart_ne_zero hφ hy)] at hz
    rw [dualVector_eq_zero] at hz
    rw [← hz]
    refine (Filter.EventuallyEq.fderiv_eq ?_).symm
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hy)] with w hw
    simp [φ.right_inv hw]

/-- The square of the product of the coordinates is a piece at a crossing. -/
theorem isHeightPiece_crossing {x : H.Surface} {Ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hΨ : IsStraightening ⊤ x Ψ)
    (hax : ∀ y ∈ Ψ.source, (y ∈ H.alphaSet ↔ (Ψ y).im = 0) ∧ (y ∈ H.betaSet ↔ (Ψ y).re = 0)) :
    IsHeightPiece H Ψ.source (fun y => ((Ψ y).re * (Ψ y).im) ^ 2) := by
  have hΨa := isStraightening_mem_maximalAtlas hΨ
  obtain ⟨hre, him⟩ := contMDiffOn_coordinates hΨa
  refine ⟨Ψ.open_source, (hre.mul him).pow 2, fun y _ => sq_nonneg _, fun y hy => ?_,
    fun y hy hK h2 _ => ⟨fun z => (Ψ z).re * (Ψ z).im, ?_, Eventually.of_forall fun _ => rfl, ?_⟩⟩
  · rw [sq_eq_zero_iff, mul_eq_zero, mem_union, (hax y hy).1, (hax y hy).2, or_comm]
  · filter_upwards [Ψ.open_source.mem_nhds hy] with z hz
    exact ((hre.contMDiffAt (Ψ.open_source.mem_nhds hz)).mul
      (him.contMDiffAt (Ψ.open_source.mem_nhds hz))).of_le (by simp)
  · have hnb := Ψ.open_source.mem_nhds hy
    have hg := gradient_mul (k := fun _ => (1 : ℝ)) ((hre.contMDiffAt hnb).of_le (by simp))
      ((him.contMDiffAt hnb).of_le (by simp))
    simp only [gradient, Complex.ofReal_one, one_mul] at hg
    rw [hg]
    have hind := im_conj_chartGradient_ne_zero hΨa hy
    rw [mem_inter_iff, (hax y hy).1, (hax y hy).2] at h2
    rw [mem_union, (hax y hy).1, (hax y hy).2] at hK
    rcases hK with h0 | h0
    · have hR : (Ψ y).re ≠ 0 := fun h1 => h2 ⟨h0, h1⟩
      simp only [h0, Complex.ofReal_zero, zero_mul, add_zero]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR) fun h1 => hind (by simp [h1])
    · have hP : (Ψ y).im ≠ 0 := fun h1 => h2 ⟨h1, h0⟩
      simp only [h0, Complex.ofReal_zero, zero_mul, zero_add]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hP) fun h1 => hind (by simp [h1])

/-- The square of the height over a curve is a piece. -/
theorem isHeightPiece_curve {Ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hΨ : Ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {U : Set H.Surface} (hU : IsOpen U)
    (hUΨ : U ⊆ Ψ.source)
    (hax : ∀ y ∈ Ψ.source, y ∈ H.alphaSet ∪ H.betaSet ↔ (Ψ y).im = 0) :
    IsHeightPiece H U (fun y => (Ψ y).im ^ 2) := by
  obtain ⟨-, him⟩ := contMDiffOn_coordinates hΨ
  refine ⟨hU, (him.pow 2).mono hUΨ, fun y _ => sq_nonneg _, fun y hy => ?_,
    fun y hy _ _ _ => ⟨fun z => (Ψ z).im, ?_, Eventually.of_forall fun _ => rfl, fun h0 => ?_⟩⟩
  · rw [sq_eq_zero_iff, hax y (hUΨ hy)]
  · filter_upwards [Ψ.open_source.mem_nhds (hUΨ hy)] with z hz
    exact (him.contMDiffAt (Ψ.open_source.mem_nhds hz)).of_le (by simp)
  · exact im_conj_chartGradient_ne_zero hΨ (hUΨ hy) (by simp [h0])

/-- Off the curves the constant one is a piece. -/
theorem isHeightPiece_one : IsHeightPiece H (H.alphaSet ∪ H.betaSet)ᶜ fun _ => 1 :=
  ⟨((isClosed_alphaSet H).union (isClosed_betaSet H)).isOpen_compl, contMDiffOn_const,
    fun _ _ => zero_le_one, fun _ hy => iff_of_false one_ne_zero hy,
    fun _ hy hK => absurd hK hy⟩

/-- The crossings and the puncture. -/
def vertices (H : AnalyticBorderedDiagram Z) : Set H.Surface :=
  (H.alphaSet ∩ H.betaSet) ∪ {H.puncture}

/-- They lie on the curves. -/
theorem vertices_subset : vertices H ⊆ H.alphaSet ∪ H.betaSet := by
  rintro x (hx | rfl)
  exacts [Or.inl hx.1, Or.inl (Or.inl (Or.inl rfl))]

variable (H) in
/-- They are finitely many. -/
theorem finite_vertices : (vertices H).Finite :=
  (finite_crossings (H := H)).union (finite_singleton _)

/-- Removing the other vertices keeps a piece. -/
theorem IsHeightPiece.avoid {U : Set H.Surface} {g : H.Surface → ℝ} (h : IsHeightPiece H U g)
    (x : H.Surface) : IsHeightPiece H (U ∩ (vertices H \ {x})ᶜ) g :=
  ⟨h.1.inter ((finite_vertices H).subset sdiff_subset).isClosed.isOpen_compl,
    h.2.1.mono inter_subset_left, fun y hy => h.2.2.1 y hy.1, fun y hy => h.2.2.2.1 y hy.1,
    fun y hy => h.2.2.2.2 y hy.1⟩

/-- **The pieces.** -/
theorem exists_pieces (hV : IsAngularField H V) (x : H.Surface) :
    ∃ (U : Set H.Surface) (g : H.Surface → ℝ), IsHeightPiece H U g ∧ x ∈ U ∧
      (∀ v ∈ vertices H, v ∈ U → v = x) ∧
      (x = H.puncture → U ⊆ H.endChart.source ∧ ∀ y, g y = endModel H.angle (H.endChart y)) ∧
      (x ∈ H.alphaSet ∩ H.betaSet → ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ,
        IsStraightening ⊤ x Ψ ∧
        (∀ y ∈ Ψ.source, (y ∈ H.alphaSet ↔ (Ψ y).im = 0) ∧ (y ∈ H.betaSet ↔ (Ψ y).re = 0)) ∧
        fieldSlope (fun y => (Ψ y).re) V x ≠ 0 ∧ fieldSlope (fun y => (Ψ y).im) V x ≠ 0 ∧
        ∀ y, g y = (Ψ y).re ^ 2 * (Ψ y).im ^ 2) := by
  have havoid : ∀ (U : Set H.Surface) (v : H.Surface), v ∈ vertices H →
      v ∈ U ∩ (vertices H \ {x})ᶜ → v = x := fun U v hv hvU => by
    by_contra hne
    exact hvU.2 ⟨hv, hne⟩
  have hself : x ∈ (vertices H \ {x})ᶜ := fun h => h.2 rfl
  by_cases hp : x = H.puncture
  · exact ⟨_, _, isHeightPiece_puncture.avoid x, ⟨hp ▸ H.endChart_spec.1, hself⟩, havoid _,
      fun _ => ⟨inter_subset_left, fun _ => rfl⟩,
      fun h => absurd (hp ▸ h.2) (puncture_notMem_betaSet (H := H))⟩
  by_cases hc : x ∈ H.alphaSet ∩ H.betaSet
  · obtain ⟨Ψ, hΨ, hax, h1, h2⟩ := exists_crossModel hV hc
    exact ⟨_, _, (isHeightPiece_crossing hΨ hax).avoid x, ⟨hΨ.mem_source, hself⟩, havoid _,
      fun h => absurd h hp, fun _ => ⟨Ψ, hΨ, hax, h1, h2, fun y => mul_pow _ _ 2⟩⟩
  by_cases hK : x ∈ H.alphaSet ∪ H.betaSet
  · obtain ⟨Ψ, hΨ, hxs, -, hax, -⟩ := exists_curveChart hV hK hc hp
    exact ⟨_, _, (isHeightPiece_curve hΨ Ψ.open_source Subset.rfl hax).avoid x, ⟨hxs, hself⟩,
      havoid _, fun h => absurd h hp, fun h => absurd h hc⟩
  · exact ⟨_, _, isHeightPiece_one, hK, fun v hv hvU => absurd (vertices_subset hv) hvU,
      fun h => absurd h hp, fun h => absurd h hc⟩

/-- **The adapted height.** -/
theorem exists_adaptedHeight (hV : IsAngularField H V) :
    ∃ h C ψ ε₁ ε₂, IsAdaptedHeight H V h C ψ ε₁ ε₂ := by
  classical
  choose U g hpc hxU havoid hpunct hcross using exists_pieces hV
  have hUo : ∀ i, IsOpen (U i) := fun i => (hpc i).1
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ U hUo
    fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  set G : H.Surface → ℝ := fun x => ∑ᶠ i, ρ i x • g i x with hG
  have hGs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G :=
    hρ.contMDiff_finsum_smul hUo fun i => (hpc i).2.1
  have hloc : ∀ x, ∀ᶠ y in 𝓝 x, G y = ∑ i ∈ ρ.fintsupport x, ρ i y * g i y ∧
      ∑ i ∈ ρ.fintsupport x, ρ i y = 1 := fun x => by
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    refine ⟨?_, ρ.sum_finsupport' y (mem_univ y) hy⟩
    rw [hG]
    dsimp only
    rw [← ρ.sum_finsupport_smul_eq_finsum]
    refine Finset.sum_subset_zero_on_sdiff hy (fun i hi => ?_) fun i _ => rfl
    have : ρ i y = 0 := by
      by_contra hne
      exact (Finset.mem_sdiff.1 hi).2 ((ρ.mem_finsupport y).2 hne)
    simp [this]
  have hsupp : ∀ i y, ρ i y ≠ 0 → y ∈ U i := fun i y h => hρ i (subset_tsupport _ h)
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    refine finsum_nonneg fun i => ?_
    by_cases h : ρ i x = 0
    · simp [h]
    · exact mul_nonneg (ρ.nonneg i x) ((hpc i).2.2.1 x (hsupp i x h))
  have hGK : ∀ x, G x = 0 ↔ x ∈ H.alphaSet ∪ H.betaSet := by
    intro x
    obtain ⟨he, hone⟩ := (hloc x).self_of_nhds
    have hU : ∀ i ∈ ρ.fintsupport x, x ∈ U i := fun i hi => hρ i ((ρ.mem_fintsupport_iff x i).1 hi)
    rw [he, Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (ρ.nonneg i x) ((hpc i).2.2.1 x (hU i hi))]
    refine ⟨fun h => ?_, fun h i hi => by rw [((hpc i).2.2.2.1 x (hU i hi)).2 h, mul_zero]⟩
    obtain ⟨i, hi, hpos⟩ : ∃ i ∈ ρ.fintsupport x, ρ i x ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_eq_zero hall] at hone
      exact zero_ne_one hone
    exact ((hpc i).2.2.2.1 x (hU i hi)).1 ((mul_eq_zero.1 (h i hi)).resolve_left hpos)
  -- near a vertex only its own piece counts
  have hvert : ∀ v ∈ vertices H, ∀ᶠ y in 𝓝 v, G y = g v y := fun v hv => by
    have hT : ρ.fintsupport v ⊆ {v} := fun i hi => Finset.mem_singleton.2
      (havoid i v hv (hρ i ((ρ.mem_fintsupport_iff v i).1 hi))).symm
    filter_upwards [ρ.eventually_finsupport_subset v] with y hy
    have h1 := ρ.sum_finsupport' y (mem_univ y) (hy.trans hT)
    rw [Finset.sum_singleton] at h1
    rw [hG]
    dsimp only
    rw [← ρ.sum_finsupport_smul_eq_finsum, Finset.sum_subset (hy.trans hT) fun i _ hi => by
        have : ρ i y = 0 := by
          by_contra hne
          exact hi ((ρ.mem_finsupport y).2 hne)
        simp [this], Finset.sum_singleton, h1, one_smul]
  have hslope : ∀ x ∈ H.alphaSet ∪ H.betaSet, x ∉ H.alphaSet ∩ H.betaSet → x ≠ H.puncture →
      ∀ᶠ y in 𝓝 x, y ∉ H.alphaSet ∪ H.betaSet → fieldSlope G V y ≠ 0 := by
    intro x hK h2 hne
    obtain ⟨Ψ, hΨ, hxs, hx0, hax, hD⟩ := exists_curveChart hV hK h2 hne
    have hu : ∀ i, ∃ u : H.Surface → ℝ, x ∈ U i →
        (∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u z) ∧ (∀ᶠ z in 𝓝 x, g i z = u z ^ 2) ∧
          chartGradient u x ≠ 0 := fun i => by
      by_cases hi : x ∈ U i
      · obtain ⟨u, hu⟩ := (hpc i).2.2.2.2 x hi hK h2 hne
        exact ⟨u, fun _ => hu⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose u hu using hu
    have hU : ∀ i ∈ ρ.fintsupport x, x ∈ U i := fun i hi => hρ i ((ρ.mem_fintsupport_iff x i).1 hi)
    have hu0 : ∀ i ∈ ρ.fintsupport x, ∀ᶠ y in 𝓝 x, (Ψ y).im = 0 → u i y = 0 := fun i hi => by
      filter_upwards [(hu i (hU i hi)).2.1, (hpc i).1.mem_nhds (hU i hi),
        Ψ.open_source.mem_nhds hxs] with y h1 hyU hys h0
      exact pow_eq_zero_iff two_ne_zero |>.1
        (h1.symm.trans (((hpc i).2.2.2.1 y hyU).2 ((hax y hys).2 h0)))
    have hsum : ∀ᶠ y in 𝓝 x, G y = ∑ i ∈ ρ.fintsupport x, ρ i y * u i y ^ 2 := by
      filter_upwards [hloc x, (ρ.fintsupport x).eventually_all.2 fun i hi =>
        (hu i (hU i hi)).2.1] with y hy hy'
      rw [hy.1]
      exact Finset.sum_congr rfl fun i hi => by rw [hy' i hi]
    have h := eventually_fieldSlope_sum_ne_zero hV.continuous hΨ hxs hx0 hD
      (T := ρ.fintsupport x) (g := G) (ρ := fun i => ⇑(ρ i)) (u := u)
      (fun i _ => Eventually.of_forall fun y => ((ρ i).contMDiff y).of_le (by simp))
      (fun i _ => ρ.nonneg i x) (hloc x).self_of_nhds.2 (fun i hi => (hu i (hU i hi)).1) hu0
      (fun i hi => fieldSlope_ne_zero hΨ hxs hx0 (hu i (hU i hi)).1.self_of_nhds (hu0 i hi)
        (hu i (hU i hi)).2.2 hD) hsum
    filter_upwards [h, Ψ.open_source.mem_nhds hxs] with y hy hys hyK
    exact hy fun h0 => hyK ((hax y hys).2 h0)
  -- no critical points near the curves
  have hregular : ∀ v ∈ H.alphaSet ∪ H.betaSet,
      ∀ᶠ y in 𝓝 v, y ∈ H.alphaSet ∪ H.betaSet ∨ chartGradient G y ≠ 0 := by
    intro v hv
    by_cases hp : v = H.puncture
    · subst hp
      obtain ⟨hsrc, hfun⟩ := hpunct H.puncture rfl
      filter_upwards [(hvert _ (Or.inr rfl)).eventually_nhds,
        H.endChart.open_source.mem_nhds H.endChart_spec.1] with y hy hys
      by_cases hK : y ∈ H.alphaSet ∪ H.betaSet
      · exact Or.inl hK
      refine Or.inr fun h0 => ?_
      rw [chartGradient_eq (endChart_mem H) hys (differentiableAt_comp_symm
          ((hGs y).of_le (by simp)) (endChart_mem H) hys), mul_eq_zero, map_eq_zero,
        or_iff_right (toChart_ne_zero (endChart_mem H) hys), dualVector_eq_zero] at h0
      have hev : G ∘ H.endChart.symm =ᶠ[𝓝 (H.endChart y)] endModel H.angle := by
        filter_upwards
          [(H.endChart.continuousAt_symm (H.endChart.map_source hys)).tendsto.eventually
            (by rw [H.endChart.left_inv hys]; exact hy),
          H.endChart.open_target.mem_nhds (H.endChart.map_source hys)] with w hw hwt
        simp only [Function.comp_apply, hw, hfun, H.endChart.right_inv hwt]
      rw [hev.fderiv_eq] at h0
      have hne : endModel H.angle (H.endChart y) ≠ 0 := fun h1 =>
        hK ((hGK y).1 (by rw [hy.self_of_nhds, hfun, h1]))
      have := endModel_radial_pos H.angle hne
      simp [h0] at this
    by_cases hc : v ∈ H.alphaSet ∩ H.betaSet
    · obtain ⟨Ψ, hΨ, hax, -, -, hfun⟩ := hcross v hc
      have hΨa := isStraightening_mem_maximalAtlas hΨ
      obtain ⟨hre, him⟩ := contMDiffOn_coordinates hΨa
      filter_upwards [(hvert v (Or.inl hc)).eventually_nhds, Ψ.open_source.mem_nhds hΨ.mem_source]
        with y hy hys
      by_cases hK : y ∈ H.alphaSet ∪ H.betaSet
      · exact Or.inl hK
      rw [mem_union, (hax y hys).1, (hax y hys).2, not_or] at hK
      refine Or.inr fun h0 => ?_
      have hev := eventually_pairing_eq (V := fun _ => (1 : ℂ)) (h := G) hΨa hys
        (hy.mono fun z hz => hz.trans (hfun z))
      have h1 := hev.self_of_nhds
      simp only [gradientPairing, h0, map_zero, mul_one] at h1
      have hprod : ((2 * ((Ψ y).re * (Ψ y).im) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (mul_ne_zero two_ne_zero (mul_ne_zero hK.2 hK.1))
      have h2 := (mul_eq_zero.1 h1.symm).resolve_left hprod
      have h3 := congrArg (fun z => (conj z : ℂ)) h2
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj, map_zero] at h3
      have hind := im_conj_chartGradient_ne_zero hΨa hys
      have h4 := congrArg (fun z => (conj (chartGradient (fun q => (Ψ q).re) y) * z).im) h3
      simp only [mul_zero, Complex.zero_im, mul_add, Complex.add_im, mul_left_comm _ (_ : ℂ) _,
        Complex.im_ofReal_mul] at h4
      refine hind ((mul_eq_zero.1 (?_ : (Ψ y).re * _ = 0)).resolve_left hK.2)
      rw [← h4]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    · filter_upwards [hslope v hv hc hp] with y hy
      by_cases hK : y ∈ H.alphaSet ∪ H.betaSet
      · exact Or.inl hK
      refine Or.inr fun h0 => hy hK ?_
      rw [← re_gradientPairing, gradientPairing, h0]
      simp
  set N := interior {y | y ∈ H.alphaSet ∪ H.betaSet ∨ chartGradient G y ≠ 0}
  obtain ⟨W, h, C, ψ, ε₁, ε₂, hW, hKW, hh, hhg, hh0, hhK, hCK, hcrit, hquad⟩ :=
    exists_height (g := G) hGs hG0 hGK (N := N) isOpen_interior
      (fun v hv => mem_interior_iff_mem_nhds.2 (hregular v hv))
      fun x hx hxK => (interior_subset hx).resolve_left hxK
  have hnear : ∀ v ∈ H.alphaSet ∪ H.betaSet, ∀ᶠ y in 𝓝 v, h y = G y := fun v hv =>
    eventually_of_mem (hW.mem_nhds (hKW hv)) hhg
  refine ⟨h, C, ψ, ε₁, ε₂, hh, hh0, hhK, hcrit, hCK, hquad, fun x hK h2 hne => ?_, fun x hx => ?_,
    ?_⟩
  · filter_upwards [hslope x hK h2 hne, (hnear x hK).eventually_nhds] with y hy hy' hyK
    rw [fieldSlope_congr V hy']
    exact hy hyK
  · obtain ⟨Ψ, hΨ, hax, h1, h2, hfun⟩ := hcross x hx
    refine ⟨Ψ, hΨ, hax, h1, h2, ?_⟩
    filter_upwards [hnear x (Or.inl hx.1), hvert x (Or.inl hx)] with y e1 e2
    rw [e1, e2, hfun]
  · filter_upwards [hnear H.puncture (vertices_subset (Or.inr rfl)),
      hvert H.puncture (Or.inr rfl)] with y e1 e2
    rw [e1, e2, (hpunct H.puncture rfl).2]

end BorderedFloer.Strips.Adjunction

end
