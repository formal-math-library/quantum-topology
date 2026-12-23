/-
The model of maps near a curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Centre
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.EastEquation
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Map
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Readings
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Transfers

/-!
# Maps near a curve

Deformation data, an adapted cover of the source, reading charts with exponential maps along a
centre, and cut-offs: with these the maps near a curve are sections of a system of strips and the
equation of a curve, on the deformed source and for a family of structures, is a family of
equations on the strips with smooth coefficients.

## Main definitions

* `BorderedFloer.Strips.CurveModel`: the data.
* `BorderedFloer.Strips.CurveModel.lead`, `BorderedFloer.Strips.CurveModel.zero`: the coefficients.

## Main results

* `BorderedFloer.Strips.CurveModel.model_coord`: the models give the deformed projection.
* `BorderedFloer.Strips.CurveModel.isSmoothStripCoeff`: the coefficients are smooth and static.
* `BorderedFloer.Strips.CurveModel.isFrame`: the frames form a cocycle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- The points of the plane over the region of a chart. -/
def chartPart {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {v : X → ℂ}
    (c : StripChart v) : Set (ℝ × ℝ) :=
  toC ⁻¹' c.region

/-- The point of the source with the coordinates `x`. -/
def chartPoint {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {v : X → ℂ}
    (c : StripChart v) (x : ℝ × ℝ) : X :=
  c.invFun (toC x)

/-- A point of the strip over the region of a chart is a coordinate of the chart. -/
theorem mem_target_of_mem_chartPart {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {v : X → ℂ} (c : StripChart v) {x : ℝ × ℝ}
    (hx : x ∈ strip ∩ chartPart c) : toC x ∈ c.target :=
  c.target_eq.symm.subset ⟨hx.2, by
    simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1.1⟩

open scoped Classical in
/-- The deformed projection in a chart of a cover: about the centre of a disc its model, elsewhere
the shift. -/
def chartModel {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {v : X → ℂ}
    {ι κ : Type*} [Fintype κ] (D : DeformationData v ι κ) {n : ℕ} (f : ι → Fin n) (s : ι → ℝ)
    (i : Fin n) : D.Parameter → ℂ → ℂ :=
  if h : ∃ l, f l = i then D.discModel h.choose (s h.choose) else D.shiftModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable (H) in
/-- A model of the maps near a curve `(u, v)` for a family `J` of structures near `p₀`, split over
`V` there. -/
structure CurveModel (V : Set H.Surface) (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (U₀ : Set P)
    (p₀ : P) (u : X → H.Surface) (v : X → ℂ) (Pm Pp E : Set X) (ι κ : Type) [Fintype ι]
    [Fintype κ] where
  /-- The deformations of the projection. -/
  data : DeformationData v ι κ
  /-- The size of the charts at east infinity. -/
  size : ℝ
  /-- The cover. -/
  cover : SourceCover H u v Pm Pp E size
  /-- The charts about the discs. -/
  disc : ι → Fin cover.size
  /-- Their scales. -/
  scale : ι → ℝ
  /-- The flat system. -/
  system : FlatSystem H
  /-- The centre. -/
  centre : X → H.Surface
  /-- The exponential maps of the reading charts. -/
  expMap : Fin cover.size → ℂ → ℂ → ℂ
  /-- The radius of the balls of the coordinates. -/
  radius : ℝ
  /-- The parameters of the deformations. -/
  params : Set data.Parameter
  /-- The cut-offs of the coefficients. -/
  cutoff : Fin cover.size → ℝ × ℝ → ℝ
  /-- Beyond this height all is static. -/
  height : ℝ
  /-- The centre is one. -/
  isCentre : IsCentre cover centre
  /-- It stays in compact parts of the reading charts. -/
  centre_compact : ∀ i, ∃ K, IsCompact K ∧ K ⊆ (cover.readingChart i).source ∧
    MapsTo centre (cover.nbhd i) K
  /-- Different discs have different charts. -/
  disc_injective : Function.Injective disc
  /-- A chart about a disc has its scaled coordinate. -/
  disc_chart : ∀ l, data.core l ⊆ (cover.chart (disc l)).source ∧
    cover.nbhd (disc l) ⊆ (data.disc l).source ∧ 0 < scale l ∧
      EqOn (cover.chart (disc l)).toFun (fun p => 1 / 2 + data.disc l p / (4 * scale l))
        (cover.chart (disc l)).source
  /-- In the others the coordinate is the projection and the cores are avoided. -/
  other_chart : ∀ i ∉ range disc, EqOn (cover.chart i).toFun v (cover.chart i).source ∧
    ∀ l, Disjoint (cover.nbhd i) (data.core l)
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The charts away from east infinity. -/
  flat_data : ∀ i, Disjoint (cover.nbhd i) E →
    FlatChartData H (cover.readingChart i) V J U₀ (chartModel data disc scale i) params (p₀, 0)
      (expMap i) radius (fun x => cover.readingChart i (centre (chartPoint (cover.chart i) x)))
      (chartPart (cover.chart i)) (cutoff i) height
  /-- The charts at east infinity. -/
  east_data : ∀ i, ¬ Disjoint (cover.nbhd i) E →
    EastChartData (chartModel data disc scale i) params 0
      (fun x => H.endChart (centre (chartPoint (cover.chart i) x)))
      (chartPart (cover.chart i)) (cutoff i) height
  /-- All structures of the family are split. -/
  split : ∀ q ∈ U₀, J q ∈ H.structuresSplitOver V
  /-- The domains of the parameters are open about the reference. -/
  isOpen_params : IsOpen U₀ ∧ p₀ ∈ U₀ ∧ IsOpen params ∧ (0 : data.Parameter) ∈ params
  /-- A cut-off is one on the plateau of its chart. -/
  cutoff_one : ∀ i, ∀ q ∈ (cover.chart i).source, q ∈ tsupport (cover.plateau i) →
    cutoff i (Complex.equivRealProdCLM ((cover.chart i).toFun q)) = 1
  /-- The exponential map is the inverse of the difference from the centre and keeps the two
  sets. -/
  expMap_spec : ∀ i, Disjoint (cover.nbhd i) E → ∀ p ∈ (cover.chart i).source,
    ∀ w ∈ ball (0 : ℂ) radius,
      let c := cover.readingChart i
      let z := c.symm (expMap i (c (centre p)) w)
      expMap i (c (centre p)) 0 = c (centre p) ∧ expMap i (c (centre p)) w ∈ c.target ∧
        (centre p, z) ∈ system.domain ∧ flatDifference system c (centre p) z = w ∧
        (centre p ∈ H.alphaSet → w.im = 0 → z ∈ H.alphaSet) ∧
        (centre p ∈ H.betaSet → w.re = 0 → z ∈ H.betaSet)
  /-- Small differences give nearby points, uniformly. -/
  expMap_small : ∀ i, Disjoint (cover.nbhd i) E → ∀ ε > 0, ∃ δ > 0,
    ∀ p ∈ (cover.chart i).source, ∀ w ∈ ball (0 : ℂ) δ,
      let a := cover.readingChart i (centre p)
      ‖expMap i a w - a‖ < ε
  /-- Nearby points are values of the exponential map at small differences. -/
  expMap_near : ∀ i, Disjoint (cover.nbhd i) E → ∀ δ > 0, ∃ η > 0,
    ∀ p ∈ (cover.chart i).source, ∀ z : ℂ,
      let c := cover.readingChart i
      ‖z - c (centre p)‖ < η → z ∈ c.target ∧ (centre p, c.symm z) ∈ system.domain ∧
        ‖flatDifference system c (centre p) (c.symm z)‖ < δ ∧
        expMap i (c (centre p)) (flatDifference system c (centre p) (c.symm z)) = z
  /-- At east infinity small logarithms stay where the structures are standard and are
  differences. -/
  east_spec : radius < system.gap ∧ radius < Real.pi ∧ size * Real.exp radius < 1 ∧
    (∀ a ∈ H.endChart.source, ‖H.endChart a‖ < size * Real.exp radius → a ∈ V) ∧
    ∀ i, ¬ Disjoint (cover.nbhd i) E → ∀ p ∈ cover.nbhd i, centre p ≠ H.puncture →
      ∀ z, cover.fibreReading system centre i p z =
        scalarEquiv.symm (Complex.log (H.endChart z / H.endChart (centre p)))

/-- Another family of structures in a flat chart. -/
theorem FlatChartData.withFamily {P' B : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    [NormedAddCommGroup B] [NormedSpace ℝ B] {c : OpenPartialHomeomorph H.Surface ℂ}
    {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P}
    {F : B → ℂ → ℂ} {U₁ : Set B} {c₀ : P × B} {e : ℂ → ℂ → ℂ} {ρ : ℝ} {A : ℝ × ℝ → ℂ}
    {W : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} {R : ℝ}
    (h : FlatChartData H c V J U₀ F U₁ c₀ e ρ A W χ R)
    {J' : P' → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U' : Set P'} {p' : P'}
    (hJ' : ∀ x₀, ContDiffOn ℝ ∞
      (fun q : P' × (ℝ × ℂ) => PathCoefficients.coefficients (J' q.1) x₀ q.2)
      (U' ×ˢ PathSpace.chartDomain ℂ x₀))
    (hU' : IsOpen U') (hp' : p' ∈ U') (hsplit : J' p' ∈ H.structuresSplitOver V) :
    FlatChartData H c V J' U' F U₁ (p', c₀.2) e ρ A W χ R where
  flat := h.flat
  oriented := h.oriented
  smooth_family := hJ'
  split := hsplit
  isOpen_param := ⟨hU', h.isOpen_param.2.1, hp', h.isOpen_param.2.2.2⟩
  smooth_model := h.smooth_model
  smooth_structure := h.smooth_structure
  re_mem := h.re_mem
  holomorphic := h.holomorphic
  radius_pos := h.radius_pos
  isOpen_part := h.isOpen_part
  smooth_map := h.smooth_map
  exponential := h.exponential
  cutoff := h.cutoff
  cutoff_static := h.cutoff_static
  static_top := h.static_top
  static_bot := h.static_bot
  model_static := h.model_static

namespace CurveModel

variable {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- The model with another family of structures, split over the same set. -/
def withFamily {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {J' : P' → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U' : Set P'} {p' : P'}
    (hJ' : ∀ x₀, ContDiffOn ℝ ∞
      (fun q : P' × (ℝ × ℂ) => PathCoefficients.coefficients (J' q.1) x₀ q.2)
      (U' ×ˢ PathSpace.chartDomain ℂ x₀))
    (hU' : IsOpen U') (hp' : p' ∈ U') (hsplit : ∀ q ∈ U', J' q ∈ H.structuresSplitOver V) :
    CurveModel H V J' U' p' u v Pm Pp E ι κ where
  data := M.data
  size := M.size
  cover := M.cover
  disc := M.disc
  scale := M.scale
  system := M.system
  centre := M.centre
  expMap := M.expMap
  radius := M.radius
  params := M.params
  cutoff := M.cutoff
  height := M.height
  isCentre := M.isCentre
  centre_compact := M.centre_compact
  disc_injective := M.disc_injective
  disc_chart := M.disc_chart
  other_chart := M.other_chart
  radius_pos := M.radius_pos
  flat_data i hi := (M.flat_data i hi).withFamily hJ' hU' hp' (hsplit p' hp')
  east_data := M.east_data
  split := hsplit
  isOpen_params := ⟨hU', hp', M.isOpen_params.2.2⟩
  cutoff_one := M.cutoff_one
  expMap_spec := M.expMap_spec
  expMap_small := M.expMap_small
  expMap_near := M.expMap_near
  east_spec := M.east_spec

/-- The parameters near the reference. -/
def domain : Set (P × M.data.Parameter) := U₀ ×ˢ M.params

/-- The reference parameter. -/
def base : P × M.data.Parameter := (p₀, 0)

/-- The reading of the centre in a chart. -/
def map (i : Fin M.cover.size) (x : ℝ × ℝ) : ℂ :=
  M.cover.readingChart i (M.centre (chartPoint (M.cover.chart i) x))

theorem map_eq (i : Fin M.cover.size) :
    M.map i = fun x => M.cover.readingChart i (M.centre (chartPoint (M.cover.chart i) x)) :=
  rfl

open scoped Classical in
/-- The leading coefficient of a chart. -/
def lead (i : Fin M.cover.size) : TR.LeadCoeff 1 (P × M.data.Parameter) :=
  if Disjoint (M.cover.nbhd i) E then
    chartLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i) (M.expMap i)
      (M.map i) (M.cutoff i) M.base
  else eastLead (chartModel M.data M.disc M.scale i) (M.cutoff i) M.base

open scoped Classical in
/-- The term of order zero of a chart. -/
def zero (i : Fin M.cover.size) : TR.ZeroCoeff 1 (P × M.data.Parameter) :=
  if Disjoint (M.cover.nbhd i) E then
    chartZero (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i) (M.expMap i)
      (M.map i) (chartPart (M.cover.chart i)) (M.cutoff i)
  else eastZero (chartModel M.data M.disc M.scale i)
    (fun x => H.endChart (M.centre (chartPoint (M.cover.chart i) x)))
    (chartPart (M.cover.chart i)) (M.cutoff i)

/-- The centre stays in the reading charts. -/
theorem mapsTo_centre (i : Fin M.cover.size) :
    MapsTo M.centre (M.cover.nbhd i) (M.cover.readingChart i).source := by
  obtain ⟨K, -, hK, hm⟩ := M.centre_compact i
  exact hm.mono_right hK

/-- The points of the strip over the region of a chart are the coordinates of its points. -/
theorem mem_target {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hx : x ∈ strip ∩ chartPart (M.cover.chart i)) : toC x ∈ (M.cover.chart i).target :=
  mem_target_of_mem_chartPart _ hx

/-- The coordinates of a point lie over the region. -/
theorem coord_mem {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source) :
    Complex.equivRealProdCLM ((M.cover.chart i).toFun q) ∈
      strip ∩ chartPart (M.cover.chart i) := by
  obtain ⟨h1, h2⟩ := (M.cover.chart i).mem_region hq
  refine ⟨by simpa [strip, closedStrip] using h2, ?_⟩
  simp only [chartPart, mem_preimage]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact h1

/-- The point of the coordinates of a point. -/
theorem chartPoint_coord {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source) :
    chartPoint (M.cover.chart i) (Complex.equivRealProdCLM ((M.cover.chart i).toFun q)) = q := by
  rw [chartPoint, show toC (Complex.equivRealProdCLM _) = _ from
    ContinuousLinearEquiv.symm_apply_apply _ _]
  exact (M.cover.chart i).left_inv' hq

/-- **The models.**  In a chart the model is the deformed projection. -/
theorem model_coord {i : Fin M.cover.size} (b : M.data.Parameter) {q : X}
    (hq : q ∈ (M.cover.chart i).source) :
    chartModel M.data M.disc M.scale i b ((M.cover.chart i).toFun q) = M.data.deform b q := by
  have hn : q ∈ M.cover.nbhd i := ((M.cover.source_eq i).subset hq).1
  unfold chartModel
  split_ifs with h
  · obtain ⟨-, hsub, hs, heq⟩ := M.disc_chart h.choose
    rw [h.choose_spec] at hsub heq
    rw [heq hq]
    exact M.data.discModel_coord hs.ne' b (hsub hn)
  · obtain ⟨hv, hcore⟩ := M.other_chart i h
    rw [hv hq, M.data.deform_of_notMem_core b fun l => disjoint_left.1 (hcore l) hn]
    rfl

/-- Off east infinity the centre misses the puncture. -/
theorem centre_ne_puncture {q : X} (hq : q ∉ E) : M.centre q ≠ H.puncture :=
  fun h => hq ((M.isCentre.eq_puncture_iff q).1 h)

/-- The domain of the parameters is open and holds the reference. -/
theorem isOpen_domain : IsOpen M.domain ∧ M.base ∈ M.domain :=
  ⟨M.isOpen_params.1.prod M.isOpen_params.2.2.1, M.isOpen_params.2.1, M.isOpen_params.2.2.2⟩

/-- **The coefficients are smooth and static.** -/
theorem isSmoothStripCoeff (i : Fin M.cover.size) :
    TR.IsSmoothStripCoeff M.domain M.radius (M.height + 1) (M.lead i) (M.zero i) := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · simp only [lead, zero, if_pos hi]
    exact (M.flat_data i hi).isSmoothStripCoeff
  · simp only [lead, zero, if_neg hi]
    have hd := M.east_data i hi
    exact EastChartData.isSmoothStripCoeff (P := P) ⟨hd.isOpen_param, hd.smooth_structure,
      hd.holomorphic, hd.isOpen_part, hd.smooth_map, hd.near_zero, hd.cutoff,
      fun x hx => hd.cutoff_bounded x (by linarith), by linarith [hd.nonneg]⟩
      M.isOpen_params.1 M.isOpen_params.2.1 M.radius_pos

/-- At the reference the leading coefficient is a complex structure turning one upwards. -/
theorem lead_base (i : Fin M.cover.size) {x : ℝ × ℝ} (hx : x ∈ strip) {w : Fin 1 → ℂ}
    (hw : w ∈ ball 0 M.radius) :
    (∀ z, M.lead i x (M.base, w) (M.lead i x (M.base, w) z) = -z) ∧
      0 < (M.lead i x (M.base, w) (fun _ => 1) 0).im := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · simp only [lead, base, map_eq, if_pos hi]
    exact (M.flat_data i hi).chartLead_sq hx hw
  · simp only [lead, base, if_neg hi]
    exact (M.east_data i hi).eastLead_sq hx w

variable (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
  ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
include hbd

/-- **The frames form a cocycle** that is smooth off east infinity and real at the boundary. -/
theorem isFrame [BorderedRiemannSurface X] (hv : IsStripMap v Pm Pp) :
    M.cover.IsFrame (M.cover.frameChange M.centre) where
  self i q _ := SourceCover.frameChange_self i q
  comp a b c q hq :=
    SourceCover.frameChange_comp (M.mapsTo_centre a (M.cover.mem_nbhd hq.1.1.1))
      (M.mapsTo_centre b (M.cover.mem_nbhd hq.1.1.2))
      (M.mapsTo_centre c (M.cover.mem_nbhd hq.1.2)) (M.centre_ne_puncture hq.2)
  smooth a b :=
    SourceCover.contMDiffOn_frameChange hv (fun _ h => h.1.1) (fun _ h => h.1.2)
      (fun q hq => (M.isCentre.smooth q hq.2).contMDiffWithinAt)
      (fun q hq => M.mapsTo_centre a (M.cover.mem_nbhd hq.1.1))
      (fun q hq => M.mapsTo_centre b (M.cover.mem_nbhd hq.1.2))
      fun q hq => M.centre_ne_puncture hq.2
  real a b q hq hqb w hw := by
    refine SourceCover.frameChange_real hqb hq.1.2 hq.1.1
      (M.mapsTo_centre a (M.cover.mem_nbhd hq.1.1)) (M.mapsTo_centre b (M.cover.mem_nbhd hq.1.2))
      (M.centre_ne_puncture hq.2) ?_ hw
    refine (hbd q ⟨hqb, fun h => h.elim ?_ hq.2⟩).imp
      (fun h => ⟨h.1, M.isCentre.mem_alpha q h.2⟩) fun h => ⟨h.1, M.isCentre.mem_beta q h.2⟩
    exact fun hp => disjoint_left.1 (M.cover.disjoint_source a) hq.1.1 hp

end CurveModel

end BorderedFloer.Strips
