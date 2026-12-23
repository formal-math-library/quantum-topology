/-
The fibre coordinates of the charts of a model and the equation in them.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.ChartCoefficients
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelCurve

/-!
# Fibre coordinates of a model

In a chart of a model a vector at a point of the strip is read in the reading chart as the point
that it stands for.  Off east infinity these coordinates are smooth with invertible fibre
derivatives, and where the cut-off is one the coefficients of the model are the equation of a
curve in the reading chart pulled back by them, in a flat chart and at east infinity alike.

## Main definitions

* `BorderedFloer.Strips.CurveModel.fibre`: the coordinates.
* `BorderedFloer.Strips.CurveModel.offEast`: the open part of the strip under a chart.
* `BorderedFloer.Strips.CurveModel.rawLead`: the leading coefficient before the cut-off.

## Main results

* `BorderedFloer.Strips.chartCoeff_endChart_of_split`: split structures at the puncture.
* `BorderedFloer.Strips.CurveModel.fibre_facts`: smoothness, invertibility, the target.
* `BorderedFloer.Strips.CurveModel.isInvertible_fibre`,
  `BorderedFloer.Strips.CurveModel.lead_eq`: the same on the closed part off east infinity.
* `BorderedFloer.Strips.CurveModel.lead_zero_eq`: the coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A structure split over `V` is `i` in the chart at the puncture there. -/
theorem chartCoeff_endChart_of_split {V : Set H.Surface} {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hJ : J ∈ H.structuresSplitOver V) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ H.endChart.target) (hzV : H.endChart.symm z ∈ V) :
    chartCoeff H.endChart (fun _ => J s) (0, z) = mulI := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hba : H.endChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    H.endChart.mem_maximalAtlas_of_contMDiffOn (contMDiffOn_endChart H).1
      (contMDiffOn_endChart H).2
  refine ContinuousLinearMap.ext fun w => ?_
  set p := H.endChart.symm z
  have hp : p ∈ H.endChart.source := H.endChart.map_target hz
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H.endChart p :=
    (H.endChart_spec.2.2.2.1 p hp).mdifferentiableAt (H.endChart.open_source.mem_nhds hp)
  set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart p
  set M' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart.symm z
  have hw : M (M' w) = w := by
    exact FloerAnalysis.mfderiv_apply_mfderiv_symm hba hz w
  have hsplit : (J s p (M' w) : ℂ) = Complex.I * M' w := (hJ.2 s hs).2 p hzV _
  show M (J s p (M' w)) = _
  calc M (J s p (M' w)) = M (Complex.I * M' w) := congrArg M hsplit
    _ = Complex.I * M (M' w) := HeegaardFloer.ModuliTransport.mfderiv_real_smul_I hd (M' w)
    _ = _ := by rw [hw]; simp

/-- The coordinates of `A exp η`. -/
private def expFibre (A : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (w : Fin 1 → ℂ) : Fin 1 → ℂ :=
  scalarEquiv.symm (A x * Complex.exp (scalarEquiv w))

private theorem hasFDerivAt_expFibre (A : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (v : Fin 1 → ℂ) :
    HasFDerivAt (expFibre A x) (scalarEquiv.symm.toContinuousLinearMap.comp
      (((A x * Complex.exp (scalarEquiv v)) • ContinuousLinearMap.id ℝ ℂ).comp
        scalarEquiv.toContinuousLinearMap)) v := by
  refine scalarEquiv.symm.hasFDerivAt.comp v ?_
  refine ((scalarEquiv.hasFDerivAt (x := v)).cexp.const_mul (A x)).congr_fderiv ?_
  ext w
  simp [mul_assoc]

private theorem isInvertible_expFibre {A : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hA : A x ≠ 0)
    (v : Fin 1 → ℂ) : (fderiv ℝ (expFibre A x) v).IsInvertible := by
  refine ⟨(scalarEquiv.trans (ContinuousLinearEquiv.smulLeft
    (Units.mk0 _ (mul_ne_zero hA (Complex.exp_ne_zero (scalarEquiv v)))))).trans
      scalarEquiv.symm, ?_⟩
  rw [(hasFDerivAt_expFibre A x v).fderiv]
  rfl

namespace CurveModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- The reading chart applied to the point of a vector, as a coordinate on the strip. -/
def fibre (i : Fin M.cover.size) (x : ℝ × ℝ) (w : Fin 1 → ℂ) : Fin 1 → ℂ :=
  scalarEquiv.symm (M.cover.readingChart i (M.point i (chartPoint (M.cover.chart i) x) w))

/-- The component of the coordinate. -/
theorem scalarEquiv_fibre (i : Fin M.cover.size) (x : ℝ × ℝ) (w : Fin 1 → ℂ) :
    scalarEquiv (M.fibre i x w) =
      M.cover.readingChart i (M.point i (chartPoint (M.cover.chart i) x) w) := by
  simp [fibre]

/-- The open part of the strip under a chart, off east infinity. -/
def offEast (i : Fin M.cover.size) : Set (ℝ × ℝ) :=
  (interior strip ∩ chartPart (M.cover.chart i)) ∩ {x | chartPoint (M.cover.chart i) x ∉ E}

/-- The points under a chart. -/
theorem chartPoint_mem {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hx : x ∈ strip ∩ chartPart (M.cover.chart i)) :
    chartPoint (M.cover.chart i) x ∈ (M.cover.chart i).source ∧
      (M.cover.chart i).toFun (chartPoint (M.cover.chart i) x) = toC x :=
  ⟨(M.cover.chart i).map_target' (M.mem_target hx),
    (M.cover.chart i).right_inv' (M.mem_target hx)⟩

/-- A point of the open part lies under the chart, off east infinity. -/
theorem of_mem_offEast {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast i) :
    x ∈ strip ∩ chartPart (M.cover.chart i) ∧
      chartPoint (M.cover.chart i) x ∈ (M.cover.chart i).source ∧
        chartPoint (M.cover.chart i) x ∉ E :=
  have h : x ∈ strip ∩ chartPart (M.cover.chart i) := ⟨interior_subset hx.1.1, hx.1.2⟩
  ⟨h, (M.chartPoint_mem h).1, hx.2⟩

/-- In a flat chart the coordinate is the fibre coordinate of the exponential map. -/
theorem fibre_flat {i : Fin M.cover.size} (hi : Disjoint (M.cover.nbhd i) E) {x : ℝ × ℝ}
    (hx : x ∈ strip ∩ chartPart (M.cover.chart i)) {w : Fin 1 → ℂ} (hw : ‖w‖ < M.radius) :
    M.fibre i x w = fibreChart (M.expMap i) (M.map i) x w := by
  obtain ⟨hq, hco⟩ := M.chartPoint_mem hx
  have hd : M.cover.readingFactor M.centre i (chartPoint (M.cover.chart i) x) * scalarEquiv w ∈
      ball (0 : ℂ) M.radius :=
    mem_ball_zero_iff.2 ((M.norm_factor_mul hi _ w).trans_lt hw)
  have hf : M.cover.readingFactor M.centre i (chartPoint (M.cover.chart i) x) = frame x.1 := by
    rw [SourceCover.readingFactor, if_pos hi, hco]
    simp [Complex.equivRealProdCLM_symm_apply]
  rw [fibre, point, if_pos hi,
    (M.cover.readingChart i).right_inv (M.expMap_spec i hi _ hq _ hd).2.1, fibreChart, hf, map_eq]

/-- At east infinity it is the exponential, times the centre. -/
private theorem fibre_east {i : Fin M.cover.size} (hi : ¬ Disjoint (M.cover.nbhd i) E)
    {x : ℝ × ℝ} (hx : x ∈ strip ∩ chartPart (M.cover.chart i)) {w : Fin 1 → ℂ}
    (hw : ‖w‖ < M.radius) :
    M.fibre i x w =
      expFibre (fun x => H.endChart (M.centre (chartPoint (M.cover.chart i) x))) x w := by
  rw [fibre, point, if_neg hi, M.cover.readingChart_east hi,
    H.endChart.right_inv (M.east_value hi (M.cover.mem_nbhd (M.chartPoint_mem hx).1) hw).1,
    expFibre]

/-- The centre in the chart at the puncture vanishes exactly at east infinity. -/
theorem endChart_centre_ne_zero {i : Fin M.cover.size} (hi : ¬ Disjoint (M.cover.nbhd i) E)
    {q : X} (hq : q ∈ (M.cover.chart i).source) :
    H.endChart (M.centre q) ≠ 0 ↔ q ∉ E := by
  refine ⟨fun h hE => h ?_, fun h => FlatSystem.endChart_ne_zero
    (M.norm_endChart_centre hi (M.cover.mem_nbhd hq)).1 (M.centre_ne_puncture h)⟩
  rw [(M.isCentre.eq_puncture_iff q).2 hE, H.endChart_spec.2.1]

/-- The part under a chart is open. -/
theorem isOpen_offEast (i : Fin M.cover.size) : IsOpen (M.offEast i) := by
  have hW : IsOpen (interior strip ∩ chartPart (M.cover.chart i)) :=
    isOpen_interior.inter ((M.cover.chart i).open_region.preimage
      Complex.equivRealProdCLM.symm.continuous)
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · have h : M.offEast i = interior strip ∩ chartPart (M.cover.chart i) :=
      inter_eq_left.2 fun x (hx : x ∈ interior strip ∩ chartPart (M.cover.chart i)) =>
        show chartPoint (M.cover.chart i) x ∉ E from fun hE => disjoint_left.1 hi
          (M.cover.mem_nbhd (M.chartPoint_mem ⟨interior_subset hx.1, hx.2⟩).1) hE
    rwa [h]
  · have h := ((M.east_data i hi).smooth_map.1.mono
      (inter_subset_inter_left _ interior_subset)).isOpen_inter_preimage hW
        (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h using 1
    ext x
    simp only [offEast, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_compl_iff,
      mem_singleton_iff, and_congr_right_iff]
    exact fun hx =>
      (M.endChart_centre_ne_zero hi (M.chartPoint_mem ⟨interior_subset hx.1, hx.2⟩).1).symm

/-- The centre in the chart at the puncture is smooth off east infinity. -/
theorem contDiffOn_endChart_centre {i : Fin M.cover.size} (hi : ¬ Disjoint (M.cover.nbhd i) E) :
    ContDiffOn ℝ ∞ (fun x => H.endChart (M.centre (chartPoint (M.cover.chart i) x)))
      (M.offEast i) :=
  (M.east_data i hi).smooth_map.2.mono fun _ hx =>
    ⟨(M.of_mem_offEast hx).1, (M.endChart_centre_ne_zero hi (M.of_mem_offEast hx).2.1).2 hx.2⟩

/-- Off east infinity, up to the edges, the coordinates are invertible in the fibre and stay in
the reading chart. -/
theorem isInvertible_fibre {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hxs : x ∈ strip ∩ chartPart (M.cover.chart i)) (hE : chartPoint (M.cover.chart i) x ∉ E)
    {w : Fin 1 → ℂ} (hw : w ∈ ball 0 M.radius) :
    (fderiv ℝ (M.fibre i x) w).IsInvertible ∧
      scalarEquiv (M.fibre i x w) ∈ (M.cover.readingChart i).target := by
  obtain ⟨hq, -⟩ := M.chartPoint_mem hxs
  refine ⟨?_, by
    rw [scalarEquiv_fibre]
    exact (M.cover.readingChart i).map_source (M.point_mem hq (mem_ball_zero_iff.1 hw))⟩
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · have hev : M.fibre i x =ᶠ[𝓝 w] fibreChart (M.expMap i) (M.map i) x :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)
        fun v hv => M.fibre_flat hi hxs (mem_ball_zero_iff.1 hv)
    rw [hev.fderiv_eq]
    exact ((M.flat_data i hi).fibre_facts.2 x hxs w hw).1
  · have hev : M.fibre i x =ᶠ[𝓝 w]
        expFibre (fun x => H.endChart (M.centre (chartPoint (M.cover.chart i) x))) x :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)
        fun v hv => M.fibre_east hi hxs (mem_ball_zero_iff.1 hv)
    rw [hev.fderiv_eq]
    exact isInvertible_expFibre ((M.endChart_centre_ne_zero hi hq).2 hE) w

/-- **The coordinates** are smooth, invertible in the fibre and stay in the reading chart. -/
theorem fibre_facts (i : Fin M.cover.size) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre i q.1 q.2)
        (M.offEast i ×ˢ ball 0 M.radius) ∧
      ∀ x ∈ M.offEast i, ∀ w ∈ ball (0 : Fin 1 → ℂ) M.radius,
        (fderiv ℝ (M.fibre i x) w).IsInvertible ∧
          scalarEquiv (M.fibre i x w) ∈ (M.cover.readingChart i).target := by
  refine ⟨?_, fun x hx w hw => ?_⟩
  · by_cases hi : Disjoint (M.cover.nbhd i) E
    · refine (((M.flat_data i hi).fibre_facts.1).mono ?_).congr fun q hq => ?_
      · exact prod_mono (fun x hx => (M.of_mem_offEast hx).1) Subset.rfl
      · exact M.fibre_flat hi (M.of_mem_offEast hq.1).1 (mem_ball_zero_iff.1 hq.2)
    · have hA := M.contDiffOn_endChart_centre hi
      refine (scalarEquiv.symm.contDiff.comp_contDiffOn ((hA.comp contDiffOn_fst
        fun q hq => hq.1).mul ((scalarEquiv.contDiff.comp contDiff_snd).cexp.contDiffOn))).congr
          fun q hq => ?_
      exact M.fibre_east hi (M.of_mem_offEast hq.1).1 (mem_ball_zero_iff.1 hq.2)
  · obtain ⟨hxs, -, hE⟩ := M.of_mem_offEast hx
    exact M.isInvertible_fibre hxs hE hw

/-- At east infinity the equation of a curve at the coordinates is the standard one. -/
private theorem equationLead_expFibre {i : Fin M.cover.size}
    (hi : ¬ Disjoint (M.cover.nbhd i) E) {x : ℝ × ℝ}
    (hxs : x ∈ strip ∩ chartPart (M.cover.chart i))
    {z : (P × M.data.Parameter) × (Fin 1 → ℂ)} (hc : z.1 ∈ M.domain)
    (hre : (M.data.deform z.1.2 (chartPoint (M.cover.chart i) x)).re ∈ Icc (0 : ℝ) 1)
    (hz : z.2 ∈ ball 0 M.radius) (u : Fin 1 → ℂ) :
    equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i) x
        (z.1, expFibre (fun x => H.endChart (M.centre (chartPoint (M.cover.chart i) x))) x z.2) u =
      scalarEquiv.symm (standardLead (chartModel M.data M.disc M.scale i) z.1.2 x
        (scalarEquiv u)) := by
  obtain ⟨hq, hco⟩ := M.chartPoint_mem hxs
  have hmem := M.east_value hi (M.cover.mem_nbhd hq) (mem_ball_zero_iff.1 hz)
  have hF : chartModel M.data M.disc M.scale i z.1.2 (toC x) =
      M.data.deform z.1.2 (chartPoint (M.cover.chart i) x) := by
    rw [← hco]
    exact M.model_coord z.1.2 hq
  have hV := M.east_spec.2.2.2.1 _ (H.endChart.map_target hmem.1)
    (by rw [H.endChart.right_inv hmem.1]; exact hmem.2)
  simp only [equationLead, deformedCoeff, M.cover.readingChart_east hi, expFibre,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [chartCoeff_endChart_of_split (M.split _ hc.1) (by rw [← hF] at hre; exact hre) hmem.1 hV]
  rfl

open scoped Classical in
/-- The leading coefficient of a chart before the cut-off. -/
def rawLead (i : Fin M.cover.size) : TR.LeadCoeff 1 (P × M.data.Parameter) :=
  if Disjoint (M.cover.nbhd i) E then
    pullLead (fibreChart (M.expMap i) (M.map i))
      (equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i))
  else eastRaw (chartModel M.data M.disc M.scale i)

/-- At the reference parameter it squares to minus one and turns one upwards. -/
theorem rawLead_facts {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hxs : x ∈ strip ∩ chartPart (M.cover.chart i)) {w : Fin 1 → ℂ} (hw : w ∈ ball 0 M.radius) :
    (∀ e, M.rawLead i x (M.base, w) (M.rawLead i x (M.base, w) e) = -e) ∧
      0 < (M.rawLead i x (M.base, w) (fun _ => 1) 0).im := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · simp only [rawLead, if_pos hi, base, map_eq]
    exact (M.flat_data i hi).pullLead_facts hxs hw
  · simp only [rawLead, if_neg hi, base]
    exact (M.east_data i hi).eastRaw_facts hxs w

/-- Where the cut-off is one the leading coefficient is the one before the cut-off. -/
theorem lead_eq_rawLead {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hxs : x ∈ strip ∩ chartPart (M.cover.chart i)) (h1 : M.cutoff i x = 1)
    {z : (P × M.data.Parameter) × (Fin 1 → ℂ)} (hz : z.2 ∈ ball 0 M.radius) :
    M.lead i x z = M.rawLead i x z := by
  have h := (M.rawLead_facts hxs hz).1
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · simp only [rawLead, if_pos hi] at h ⊢
    simp only [lead, if_pos hi, chartLead]
    exact (extend_of_one (b := fun _ _ => (0 : Fin 1 → ℂ)) h1 h).1
  · simp only [rawLead, if_neg hi] at h ⊢
    simp only [lead, if_neg hi, eastLead]
    exact (extend_of_one (b := fun _ _ => (0 : Fin 1 → ℂ)) h1 h).1

/-- Off east infinity, up to the edges, the coefficient before the cut-off is that of the equation
of a curve pulled back by the coordinates. -/
theorem rawLead_eq {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hxs : x ∈ strip ∩ chartPart (M.cover.chart i)) (hE : chartPoint (M.cover.chart i) x ∉ E)
    {z : (P × M.data.Parameter) × (Fin 1 → ℂ)} (hc : z.1 ∈ M.domain)
    (hre : (M.data.deform z.1.2 (chartPoint (M.cover.chart i) x)).re ∈ Icc (0 : ℝ) 1)
    (hz : z.2 ∈ ball 0 M.radius) :
    M.rawLead i x z = pullLead (M.fibre i)
      (equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)) x z := by
  obtain ⟨hq, hco⟩ := M.chartPoint_mem hxs
  set j := equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)
  have hfi : ∀ {Φ : (Fin 1 → ℂ) → (Fin 1 → ℂ)},
      (∀ w : Fin 1 → ℂ, ‖w‖ < M.radius → M.fibre i x w = Φ w) →
      M.fibre i x z.2 = Φ z.2 ∧ fderiv ℝ (M.fibre i x) z.2 = fderiv ℝ Φ z.2 := fun {Φ} hΦ =>
    ⟨hΦ z.2 (mem_ball_zero_iff.1 hz), (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw => hΦ w (mem_ball_zero_iff.1 hw)).fderiv_eq⟩
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · obtain ⟨e1, e2⟩ := hfi (Φ := fibreChart (M.expMap i) (M.map i) x)
      fun w hw => M.fibre_flat hi hxs hw
    simp only [rawLead, if_pos hi, pullLead, e1, e2, j]
  · set A := fun x => H.endChart (M.centre (chartPoint (M.cover.chart i) x))
    set F := chartModel M.data M.disc M.scale i
    obtain ⟨e1, e2⟩ := hfi (Φ := expFibre A x) fun w hw => M.fibre_east hi hxs hw
    have hA0 : A x ≠ 0 := (M.endChart_centre_ne_zero hi hq).2 hE
    have hj : ∀ u : Fin 1 → ℂ, j x (z.1, expFibre A x z.2) u =
        scalarEquiv.symm (standardLead F z.1.2 x (scalarEquiv u)) :=
      fun u => M.equationLead_expFibre hi hxs hc hre hz u
    have hinv := isInvertible_expFibre hA0 z.2
    have hder := (hasFDerivAt_expFibre A x z.2).fderiv
    simp only [rawLead, if_neg hi]
    refine ContinuousLinearMap.ext fun u => ?_
    simp only [pullLead, e1, e2, ContinuousLinearMap.comp_apply]
    rw [eq_comm, hinv.inverse_apply_eq, hj, hder]
    simp [F, eastRaw, standardLead_mul]

/-- **The leading coefficient.**  Off east infinity, up to the edges, where the cut-off is one it is
that of the equation of a curve pulled back by the coordinates. -/
theorem lead_eq {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hxs : x ∈ strip ∩ chartPart (M.cover.chart i)) (hE : chartPoint (M.cover.chart i) x ∉ E)
    (h1 : M.cutoff i x = 1) {z : (P × M.data.Parameter) × (Fin 1 → ℂ)} (hc : z.1 ∈ M.domain)
    (hre : (M.data.deform z.1.2 (chartPoint (M.cover.chart i) x)).re ∈ Icc (0 : ℝ) 1)
    (hz : z.2 ∈ ball 0 M.radius) :
    M.lead i x z = pullLead (M.fibre i)
      (equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)) x z :=
  (M.lead_eq_rawLead hxs h1 hz).trans (M.rawLead_eq hxs hE hc hre hz)

/-- **The coefficients.**  Where the cut-off is one they are the equation of a curve in the reading
chart pulled back by the coordinates, for a deformed projection over the strip. -/
theorem lead_zero_eq {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast i)
    (h1 : M.cutoff i x = 1) {z : (P × M.data.Parameter) × (Fin 1 → ℂ)} (hc : z.1 ∈ M.domain)
    (hre : (M.data.deform z.1.2 (chartPoint (M.cover.chart i) x)).re ∈ Icc (0 : ℝ) 1)
    (hz : z.2 ∈ ball 0 M.radius) :
    let j := equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)
    M.lead i x z = pullLead (M.fibre i) j x z ∧
      M.zero i x z = pullZero (M.offEast i) (M.fibre i) j x z := by
  intro j
  obtain ⟨hxs, hq, hE⟩ := M.of_mem_offEast hx
  refine ⟨M.lead_eq hxs hE h1 hc hre hz, ?_⟩
  have hfi : ∀ {Φ : ℝ × ℝ → (Fin 1 → ℂ) → (Fin 1 → ℂ)},
      (∀ y ∈ strip ∩ chartPart (M.cover.chart i), ∀ w : Fin 1 → ℂ, ‖w‖ < M.radius →
        M.fibre i y w = Φ y w) →
      M.fibre i x z.2 = Φ x z.2 ∧ fderiv ℝ (M.fibre i x) z.2 = fderiv ℝ (Φ x) z.2 ∧
        ∀ S : Set (ℝ × ℝ), IsOpen S → x ∈ S →
          fderivWithin ℝ (fun y => M.fibre i y z.2) (M.offEast i) x =
            fderivWithin ℝ (fun y => Φ y z.2) S x := fun {Φ} hΦ => by
    refine ⟨hΦ x hxs z.2 (mem_ball_zero_iff.1 hz), Filter.EventuallyEq.fderiv_eq ?_,
      fun S hS hxS => ?_⟩
    · exact eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw =>
        hΦ x hxs w (mem_ball_zero_iff.1 hw)
    · rw [fderivWithin_of_isOpen (M.isOpen_offEast i) hx, fderivWithin_of_isOpen hS hxS]
      exact (eventuallyEq_of_mem ((M.isOpen_offEast i).mem_nhds hx) fun y hy =>
        hΦ y (M.of_mem_offEast hy).1 z.2 (mem_ball_zero_iff.1 hz)).fderiv_eq
  have hxi : x ∈ interior strip ∩ chartPart (M.cover.chart i) := hx.1
  have hpart : IsOpen (chartPart (M.cover.chart i)) :=
    (M.cover.chart i).open_region.preimage Complex.equivRealProdCLM.symm.continuous
  have hinter : ∀ f : ℝ × ℝ → Fin 1 → ℂ,
      fderivWithin ℝ f (strip ∩ chartPart (M.cover.chart i)) x =
        fderivWithin ℝ f (interior strip ∩ chartPart (M.cover.chart i)) x := fun f => by
    rw [fderivWithin_of_isOpen (isOpen_interior.inter hpart) hxi, fderivWithin_of_mem_nhds]
    exact mem_of_superset ((isOpen_interior.inter hpart).mem_nhds hxi)
      (inter_subset_inter_left _ interior_subset)
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · obtain ⟨e1, e2, e3⟩ := hfi (Φ := fibreChart (M.expMap i) (M.map i))
      fun y hy w hw => M.fibre_flat hi hy hw
    have hd := M.flat_data i hi
    obtain ⟨-, h3⟩ := extend_of_one (c₀ := M.base)
      (a := pullLead (fibreChart (M.expMap i) (M.map i)) j)
      (b := pullZero (strip ∩ chartPart (M.cover.chart i)) (fibreChart (M.expMap i) (M.map i)) j)
      h1 (z := z) (fun w => (hd.pullLead_facts hxs hz).1 w)
    simp only [zero, if_pos hi, chartZero]
    refine h3.trans ?_
    simp only [pullZero, e1, e2, hinter, e3 _ (isOpen_interior.inter hpart) hxi]
  · set A := fun x => H.endChart (M.centre (chartPoint (M.cover.chart i) x))
    set F := chartModel M.data M.disc M.scale i
    obtain ⟨e1, e2, e3⟩ := hfi (Φ := expFibre A) fun y hy w hw => M.fibre_east hi hy hw
    have hd := M.east_data i hi
    have hA0 : A x ≠ 0 := (M.endChart_centre_ne_zero hi hq).2 hE
    obtain ⟨-, h3⟩ := extend_of_one (c₀ := M.base) (a := eastRaw F)
      (b := fun y (z : (P × M.data.Parameter) × (Fin 1 → ℂ)) => scalarEquiv.symm
        (eastTerm F A (chartPart (M.cover.chart i)) z.1.2 y))
      h1 (z := z) (fun w => (hd.eastRaw_facts hxs z.2).1 w)
    simp only [zero, if_neg hi, eastZero]
    have hj : ∀ u : Fin 1 → ℂ, j x (z.1, expFibre A x z.2) u =
        scalarEquiv.symm (standardLead F z.1.2 x (scalarEquiv u)) :=
      fun u => M.equationLead_expFibre hi hxs hc hre hz u
    have hinv := isInvertible_expFibre hA0 z.2
    have hder := (hasFDerivAt_expFibre A x z.2).fderiv
    refine h3.trans ?_
    simp only [pullZero, e1, e2, e3 _ (isOpen_interior.inter hpart) hxi]
    rw [eq_comm, hinv.inverse_apply_eq, hj, hder, fderivWithin_of_isOpen
      (isOpen_interior.inter hpart) hxi]
    have hAd : DifferentiableAt ℝ A x :=
      ((M.contDiffOn_endChart_centre hi).differentiableOn (by simp) x hx).differentiableAt
        ((M.isOpen_offEast i).mem_nhds hx)
    have hΦ : HasFDerivAt (fun y => expFibre A y z.2)
        (scalarEquiv.symm.toContinuousLinearMap.comp
          (Complex.exp (scalarEquiv z.2) • fderiv ℝ A x)) x :=
      scalarEquiv.symm.hasFDerivAt.comp x (hAd.hasFDerivAt.mul_const _)
    have hA' : fderivWithin ℝ A (strip ∩ chartPart (M.cover.chart i)) x = fderiv ℝ A x :=
      fderivWithin_of_mem_nhds (mem_of_superset ((isOpen_interior.inter hpart).mem_nhds hxi)
        (inter_subset_inter_left _ interior_subset))
    rw [hΦ.fderiv]
    apply scalarEquiv.injective
    simp [eastTerm, if_neg hA0, hA', standardLead_mul]
    field_simp

end CurveModel

end BorderedFloer.Strips
