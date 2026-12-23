/-
The maps near two merging sheets at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSurface
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsDisc
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelFibre
import Canon.Lemmas.Analysis.Complex.HalfPlaneReflection

/-!
# The maps near two merging sheets

A pair of punctures over one point at east infinity, with the exponents of a join or a shuffle,
gives for small `p, q` and a family of sections two maps.  On the old source it is that of the
model, corrected in the two discs by the cut off small terms of the double cover.  On the piece of
the half-plane it is the exponential of the logarithm of the double cover plus the function of
the pair of readings.  Where the correction is not cut off the two agree on the preimages, once
the constants match.

## Main definitions

* `BorderedFloer.Strips.East.DoublePair`: the pairs of discs.
* `BorderedFloer.Strips.East.DoublePair.outerCurve`: the map on the old source.
* `BorderedFloer.Strips.East.DoublePair.innerCurve`: the map on the piece.

## Main results

* `BorderedFloer.Strips.East.DoublePair.outerCurve_sheet_eq`: they agree.
* `BorderedFloer.Strips.East.DoublePair.outerCurve_zero`: without merging the first is that of
  the model.
-/

open scoped Manifold ContDiff Topology ENNReal ComplexConjugate
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East

/-- A function on the upper half-plane continued by conjugation. -/
def upperReflect (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  if 0 ≤ w.im then f w else conj (f (conj w))

/-- On the upper half-plane nothing changes. -/
theorem upperReflect_of_nonneg {f : ℂ → ℂ} {w : ℂ} (hw : 0 ≤ w.im) : upperReflect f w = f w :=
  if_pos hw

/-- A continuous function holomorphic above the axis and real on it continues holomorphically. -/
theorem differentiableOn_upperReflect {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hsymm : ∀ z ∈ U, conj z ∈ U) (hc : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (U ∩ {z | 0 < z.im}))
    (hreal : ∀ z ∈ U, z.im = 0 → (f z).im = 0) : DifferentiableOn ℂ (upperReflect f) U := by
  obtain ⟨g, hg, he, hs⟩ := Complex.exists_differentiableOn_eqOn_conj_symm hU hsymm hc hd hreal
  refine hg.congr fun z hz => ?_
  rw [upperReflect]
  split_ifs with h
  · exact (he ⟨hz, h⟩).symm
  · rw [← he ⟨hsymm z hz, show (0 : ℝ) ≤ (conj z).im by
      rw [Complex.conj_im]; linarith [not_le.1 h]⟩,
      hs z hz, Complex.conj_conj]

/-- The point of the plane with the coordinate `w` at `1 + i t₀`. -/
def planePoint (t₀ : ℝ) (w : ℂ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (eastPoint t₀ w)

/-- A half disc of coordinates gives the half disc of points. -/
theorem planePoint_mem {t₀ R : ℝ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im}) :
    planePoint t₀ w ∈ mergeRegion t₀ R := by
  refine ⟨?_, by rw [planePoint, edgeCoord_eastPoint]; exact mem_ball_zero_iff.1 hw.1⟩
  have h : (0 : ℝ) ≤ w.im := hw.2
  simp [planePoint, h]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Two discs over one point at east infinity with the exponents `a + b - c` and `c` and the
angles of two merging sheets: `a`, `b` are those of the two preimages of the point. -/
structure DoublePair (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (t₀ : ℝ) where
  /-- The punctures. -/
  puncture : Bool → X
  /-- The charts of the discs. -/
  chart : Bool → Fin M.cover.size
  /-- The angle. -/
  angle : ℝ
  /-- The holomorphic functions. -/
  holo : Bool → ℂ → ℂ
  /-- The exponent at the preimage `p`. -/
  left : ℝ
  /-- The exponent at the preimage `-q`. -/
  right : ℝ
  /-- The exponent of the second sheet. -/
  lower : ℝ
  /-- The radius of the discs. -/
  radius : ℝ
  /-- The cut-off of the correction. -/
  cut : ContDiffBump (0 : ℂ)
  /-- It is carried by the discs. -/
  cut_lt : cut.rOut < radius
  /-- The punctures are two. -/
  puncture_ne : puncture true ≠ puncture false
  /-- The exponents of a join or a shuffle. -/
  exponents : 0 < left ∧ 0 ≤ right ∧ (left - lower) * (right - lower) < 0
  /-- The discs. -/
  spec : ∀ k, IsMergeDisc M t₀ (puncture k) (chart k) radius
    (if k then angle else angle + (left - lower) * Real.pi)
    (if k then left + right - lower else lower) (holo k)

namespace DoublePair

variable {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)

/-- The point of a sheet. -/
def sheet (k : Bool) (w : ℂ) : X :=
  chartPoint (M.cover.chart (D.chart k)) (planePoint t₀ w)

/-- The coordinate of a point on a sheet. -/
def coordOf (k : Bool) (z : X) : ℂ :=
  edgeCoord t₀ (Complex.equivRealProdCLM ((M.cover.chart (D.chart k)).toFun z))

/-- The disc on a sheet. -/
def disc (k : Bool) : Set X :=
  {z | z ∈ (M.cover.chart (D.chart k)).source ∧
    Complex.equivRealProdCLM ((M.cover.chart (D.chart k)).toFun z) ∈ mergeRegion t₀ D.radius}

/-- The radius at which the piece of the half-plane is glued. -/
def gluingRadius : ℝ :=
  D.cut.rIn / 3

/-- A point of a sheet lies in its disc, with the given coordinate. -/
theorem sheet_spec (k : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) :
    D.sheet k w ∈ D.disc k ∧ D.coordOf k (D.sheet k w) = w ∧
      v (D.sheet k w) = eastPoint t₀ w := by
  have hd := D.spec k
  have hx := planePoint_mem (t₀ := t₀) hw
  obtain ⟨h1, h2⟩ := M.chartPoint_mem
    ⟨mem_strip_of_mem_mergeRegion hd.radius.2 hx, (hd.part _ hx).1⟩
  refine ⟨⟨h1, ?_⟩, ?_, ?_⟩
  · rw [sheet, h2, ContinuousLinearEquiv.apply_symm_apply]
    exact hx
  · rw [coordOf, sheet, h2, ContinuousLinearEquiv.apply_symm_apply, planePoint,
      edgeCoord_eastPoint]
  · rw [sheet, (hd.part _ hx).2, planePoint, ContinuousLinearEquiv.symm_apply_apply]

/-- A point of a disc is that of its coordinate. -/
theorem exists_sheet_eq (k : Bool) {z : X} (hz : z ∈ D.disc k) :
    D.coordOf k z ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} ∧ D.sheet k (D.coordOf k z) = z := by
  refine ⟨⟨mem_ball_zero_iff.2 hz.2.2, edgeCoord_im_nonneg hz.2.1⟩, ?_⟩
  rw [sheet, planePoint, coordOf, ← toC_eq_eastPoint, ContinuousLinearEquiv.apply_symm_apply,
    M.chartPoint_coord hz.1]

/-- The disc is open. -/
theorem isOpen_disc (k : Bool) : IsOpen (D.disc k) := by
  set C := M.cover.chart (D.chart k)
  have h : D.disc k = C.source ∩
      (fun p => Complex.equivRealProdCLM (C.toFun p)) ⁻¹' {x | ‖edgeCoord t₀ x‖ < D.radius} := by
    ext z
    refine ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, ?_, hz.2⟩⟩
    simpa [closedStrip] using ((C.mem_region hz.1).2).2
  rw [h]
  exact (Complex.equivRealProdCLM.continuous.comp_continuousOn
    C.continuousOn_toFun).isOpen_inter_preimage C.open_source
      (isOpen_lt (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm continuous_const)

/-- In a disc only its chart carries cut-off functions, which are one. -/
theorem weights_of_mem {k : Bool} {z : X} (hz : z ∈ D.disc k) :
    (∀ j, j ≠ D.chart k → M.cover.psi j z = 0 ∧ M.cover.plateau j z = 0) ∧
      M.cover.psi (D.chart k) z = 1 ∧ M.cover.plateau (D.chart k) z = 1 := by
  have hd := D.spec k
  rw [← M.chartPoint_coord hz.1]
  exact ⟨fun j hj => hd.others _ hz.2 j hj, (hd.one _ hz.2).1, (hd.one _ hz.2).2.1⟩

/-- The two sheets have different charts. -/
theorem injective_chart : Function.Injective D.chart := fun k k' h => by
  have hq := M.cover.puncture_single (D.chart k)
    ⟨.inr (D.spec k).puncture.1, (D.spec k).puncture.2.1⟩
    ⟨.inr (D.spec k').puncture.1, h ▸ (D.spec k').puncture.2.1⟩
  cases k <;> cases k'
  exacts [rfl, absurd hq D.puncture_ne.symm, absurd hq D.puncture_ne, rfl]

/-- **The discs are disjoint.** -/
theorem eq_of_mem_disc {k k' : Bool} {z : X} (hz : z ∈ D.disc k) (hz' : z ∈ D.disc k') :
    k = k' := by
  refine D.injective_chart (by_contra fun hne => ?_)
  have h1 := ((D.weights_of_mem hz').1 _ hne).1
  rw [(D.weights_of_mem hz).2.1] at h1
  exact one_ne_zero h1

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The value of a family on a sheet. -/
def sectionValue (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool) (w : ℂ) : ℂ :=
  scalarEquiv (CR.rep (η (D.chart k)) (planePoint t₀ w))

/-- The logarithm of a family on a sheet up to the power, continued by conjugation. -/
def reading (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool) : ℂ → ℂ :=
  upperReflect fun w => D.holo k w + D.sectionValue η k w

/-- The difference of the two readings from its value at the centre. -/
def readingDiff (η : Fin M.cover.size → TR.StripSections 1 p) (w : ℂ) : ℂ :=
  D.reading η true w - D.reading η false w - (D.reading η true 0 - D.reading η false 0)

/-- The value that the constants of the two sheets must match. -/
def matchValue (η : Fin M.cover.size → TR.StripSections 1 p) : ℝ :=
  (D.reading η false 0 - D.reading η true 0).re

/-- The cut off small term on a sheet. -/
def correction (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool) (w : ℂ) : ℂ :=
  D.cut w * if k then
    sheetCorrection (D.left + D.right - D.lower) D.left D.right s.1 s.2 w +
      sheetMixing s.1 s.2 w * D.readingDiff η w
  else
    sheetCorrection D.lower D.right D.left s.1 s.2 w -
      sheetMixing s.1 s.2 w * D.readingDiff η w

open scoped Classical in
/-- The map on the old source. -/
def outerCurve (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) (z : X) : H.Surface :=
  if h : ∃ k, z ∈ D.disc k then
    H.endChart.symm (H.endChart (M.centre z) * Complex.exp (D.sectionValue η h.choose
      (D.coordOf h.choose z) + D.correction s η h.choose (D.coordOf h.choose z)))
  else M.curve η z

/-- The value on the piece of the half-plane in the chart at the puncture. -/
def innerValue (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) (z : ℂ) : ℂ :=
  Complex.exp ((D.angle : ℂ) * Complex.I + pairFunction (D.reading η true)
      (fun w => D.reading η false w + (D.reading η true 0 - D.reading η false 0)) s.1 s.2 z) *
    (upperPower D.left (z - s.1) * upperPower D.right (z + s.2) * (upperPower D.lower z)⁻¹)

/-- The map on the piece. -/
def innerCurve (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) (z : ℂ) : H.Surface :=
  H.endChart.symm (D.innerValue s η z)

variable {η : Fin M.cover.size → TR.StripSections 1 p}

/-- The values of a family are real on the axis. -/
theorem sectionValue_im {k : Bool} {w : ℂ} (hw : w.im = 0) : (D.sectionValue η k w).im = 0 := by
  have h := CR.rep_mem_right (η (D.chart k)) (planePoint t₀ w).2
  rw [show ((1 : ℝ), (planePoint t₀ w).2) = planePoint t₀ w from
    Prod.ext (by simp [planePoint, hw]) rfl] at h
  exact h 0

/-- The readings at the centre differ by a real number. -/
theorem reading_zero_sub : D.reading η false 0 - D.reading η true 0 = D.matchValue η := by
  refine Complex.ext (by simp [matchValue]) ?_
  have h0 : ∀ k, (D.reading η k 0).im = 0 := fun k => by
    rw [reading, upperReflect_of_nonneg le_rfl, Complex.add_im,
      (D.spec k).holomorphic.2 0 (mem_ball_self (D.spec k).radius.1) rfl, D.sectionValue_im rfl,
      add_zero]
  simp [h0]

/-- The map in a disc. -/
theorem outerCurve_sheet (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) :
    D.outerCurve s η (D.sheet k w) = H.endChart.symm (H.endChart (M.centre (D.sheet k w)) *
      Complex.exp (D.sectionValue η k w + D.correction s η k w)) := by
  classical
  obtain ⟨hm, hc, -⟩ := D.sheet_spec k hw
  have h : ∃ k', D.sheet k w ∈ D.disc k' := ⟨k, hm⟩
  rw [outerCurve, dif_pos h, D.eq_of_mem_disc h.choose_spec hm, hc]

/-- The map outside the discs. -/
theorem outerCurve_of_notMem (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) {z : X}
    (hz : ∀ k, z ∉ D.disc k) : D.outerCurve s η z = M.curve η z := by
  classical
  exact dif_neg fun ⟨k, hk⟩ => hz k hk

/-- The map of the model in a disc. -/
theorem curve_sheet (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) :
    M.curve η (D.sheet k w) = H.endChart.symm (H.endChart (M.centre (D.sheet k w)) *
      Complex.exp (D.sectionValue η k w)) := by
  classical
  obtain ⟨hm, -, -⟩ := D.sheet_spec k hw
  obtain ⟨hne, hψ, hone⟩ := D.weights_of_mem hm
  have h : ∃ i, D.sheet k w ∈ (M.cover.chart i).source ∧ M.cover.psi i (D.sheet k w) ≠ 0 :=
    ⟨D.chart k, hm.1, by rw [hψ]; exact one_ne_zero⟩
  have hi : h.choose = D.chart k := by_contra fun hni => h.choose_spec.2 ((hne _ hni).1)
  rw [CurveModel.curve, dif_pos h, hi, CurveModel.point,
    if_neg (not_disjoint_iff.2 ⟨_, (D.spec k).puncture.2.1, (D.spec k).puncture.1⟩)]
  congr 4
  rw [SourceCover.patch, Finset.sum_eq_single (D.chart k) (fun j _ hj => by
    rw [(hne j hj).2, zero_smul]) (by simp), hone, one_smul, SourceCover.frameChange_self]
  obtain ⟨-, h2⟩ := M.chartPoint_mem ⟨mem_strip_of_mem_mergeRegion (D.spec k).radius.2
    (planePoint_mem hw), ((D.spec k).part _ (planePoint_mem hw)).1⟩
  rw [ContinuousLinearMap.id_apply, sheet, h2, ContinuousLinearEquiv.apply_symm_apply]

/-- **Outside the rims the map is that of the model.** -/
theorem outerCurve_of_far (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) {z : X}
    (hfar : ∀ k, z ∈ D.disc k → D.cut.rOut ≤ ‖D.coordOf k z‖) :
    D.outerCurve s η z = M.curve η z := by
  by_cases h : ∃ k, z ∈ D.disc k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
    have h0 : D.cut (D.coordOf k z) = 0 :=
      D.cut.zero_of_le_dist (by simpa using hfar k hk)
    conv_lhs => rw [← he, D.outerCurve_sheet s η k hw]
    conv_rhs => rw [← he, D.curve_sheet η k hw]
    simp [correction, h0]
  · push Not at h
    exact D.outerCurve_of_notMem s η h

/-- **Without merging the map is that of the model.** -/
theorem outerCurve_zero (η : Fin M.cover.size → TR.StripSections 1 p) :
    D.outerCurve 0 η = M.curve η := by
  funext z
  by_cases h : ∃ k, z ∈ D.disc k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
    conv_lhs => rw [← he, D.outerCurve_sheet 0 η k hw]
    conv_rhs => rw [← he, D.curve_sheet η k hw]
    rcases eq_or_ne (D.coordOf k z) 0 with h0 | h0
    · have hE : D.sheet k (D.coordOf k z) ∈ E := by
        refine (((D.spec k).east _ (planePoint_mem hw)).1).2 ?_
        rw [planePoint, edgeCoord_eastPoint, h0]
      rw [(M.isCentre.eq_puncture_iff _).2 hE, H.endChart_spec.2.1, zero_mul, zero_mul]
    · cases k <;> simp [correction, sheetCorrection_zero _ _ _ h0, sheetMixing_zero h0]
  · push Not at h
    exact D.outerCurve_of_notMem 0 η h

variable {s : ℝ × ℝ}

/-- The value off the punctures is an exponential. -/
theorem innerValue_of_ne {z : ℂ} (hz : z ≠ 0) (hp : z ≠ s.1) (hq : z ≠ -(s.2 : ℂ)) :
    D.innerValue s η z = Complex.exp ((D.angle : ℂ) * Complex.I +
      doubleLog s.1 s.2 D.left D.right D.lower z + pairFunction (D.reading η true)
        (fun w => D.reading η false w + (D.reading η true 0 - D.reading η false 0)) s.1 s.2 z) := by
  rw [innerValue, upperPower_of_ne _ (sub_ne_zero.2 hp),
    upperPower_of_ne _ (fun h => hq (eq_neg_of_add_eq_zero_left h)), upperPower_of_ne _ hz,
    ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, doubleLog]
  congr 1
  ring

/-- The punctures of the piece. -/
theorem innerValue_eq_zero_iff {z : ℂ} (hz : z ≠ 0) :
    D.innerValue s η z = 0 ↔ z = s.1 ∨ (D.right ≠ 0 ∧ z = -(s.2 : ℂ)) := by
  simp [innerValue, Complex.exp_ne_zero, upperPower_eq_zero_iff, D.exponents.1.ne', hz,
    sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- **The two maps agree** on the preimages where the correction is not cut off. -/
theorem innerValue_sheetRoot (hp : 0 < s.1) (hq : 0 < s.2)
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η) (k : Bool) {w : ℂ} (hw : 0 ≤ w.im) (hpw : s.1 < ‖w‖ / 8)
    (hqw : s.2 < ‖w‖ / 8) (hwR : ‖w‖ ≤ D.cut.rIn) :
    D.innerValue s η (sheetRoot s.1 s.2 k w) = H.endChart (M.centre (D.sheet k w)) *
      Complex.exp (D.sectionValue η k w + D.correction s η k w) := by
  have hwD : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_zero_iff.2 (hwR.trans_lt (D.cut.rIn_lt_rOut.trans D.cut_lt)), hw⟩
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hp' : |s.1| < ‖w‖ / 8 := by rwa [abs_of_pos hp]
  have hq' : |s.2| < ‖w‖ / 8 := by rwa [abs_of_pos hq]
  have hcut : D.cut w = 1 := D.cut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hwR)
  obtain ⟨-, hz, hcov, -⟩ := sheetRoot_spec hp hq hpw hqw hw k
  have hnot : ∀ x : ℂ, doubleCover s.1 s.2 x = 0 → sheetRoot s.1 s.2 k w ≠ x := fun x hx he =>
    hw0 (by rw [← hcov, he, hx])
  rw [D.innerValue_of_ne hz
      (hnot _ ((doubleCover_eq_zero_iff (Complex.ofReal_ne_zero.2 hp.ne')).2 (.inl rfl)))
      (hnot _ ((doubleCover_eq_zero_iff (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hq.ne'))).2
        (.inr rfl)))]
  obtain ⟨hs1, hs2⟩ := pairFunction_sheets (η₁ := D.reading η true)
    (η₂ := fun w => D.reading η false w + (D.reading η true 0 - D.reading η false 0))
    hp' hq' (mul_pos hp hq).ne' (by ring)
  have hval := (D.spec k).value _ (planePoint_mem hwD)
  rw [planePoint, edgeCoord_eastPoint, upperPower_of_ne _ hw0, ← planePoint] at hval
  have hμ := D.reading_zero_sub (η := η)
  rw [sheet, hval, ← Complex.exp_add, ← Complex.exp_add]
  cases k
  · simp only [sheetRoot, Bool.false_eq_true, if_false, correction, hcut, readingDiff,
      doubleLog_inner hpw hqw hp hq hw, hs2, hmatch]
    simp only [reading, upperReflect_of_nonneg hw] at hμ ⊢
    push_cast
    congr 1
    linear_combination -hμ
  · simp only [sheetRoot, if_true, correction, hcut, readingDiff,
      doubleLog_outer hp' hq' hw, hs1]
    simp only [reading, upperReflect_of_nonneg hw]
    push_cast
    congr 1
    ring

/-- **The two maps glue.** -/
theorem outerCurve_sheet_eq (hp : 0 < s.1) (hq : 0 < s.2)
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η) (k : Bool) {w : ℂ} (hw : 0 ≤ w.im) (hpw : s.1 < ‖w‖ / 8)
    (hqw : s.2 < ‖w‖ / 8) (hwR : ‖w‖ ≤ D.cut.rIn) :
    D.outerCurve s η (D.sheet k w) = D.innerCurve s η (sheetRoot s.1 s.2 k w) := by
  rw [D.outerCurve_sheet s η k ⟨mem_ball_zero_iff.2
      (hwR.trans_lt (D.cut.rIn_lt_rOut.trans D.cut_lt)), hw⟩,
    innerCurve, D.innerValue_sheetRoot hp hq hmatch k hw hpw hqw hwR]

end DoublePair

end BorderedFloer.Strips.East
