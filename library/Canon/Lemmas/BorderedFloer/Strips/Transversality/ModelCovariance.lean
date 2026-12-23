/-
The change of the linearised equation of a model between two charts.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelChange
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelDirections

/-!
# The linearised equation between two charts

Where the equation of a family vanishes in the chart `j` of a model, the change of the equation
to the chart `i` passes to derivatives: the linearised equations in the two charts differ by the
same linear map, and so do the derivatives in the directions of perturbation of the structures.

## Main definitions

* `BorderedFloer.Strips.CurveModel.directionExpr`: the direction at a point and a jet.

## Main results

* `BorderedFloer.Strips.CurveModel.fderiv_jetExpr_change`: the linearised change.
* `BorderedFloer.Strips.CurveModel.directionExpr_change`: the change of the directions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- If two functions vanishing at a point differ along a sequence tending to it by linear maps
that converge, their derivatives differ by the limit. -/
private theorem deriv_eq_of_seq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {g : ℝ → E} {f' : F} {g' : E}
    {Φ : ℝ → E →L[ℝ] F} (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) (hΦ : ContinuousAt Φ 0)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] 0)) (h : ∀ n, f (t n) = Φ (t n) (g (t n)))
    (hg0 : g 0 = 0) (hf0 : f 0 = 0) : f' = Φ 0 g' := by
  have h1 := hf.tendsto_slope_zero.comp ht
  have h2 := hg.tendsto_slope_zero.comp ht
  have h0 : Tendsto t atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h1.congr fun n => ?_)
    (((continuous_fst.clm_apply continuous_snd).tendsto (Φ 0, g')).comp
      ((hΦ.tendsto.comp h0).prodMk_nhds h2))
  simp only [Function.comp_apply, zero_add, hg0, hf0, sub_zero, h, map_smul]

/-- If two maps vanishing at two points differ, along two lines through them, by linear maps that
converge, their derivatives along the lines differ by the limit. -/
private theorem fderiv_change_of_seq {Q E F G : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {fi : Q × E → F} {fj : Q × E → G} {b : Q} (w : Q)
    {zi zj : E} (wi wj : E) (hi : DifferentiableAt ℝ fi (b, zi))
    (hj : DifferentiableAt ℝ fj (b, zj)) {Φ : ℝ → G →L[ℝ] F} (hΦ : ContinuousAt Φ 0) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[≠] 0))
    (h : ∀ n, fi (b + t n • w, zi + t n • wi) = Φ (t n) (fj (b + t n • w, zj + t n • wj)))
    (hj0 : fj (b, zj) = 0) (hi0 : fi (b, zi) = 0) :
    fderiv ℝ fi (b, zi) (w, wi) = Φ 0 (fderiv ℝ fj (b, zj) (w, wj)) := by
  have hline : ∀ (z v : E), HasDerivAt (fun s : ℝ => ((b + s • w, z + s • v) : Q × E)) (w, v) 0 :=
    fun z v => (((hasDerivAt_id (0 : ℝ)).smul_const w).congr_deriv (one_smul ℝ w)).const_add b
      |>.prodMk ((((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)).const_add z)
  exact deriv_eq_of_seq (hi.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline zi wi) (by simp))
    (hj.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline zj wj) (by simp)) hΦ ht h
    (by simpa using hj0) (by simpa using hi0)

/-- A sequence of nonzero numbers, as small as wished, tending to zero. -/
private theorem exists_seq_small {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ → ℝ, (∀ n, |t n| < ε) ∧ Tendsto t atTop (𝓝[≠] 0) := by
  refine ⟨fun n => ε / (n + 2), fun n => ?_, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩⟩
  · rw [abs_of_pos (by positivity)]
    exact div_lt_self hε (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  · exact (tendsto_const_div_atTop_nhds_zero_nat ε).comp (tendsto_add_atTop_nat 2) |>.congr
      fun n => by simp [Function.comp_apply]
  · exact Eventually.of_forall fun n => (div_pos hε (by positivity)).ne'

/-- A function continuous on a product is continuous in the second variable. -/
private theorem continuousAt_fst_slice {A B F : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace F] {f : A → B → F} {S : Set A} {T : Set B}
    (h : ContinuousOn (fun q : A × B => f q.1 q.2) (S ×ˢ T)) {a : A} (ha : a ∈ S) (hT : IsOpen T)
    {b : B} (hb : b ∈ T) : ContinuousAt (f a) b :=
  (h.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hw => ⟨ha, hw⟩)).continuousAt (hT.mem_nhds hb)

/-- The form of the change of the equation is continuous. -/
private theorem continuousAt_sub_smul_comp {Z F : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Z → F →L[ℝ] F} {z : Z} (A L : F →L[ℝ] F) (c : ℝ)
    (ha : ContinuousAt a z) : ContinuousAt (fun z => (A - c • a z).comp L) z := by
  have hg : Continuous fun B : F →L[ℝ] F => (A - c • B).comp L :=
    (ContinuousLinearMap.precomp F L).continuous.comp
      ((continuous_const (y := A)).sub ((c • ContinuousLinearMap.id ℝ (F →L[ℝ] F)).continuous))
  exact hg.continuousAt.comp ha

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι' : Type*}
  (T : (ι' → TR.StripSections d p) →L[ℝ] (ι' → TR.StripSections d p))

/-- The representative of a reading on a line of families. -/
private theorem rep_line (η σ : ι' → TR.StripSections d p) (t : ℝ) (l : ι') (x : ℝ × ℝ) :
    CR.rep (T (η + t • σ) l) x = CR.rep (T η l) x + t • CR.rep (T σ l) x := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  rw [map_add T, map_smul T, Pi.add_apply, Pi.smul_apply, map_add (CR.rep (d := d)),
    map_smul (CR.rep (d := d))]
  rfl

/-- The jet of a reading on a line of families. -/
private theorem jet_line (η σ : ι' → TR.StripSections d p) (t : ℝ) (l : ι') :
    CR.jet (T (η + t • σ) l) =ᵐ[volume.restrict strip]
      fun x => CR.jet (T η l) x + t • CR.jet (T σ l) x := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  have h1 : CR.jet (T (η + t • σ) l) = CR.jet (T η l) + t • CR.jet (T σ l) := by
    rw [map_add T, map_smul T]
    rfl
  rw [h1]
  filter_upwards [Lp.coeFn_add (CR.jet (T η l)) (t • CR.jet (T σ l)),
    Lp.coeFn_smul t (CR.jet (T σ l))] with x h2 h3
  exact h2.trans (congrArg (CR.jet (T η l) x + ·) h3)

/-- A reading on a short line of families stays small. -/
private theorem norm_rep_line_lt (η σ : ι' → TR.StripSections d p) {t δ B : ℝ} {l : ι'}
    {x : ℝ × ℝ} (h₀ : ‖CR.rep (T η l) x‖ ≤ δ / 2) (h₁ : ‖CR.rep (T σ l) x‖ ≤ B)
    (h₂ : |t| * |B| < δ / 2) : ‖CR.rep (T (η + t • σ) l) x‖ < δ := by
  rw [rep_line]
  refine (norm_add_le _ _).trans_lt ((add_le_add h₀ ?_).trans_lt
    ((add_lt_add_right h₂ _).trans_eq (add_halves δ)))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h₁.trans (le_abs_self B)) (abs_nonneg _)

/-- Equal data give equal values. -/
private theorem eq_apply_of_eq {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A a : F} {B b : G} {T' T : G →L[ℝ] F}
    (h : A = T' B) (hT : T' = T) (ha : A = a) (hb : B = b) : a = T b := by
  subst hT ha hb
  exact h

/-- A velocity without second component keeps the second component. -/
private theorem snd_add_smul {P Q : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup Q]
    [Module ℝ Q] (b : P × Q) (e : P) (t : ℝ) : (b + t • (e, (0 : Q))).2 = b.2 := by
  rw [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]

/-- The reading of the zero family has zero jets. -/
private theorem jet_reading_zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι' : Type*} [Fintype ι']
    (r : ι' → ι' → Transfer d) (l : ι') :
    CR.jet (combine r p 0 l) =ᵐ[volume.restrict strip] fun _ => 0 := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  rw [map_zero (combine r p)]
  exact Lp.coeFn_zero _ _ _

/-- A line stays for a short time in an open set. -/
private theorem eventually_mem_add_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set W} (hS : IsOpen S) {b : W} (hb : b ∈ S) (w : W) :
    ∀ᶠ t : ℝ in 𝓝 0, b + t • w ∈ S :=
  (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually_mem
    (hS.mem_nhds (by simpa using hb))

/-- Short times. -/
private theorem eventually_abs_mul_lt (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, |t| * |B| < ε :=
  (continuous_abs.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simpa using hε))

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J₀ : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J₀ U₀ p₀ u v Pm Pp E ι κ)

/-- The derivative of the equation in a direction, at a point and a jet. -/
def directionExpr (Y : DirectionOf H V) (J : H.structuresSplitOver V) (i : Fin M.cover.size)
    (x : ℝ × ℝ) (q : M.data.Parameter × TR.Jet 1) : Fin 1 → ℂ :=
  TR.jetExpr (M.pathLead (commutatorPath J.1 Y.1) i) (M.pathZero (commutatorPath J.1 Y.1) i) x q -
    TR.jetExpr (M.pathLead J.1 i) (M.pathZero J.1 i) x q

variable [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [CompactSpace X] in
/-- The change of the equation is continuous in the parameter and the value. -/
theorem continuousAt_changeMap (i j : Fin M.cover.size) {q : X}
    (hq : q ∈ (M.cover.chart i).source) {z : (P × M.data.Parameter) × (Fin 1 → ℂ)}
    (hb : z.1 ∈ M.domain) (hw : ‖z.2‖ < M.radius) :
    ContinuousAt (fun z => M.changeMap i j z.1 q z.2) z := by
  set x := Complex.equivRealProdCLM ((M.cover.chart i).toFun q)
  have ha : ContinuousAt (fun z => M.lead i x z) z :=
    continuousAt_fst_slice (M.isSmoothStripCoeff i).contDiffOn_lead.continuousOn (M.coord_mem hq).1
      (M.isOpen_domain.1.prod isOpen_ball) ⟨hb, mem_ball_zero_iff.2 hw⟩
  exact continuousAt_sub_smul_comp _ _ _ ha

omit [BorderedRiemannSurface X] in
/-- The equation is differentiable at the jet of a small reading. -/
private theorem differentiableAt_reading [BorderedRiemannSurface X] (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) {b : P × M.data.Parameter}
    (hb : b ∈ M.domain) {η : Fin M.cover.size → TR.StripSections 1 p} {δ : ℝ} (hδ : δ < M.radius)
    (hη : ∀ l x, ‖CR.rep (combine (M.cover.reading hv hL) p η l) x‖ ≤ δ) {l : Fin M.cover.size}
    {z : ℝ × ℝ} (hz : z ∈ strip) (hz' : (CR.jet (combine (M.cover.reading hv hL) p η l) z).1 =
      CR.rep (combine (M.cover.reading hv hL) p η l) z) :
    DifferentiableAt ℝ (TR.jetExpr (M.lead l) (M.zero l) z)
      (b, CR.jet (combine (M.cover.reading hv hL) p η l) z) :=
  differentiableAt_jetExpr (M.isSmoothStripCoeff l) hz
    ⟨hb, mem_ball_zero_iff.2 (hz' ▸ (hη l z).trans_lt hδ)⟩

omit [CompactSpace X] in
/-- The change is continuous along a line of parameters and families. -/
private theorem continuousAt_changeMap_line (i j : Fin M.cover.size) {q : X}
    (hq : q ∈ (M.cover.chart i).source) {b : P × M.data.Parameter} (hb : b ∈ M.domain) (e : P)
    (η σ : Fin M.cover.size → TR.StripSections 1 p)
    (hw : ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius) :
    ContinuousAt (fun s : ℝ => M.changeMap i j (b + s • (e, (0 : M.data.Parameter))) q
      (M.cover.patch (M.cover.frameChange M.centre) (η + s • σ) i q)) 0 := by
  have hlin : ∀ s : ℝ, M.cover.patch (M.cover.frameChange M.centre) (η + s • σ) i q =
      M.cover.patch (M.cover.frameChange M.centre) η i q +
        s • M.cover.patch (M.cover.frameChange M.centre) σ i q := fun s => by
    simp only [SourceCover.patch, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_add,
      Finset.sum_add_distrib, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => smul_comm _ _ _)
  simp only [hlin]
  exact ContinuousAt.comp (g := fun z : (P × M.data.Parameter) × (Fin 1 → ℂ) =>
      M.changeMap i j z.1 q z.2)
    (f := fun s : ℝ => (b + s • (e, (0 : M.data.Parameter)),
      M.cover.patch (M.cover.frameChange M.centre) η i q +
        s • M.cover.patch (M.cover.frameChange M.centre) σ i q))
    (M.continuousAt_changeMap i j hq (by simpa using hb) (by simpa using hw))
    ((continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)))

/-- A point of an overlap in two charts. -/
theorem change_point (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) {i j : Fin M.cover.size}
    {x : ℝ × ℝ} (hxi : x ∈ interior strip) (hxt : toC x ∈ (M.cover.chart i).target)
    (hψi : M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0)
    (hψj : M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0) :
    x ∈ (M.cover.reading hv hL i j).region ∧ holoMap (M.cover.chartChange i j) x ∈ strip ∧
      chartPoint (M.cover.chart i) x ∈ (M.cover.chart i).source ∧
      Complex.equivRealProdCLM ((M.cover.chart i).toFun (chartPoint (M.cover.chart i) x)) = x ∧
      M.cover.plateau i (chartPoint (M.cover.chart i) x) = 1 := by
  set q := chartPoint (M.cover.chart i) x
  have hxs : x ∈ strip ∩ chartPart (M.cover.chart i) :=
    ⟨interior_subset hxi, ((M.cover.chart i).target_eq.subset hxt).1⟩
  obtain ⟨hqi, hco⟩ := M.chartPoint_mem hxs
  have hxq : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) = x := by
    rw [hco, ContinuousLinearEquiv.apply_symm_apply]
  have hqj : q ∈ (M.cover.chart j).source :=
    M.cover.mem_source hqi (M.cover.psi_subset j (subset_tsupport _ hψj))
  have hone : ∀ {l : Fin M.cover.size}, M.cover.psi l q ≠ 0 → M.cover.plateau l q = 1 :=
    fun {l} h => (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one l) q
      (subset_tsupport _ h)).self_of_nhds
  refine ⟨(M.cover.reading hv hL i j).mem_region hxi (subset_tsupport _ ?_), ?_, hqi, hxq, hone hψi⟩
  · rw [Function.mem_support]
    show (M.cover.transfer hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j).mult x ≠ 0
    rw [M.cover.transfer_mult hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j hxs.1,
      chartField_of_mem _ _ hxt]
    show (M.cover.plateau i q * M.cover.plateau j q) • M.cover.frameChange M.centre i j q ≠ 0
    rw [hone hψi, hone hψj, one_mul, one_smul]
    intro h0
    have h := congrArg (fun T : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => T (fun _ => 1) 0)
      (M.cover.frame_comp hL hqj hqi hqj)
    simp [h0] at h
  · rw [← hxq, M.cover.holoMap_chartChange hqi hqj]
    exact (M.coord_mem hqj).1

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- Small times on a line of parameters and families, on which the readings stay small. -/
private theorem exists_line_times (hp : 2 < p) (hp' : p ≠ ⊤) {b : P × M.data.Parameter}
    (hb : b ∈ M.domain) (e : P)
    (T : (Fin M.cover.size → TR.StripSections 1 p) →L[ℝ] (Fin M.cover.size → TR.StripSections 1 p))
    (η σ : Fin M.cover.size → TR.StripSections 1 p) {δ : ℝ} (hδ : 0 < δ)
    (hη : ∀ l x, ‖CR.rep (T η l) x‖ ≤ δ / 2) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝[≠] 0) ∧
      (∀ n, b + t n • (e, (0 : M.data.Parameter)) ∈ M.domain ∧
        (b + t n • (e, (0 : M.data.Parameter))).2 = b.2) ∧
      ∀ n l x, ‖CR.rep (T (η + t n • σ) l) x‖ < δ := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ l x, ‖CR.rep (T σ l) x‖ ≤ B :=
    ⟨∑ l, ‖TR.stripEval hp hp' (T σ l)‖, fun l x => (TR.norm_rep_le_stripEval hp hp' _ x).trans
      (Finset.single_le_sum (fun l _ => norm_nonneg (TR.stripEval hp hp' (T σ l)))
        (Finset.mem_univ l))⟩
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 ((eventually_mem_add_smul M.isOpen_domain.1
    hb (e, (0 : M.data.Parameter))).and (eventually_abs_mul_lt B (half_pos hδ)))
  obtain ⟨t, htε, ht⟩ := exists_seq_small hε
  have h : ∀ n, dist (t n) 0 < ε := fun n => by simpa using htε n
  exact ⟨t, ht, fun n => ⟨(hεt (h n)).1, snd_add_smul b e _⟩,
    fun n l x => norm_rep_line_lt T η σ (hη l x) (hB l x) (hεt (h n)).2⟩

/-- The limit of the change along a line. -/
private theorem ae_fderiv_change (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) (hp' : p ≠ ⊤)
    {b : P × M.data.Parameter} (hb : b ∈ M.domain) (e : P)
    (η σ : Fin M.cover.size → TR.StripSections 1 p) {δ : ℝ} (hδ : δ < M.radius)
    (hη : ∀ l x, ‖CR.rep (combine (M.cover.reading hv hL) p η l) x‖ ≤ δ)
    {i j : Fin M.cover.size} {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] 0))
    (hchg : ∀ n, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0 →
      TR.jetExpr (M.lead i) (M.zero i) x (b + t n • (e, (0 : M.data.Parameter)),
          CR.jet (combine (M.cover.reading hv hL) p (η + t n • σ) i) x) =
        M.changeMap i j (b + t n • (e, (0 : M.data.Parameter))) (chartPoint (M.cover.chart i) x)
          (M.cover.patch (M.cover.frameChange M.centre) (η + t n • σ) i
            (chartPoint (M.cover.chart i) x))
          (TR.jetExpr (M.lead j) (M.zero j) (holoMap (M.cover.chartChange i j) x)
            (b + t n • (e, (0 : M.data.Parameter)), CR.jet (combine (M.cover.reading hv hL) p
              (η + t n • σ) j) (holoMap (M.cover.chartChange i j) x))))
    (hchg0 : ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0 →
      TR.jetExpr (M.lead i) (M.zero i) x (b, CR.jet (combine (M.cover.reading hv hL) p η i) x) =
        M.changeMap i j b (chartPoint (M.cover.chart i) x)
          (M.cover.patch (M.cover.frameChange M.centre) η i (chartPoint (M.cover.chart i) x))
          (TR.jetExpr (M.lead j) (M.zero j) (holoMap (M.cover.chartChange i j) x)
            (b, CR.jet (combine (M.cover.reading hv hL) p η j)
              (holoMap (M.cover.chartChange i j) x)))) :
    ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0 →
      TR.jetExpr (M.lead j) (M.zero j) (holoMap (M.cover.chartChange i j) x)
          (b, CR.jet (combine (M.cover.reading hv hL) p η j)
            (holoMap (M.cover.chartChange i j) x)) = 0 →
      fderiv ℝ (TR.jetExpr (M.lead i) (M.zero i) x)
          (b, CR.jet (combine (M.cover.reading hv hL) p η i) x)
          ((e, 0), CR.jet (combine (M.cover.reading hv hL) p σ i) x) =
        M.changeMap i j b (chartPoint (M.cover.chart i) x)
          (M.cover.patch (M.cover.frameChange M.centre) η i (chartPoint (M.cover.chart i) x))
          (fderiv ℝ (TR.jetExpr (M.lead j) (M.zero j) (holoMap (M.cover.chartChange i j) x))
            (b, CR.jet (combine (M.cover.reading hv hL) p η j)
              (holoMap (M.cover.chartChange i j) x))
            ((e, 0), CR.jet (combine (M.cover.reading hv hL) p σ j)
              (holoMap (M.cover.chartChange i j) x))) := by
  classical
  let r := combine (M.cover.reading hv hL) p
  let τ := M.cover.reading hv hL i j
  have hmap : τ.map = M.cover.chartChange i j :=
    M.cover.transfer_map hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j
  filter_upwards [ae_all_iff.2 hchg, hchg0, ae_all_iff.2 fun n => jet_line r η σ (t n) i,
    ae_all_iff.2 fun n => τ.ae_comp_of_mem_region (jet_line r η σ (t n) j),
    τ.ae_comp_of_mem_region (CR.rep_ae_eq (r η j)), CR.rep_ae_eq (r η i),
    ae_restrict_mem_interior] with x hxn hx0 hji hjj hrj hri hxi hxt hψi hψj hej
  obtain ⟨hxr, hys, hqi, hxq, h1i⟩ := M.change_point hv hL hxi hxt hψi hψj
  rw [hmap] at hjj hrj
  have hw : ‖M.cover.patch (M.cover.frameChange M.centre) η i
      (chartPoint (M.cover.chart i) x)‖ < M.radius := by
    rw [← one_smul ℝ (M.cover.patch _ η i _), ← h1i, ← M.cover.rep_reading hv hL hp' η i hqi, hxq]
    exact (hη i x).trans_lt hδ
  exact fderiv_change_of_seq (e, (0 : M.data.Parameter)) _ _
    (M.differentiableAt_reading hv hL hb hδ hη (interior_subset hxi) hri)
    (M.differentiableAt_reading hv hL hb hδ hη hys (hrj hxr))
    (M.continuousAt_changeMap_line i j hqi hb e η σ hw)
    ht (fun n => by rw [← hji n, ← hjj n hxr]; exact hxn n hxt hψi hψj) hej
    ((hx0 hxt hψi hψj).trans (by rw [hej, map_zero])) |>.trans
      (by simp only [zero_smul, add_zero]; rfl)

variable (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **The linearised change.**  Where the equation of a family with small readings vanishes, its
derivatives in two charts, along a velocity of the structures and a family, differ by the change
of the equation. -/
theorem fderiv_jetExpr_change (hp : 2 < p) (hp' : p ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ M.radius)
    (hchange : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
      ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
        M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w)
    {b : P × M.data.Parameter} (hb : b ∈ M.domain) (hreg : M.data.IsRegular b.2)
    (hre : ∀ q ∉ Pm ∪ Pp, (M.data.deform b.2 q).re ∈ Icc (0 : ℝ) 1)
    (η σ : Fin M.cover.size → TR.StripSections 1 p) (e : P)
    (hη : ∀ l x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x‖ ≤ δ / 2)
    {i j : Fin M.cover.size} (hij : i ≠ j) :
    ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0 →
      TR.jetExpr (M.lead j) (M.zero j) (holoMap (M.cover.chartChange i j) x)
          (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j)
            (holoMap (M.cover.chartChange i j) x)) = 0 →
      fderiv ℝ (TR.jetExpr (M.lead i) (M.zero i) x)
          (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x)
          ((e, 0), CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ i) x) =
        M.changeMap i j b (chartPoint (M.cover.chart i) x)
          (M.cover.patch (M.cover.frameChange M.centre) η i (chartPoint (M.cover.chart i) x))
          (fderiv ℝ (TR.jetExpr (M.lead j) (M.zero j) (holoMap (M.cover.chartChange i j) x))
            (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j)
              (holoMap (M.cover.chartChange i j) x))
            ((e, 0), CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ j)
              (holoMap (M.cover.chartChange i j) x))) := by
  classical
  obtain ⟨t, ht, htb, htd⟩ := M.exists_line_times hp hp' hb e
    (combine (M.cover.reading hv (M.isFrame hbd hv)) p) η σ hδ hη
  have hchg := fun n => M.jetExpr_change_of_point hv hbd hp' hδr hchange (htb n).1
    ((htb n).2.symm ▸ hreg) ((htb n).2.symm ▸ hre) _ (fun l x _ => htd n l x) hij
  have hchg0 := M.jetExpr_change_of_point hv hbd hp' hδr hchange hb hreg hre η
    (fun l x _ => (hη l x).trans_lt (half_lt_self hδ)) hij
  exact M.ae_fderiv_change hv (M.isFrame hbd hv) hp' hb e η σ
    ((half_lt_self hδ).trans_le hδr) hη ht hchg hchg0

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The coefficients of the model with the family in a direction. -/
theorem withFamily_coeff (J : H.structuresSplitOver V) (hJ : J.1 = J₀ p₀)
    (Y : DirectionOf H V) (i : Fin M.cover.size) :
    let M' := M.withFamily (J' := fun e => (directionFamily J ![Y] e).1)
      (directionFamily_spec J ![Y]).2.2.2.2.1 (directionFamily_spec J ![Y]).1
      (directionFamily_spec J ![Y]).2.1 fun e _ => (directionFamily J ![Y] e).2
    (M'.lead i = fun x z => M.pathLead (directionFamily J ![Y] z.1.1).1 i x (z.1.2, z.2)) ∧
      M'.zero i = fun x z => M.pathZero (directionFamily J ![Y] z.1.1).1 i x (z.1.2, z.2) := by
  intro M'
  have hJ0 : (directionFamily J ![Y] 0).1 = J₀ p₀ :=
    (congrArg Subtype.val (directionFamily_spec J ![Y]).2.2.1).trans hJ
  refine ⟨(M'.lead_eq_pathLead i).trans (funext fun x => funext fun z => ?_),
    (M'.zero_eq_pathZero i).trans rfl⟩
  simp only [pathLead, M', withFamily, hJ0]
  rfl

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The derivative in a direction is that of the family in it. -/
private theorem directionExpr_eq_fderiv (J : H.structuresSplitOver V) (hJ : J.1 = J₀ p₀)
    (Y : DirectionOf H V) {b : M.data.Parameter} (hb : b ∈ M.params) (i : Fin M.cover.size)
    {x : ℝ × ℝ} (hx : x ∈ strip) {a : TR.Jet 1} (ha : ‖a.1‖ < M.radius) :
    let M' := M.withFamily (J' := fun e => (directionFamily J ![Y] e).1)
      (directionFamily_spec J ![Y]).2.2.2.2.1 (directionFamily_spec J ![Y]).1
      (directionFamily_spec J ![Y]).2.1 fun e _ => (directionFamily J ![Y] e).2
    fderiv ℝ (TR.jetExpr (M'.lead i) (M'.zero i) x) (((0 : EuclideanSpace ℝ (Fin 1)), b), a)
        ((EuclideanSpace.single 0 1, 0), 0) = M.directionExpr Y J i x (b, a) := by
  intro M'
  obtain ⟨hU, h0, hJ0, -, -, -, -⟩ := directionFamily_spec J ![Y]
  have hd := differentiableAt_jetExpr (M'.isSmoothStripCoeff i) hx
    (q := (((0 : EuclideanSpace ℝ (Fin 1)), b), a)) ⟨⟨h0, hb⟩, mem_ball_zero_iff.2 ha⟩
  set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hline : HasDerivAt (fun t : ℝ => (((t • e₁, b), a) :
      (EuclideanSpace ℝ (Fin 1) × M.data.Parameter) × TR.Jet 1)) ((e₁, 0), 0) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).smul_const e₁).congr_deriv (one_smul ℝ e₁)).prodMk
      (hasDerivAt_const 0 b)).prodMk (hasDerivAt_const 0 a)
  have hfun : ∀ t : ℝ, TR.jetExpr (M'.lead i) (M'.zero i) x ((t • e₁, b), a) =
      TR.jetExpr (M.pathLead (directionFamily J ![Y] (t • e₁)).1 i)
        (M.pathZero (directionFamily J ![Y] (t • e₁)).1 i) x (b, a) := fun t => by
    show _ + M'.lead i x ((t • e₁, b), a.1) a.2.2 + M'.zero i x ((t • e₁, b), a.1) = _
    rw [(M.withFamily_coeff J hJ Y i).1, (M.withFamily_coeff J hJ Y i).2]
    rfl
  refine ((hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
    (by simp only [zero_smul]; rfl)).unique
    ((M.hasDerivAt_jetExpr_direction J ![Y] e₁ i hx (q := (b, a)) hb).congr_of_eventuallyEq
      (Eventually.of_forall hfun))).trans ?_
  simp [directionExpr, e₁]

omit [CompactSpace X] in
/-- At the reference the model with the family in a direction is the model. -/
private theorem withFamily_base (J : H.structuresSplitOver V) (hJ : J.1 = J₀ p₀)
    (Y : DirectionOf H V) (i j : Fin M.cover.size) :
    let M' := M.withFamily (J' := fun e => (directionFamily J ![Y] e).1)
      (directionFamily_spec J ![Y]).2.2.2.2.1 (directionFamily_spec J ![Y]).1
      (directionFamily_spec J ![Y]).2.1 fun e _ => (directionFamily J ![Y] e).2
    (∀ (x : ℝ × ℝ) (b : M.data.Parameter) (a : TR.Jet 1),
      TR.jetExpr (M'.lead i) (M'.zero i) x (((0 : EuclideanSpace ℝ (Fin 1)), b), a) =
        TR.jetExpr (M.pathLead J.1 i) (M.pathZero J.1 i) x (b, a)) ∧
      ∀ (b : M.data.Parameter) (q : X) (w : Fin 1 → ℂ),
        M'.changeMap i j ((0 : EuclideanSpace ℝ (Fin 1)), b) q w = M.changeMap i j (p₀, b) q w := by
  intro M'
  obtain ⟨hl, hz⟩ := M.withFamily_coeff J hJ Y i
  have hJ0 : (directionFamily J ![Y] 0).1 = J.1 :=
    congrArg Subtype.val (directionFamily_spec J ![Y]).2.2.1
  refine ⟨fun x b a => ?_, fun b q w => ?_⟩
  · show _ + M'.lead i x ((0, b), a.1) a.2.2 + M'.zero i x ((0, b), a.1) = _
    rw [hl, hz]
    simp only [hJ0]
    rfl
  · simp only [changeMap]
    rw [hl, M.lead_eq_pathLead]
    simp only [hJ0, hJ]
    rfl

/-- **The change of the directions.**  Where the equation of a family with small readings vanishes,
the derivatives in a direction of perturbation in two charts differ by the change of the
equation. -/
theorem directionExpr_change (hp : 2 < p) (hp' : p ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ M.radius)
    (hchange : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
      ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
        M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w)
    (J : H.structuresSplitOver V) (hJ : J.1 = J₀ p₀) (Y : DirectionOf H V)
    {b : M.data.Parameter} (hb : b ∈ M.params) (hreg : M.data.IsRegular b)
    (hre : ∀ q ∉ Pm ∪ Pp, (M.data.deform b q).re ∈ Icc (0 : ℝ) 1)
    (η : Fin M.cover.size → TR.StripSections 1 p)
    (hη : ∀ l x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x‖ ≤ δ / 2)
    {i j : Fin M.cover.size} (hij : i ≠ j) :
    ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0 →
      TR.jetExpr (M.pathLead J.1 j) (M.pathZero J.1 j) (holoMap (M.cover.chartChange i j) x)
          (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j)
            (holoMap (M.cover.chartChange i j) x)) = 0 →
      M.directionExpr Y J i x
          (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) =
        M.changeMap i j (p₀, b) (chartPoint (M.cover.chart i) x)
          (M.cover.patch (M.cover.frameChange M.centre) η i (chartPoint (M.cover.chart i) x))
          (M.directionExpr Y J j (holoMap (M.cover.chartChange i j) x)
            (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j)
              (holoMap (M.cover.chartChange i j) x))) := by
  obtain ⟨hU, h0, hJ0, -, hsm, -, -⟩ := directionFamily_spec J ![Y]
  let M' := M.withFamily (J' := fun e => (directionFamily J ![Y] e).1) hsm hU h0
    fun e _ => (directionFamily J ![Y] e).2
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have h := M'.fderiv_jetExpr_change hv hbd hp hp' hδ hδr hchange (b := (0, b)) ⟨h0, hb⟩ hreg hre
    η 0 e₁ hη hij
  let τ := M.cover.reading hv (M.isFrame hbd hv) i j
  have hmap : τ.map = M.cover.chartChange i j :=
    M.cover.transfer_map hv _ M.cover.isWeight_plateau M.cover.isWeight_plateau i j
  filter_upwards [h, jet_reading_zero (M.cover.reading hv (M.isFrame hbd hv)) (p := p) i,
    τ.ae_comp_of_mem_region (jet_reading_zero (M.cover.reading hv (M.isFrame hbd hv)) (p := p) j),
    τ.ae_comp_of_mem_region (CR.rep_ae_eq (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j)),
    CR.rep_ae_eq (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i),
    ae_restrict_mem_interior] with x hx h0i h0j hrj hri hxi hxt hψi hψj hej
  obtain ⟨hxr, hys, hqi, hxq, -⟩ := M.change_point hv (M.isFrame hbd hv) hxi hxt hψi hψj
  rw [hmap] at h0j hrj
  have hx' := hx hxt hψi hψj (by
    exact ((M.withFamily_base J hJ Y j j).1 _ _ _).trans hej)
  rw [show CR.jet (combine (M'.cover.reading hv (M'.isFrame hbd hv)) p 0 i) x = 0 from h0i,
    show CR.jet (combine (M'.cover.reading hv (M'.isFrame hbd hv)) p 0 j)
      (holoMap (M'.cover.chartChange i j) x) = 0 from h0j hxr] at hx'
  refine eq_apply_of_eq hx' ((M.withFamily_base J hJ Y i j).2 _ _ _)
    (M.directionExpr_eq_fderiv J hJ Y hb i (interior_subset hxi) ?_)
    (M.directionExpr_eq_fderiv J hJ Y hb j hys ?_)
  · exact (congrArg norm hri).trans_lt ((hη i x).trans_lt (by linarith))
  · exact (congrArg norm (hrj hxr)).trans_lt ((hη j _).trans_lt (by linarith))

end CurveModel

end BorderedFloer.Strips
