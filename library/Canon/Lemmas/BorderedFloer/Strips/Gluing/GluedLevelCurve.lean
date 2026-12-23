/-
The map of one level of a glued zero.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenEnds
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Cutoffs
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ZeroCriterion
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ZeroPerturbation
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelFamily

/-!
# One level of a glued zero as a family of curves

The glued value of the equation of a level vanishes outside the charts of the joined end and there
at the times where the weight of the level is not zero.  As those charts meet no other where the
weight is zero, the equation of every chart then vanishes at these times.  So the maps of late
levels solve the equation of a curve below the neck; they form a family of perturbations of the
curve with the points separated, no arc met twice at one height and the chords of the curve.

## Main results

* `BorderedFloer.Strips.Gluing.neckWeight_ne_zero`, `BorderedFloer.Strips.Gluing.neckWeight_ne_one`:
  the times of the two levels.
* `BorderedFloer.Strips.CurveModel.gluedMap_lead_eq_path`: the equation of the path of the family.
* `BorderedFloer.Strips.CurveModel.eventually_equation_of_values`: the equations of the charts.
* `BorderedFloer.Strips.CurveModel.solvesAt_curve_of_times`: the equation of a curve at a point.
* `BorderedFloer.Strips.CurveModel.levelFamily_facts`: **the facts of one level**.
* `BorderedFloer.Strips.CurveModel.eventually_levelFamily`: late levels have them.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

open Linear EuclideanHalfSpace DiscBranchedCover

namespace Gluing

/-- The weight of the first level is not zero below an eighth of the neck above its middle. -/
theorem neckWeight_ne_zero {R t : ℝ} (hR : 0 < R) (h : 8 * t < R) :
    (neckWeight R : ℝ → ℝ) t ≠ 0 := by
  have hlt : 4 * t / R + 1 / 2 < 1 := by
    rw [div_add' _ _ _ hR.ne', div_lt_one hR]
    linarith
  rw [neckWeight, coe_one_sub, coe_step, sub_ne_zero]
  exact (Real.smoothTransition.lt_one_of_lt_one hlt).ne'

/-- The weight of the first level is not one above an eighth of the neck below its middle. -/
theorem neckWeight_ne_one {R t : ℝ} (hR : 0 < R) (h : -R < 8 * t) :
    (neckWeight R : ℝ → ℝ) t ≠ 1 := by
  have hpos : 0 < 4 * t / R + 1 / 2 := by
    rw [div_add' _ _ _ hR.ne']
    exact div_pos (by linarith) hR
  rw [neckWeight, coe_one_sub, coe_step, Ne, sub_eq_self]
  exact (Real.smoothTransition.pos_of_pos hpos).ne'

end Gluing

namespace CurveModel

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set H.Surface}
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  {γ : Type*} [Fintype γ] (ch : γ ↪ Fin M.cover.size)

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The glued equation of the model at a parameter of the family is that of its path. -/
theorem gluedMap_lead_eq_path (r G : Fin M.cover.size → Fin M.cover.size → Transfer 1) (q : P)
    (b : M.data.Parameter) (η : Fin M.cover.size → TR.StripSections 1 p) :
    gluedMap r G M.lead M.zero ((q, b), η) =
      gluedMap r G (M.pathLead (J q)) (M.pathZero (J q)) (b, η) := by
  refine congrArg (combineValue G p) (funext fun i => ?_)
  rw [M.lead_eq_pathLead, M.zero_eq_pathZero]
  rfl

/-- **The equations of the charts.**  Near a reference, if charts of an end are isolated at the
times `I` and the glued values of the equation vanish outside them and in them at times in `W`,
which contains all times outside `I`, then the equation of every chart vanishes where the cut-off
function of the chart is not zero, in those of the end at times in `W`. -/
theorem eventually_equation_of_values [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) η₀ i q) = K i q)
    {I : Set ℝ}
    (hG : Gluing.IsIsolatedCharts
      (M.cover.gluing hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK)) ch I)
    (hfar : ∀ m i, i ≠ ch m → ∀ q ∈ (M.cover.chart (ch m)).source,
      ((M.cover.chart (ch m)).toFun q).im ∈ I → M.cover.psi i q = 0) :
    ∀ᶠ z in 𝓝 (M.base, η₀), ∀ W : Set ℝ, Wᶜ ⊆ I →
      (∀ k ∉ range ch, gluedMap (M.cover.reading hv (M.isFrame hbd hv))
        (M.cover.gluing hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK))
        M.lead M.zero z k = 0) →
      (∀ m, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.2 ∈ W →
        gluedMap (M.cover.reading hv (M.isFrame hbd hv))
          (M.cover.gluing hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK))
          M.lead M.zero z (ch m) x = 0) →
      ∀ i, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, toC x ∈ (M.cover.chart i).target →
        M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 → (∀ m, ch m = i → x.2 ∈ W) →
        TR.jetExpr (M.lead i) (M.zero i) x
          (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x) = 0 := by
  classical
  filter_upwards [M.eventually_combineValue_eq_zero_iff hv hbd hp hp' hδ hc η₀ hη₀ K hK hKeq]
    with z ⟨hdom, hiff⟩ W hWI hout hin
  let r := M.cover.reading hv (M.isFrame hbd hv)
  let G := M.cover.gluing hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK)
  let w := gluedMap r G M.lead M.zero z
  let F := fun i => TR.stripMap (M.lead i) (M.zero i) (readAt r i z)
  have hext : w = Gluing.extend ch _ fun m => w (ch m) := funext fun k => by
    by_cases hk : k ∈ range ch
    · obtain ⟨m, rfl⟩ := hk
      rw [Gluing.extend_apply]
    · exact (hout k hk).trans (Gluing.extend_apply_of_notMem _ hk).symm
  have hGw : combineValue G p w = w := by
    refine (congrArg (combineValue G p) hext).trans ?_
    exact (Gluing.combineValue_extend hp' hG fun m => (hin m).mono fun x hx hI =>
      hx (by_contra fun hW => hI (hWI hW))).trans hext.symm
  let g : Fin M.cover.size → ℝ × ℝ → Fin 1 → ℂ := fun i x =>
    if ∃ m, ch m = i ∧ x.2 ∉ W then w i x else 0
  have hg : ∀ i, ⇑(w i) =ᵐ[volume.restrict strip] g i := fun i => by
    by_cases hi : i ∈ range ch
    · obtain ⟨m, rfl⟩ := hi
      filter_upwards [hin m] with x hx
      by_cases hW : x.2 ∈ W
      · rw [hx hW]
        exact (if_neg fun ⟨_, _, h⟩ => h hW).symm
      · exact (if_pos ⟨m, rfl, hW⟩).symm
    · rw [show w i = 0 from hout i hi]
      filter_upwards [Lp.coeFn_zero (Fin 1 → ℂ) p (volume.restrict strip)] with x hx
      rw [hx]
      exact (if_neg fun ⟨m, hm, _⟩ => hi ⟨m, hm⟩).symm
  have hkey := (hiff (F - w) (fun i x => TR.jetExpr (M.lead i) (M.zero i) x
      (z.1, CR.jet (combine r p z.2 i) x) - g i x) (fun i => ?_) fun i j hij x hxt hψi hψj => ?_).1
    ((map_sub (combineValue G p) F w).trans (sub_eq_zero.2 hGw.symm))
  · intro i
    filter_upwards [hkey i] with x hx hxt hψ hcond
    have h := hx hxt hψ
    rwa [show g i x = 0 from if_neg fun ⟨m, hm, hW⟩ => hW (hcond m hm), sub_zero] at h
  · filter_upwards [Lp.coeFn_sub (F i) (w i),
      (M.isSmoothStripCoeff i).stripMap_ae hp hp' (hdom.2 i), hg i] with x h1 h2 h3
    show (F i - w i : Lp _ p _) x = _
    rw [h1, Pi.sub_apply, h2, h3]
    rfl
  · rw [show g i x = 0 from if_neg ?_, sub_zero]
    rintro ⟨m, rfl, hW⟩
    refine hψj (hfar m j hij.symm _ ((M.cover.chart (ch m)).map_target' hxt) (hWI ?_))
    rw [show (M.cover.chart (ch m)).toFun (chartPoint (M.cover.chart (ch m)) x) = toC x from
      (M.cover.chart (ch m)).right_inv' hxt]
    simpa [Complex.equivRealProdCLM_symm_apply] using hW

/-- **The equation of a curve at a point.**  If the equation of every chart vanishes where its
cut-off function is not zero, in the charts `ch` at times in `W`, the map solves the equation of a
curve at the points whose times in these charts are in `W`. -/
theorem solvesAt_curve_of_times (hE : E ⊆ (𝓡∂ 2).boundary X) (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hz : z.1 ∈ M.domain) (hreg : M.data.IsRegular z.1.2)
    (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform z.1.2 q).re ∈ Ioo (0 : ℝ) 1)
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x‖ ≤ c)
    {W : Set ℝ} (hW : IsOpen W)
    (heq : ∀ i, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      toC x ∈ (M.cover.chart i).target → M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
        (∀ m, ch m = i → x.2 ∈ W) → TR.jetExpr (M.lead i) (M.zero i) x
          (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x) = 0)
    {q : X} (hq : ∀ m, q ∈ (M.cover.chart (ch m)).source →
      ((M.cover.chart (ch m)).toFun q).im ∈ W) :
    SolvesAt H M.data (J z.1.1) z.1.2 (M.curve z.2) q := by
  intro e he a ha ht hpe
  subst hpe
  have hnb : param e a ∉ (𝓡∂ 2).boundary X := fun h => ha.ne' <| by
    have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨ha.le, ht⟩)).2 h
    rwa [coord_param e ⟨ha.le, ht⟩] at h1
  obtain ⟨i, hi, hψ⟩ := M.exists_psi_ne_zero fun h => hnb (hv.subset_boundary h)
  set O := M.weightPart i ∩ ⋂ m ∈ {m | ch m = i}, (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' W
  have hO : IsOpen O := (M.isOpen_weightPart i).inter
    ((toFinite _).isOpen_biInter fun _ _ => hW.preimage continuous_snd)
  refine M.solvesAt_curve hv hbd hp hp' hδ hc hz hreg hre hη hO inter_subset_left ?_ hi
    ⟨M.mem_weightPart_coord hi hnb (fun h => hnb (hE h)) hψ, mem_iInter₂.2 fun m hm => ?_⟩
    e he a ha ht rfl
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (fun x hx => (M.of_mem_offEast hx.1.1).1.1) (heq i),
      ae_restrict_mem hO.measurableSet] with x h hx
    exact h (M.mem_target (M.of_mem_offEast hx.1.1).1) hx.1.2 fun m hm => mem_iInter₂.1 hx.2 m hm
  · obtain rfl : ch m = i := hm
    exact hq m hi

set_option maxHeartbeats 400000 in
/-- **The facts of one level.**  A sequence of parameters and families with small readings tending
to the curve, in which the equation of every chart vanishes below the neck, has maps that form a
family of perturbations, solve the equation of a curve where the deformed projection has a time in
`T n`, separate the points and arcs at east infinity and keep the chords. -/
theorem levelFamily_facts {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hV : V ∈ 𝓝 H.puncture) (hR : IsEmbeddedReference H M.data x y ρs Pm Pp E u)
    (hch : ∀ m, (M.cover.nbhd (ch m) ∩ (Pm ∪ Pp)).Nonempty)
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u)
    {z : ℕ → (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hz : Tendsto (fun n => ((z n).1.2, (z n).2)) atTop (𝓝 (0, η₀)))
    (hJ : Tendsto (fun n => J (z n).1.1) atTop (𝓝 (J p₀)))
    (hgood : ∀ n, (z n).1 ∈ M.domain ∧ M.data.IsRegular (z n).1.2 ∧
      (∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform (z n).1.2 q).re ∈ Ioo (0 : ℝ) 1) ∧
      (∀ q, dist (M.data.deform (z n).1.2 q) (v q) ≤ 1) ∧
      ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p (z n).2 i) a‖ ≤ c)
    {W T : ℕ → Set ℝ} (hW : ∀ n, IsOpen (W n)) (hTW : ∀ n, ∀ t ∈ T n, closedBall t 1 ⊆ W n)
    (hT : ∀ r : ℝ, ∀ᶠ n in atTop, closedBall 0 r ⊆ T n)
    (heq : ∀ n i, ∀ᵐ a ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      toC a ∈ (M.cover.chart i).target → M.cover.psi i (chartPoint (M.cover.chart i) a) ≠ 0 →
        (∀ m, ch m = i → a.2 ∈ W n) → TR.jetExpr (M.lead i) (M.zero i) a
          ((z n).1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p (z n).2 i) a) = 0) :
    let b := fun n => (z n).1.2
    let U := fun n => M.curve (z n).2
    IsPerturbationFamily H M.data V (J p₀) u Pm Pp (fun _ => E) (fun n => J (z n).1.1) b U ∧
      (∀ n q, (M.data.deform (b n) q).im ∈ T n →
        SolvesAt H M.data (J (z n).1.1) (b n) (U n) q) ∧
      (∀ q ∈ E, ∀ q' ∈ E, q ≠ q' → v q = v q' →
        ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E → a.2.2 ∉ E →
          M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
            U a.1 a.2.1 ≠ U a.1 a.2.2) ∧
      (∀ i, ∀ q ∈ E, ∀ q', q' ∉ Pm ∪ Pp → q ≠ q' → v q = v q' →
        ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E → a.2.2 ∉ E → (v a.2.1).re = 1 →
          M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
            U a.1 a.2.1 ∈ range (H.arc i) → U a.1 a.2.2 ∉ range (H.arc i)) ∧
      ∀ᶠ n in atTop, ∃ (t : Fin ρs.length → ℝ)
        (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
        StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
          ∀ q : E, M.data.deform (b n) q = 1 + t (lab q).1 * Complex.I ∧
            H.HasChord (U n) q (lab q).2 := by
  intro b U
  have hE : E ⊆ (𝓡∂ 2).boundary X := fun q hq => hR.punctures.2.1 (.inr hq)
  have hU := M.isPerturbationFamily_curve hv hbd hE hV hp hp' hδ hc hη₀ hu
    (fun n => (hgood n).1.1) (fun n => (hgood n).2.2.2.2) hz hJ
  have hexp := M.isExpNear_curve hv hbd hR.punctures.2.2.2 hp hp' hδ hc hη₀ hu
    ((continuous_snd.tendsto _).comp hz) fun n => (hgood n).2.2.2.2
  have hdist : ∀ n q, |(M.data.deform (b n) q).im - (v q).im| ≤ 1 := fun n q =>
    (by simpa using Complex.abs_im_le_norm (M.data.deform (b n) q - v q) :
      |(M.data.deform (b n) q).im - (v q).im| ≤ _).trans
      ((dist_eq_norm _ _).symm.trans_le ((hgood n).2.2.2.1 q))
  have hsol : ∀ n q, (M.data.deform (b n) q).im ∈ T n →
      SolvesAt H M.data (J (z n).1.1) (b n) (U n) q := fun n q hq => by
    refine M.solvesAt_curve_of_times hv hbd ch hE hp hp' hδ hc (hgood n).1 (hgood n).2.1
      (hgood n).2.2.1 (hgood n).2.2.2.2 (hW n) (heq n) fun m hm => ?_
    obtain ⟨a, ha, haP⟩ := hch m
    rw [M.cover.coord_eq (ch m) ⟨a, ha, hv.subset_boundary haP⟩ hm]
    exact hTW n _ hq (mem_closedBall.2 (by rw [Real.dist_eq, abs_sub_comm]; exact hdist n q))
  refine ⟨hU, hsol,
    fun q hq q' hq' hne hvv => hU.separates_of_isExpNear hR hexp hq hq' hq hq' hne hvv,
    fun i q hq q' hq' hne _ => hU.arcs_of_isExpNear hR hexp i hq hq' hq id hne,
    hU.eventually_chords hR hexp fun q hq => ?_⟩
  have hqP : q ∉ Pm ∪ Pp := fun h => disjoint_left.1 hR.punctures.2.2.2 h hq
  have hcont : ContinuousAt (fun r => (v r).im) q :=
    Complex.continuous_im.continuousAt.comp ((hv.continuousOn.continuousAt
      (hv.finite.isClosed.isOpen_compl.mem_nhds hqP)))
  filter_upwards [tendsto_fst.eventually (hT (|(v q).im| + 2)),
    tendsto_snd.eventually (hcont.eventually (ball_mem_nhds _ one_pos))] with a ha hr
  refine hsol _ _ (ha (mem_closedBall_zero_iff.2 ?_))
  rw [Real.dist_eq] at hr
  have h1 := abs_sub_abs_le_abs_sub (M.data.deform (b a.1) a.2).im (v a.2).im
  have h2 := abs_sub_abs_le_abs_sub (v a.2).im (v q).im
  rw [Real.norm_eq_abs]
  linarith [hdist a.1 a.2]

set_option maxHeartbeats 400000 in
/-- **Late levels.**  A sequence tending to the reference in which the glued values of the
equation vanish outside the charts `ch` and in them at the times in `W n`, which eventually contain
all times outside the isolated part, has late shifts with readings below a bound and the facts of
one level. -/
theorem eventually_levelFamily [FiniteDimensional ℝ P] {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hV : V ∈ 𝓝 H.puncture)
    (hR : IsEmbeddedReference H M.data x y ρs Pm Pp E u)
    (hch : ∀ m, (M.cover.nbhd (ch m) ∩ (Pm ∪ Pp)).Nonempty)
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c d : ℝ} (hδ : M.IsChangeRadius δ) (hd : max c 0 < d)
    (hdδ : d < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) a‖ ≤ c)
    (hu : M.curve η₀ = u)
    {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) η₀ i q) = K i q)
    {I : Set ℝ}
    (hG : Gluing.IsIsolatedCharts
      (M.cover.gluing hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK)) ch I)
    (hfar : ∀ m i, i ≠ ch m → ∀ q ∈ (M.cover.chart (ch m)).source,
      ((M.cover.chart (ch m)).toFun q).im ∈ I → M.cover.psi i q = 0)
    {z : ℕ → (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hz : Tendsto z atTop (𝓝 (M.base, η₀)))
    (hJ : Tendsto (fun n => J (z n).1.1) atTop (𝓝 (J p₀)))
    {W T : ℕ → Set ℝ} (hW : ∀ n, IsOpen (W n))
    (hlate : ∀ᶠ n in atTop, (W n)ᶜ ⊆ I ∧ ∀ t ∈ T n, closedBall t 1 ⊆ W n)
    (hT : ∀ r : ℝ, ∀ᶠ n in atTop, closedBall 0 r ⊆ T n)
    (hvals : ∀ᶠ n in atTop,
      (∀ i ∉ range ch, gluedMap (M.cover.reading hv (M.isFrame hbd hv))
        (M.cover.gluing hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK))
        M.lead M.zero (z n) i = 0) ∧
      ∀ m, ∀ᵐ a ∂(volume : Measure (ℝ × ℝ)).restrict strip, a.2 ∈ W n →
        gluedMap (M.cover.reading hv (M.isFrame hbd hv))
          (M.cover.gluing hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK))
          M.lead M.zero (z n) (ch m) a = 0) :
    ∀ᶠ N in atTop,
      (∀ n i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p (z (n + N)).2 i) a‖
        ≤ d) ∧
      let b := fun n => (z (n + N)).1.2
      let U := fun n => M.curve (z (n + N)).2
      IsPerturbationFamily H M.data V (J p₀) u Pm Pp (fun _ => E) (fun n => J (z (n + N)).1.1) b U ∧
        (∀ n q, (M.data.deform (b n) q).im ∈ T (n + N) →
          SolvesAt H M.data (J (z (n + N)).1.1) (b n) (U n) q) ∧
        (∀ q ∈ E, ∀ q' ∈ E, q ≠ q' → v q = v q' →
          ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E → a.2.2 ∉ E →
            M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
              U a.1 a.2.1 ≠ U a.1 a.2.2) ∧
        (∀ i, ∀ q ∈ E, ∀ q', q' ∉ Pm ∪ Pp → q ≠ q' → v q = v q' →
          ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E → a.2.2 ∉ E → (v a.2.1).re = 1 →
            M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
              U a.1 a.2.1 ∈ range (H.arc i) → U a.1 a.2.2 ∉ range (H.arc i)) ∧
        ∀ᶠ n in atTop, ∃ (t : Fin ρs.length → ℝ)
          (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
          StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
            ∀ q : E, M.data.deform (b n) q = 1 + t (lab q).1 * Complex.I ∧
              H.HasChord (U n) q (lab q).2 := by
  have hc : c < δ := ((le_max_left c 0).trans_lt hd).trans hdδ
  have hb : Tendsto (fun n => (z n).1.2) atTop (𝓝 0) :=
    ((continuous_snd.comp continuous_fst).tendsto' (M.base, η₀) 0 rfl).comp hz
  have hgood : ∀ᶠ n in atTop, (z n).1 ∈ M.domain ∧ M.data.IsRegular (z n).1.2 ∧
      (∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform (z n).1.2 q).re ∈ Ioo (0 : ℝ) 1) ∧
      (∀ q, dist (M.data.deform (z n).1.2 q) (v q) ≤ 1) ∧
      ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p (z n).2 i) a‖ ≤ d :=
    (((continuous_fst.tendsto _).comp hz).eventually
      (M.isOpen_domain.1.mem_nhds M.isOpen_domain.2)).and ((hb.eventually
        M.data.eventually_regular).and ((hb.eventually
        (M.data.eventually_re_deform_mem_Ioo hv)).and ((hb.eventually
        (M.data.eventually_dist_deform_le one_pos)).and
          (((continuous_snd.tendsto _).comp hz).eventually
            (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hd
              fun i a => (hη₀ i a).trans (le_max_left c 0))))))
  have heq := hz.eventually (M.eventually_equation_of_values hv hbd ch hp hp' hδ hc hη₀ hK hKeq
    hG hfar)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hgood.and hlate).and (heq.and hvals))
  refine eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
  have h := fun n => hN₀ (n + N) (hN.trans (Nat.le_add_left N n))
  have hlim : Tendsto (fun n => ((z (n + N)).1.2, (z (n + N)).2)) atTop (𝓝 (0, η₀)) :=
    (((continuous_snd.comp continuous_fst).prodMk continuous_snd).tendsto' (M.base, η₀) _
      rfl).comp (hz.comp (tendsto_add_atTop_nat N))
  exact ⟨fun n => (h n).1.1.2.2.2.2, M.levelFamily_facts hv hbd ch hV hR hch hp hp' hδ hdδ
    (fun i a => ((hη₀ i a).trans (le_max_left c 0)).trans hd.le) hu hlim
    (hJ.comp (tendsto_add_atTop_nat N)) (fun n => (h n).1.1) (fun n => hW _)
    (fun n => (h n).1.2.2) (fun r => (tendsto_add_atTop_nat N).eventually (hT r))
    fun n => (h n).2.1 _ (h n).1.2.1 (h n).2.2.1 (h n).2.2.2⟩

end CurveModel

end BorderedFloer.Strips
