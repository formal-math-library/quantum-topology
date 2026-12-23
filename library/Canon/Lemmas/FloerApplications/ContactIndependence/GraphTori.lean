/-
Graphs of functions in the plane, their frames and disks between them.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.GraphSets
import Canon.Lemmas.FloerApplications.ContactIndependence.PlaneSystem
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue

/-!
# Graphs in the plane

The graph of a smooth function `g` of the real part is a curve with the tangent at the angle `θ`,
`tan θ = g'`.  Between two crossings of two such graphs the segments between them form a disk, with
a frame turning between the two tangents and standing still outside a bounded time.

## Main results

* `FarFloer.ContactIndependence.TrianglePlane.image_graphFrame`: the tangent lines.
* `FarFloer.ContactIndependence.TrianglePlane.graphTori`: the frames of two graphs.
* `FarFloer.ContactIndependence.TrianglePlane.exists_isOver_sideRep`: the disks.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Complex HeegaardFloer SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation (scalarMul scalarMul_apply scalarMul_inverse scalarL diagI IsGeneric
  IsTamedPath standardForm isTamingForm_standardForm)

noncomputable section

namespace FarFloer.ContactIndependence.TrianglePlane

/-- The point `a` of the real axis. -/
def axisPoint (a : ℝ) : Fin 1 → ℂ :=
  fun _ => (a : ℂ)

/-- A zero of `g` is a point of its graph. -/
theorem axisPoint_mem {g : ℝ → ℝ} {a : ℝ} (h : g a = 0) : axisPoint a ∈ graphSet g := by
  simp [graphSet, axisPoint, h]

/-- The angle `θ` is that of the tangents of the smooth graph of `g`. -/
structure IsSlope (g θ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  smooth_angle : ContDiff ℝ ∞ θ
  sin_eq : ∀ x, Real.sin (θ x) = deriv g x * Real.cos (θ x)

/-- **The tangent line of a graph.** -/
theorem image_graphFrame {g θ : ℝ → ℝ} (h : IsSlope g θ) {q : Fin 1 → ℂ} (hq : q ∈ graphSet g) :
    lineFrame (θ (q 0).re) '' realVectors 1 = tangentVectors (graphSet g) q := by
  set x := (q 0).re with hx
  have hd : ∀ y, HasDerivAt g (deriv g y) y := fun y =>
    ((h.smooth.differentiable (by simp)).differentiableAt).hasDerivAt
  have hframe : ∀ v : Fin 1 → ℂ, (lineFrame (θ x) v 0) = exp (θ x * I) * v 0 := fun v => rfl
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    set a := Real.cos (θ x) * (v 0).re
    have hw : lineFrame (θ x) v 0 = (a : ℂ) + ((deriv g x * a : ℝ) : ℂ) * I := by
      rw [hframe]
      refine Complex.ext ?_ ?_ <;>
        simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, show (v 0).im = 0 from hv 0, h.sin_eq, a,
          cos_ofReal_re]
      ring
    set c : ℝ → Fin 1 → ℂ := fun t _ => ((x + a * t : ℝ) : ℂ) + ((g (x + a * t) : ℝ) : ℂ) * I
    have hl : ContDiff ℝ ∞ fun t : ℝ => x + a * t :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hcs : ContDiff ℝ ∞ c := contDiff_pi.2 fun _ =>
      (ofRealCLM.contDiff.comp hl).add ((ofRealCLM.contDiff.comp (h.smooth.comp hl)).mul
        contDiff_const)
    refine ⟨c, contMDiff_iff_contDiff.2 hcs, ?_, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      simp [graphSet, c]
    · refine funext fun k => ?_
      rw [Subsingleton.elim k 0]
      refine Complex.ext (by simp [c, hx]) ?_
      simp only [c, mul_zero, add_zero]
      simpa [hx] using (show (q 0).im = g (q 0).re from hq).symm
    · have h1 : HasDerivAt (fun t : ℝ => x + a * t) a 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add x
      have h2 : HasDerivAt (fun t : ℝ => g (x + a * t)) (deriv g x * a) 0 :=
        (hd x).comp_of_eq 0 h1 (by simp)
      have h3 : HasDerivAt c (lineFrame (θ x) v) 0 := hasDerivAt_pi.2 fun k => by
        rw [Subsingleton.elim k 0, hw]
        exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)
      show (show Fin 1 → ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) c 0 (1 : ℝ)) = _
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (f := c) (x := (0 : ℝ))).trans h3.deriv
  · rintro ⟨c, hc, hr, hc0, rfl⟩
    have hcd : HasDerivAt c (deriv c 0) 0 :=
      (((contMDiff_iff_contDiff.1 hc).differentiable (by simp)).differentiableAt).hasDerivAt
    have hc1 := hasDerivAt_pi.1 hcd 0
    have hre : HasDerivAt (fun t => (c t 0).re) (deriv c 0 0).re 0 :=
      reCLM.hasFDerivAt.comp_hasDerivAt 0 hc1
    have him : HasDerivAt (fun t => (c t 0).im) (deriv c 0 0).im 0 :=
      imCLM.hasFDerivAt.comp_hasDerivAt 0 hc1
    have him' : HasDerivAt (fun t => (c t 0).im) (deriv g x * (deriv c 0 0).re) 0 := by
      refine ((hd x).comp_of_eq 0 hre (by simp [hc0, hx])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
      exact hr ⟨t, rfl⟩
    have e : (deriv c 0 0).im = deriv g x * (deriv c 0 0).re := him.unique him'
    refine ⟨(exp (θ x * I))⁻¹ • deriv c 0, fun k => ?_, ?_⟩
    · rw [Subsingleton.elim k 0]
      rw [Pi.smul_apply, smul_eq_mul, show (exp (θ x * I))⁻¹ = exp (((-θ x : ℝ) : ℂ) * I) by
        rw [← exp_neg]; push_cast; ring_nf]
      simp [-ofReal_neg, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, e, h.sin_eq]
      ring
    · show lineFrame (θ x) _ = (show Fin 1 → ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) c 0 (1 : ℝ))
      rw [mfderiv_eq_fderiv]
      refine Eq.trans ?_ (fderiv_apply_one_eq_deriv (f := c) (x := (0 : ℝ))).symm
      simp [lineFrame, smul_smul]

theorem smooth_graphFrame {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (γ : ℝ → Fin 1 → ℂ) (s : Set ℝ)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) ∞ γ s) (v : Fin 1 → ℂ) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun t => (⟨γ t, lineFrame (θ (γ t 0).re) v⟩ :
        TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))) s := by
  intro t ht
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨hγ t ht, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact ((ofRealCLM.contDiff.comp_contDiffOn (hθ.comp_contDiffOn (reCLM.contDiff.comp_contDiffOn
    ((contDiff_apply ℝ ℂ (0 : Fin 1)).comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hγ))))).mul
      contDiffOn_const).cexp.smul contDiffOn_const |>.contMDiffOn t ht

theorem extendsLocally_graphFrame {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (T : Set (Fin 1 → ℂ)) :
    FloerAnalysis.Orientation.ExtendsLocallyAlong T fun q => lineFrame (θ (q 0).re) := fun x _ =>
  ⟨univ, isOpen_univ, trivial, by rw [extChartAt_model_space_eq_id]; exact subset_univ _,
    fun q => scalarMul (exp (θ (q 0).re * I)),
    scalarL.contDiff.comp_contDiffOn ((ofRealCLM.contDiff.comp (hθ.comp (reCLM.contDiff.comp
      (contDiff_apply ℝ ℂ (0 : Fin 1))))).mul contDiff_const).cexp.contDiffOn, fun z _ => by
    show (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x) z).comp _ = _
    rw [extChartAt_model_space_eq_id]
    show (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) id z).comp _ = _
    rw [mfderiv_id]
    exact (ContinuousLinearMap.id_comp _).trans rfl⟩

/-- The frames of two graphs. -/
def graphTori {g θ g' θ' : ℝ → ℝ} (h : IsSlope g θ) (h' : IsSlope g' θ')
    (hgen : ∀ x, g x = g' x → IsGeneric (d := 1) fun _ => θ x - θ' x) :
    FloerAnalysis.Orientation.FramedTori (d := 1) (graphSet g) (graphSet g') where
  frameα q := lineFrame (θ (q 0).re)
  frameβ q := lineFrame (θ' (q 0).re)
  angle q _ := θ (q 0).re - θ' (q 0).re
  bijective_α _ _ := bijective_lineFrame _
  bijective_β _ _ := bijective_lineFrame _
  image_α _ hx := image_graphFrame h hx
  image_β _ hx := image_graphFrame h' hx
  smooth_α γ s hγ _ := smooth_graphFrame h.smooth_angle γ s hγ
  smooth_β γ s hγ _ := smooth_graphFrame h'.smooth_angle γ s hγ
  isGeneric q hq := hgen _ ((show (q 0).im = _ from hq.1).symm.trans hq.2)
  rotation _ _ v := funext fun k => by
    simp only [lineFrame, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
      TR.endRotation_apply]
    rw [← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring

theorem extendsLocally_graphTori {g θ g' θ' : ℝ → ℝ} (h : IsSlope g θ) (h' : IsSlope g' θ')
    (hgen : ∀ x, g x = g' x → IsGeneric (d := 1) fun _ => θ x - θ' x) :
    (graphTori h h' hgen).ExtendsLocally :=
  ⟨extendsLocally_graphFrame h.smooth_angle _, extendsLocally_graphFrame h'.smooth_angle _⟩

theorem standardForm_graphSet {g θ : ℝ → ℝ} (h : IsSlope g θ) {q u w : Fin 1 → ℂ}
    (hq : q ∈ graphSet g) (hu : u ∈ tangentVectors (graphSet g) q)
    (hw : w ∈ tangentVectors (graphSet g) q) : standardForm 1 u w = 0 :=
  standardForm_image_lineFrame (image_graphFrame h hq ▸ hu) (image_graphFrame h hq ▸ hw)

theorem isTamedPath_graph {g θ g' θ' : ℝ → ℝ} (h : IsSlope g θ) (h' : IsSlope g' θ') :
    IsTamedPath (graphSet g) (graphSet g') flatPlanePath :=
  ⟨PlaneModel.isAlmostComplexPath_smul_I 1, fun _ => ⟨standardForm 1, isTamingForm_standardForm 1,
    fun _ _ v hv => (isTamingForm_standardForm 1).pos v hv,
    fun hq _ hv _ hw => standardForm_graphSet h hq hv hw,
    fun hq _ hv _ hw => standardForm_graphSet h' hq hv hw⟩⟩

/-! ### Disks between two graphs -/

/-- The move from `a` to `b` between the times `0` and `1`. -/
def move (a b t : ℝ) : ℝ :=
  a + (b - a) * Real.smoothTransition t

theorem move_sides (a b : ℝ) {t : ℝ} :
    (t ≤ 0 → move a b t = a) ∧ (1 ≤ t → move a b t = b) :=
  ⟨fun h => by simp [move, Real.smoothTransition.zero_of_nonpos h],
    fun h => by simp [move, Real.smoothTransition.one_of_one_le h]⟩

theorem contDiff_move (a b : ℝ) : ContDiff ℝ ∞ (move a b) :=
  contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)

/-- The segments over the real part `move a b t` from the graph of `g'` at `s = 0` to that of `g`
at `s = 1`, with the frame turning between their tangents. -/
def sideRep (g θ g' θ' : ℝ → ℝ) (a b : ℝ) : StripRep 1 (Fin 1 → ℂ) :=
  (fun p _ => (move a b p.2 : ℂ) +
      (((1 - p.1) * g' (move a b p.2) + p.1 * g (move a b p.2) : ℝ) : ℂ) * I,
    fun p => scalarMul
      (exp ((θ' (move a b p.2) + (θ (move a b p.2) - θ' (move a b p.2)) * p.1 : ℝ) * I)),
    fun p => scalarMul
      (exp ((θ' (move a b p.2) + (θ (move a b p.2) - θ' (move a b p.2)) * p.1 : ℝ) * I))⁻¹,
    fun p => scalarMul (((θ (move a b p.2) - θ' (move a b p.2) : ℝ) : ℂ) * I))

variable {g θ g' θ' : ℝ → ℝ} {a b : ℝ}

/-- Where the graphs cross the disk stands at the crossing. -/
theorem map_sideRep {p : ℝ × ℝ} {z : ℝ} (hz : move a b p.2 = z) (h : g z = 0) (h' : g' z = 0) :
    (sideRep g θ g' θ' a b).map p = axisPoint z := by
  refine funext fun _ => ?_
  show (move a b p.2 : ℂ) + _ = _
  simp [hz, h, h', axisPoint]

theorem continuousOn_sideRep (hg : Continuous g) (hg' : Continuous g') (c : ℝ) :
    Continuous fun p : ℝ × ℝ => (sideRep g θ g' θ' a b).map (p.1, p.2 + c) := by
  have hm : Continuous fun p : ℝ × ℝ => move a b (p.2 + c) :=
    (contDiff_move a b).continuous.comp (continuous_snd.add continuous_const)
  refine continuous_pi fun _ => ?_
  show Continuous fun p : ℝ × ℝ => (move a b (p.2 + c) : ℂ) +
    (((1 - p.1) * g' (move a b (p.2 + c)) + p.1 * g (move a b (p.2 + c)) : ℝ) : ℂ) * I
  exact (continuous_ofReal.comp hm).add ((continuous_ofReal.comp
    (((continuous_const.sub continuous_fst).mul (hg'.comp hm)).add
      (continuous_fst.mul (hg.comp hm)))).mul continuous_const)

/-- The disk moved by the time `c`. -/
theorem exists_whitneyDisk_sideRep (hg : Continuous g) (hg' : Continuous g')
    (ha : g a = 0 ∧ g' a = 0) (hb : g b = 0 ∧ g' b = 0) (c : ℝ) :
    ∃ u : C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ),
      IsWhitneyDisk (graphSet g) (graphSet g') (axisPoint a) (axisPoint b) u ∧
      ∀ p ∈ HeegaardFloer.strip, stripForm u p = (sideRep g θ g' θ' a b).map (p.1, p.2 + c) := by
  refine exists_whitneyDisk_of_strip (e := id) Topology.IsInducing.id
    (v := fun p => (sideRep g θ g' θ' a b).map (p.1, p.2 + c))
    ⟨axisPoint_mem ha.1, axisPoint_mem ha.2⟩ ⟨axisPoint_mem hb.1, axisPoint_mem hb.2⟩
    (continuousOn_sideRep hg hg' c).continuousOn (fun t => ?_) (fun t => ?_)
    (fun ε hε => ⟨c, fun z hz => ?_⟩) (fun ε hε => ⟨1 - c, fun z hz => ?_⟩)
  · simp [graphSet, sideRep, StripRep.map]
  · simp [graphSet, sideRep, StripRep.map]
  · rw [map_sideRep ((move_sides a b).1 (show z.2 + c ≤ 0 by linarith [mem_Iic.1 hz.2])) ha.1 ha.2]
    simpa using hε
  · rw [map_sideRep ((move_sides a b).2 (show 1 ≤ z.2 + c by linarith [mem_Ici.1 hz.2])) hb.1 hb.2]
    simpa using hε

/-- **The disk between two crossings lies over a class.** -/
theorem exists_isOver_sideRep (h : IsSlope g θ) (h' : IsSlope g' θ') (ha : g a = 0 ∧ g' a = 0)
    (hb : g b = 0 ∧ g' b = 0) :
    ∃ φ : WhitneyClass (graphSet g) (graphSet g') (axisPoint a) (axisPoint b),
      (sideRep g θ g' θ' a b).IsOver φ := by
  obtain ⟨u, hu, hv⟩ := exists_whitneyDisk_sideRep (θ := θ) (θ' := θ') h.smooth.continuous
    h'.smooth.continuous ha hb 0
  set r := sideRep g θ g' θ' a b with hr
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => move a b p.2 := (contDiff_move a b).comp contDiff_snd
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      θ' (move a b p.2) + (θ (move a b p.2) - θ' (move a b p.2)) * p.1 :=
    (h'.smooth_angle.comp hm).add (((h.smooth_angle.comp hm).sub (h'.smooth_angle.comp hm)).mul
      contDiff_fst)
  have hmap : ContDiff ℝ ∞ r.map := contDiff_pi.2 fun _ => (ofRealCLM.contDiff.comp hm).add
    ((ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_fst).mul (h'.smooth.comp hm)).add
      (contDiff_fst.mul (h.smooth.comp hm)))).mul contDiff_const)
  refine ⟨Quot.mk _ ⟨u, hu⟩, ⟨u, hu, rfl, fun p hp => ?_⟩,
    fun p _ => scalarMul_inverse (exp_ne_zero _), ?_, ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [FloerAnalysis.Orientation.diskExtension_stripPoint_eq, hv p hp, add_zero]
  · intro q hq
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨((hmap.comp contDiff_fst).contMDiff q).contMDiffWithinAt, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact ((((ofRealCLM.contDiff.comp (hA.comp contDiff_fst)).mul contDiff_const).cexp.smul
      contDiff_snd).contMDiff q).contMDiffWithinAt
  · exact (scalarL.contDiff.comp ((ofRealCLM.contDiff.comp
      ((h.smooth_angle.comp hm).sub (h'.smooth_angle.comp hm))).mul contDiff_const)).contDiffOn
  · have hq : r.map (1, t) ∈ graphSet g := by simp [graphSet, r, sideRep, StripRep.map]
    rw [← image_graphFrame h hq]
    simp [r, sideRep, StripRep.map, StripRep.frame, lineFrame]
    exact image_congr fun w _ => scalarMul_apply _ w
  · have hq : r.map (0, t) ∈ graphSet g' := by simp [graphSet, r, sideRep, StripRep.map]
    rw [← image_graphFrame h' hq]
    simp [r, sideRep, StripRep.map, StripRep.frame, lineFrame]
    exact image_congr fun w _ => scalarMul_apply _ w
  · refine hasEnd_of_tail (R := 0) (c := θ' a) (e := θ a - θ' a) (fun p _ hp => ?_)
      (fun p _ hp => ?_) fun p _ hp => ?_
    all_goals
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        neg_pos] at hp
      have hz := (move_sides a b).1 hp.le
    · exact map_sideRep hz ha.1 ha.2
    · simp [r, sideRep, StripRep.frame, hz]
    · simp [r, sideRep, StripRep.potential, hz, diagI_const]
  · refine hasEnd_of_tail (R := 1) (c := θ' b) (e := θ b - θ' b) (fun p _ hp => ?_)
      (fun p _ hp => ?_) fun p _ hp => ?_
    all_goals
      simp only [Units.val_one, Int.cast_one, one_mul] at hp
      have hz := (move_sides a b).2 hp.le
    · exact map_sideRep hz hb.1 hb.2
    · simp [r, sideRep, StripRep.frame, hz]
    · simp [r, sideRep, StripRep.potential, hz, diagI_const]

/-- The disk stands still outside the times `[0, 1]`. -/
theorem isStaticBeyond_sideRep {R : ℝ} (hR : 1 ≤ R) :
    (sideRep g θ g' θ' a b).IsStaticBeyond R := fun s t t' hsign ht ht' => by
  have e : move a b t = move a b t' := by
    rcases le_abs.1 ht with h | h <;> rcases le_abs.1 ht' with h' | h'
    · rw [(move_sides a b).2 (by linarith), (move_sides a b).2 (by linarith)]
    · nlinarith
    · nlinarith
    · rw [(move_sides a b).1 (by linarith), (move_sides a b).1 (by linarith)]
  simp [sideRep, StripRep.map, StripRep.frame, StripRep.potential, e]

end FarFloer.ContactIndependence.TrianglePlane

end
