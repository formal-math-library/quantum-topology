/-
Moving one part of a link diagram into a region.
-/
import Canon.Lemmas.BarNatan.Realization.Redraw
import Canon.Lemmas.BarNatan.Realization.SideValue

/-!
# Moving a part of a diagram

One part of a link diagram can be moved into a small disc next to any side of the other parts, such
that a given side of it becomes its outside.  The map is an inversion at a point next to that side.

## Main results

* `AdditionalLemmas.exists_move`.
-/

open BarNatan OrientedTangleDiagram Set Filter ComplexCurve Diagram
open scoped Topology

noncomputable section

namespace AdditionalLemmas

variable {X : OrientedTangleDiagram []} {F : Knot.Frame X.toCode}

/-! ### The parts of a redrawn frame -/

section Redraw

variable {D' : PlaneDiagram F.n} (h : CrossesAlike F.diagram D')

theorem isOn_redraw (n : Fin F.n) (j : Part X) : IsOn (redraw F h) n j ↔ IsOn F n j := by
  rcases j with _ | _ <;> rfl

theorem foot_redraw (a) : foot (redraw F h) a = foot F a := by
  rcases a with _ | ⟨_, _⟩ <;> rfl

theorem isSimple_redraw {n : Fin F.n} {t : ℝ} (hs : F.complexDrawing.IsSimple n t) :
    (redraw F h).complexDrawing.IsSimple n t := by
  intro j s hj
  rw [(redraw F h).complexDrawing_curve, (redraw F h).complexDrawing_curve] at hj
  refine hs j s ?_
  rw [F.complexDrawing_curve, F.complexDrawing_curve]
  exact congrArg _ ((h.meet j n s t).1 (planeToComplex_injective hj))

/-- A part whose components are unchanged is drawn in the same place. -/
theorem partSet_redraw {i : Part X} (hi : ∀ n, IsOn F n i → D' n = F.diagram n) :
    (redraw F h).partData.partSet i = F.partData.partSet i := by
  ext x
  rw [mem_partSet_iff, mem_partSet_iff]
  refine exists_congr fun n => exists_congr fun t => ?_
  rw [isOn_redraw]
  refine and_congr_right fun hn => ?_
  rw [(redraw F h).complexDrawing_curve, F.complexDrawing_curve]
  show planeToComplex (D' n t) = x ↔ _
  rw [hi n hn]

/-- The points next to a side of an unchanged component are the same. -/
theorem near_redraw {a} (ha : D' (foot F a).1 = F.diagram (foot F a).1) :
    near (redraw F h) (some a) = near F (some a) := by
  have h1 : ∀ t, (redraw F h).complexDrawing.curve (foot F a).1 t =
      F.complexDrawing.curve (foot F a).1 t := fun t => by
    rw [(redraw F h).complexDrawing_curve, F.complexDrawing_curve]
    exact congrArg (fun f => planeToComplex (f t)) ha
  have h2 : ∀ t, (redraw F h).complexDrawing.velocity (foot F a).1 t =
      F.complexDrawing.velocity (foot F a).1 t := fun t => by
    rw [(redraw F h).complexDrawing_velocity, F.complexDrawing_velocity]
    exact congrArg (fun f => planeToComplex (deriv f t)) ha
  simp only [near, foot_redraw, h1, h2]

/-- What an unchanged part does not separate, it does not separate in the redrawn frame. -/
theorem partWinding_redraw {i : Part X} (hi : ∀ n, IsOn F n i → D' n = F.diagram n) {x y : ℂ}
    (hx : x ∉ F.partData.partSet i) (hy : y ∉ F.partData.partSet i)
    (hxy : F.partData.partWinding i x = F.partData.partWinding i y) :
    (redraw F h).partData.partWinding i x = (redraw F h).partData.partWinding i y := by
  refine (redraw F h).partData.isPieceFamily.eq_of_isPreconnected i
    (connectedComponentIn (F.partData.partSet i)ᶜ x) isPreconnected_connectedComponentIn ?_ x
    (mem_connectedComponentIn hx) y (F.partData.mem_connectedComponentIn_partSet i hx hy hxy)
  rw [partSet_redraw h hi]
  exact disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz

end Redraw

/-! ### The inversion -/

open Classical in
/-- The map of the plane for each component: those on the part `j` are inverted at `p` into a
disc about `c`, with factor `η`, the others stay. -/
def invert (F : Knot.Frame X.toCode) (j : Part X) (p c η : ℂ) (n : Fin F.n) (z : ℂ) : ℂ :=
  if IsOn F n j then c + η * (z - p)⁻¹ else z

open Classical in
/-- The derivative of the inversion along the components. -/
def invertDeriv (F : Knot.Frame X.toCode) (j : Part X) (p η : ℂ) (n : Fin F.n) (t : ℝ) : ℂ :=
  if IsOn F n j then -(η * ((planeToComplex (F.diagram n t) - p) ^ 2)⁻¹) else 1

/-- Components that cross lie on the same part. -/
theorem isOn_iff_of_eq {n m : Fin F.n} {s t : ℝ} (h : F.diagram n s = F.diagram m t) (j : Part X) :
    IsOn F n j ↔ IsOn F m j := by
  rw [isOn_iff_curve_mem s, isOn_iff_curve_mem t, F.complexDrawing_curve, F.complexDrawing_curve, h]

/-- The inversion of a part is conformal if its image keeps away from the other parts. -/
theorem isConformal_invert {j : Part X} {p c η : ℂ} (hp : p ∉ F.partData.partSet j) (hη : η ≠ 0)
    (hc : ∀ z ∈ F.partData.partSet j, ∀ i ≠ j, c + η * (z - p)⁻¹ ∉ F.partData.partSet i) :
    IsConformal F.diagram (invert F j p c η) (invertDeriv F j p η) := by
  classical
  have hmem : ∀ {n} (_ : IsOn F n j) (t : ℝ),
      planeToComplex (F.diagram n t) ∈ F.partData.partSet j := fun hn t => by
    rw [← F.complexDrawing_curve]
    exact hn.curve_mem t
  have hne : ∀ {n} (_ : IsOn F n j) (t : ℝ), planeToComplex (F.diagram n t) - p ≠ 0 :=
    fun hn t h0 => hp (sub_eq_zero.1 h0 ▸ hmem hn t)
  refine ⟨fun n t => ?_, fun n t => ?_, fun n t => ?_, fun n m s t => ?_, fun n m s t e => ?_⟩
  · by_cases hn : IsOn F n j
    · have e : invert F j p c η n = fun z => c + η * (z - p)⁻¹ := funext fun z => if_pos hn
      rw [e]
      exact contDiffAt_const.add (contDiffAt_const.mul
        ((contDiffAt_id.sub contDiffAt_const).inv (hne hn t)))
    · have e : invert F j p c η n = fun z => z := funext fun z => if_neg hn
      rw [e]
      exact contDiffAt_id
  · by_cases hn : IsOn F n j
    · have e : invert F j p c η n = fun z => c + η * (z - p)⁻¹ := funext fun z => if_pos hn
      rw [e, invertDeriv, if_pos hn]
      have h1 := ((((hasDerivAt_id (planeToComplex (F.diagram n t))).sub_const p).inv
        (hne hn t)).const_mul η).const_add c
      refine h1.congr_deriv ?_
      simp only [id]
      ring
    · have e : invert F j p c η n = fun z => z := funext fun z => if_neg hn
      rw [e, invertDeriv, if_neg hn]
      exact hasDerivAt_id _
  · rw [invertDeriv]
    split_ifs with hn
    · exact neg_ne_zero.2 (mul_ne_zero hη (inv_ne_zero (pow_ne_zero 2 (hne hn t))))
    · exact one_ne_zero
  · have hmix : ∀ {n m : Fin F.n} (s t : ℝ), IsOn F n j → ¬ IsOn F m j →
        c + η * (planeToComplex (F.diagram n s) - p)⁻¹ ≠ planeToComplex (F.diagram m t) := by
      intro n m s t hn hm e
      obtain ⟨i, hi⟩ := F.exists_partSet (F.complexDrawing.curve_mem_support m t)
      have hij : i ≠ j := fun h => hm ((isOn_iff_curve_mem t).2 (h ▸ hi))
      rw [F.complexDrawing_curve, ← e] at hi
      exact hc _ (hmem hn s) i hij hi
    unfold invert
    split_ifs with hn hm hm
    · rw [add_right_inj, mul_right_inj' hη, inv_inj, sub_left_inj, planeToComplex_injective.eq_iff]
    · exact iff_of_false (hmix s t hn hm) fun e => hm ((isOn_iff_of_eq e j).1 hn)
    · exact iff_of_false (fun e => hmix t s hm hn e.symm) fun e => hn ((isOn_iff_of_eq e j).2 hm)
    · exact planeToComplex_injective.eq_iff
  · rw [invertDeriv, invertDeriv, e]
    exact if_congr (isOn_iff_of_eq e j) rfl rfl

section Inverted

variable {j : Part X} {p c η : ℂ} (hp : p ∉ F.partData.partSet j) (hη : η ≠ 0)
  (hc : ∀ z ∈ F.partData.partSet j, ∀ i ≠ j, c + η * (z - p)⁻¹ ∉ F.partData.partSet i)

/-- The frame with the part `j` inverted at `p` into a disc about `c`. -/
abbrev inverted : Knot.Frame X.toCode := redraw F (isConformal_invert hp hη hc).crossesAlike

/-- Components on other parts stay. -/
theorem movedDiagram_invert {n : Fin F.n} (hn : ¬ IsOn F n j) :
    movedDiagram F.diagram (isConformal_invert hp hη hc) n = F.diagram n :=
  funext fun t => planeToComplex_injective
    ((planeToComplex_movedDiagram _ (isConformal_invert hp hη hc) n t).trans (if_neg hn))

/-- Components on the part are inverted. -/
theorem curve_inverted {n : Fin F.n} (hn : IsOn F n j) (t : ℝ) :
    (inverted hp hη hc).complexDrawing.curve n t =
      c + η * (F.complexDrawing.curve n t - p)⁻¹ := by
  rw [(inverted hp hη hc).complexDrawing_curve, F.complexDrawing_curve]
  exact (planeToComplex_movedDiagram _ (isConformal_invert hp hη hc) n t).trans (if_pos hn)

theorem velocity_inverted {n : Fin F.n} (hn : IsOn F n j) (t : ℝ) :
    (inverted hp hη hc).complexDrawing.velocity n t =
      -(η * ((F.complexDrawing.curve n t - p) ^ 2)⁻¹) * F.complexDrawing.velocity n t := by
  rw [(inverted hp hη hc).complexDrawing_velocity, F.complexDrawing_velocity,
    F.complexDrawing_curve]
  refine (congrArg planeToComplex ((isConformal_invert hp hη hc).deriv_complexToPlane n t)).trans ?_
  rw [planeToComplex_complexToPlane, invertDeriv, if_pos hn]

theorem isOn_inverted (n : Fin F.n) (i : Part X) :
    IsOn (inverted hp hη hc) n i ↔ IsOn F n i :=
  isOn_redraw (isConformal_invert hp hη hc).crossesAlike n i

theorem mem_partSet_inverted {x : ℂ} : x ∈ (inverted hp hη hc).partData.partSet j ↔
    ∃ z ∈ F.partData.partSet j, c + η * (z - p)⁻¹ = x := by
  rw [mem_partSet_iff]
  constructor
  · rintro ⟨n, t, hn, rfl⟩
    have hn' := (isOn_inverted hp hη hc n j).1 hn
    exact ⟨_, hn'.curve_mem t, (curve_inverted hp hη hc hn' t).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨n, t, hn, rfl⟩ := mem_partSet_iff.1 hz
    exact ⟨n, t, (isOn_inverted hp hη hc n j).2 hn, curve_inverted hp hη hc hn t⟩

/-- The points next to the sides of other parts are the same. -/
theorem near_inverted {σ : Side X} (hσ : IsSideOf {j}ᶜ σ) :
    near (inverted hp hη hc) σ = near F σ := by
  rcases σ with _ | a
  · rfl
  · refine near_redraw _ (movedDiagram_invert hp hη hc fun h => ?_)
    exact hσ a rfl ((foot_isOn a).eq h)

/-- **A side at which a part is inverted becomes its outside.** -/
theorem sideValue_inverted {a} (ha : part a = j) {θ Θ ε₁ : ℝ} (hθ : θ ∈ Ioo 0 Θ)
    (hs : ∀ u ∈ Ioo 0 Θ,
      F.complexDrawing.IsSimple (foot F a).1 ((foot F a).2.1 + (foot F a).2.2 * u)) (hε₁ : 0 < ε₁)
    {q w : ℂ} (hq : q = F.complexDrawing.curve (foot F a).1 ((foot F a).2.1 + (foot F a).2.2 * θ))
    (hw : w = -((foot F a).2.2 * F.complexDrawing.velocity (foot F a).1
      ((foot F a).2.1 + (foot F a).2.2 * θ) * Complex.I)) (hpq : p = q + ε₁ * w)
    (hoff : ∀ ε ∈ Ioo 0 ε₁, q + (ε : ℂ) * w ∉ F.partData.partSet j) :
    sideValue (inverted hp hη hc) (some a) j = 0 := by
  subst ha
  have hon : IsOn F (foot F a).1 (part a) := foot_isOn a
  have hfoot : foot (inverted hp hη hc) a = foot F a := foot_redraw _ a
  have hw0 : w ≠ 0 := fun h => by
    have h1 := cross_right_neg (F := F) a ((foot F a).2.1 + (foot F a).2.2 * θ)
    rw [← hw, h] at h1
    simp [cross] at h1
  have hqp : q - p ≠ 0 := by
    rw [hpq, sub_add_cancel_left, neg_ne_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hε₁.ne') hw0
  -- the image of the segment from the side to the centre of the inversion
  set f : ℝ → ℂ := fun ε => c + η * (q + ε * w - p)⁻¹ with hf
  set w' : ℂ := -(η * ((q - p) ^ 2)⁻¹) * w with hw'
  have hf0 : f 0 = (inverted hp hη hc).complexDrawing.curve (foot F a).1
      ((foot F a).2.1 + (foot F a).2.2 * θ) := by
    rw [curve_inverted hp hη hc hon, ← hq]
    simp [f]
  have hv' : w' = -((foot F a).2.2 * (inverted hp hη hc).complexDrawing.velocity (foot F a).1
      ((foot F a).2.1 + (foot F a).2.2 * θ) * Complex.I) := by
    rw [velocity_inverted hp hη hc hon, ← hq, hw', hw]
    ring
  have hD : HasDerivAt f w' 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => q + ε * w - p) w 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).const_add q).sub_const p
    have h2 := ((h1.fun_inv (by simpa using hqp)).const_mul η).const_add c
    refine h2.congr_deriv ?_
    simp only [Complex.ofReal_zero, zero_mul, add_zero, hw']
    ring
  have hev := eventually_eq_sideValue (F := inverted hp hη hc) a hθ (w := w')
  rw [hfoot] at hev
  have hcr := cross_right_neg (F := inverted hp hη hc) a ((foot F a).2.1 + (foot F a).2.2 * θ)
  rw [hfoot, ← hv'] at hcr
  set M := (inverted hp hη hc).partData
  have hmem := Diagram.RawPD.ComplexDrawing.eventually_mem_of_tendsto
    (A := (inverted hp hη hc).complexDrawing)
    (isSimple_redraw (isConformal_invert hp hη hc).crossesAlike (hs θ hθ)) (w := w')
    (s := {x | (∀ i, x ∉ M.partSet i) ∧
      (fun i => M.partWinding i x) = sideValue (inverted hp hη hc) (some a)}) (f := f)
    (fun h0 => by rw [cross_real_mul_left, h0, mul_zero] at hcr; exact lt_irrefl 0 hcr)
    (fun S hS hsub x hx y hy hxs => ⟨fun i h => hsub hy (M.partSet_subset_support i h),
      (M.partWinding_eq_of_isPreconnected hS (fun i => disjoint_left.2 fun z hz hz' =>
        hsub hz (M.partSet_subset_support i hz')) hy hx).trans hxs.2⟩)
    (hev (fun u hu => isSimple_redraw _ (hs u hu)) hcr) (by
      refine hD.tendsto_slope_zero_right.congr fun ε => ?_
      rw [← hf0, zero_add, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  -- the segment runs to infinity off the part
  have hsub : ∀ ε : ℝ, q + ε * w - p = ((ε - ε₁ : ℝ) : ℂ) * w := fun ε => by
    rw [hpq]; push_cast; ring
  have hne : ∀ ε : ℝ, ε < ε₁ → q + ε * w - p ≠ 0 := fun ε hε => by
    rw [hsub]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hε.ne)) hw0
  have hinf : Tendsto f (𝓝[<] ε₁) (Bornology.cobounded ℂ) := by
    refine (tendsto_const_add_cobounded c).comp ((tendsto_mul_left_cobounded hη).comp
      (tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)))
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (by fun_prop : Continuous fun ε : ℝ => q + ε * w - p).tendsto' ε₁ 0 (by rw [hsub]; simp)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hne ε hε
  obtain ⟨ε, hε, hεI⟩ := (hmem.and (Ioo_mem_nhdsGT hε₁)).exists
  obtain ⟨ε', hε', hεI'⟩ := ((hinf.eventually (M.isPieceFamily.eventually_eq_zero (part a))).and
    (Ioo_mem_nhdsLT hε₁)).exists
  rw [← hε.2]
  refine (M.isPieceFamily.eq_of_isPreconnected (part a) (f '' Ioo 0 ε₁)
    (isPreconnected_Ioo.image _ ?_) ?_ _ ⟨ε, hεI, rfl⟩ _ ⟨ε', hεI', rfl⟩).trans hε'
  · exact continuousOn_const.add (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
      fun ε hε => hne ε hε.2))
  · refine disjoint_left.2 ?_
    rintro _ ⟨ε, hε, rfl⟩ hx
    obtain ⟨z, hz, e⟩ := (mem_partSet_inverted hp hη hc).1 hx
    rw [add_right_inj, mul_right_inj' hη, inv_inj, sub_left_inj] at e
    exact hoff ε hε (e ▸ hz)

end Inverted

/-- **A part can be moved into any region** such that a given side of it becomes its outside.  What
the other parts do not separate stays together; the moved part separates none of the other sides;
and the given side lies in the chosen region. -/
theorem exists_move (a : X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool) {c : ℂ}
    (hc : ∀ i, c ∉ F.partData.partSet i) :
    ∃ F' : Knot.Frame X.toCode,
      (∀ σ τ, IsSideOf {part a}ᶜ σ → IsSideOf {part a}ᶜ τ → ∀ i ≠ part a,
        sideValue F σ i = sideValue F τ i → sideValue F' σ i = sideValue F' τ i) ∧
      (∀ σ, IsSideOf {part a}ᶜ σ → sideValue F' σ (part a) = 0) ∧
      sideValue F' (some a) (part a) = 0 ∧
      ∀ σ, IsSideOf {part a}ᶜ σ → ∀ i ≠ part a, sideValue F σ i = F.partData.partWinding i c →
        sideValue F' (some a) i = sideValue F' σ i := by
  have hcpt := F.partData.isPieceFamily.isCompact
  -- a disc about `c` that misses the drawing
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball c r ⊆ (⋃ i, F.partData.partSet i)ᶜ :=
    Metric.isOpen_iff.1 (isCompact_iUnion hcpt).isClosed.isOpen_compl c fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hc i hi
  have hball' : ∀ i, ∀ x ∈ Metric.ball c r, x ∉ F.partData.partSet i := fun i x hx h =>
    hball hx (mem_iUnion.2 ⟨i, h⟩)
  -- the centre of the inversion next to the side
  obtain ⟨Θ, hΘ, hs⟩ := exists_isSimple (F := F) a
  have hθ : Θ / 2 ∈ Ioo 0 Θ := ⟨half_pos hΘ, half_lt_self hΘ⟩
  obtain ⟨δ, hδ, hoff⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_eq_sideValue a hθ hs (cross_right_neg a _))
  have hδ' : (0 : ℝ) < δ / 2 := half_pos hδ
  set q := F.complexDrawing.curve (foot F a).1 ((foot F a).2.1 + (foot F a).2.2 * (Θ / 2)) with hq
  set w := -((foot F a).2.2 * F.complexDrawing.velocity (foot F a).1
    ((foot F a).2.1 + (foot F a).2.2 * (Θ / 2)) * Complex.I) with hw
  set p := q + (δ / 2 : ℝ) * w with hpq
  have hp : p ∉ F.partData.partSet (part a) :=
    (hoff ⟨hδ', half_lt_self hδ⟩).1 (part a)
  obtain ⟨d, hd, hdp⟩ : ∃ d > 0, Metric.ball p d ⊆ (F.partData.partSet (part a))ᶜ :=
    Metric.isOpen_iff.1 (hcpt _).isClosed.isOpen_compl p hp
  have hη : ((r * d / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have himage : ∀ z ∈ F.partData.partSet (part a),
      c + ((r * d / 2 : ℝ) : ℂ) * (z - p)⁻¹ ∈ Metric.closedBall c (r / 2) := fun z hz => by
    have hz' : d ≤ ‖z - p‖ := by
      by_contra! h
      exact hdp (mem_ball_iff_norm.2 h) hz
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (hd.trans_le hz')]
    nlinarith
  have hsub : Metric.closedBall c (r / 2) ⊆ Metric.ball c r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  have himage' : ∀ z ∈ F.partData.partSet (part a), ∀ i ≠ part a,
      c + ((r * d / 2 : ℝ) : ℂ) * (z - p)⁻¹ ∉ F.partData.partSet i := fun z hz i _ =>
    hball' i _ (hsub (himage z hz))
  set F' := inverted hp hη himage' with hF'
  have hset : F'.partData.partSet (part a) ⊆ Metric.closedBall c (r / 2) := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := (mem_partSet_inverted hp hη himage').1 hx
    exact himage z hz
  have hstay : ∀ i ≠ part a, ∀ n, IsOn F n i →
      movedDiagram F.diagram (isConformal_invert hp hη himage') n = F.diagram n :=
    fun i hi n hn => movedDiagram_invert hp hη himage' fun h => hi (hn.eq h)
  -- points next to the sides of the other parts
  have hnear : ∀ σ, IsSideOf {part a}ᶜ σ → ∃ x, (∀ i : Part X, x ∉ F.partData.partSet i) ∧
      (∀ i : Part X, F.partData.partWinding i x = sideValue F σ i) ∧
      ∀ i : Part X, F'.partData.partWinding i x = sideValue F' σ i := fun σ hσ => by
    have h1 := eventually_near (F := F') σ
    rw [near_inverted hp hη himage' hσ] at h1
    obtain ⟨x, h2, h3⟩ := ((eventually_near (F := F) σ).and h1).exists
    exact ⟨x, h2.1, congrFun h2.2, congrFun h3.2⟩
  refine ⟨F', fun σ τ hσ hτ i hi e => ?_, fun σ hσ => ?_, ?_, fun σ hσ i hi e => ?_⟩
  · obtain ⟨x, hx, h1, h2⟩ := hnear σ hσ
    obtain ⟨y, hy, h3, h4⟩ := hnear τ hτ
    exact (h2 i).symm.trans ((partWinding_redraw _ (hstay i hi) (hx i) (hy i)
      ((h1 i).trans (e.trans (h3 i).symm))).trans (h4 i))
  · -- the complement of the disc is connected
    have hfar : ∀ᶠ x in Bornology.cobounded ℂ, x ∉ Metric.closedBall c (r / 2) :=
      Metric.isBounded_closedBall
    have h1 : ∀ᶠ x in near F' σ, x ∉ Metric.closedBall c (r / 2) := by
      rcases σ with _ | b
      · exact hfar
      · refine eventually_near_mem b Metric.isClosed_closedBall.isOpen_compl fun x hx h => ?_
        rw [partSet_redraw _ (hstay (part b) (hσ b rfl))] at hx
        exact hball' _ x (hsub h) hx
    obtain ⟨x, hx, hxσ⟩ := (h1.and (eventually_near (F := F') σ)).exists
    obtain ⟨y, hy, hy0⟩ := (hfar.and (F'.partData.isPieceFamily.eventually_eq_zero (part a))).exists
    rw [← hxσ.2]
    exact (F'.partData.isPieceFamily.eq_of_isPreconnected (part a) _
      (Jordan.isPreconnected_compl_closedBall c (r / 2))
      (disjoint_left.2 fun z hz hz' => hz (hset hz')) x hx y hy).trans hy0
  · exact sideValue_inverted hp hη himage' rfl hθ hs hδ' hq hw hpq fun ε hε =>
      (hoff ⟨hε.1, hε.2.trans (half_lt_self hδ)⟩).1 _
  · obtain ⟨x, hx, hxa⟩ := ((eventually_near_mem (F := F') a Metric.isOpen_ball
      (hset.trans hsub)).and (eventually_near (F := F') (some a))).exists
    obtain ⟨y, hy, h1, h2⟩ := hnear σ hσ
    refine (congrFun hxa.2 i).symm.trans (Eq.trans ?_ (h2 i))
    refine (F'.partData.isPieceFamily.eq_of_isPreconnected i (Metric.ball c r)
      (convex_ball c r).isPreconnected ?_ x hx c (Metric.mem_ball_self hr)).trans ?_
    · rw [partSet_redraw _ (hstay i hi)]
      exact disjoint_left.2 (hball' i)
    · exact partWinding_redraw _ (hstay i hi) (hc i) (hy i) (e.symm.trans (h1 i).symm)

end AdditionalLemmas

end
