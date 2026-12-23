/-
The two handlebodies of the solid torus diagram and the discs of its curves.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Graph
import Canon.Lemmas.BorderedFloer.DiagramExistence.PolygonDisc

/-!
# The pieces on the two sides of the wall

Inside the wall lies a solid torus, about the core and reaching the boundary in the marked disc.
Outside lies the boundary torus less that disc, thickened by the depth, which is a thickened
cross.

## Main results

* `BorderedFloer.SolidModel.exists_homeomorph_innerPiece`,
  `BorderedFloer.SolidModel.exists_homeomorph_outerPiece`: the handlebodies of genus one and two,
  frontier to frontier.
* `BorderedFloer.SolidModel.exists_beta_disc`, `BorderedFloer.SolidModel.exists_arc_disc`: the
  discs of the circle and of the arcs completed by the cores of the handles.
-/

open scoped Manifold Real Topology
open Set Complex Filter BorderedFloer.PlanarBand BorderedFloer.PointedMatchedCircle
open HeegaardFloer (AngleTorus)
open BorderedFloer.AnalyticDiagramTest (solidTorus torusCircle)

noncomputable section

namespace BorderedFloer.SolidModel

/-! ### The sets -/

/-- The points no nearer the core than the wall, over the square less the round disc. -/
def outerPiece : Set SolidModel := {y | radius ≤ angleDist y ∧ wall y ≤ ‖(coe y).1‖}

/-- The wall is between half way and the boundary. -/
theorem wall_mem (y : SolidModel) : 1 / 2 ≤ wall y ∧ wall y ≤ 1 := by
  obtain ⟨d0, d1, -⟩ := depth_spec (angleDist y)
  constructor <;> rw [wall] <;> linarith

/-- The wall reaches the boundary exactly over the round disc. -/
theorem wall_eq_one_iff (y : SolidModel) : wall y = 1 ↔ angleDist y ≤ radius := by
  rw [wall, sub_eq_self, (depth_spec _).2.2.1]

/-- The punctured torus and the marked circle make the closed wall. -/
theorem wall_closure : wallMap '' {solidTorus.puncture}ᶜ ∪
    range (fun t => boundaryMap (Surface.markedCircle torusCircle t)) =
      {y | radius ≤ angleDist y ∧ ‖(coe y).1‖ = wall y} := by
  obtain ⟨hR0, hR1⟩ := radius_mem
  rw [image_wallMap]
  ext y
  constructor
  · rintro (⟨h1, h2⟩ | ⟨t, rfl⟩)
    · exact ⟨h1.le, h2⟩
    · dsimp only
      rw [boundaryMap_markedCircle]
      set z := (radius : ℂ) * exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * I)
      have hn : ‖z‖ = radius := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hR0.le]
      have hd : angleDist (atAngles 1 z) = radius := by
        rw [angleDist_atAngles one_pos le_rfl
          ((side_le_norm z).trans (by rw [hn]; linarith [Real.pi_gt_three])), hn]
      exact ⟨hd.ge, by rw [(wall_eq_one_iff _).2 hd.le, norm_fst_atAngles zero_le_one le_rfl]⟩
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with h | h
    · exact Or.inl ⟨h, h2⟩
    · refine Or.inr ⟨(π / 4 - (angles y).arg) / (2 * π), ?_⟩
      have hw : ‖(coe y).1‖ = 1 := h2.trans ((wall_eq_one_iff y).2 h.ge)
      have hn : ‖angles y‖ = radius := by
        rw [← angleDist_eq (norm_pos_iff.1 (by rw [hw]; exact one_pos)), h]
      dsimp only
      rw [boundaryMap_markedCircle, mul_div_cancel₀ _ (by positivity), sub_sub_cancel, ← hn,
        norm_mul_exp_arg_mul_I]
      conv_rhs => rw [← (angles_spec y).2, hw]

/-- The pieces cover, meet in the wall, and meet the boundary in the two parts of the surface. -/
theorem pieces_spec : outerPiece ∪ innerPiece = univ ∧
    outerPiece ∩ innerPiece = {y | radius ≤ angleDist y ∧ ‖(coe y).1‖ = wall y} ∧
    outerPiece ∩ range boundaryMap = boundaryMap '' Surface.markedComplement torusCircle ∧
    innerPiece ∩ range boundaryMap = boundaryMap '' Surface.markedDisc torusCircle := by
  rw [range_boundaryMap, boundary_eq, image_markedComplement, image_markedDisc]
  refine ⟨eq_univ_of_forall fun y => ?_, ?_, ?_, ?_⟩
  · rcases le_or_gt ‖(coe y).1‖ (wall y) with h | h
    · exact Or.inr h
    · refine Or.inl ⟨not_lt.1 fun hd => ?_, h.le⟩
      rw [(wall_eq_one_iff y).2 hd.le] at h
      exact absurd (norm_fst y) (not_le.2 h)
  · ext y
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.2 h.1.2⟩, fun h => ⟨⟨h.1, h.2.ge⟩, h.2.le⟩⟩
  · ext y
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, (wall_mem y).2.trans_eq h.1.symm⟩, h.1⟩⟩
  · ext y
    refine ⟨fun h => ⟨h.2, (wall_eq_one_iff y).1 (le_antisymm (wall_mem y).2 ?_)⟩,
        fun h => ⟨?_, h.1⟩⟩
    · rw [← show ‖(coe y).1‖ = 1 from h.2]
      exact h.1
    · change ‖(coe y).1‖ ≤ wall y
      rw [(wall_eq_one_iff y).2 h.2, h.1]

/-- The border of the inner piece: the closed wall and the marked disc. -/
theorem border_innerPiece : {y | radius ≤ angleDist y ∧ ‖(coe y).1‖ = wall y} ∪
    boundaryMap '' Surface.markedDisc torusCircle = {y | ‖(coe y).1‖ = wall y} := by
  rw [image_markedDisc]
  ext y
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact h.2
    · exact h1.trans ((wall_eq_one_iff y).2 h2).symm
  · intro h
    rcases le_total radius (angleDist y) with h' | h'
    · exact Or.inl ⟨h', h⟩
    · exact Or.inr ⟨h.trans ((wall_eq_one_iff y).2 h'), h'⟩

/-- The border of the outer piece: the closed wall and the rest of the boundary. -/
theorem border_outerPiece : {y | radius ≤ angleDist y ∧ ‖(coe y).1‖ = wall y} ∪
    boundaryMap '' Surface.markedComplement torusCircle =
      {y | radius ≤ angleDist y ∧ (‖(coe y).1‖ = wall y ∨ ‖(coe y).1‖ = 1)} := by
  rw [image_markedComplement]
  ext y
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨h.1, Or.inl h.2⟩
    · exact ⟨h2, Or.inr h1⟩
  · rintro ⟨h1, h | h⟩
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h, h1⟩

/-! ### Inside the wall -/

/-- The point at the proportion `ω` of the wall over the angle `v`. -/
def innerPoint (x : ℂ × ℂ) : SolidModel :=
  point (((1 - depth (torusDist (((‖x.1‖⁻¹ : ℝ) : ℂ) * x.1) x.2) : ℝ) : ℂ) * x.1, x.2)

/-- The place of that point. -/
theorem innerPoint_spec {x : ℂ × ℂ} (h1 : ‖x.1‖ ≤ 1) (h2 : ‖x.2‖ = 1) :
    ∃ c : ℝ, 0 < c ∧ coe (innerPoint x) = ((c : ℂ) * x.1, x.2) ∧
      (x.1 ≠ 0 → wall (innerPoint x) = c) ∧ ‖(coe (innerPoint x)).1‖ = c * ‖x.1‖ := by
  obtain ⟨d0, d1, -⟩ := depth_spec (torusDist (((‖x.1‖⁻¹ : ℝ) : ℂ) * x.1) x.2)
  set c := 1 - depth (torusDist (((‖x.1‖⁻¹ : ℝ) : ℂ) * x.1) x.2) with hc
  have hc0 : 0 < c := by linarith
  have hn : ‖(c : ℂ) * x.1‖ = c * ‖x.1‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hc0.le]
  have he : coe (innerPoint x) = ((c : ℂ) * x.1, x.2) :=
    coe_point ⟨hn.trans_le ((mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans h1), h2⟩
  refine ⟨c, hc0, he, fun hx => ?_, by rw [he]; exact hn⟩
  rw [wall, angleDist, he]
  simp only
  rw [hn, ← mul_assoc, ← ofReal_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc0.ne', one_mul]

/-- The inner piece is filled continuously by the solid torus. -/
theorem continuous_innerPoint :
    Continuous fun x : Metric.closedBall (0 : ℂ) 1 × Circle =>
        innerPoint ((x.1 : ℂ), (x.2 : ℂ)) := by
  rw [isEmbedding_coe.continuous_iff]
  have hcoe : coe ∘ (fun x : Metric.closedBall (0 : ℂ) 1 × Circle =>
      innerPoint ((x.1 : ℂ), (x.2 : ℂ))) = fun x : Metric.closedBall (0 : ℂ) 1 × Circle =>
        (((1 - depth (torusDist (((‖(x.1 : ℂ)‖⁻¹ : ℝ) : ℂ) * (x.1 : ℂ)) (x.2 : ℂ)) : ℝ) : ℂ) *
          (x.1 : ℂ), (x.2 : ℂ)) := funext fun x => by
    obtain ⟨d0, d1, -⟩ :=
      depth_spec (torusDist (((‖(x.1 : ℂ)‖⁻¹ : ℝ) : ℂ) * (x.1 : ℂ)) (x.2 : ℂ))
    refine coe_point ⟨?_, Circle.norm_coe _⟩
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
      (mem_closedBall_zero_iff.1 x.1.2)
  rw [hcoe]
  refine Continuous.prodMk (continuous_iff_continuousAt.2 fun x => ?_) (by fun_prop)
  rcases eq_or_ne (x.1 : ℂ) 0 with hx | hx
  · rw [ContinuousAt, hx, mul_zero]
    refine squeeze_zero_norm (fun y => ?_) ?_ (a := fun y => ‖(y.1 : ℂ)‖)
    · obtain ⟨d0, d1, -⟩ :=
        depth_spec (torusDist (((‖(y.1 : ℂ)‖⁻¹ : ℝ) : ℂ) * (y.1 : ℂ)) (y.2 : ℂ))
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    · have h : Continuous fun y : Metric.closedBall (0 : ℂ) 1 × Circle => ‖(y.1 : ℂ)‖ := by fun_prop
      simpa [hx] using h.tendsto x
  · have hf : Continuous fun y : Metric.closedBall (0 : ℂ) 1 × Circle => (y.1 : ℂ) := by fun_prop
    have hdir : ContinuousAt (fun y : Metric.closedBall (0 : ℂ) 1 × Circle =>
        (((‖(y.1 : ℂ)‖⁻¹ : ℝ) : ℂ) * (y.1 : ℂ), (y.2 : ℂ))) x :=
      ((continuous_ofReal.continuousAt.comp (hf.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 hx))).mul
        hf.continuousAt).prodMk (by fun_prop)
    exact (continuous_ofReal.continuousAt.comp (continuousAt_const.sub
      (contDiff_depth.continuous.continuousAt.comp
        (ContinuousAt.comp (g := fun p : ℂ × ℂ => torusDist p.1 p.2)
          continuous_torusDist.continuousAt hdir)))).mul hf.continuousAt

/-- The inner piece is a handlebody of genus one. -/
theorem exists_homeomorph_innerPiece : ∃ f : innerPiece ≃ₜ Manifold3.handlebody 1,
    ∀ y : innerPiece, ‖(coe (y : SolidModel)).1‖ = wall y ↔
      (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 1) := by
  obtain ⟨e, he⟩ := Manifold3.exists_homeomorph_handlebody_one
  have hmem : ∀ x : Metric.closedBall (0 : ℂ) 1 × Circle,
      innerPoint ((x.1 : ℂ), (x.2 : ℂ)) ∈ innerPiece ∧
        (‖(coe (innerPoint ((x.1 : ℂ), (x.2 : ℂ)))).1‖ = wall (innerPoint ((x.1 : ℂ), (x.2 : ℂ))) ↔
          ‖(x.1 : ℂ)‖ = 1) := fun x => by
    have hx := mem_closedBall_zero_iff.1 x.1.2
    obtain ⟨c, hc, -, hw, hn⟩ := innerPoint_spec
        (x := ((x.1 : ℂ), (x.2 : ℂ))) hx (Circle.norm_coe _)
    simp only at hn hw
    have hp := wall_mem (innerPoint ((x.1 : ℂ), (x.2 : ℂ)))
    rcases eq_or_ne (x.1 : ℂ) 0 with h | h
    · rw [h, norm_zero, mul_zero] at hn
      rw [h] at hp ⊢
      refine ⟨show ‖(coe (innerPoint (0, (x.2 : ℂ)))).1‖ ≤ wall (innerPoint (0, (x.2 : ℂ))) by
        rw [hn]; linarith, iff_of_false (by rw [hn]; linarith) (by simp)⟩
    · rw [show wall _ = c from hw h, hn]
      exact ⟨show ‖(coe (innerPoint ((x.1 : ℂ), (x.2 : ℂ)))).1‖ ≤
          wall (innerPoint ((x.1 : ℂ), (x.2 : ℂ))) by
        rw [hn, hw h]; exact mul_le_of_le_one_right hc.le hx,
        mul_eq_left₀ hc.ne'⟩
  let G : Metric.closedBall (0 : ℂ) 1 × Circle → innerPiece := fun x => ⟨_, (hmem x).1⟩
  have hinj : Function.Injective G := fun x x' h => by
    have h' := congrArg (fun y : innerPiece => coe (y : SolidModel)) h
    obtain ⟨c, hc, ec, hw, -⟩ := innerPoint_spec (x := ((x.1 : ℂ), (x.2 : ℂ)))
      (mem_closedBall_zero_iff.1 x.1.2) (Circle.norm_coe _)
    obtain ⟨c', hc', ec', hw', -⟩ := innerPoint_spec (x := ((x'.1 : ℂ), (x'.2 : ℂ)))
      (mem_closedBall_zero_iff.1 x'.1.2) (Circle.norm_coe _)
    simp only [G, ec, ec', Prod.mk.injEq] at h'
    have hval : innerPoint ((x.1 : ℂ), (x.2 : ℂ)) = innerPoint ((x'.1 : ℂ), (x'.2 : ℂ)) :=
      congrArg Subtype.val h
    simp only at hw hw'
    obtain ⟨h1, h2⟩ := h'
    refine Prod.ext (Subtype.ext ?_) (Circle.ext h2)
    rcases eq_or_ne (x.1 : ℂ) 0 with hx | hx
    · rw [hx, mul_zero, eq_comm, mul_eq_zero, ofReal_eq_zero] at h1
      exact hx.trans (h1.resolve_left hc'.ne').symm
    · have hx' : (x'.1 : ℂ) ≠ 0 := fun e => by
        rw [e, mul_zero, mul_eq_zero, ofReal_eq_zero] at h1
        exact hx (h1.resolve_left hc.ne')
      have hcc : c = c' := (hw hx).symm.trans ((congrArg wall hval).trans (hw' hx'))
      rw [← hcc] at h1
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hc.ne') h1
  have hsurj : Function.Surjective G := fun y => by
    obtain ⟨y, hy⟩ := y
    have hw : 0 < wall y := by linarith [(wall_mem y).1]
    set ω : ℂ := ((wall y)⁻¹ : ℝ) * (coe y).1 with hω
    have hn : ‖ω‖ ≤ 1 := by
      rw [hω, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ hw]
      exact hy
    refine ⟨(⟨ω, mem_closedBall_zero_iff.2 hn⟩, angle y),
        Subtype.ext (isEmbedding_coe.injective ?_)⟩
    obtain ⟨c, hc, ec, -, -⟩ := innerPoint_spec (x := (ω, (coe y).2)) hn (norm_snd y)
    change coe (innerPoint (ω, (coe y).2)) = coe y
    rcases eq_or_ne (coe y).1 0 with h0 | h0
    · rw [ec, show ω = 0 by rw [hω, h0, mul_zero]]
      simp only [mul_zero]
      exact Prod.ext h0.symm rfl
    · have he' : ((‖ω‖⁻¹ : ℝ) : ℂ) * ω = ((‖(coe y).1‖⁻¹ : ℝ) : ℂ) * (coe y).1 := by
        rw [hω, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc,
          ← ofReal_mul]
        congr 2
        field_simp
      have hcw : ((1 - depth (torusDist (((‖ω‖⁻¹ : ℝ) : ℂ) * ω) (coe y).2) : ℝ) : ℂ) * ω =
          (coe y).1 := by
        rw [he', ← angleDist, ← wall, hω, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hw.ne',
          ofReal_one, one_mul]
      have hpair := coe_point (p := ((coe y).1, (coe y).2)) ⟨norm_fst y, norm_snd y⟩
      rw [innerPoint]
      simp only
      rw [hcw]
      exact hpair
  have hG : Continuous G := continuous_innerPoint.subtype_mk _
  let Ψ : Metric.closedBall (0 : ℂ) 1 × Circle ≃ₜ innerPiece :=
    hG.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hinj, hsurj⟩)
  refine ⟨Ψ.symm.trans e.symm, fun y => ?_⟩
  rw [he, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  conv_lhs => rw [← Ψ.apply_symm_apply y]
  exact (hmem (Ψ.symm y)).2

/-! ### Angles on the axes -/

/-- The coordinate of a point of the plane across the axis of an arc. -/
def off (i : Fin (2 * 1)) (z : ℂ) : ℝ := if i = 0 then z.im else z.re

/-- The axes: unit vectors, and the points with no coordinate across. -/
theorem axis_spec (i : Fin (2 * 1)) : ‖axis i‖ = 1 ∧
    (∀ b : ℝ, side ((b : ℂ) * axis i) = |b| ∧ off i ((b : ℂ) * axis i) = 0) ∧
    (∀ z, off i z = 0 → ∃ b : ℝ, z = (b : ℂ) * axis i) := by
  fin_cases i
  · refine ⟨by simp [axis], fun b => by simp [axis, off, side], fun z hz => ⟨z.re, ?_⟩⟩
    simp only [off] at hz
    apply Complex.ext <;> simp_all [axis]
  · refine ⟨by simp [axis], fun b => by simp [axis, off, side], fun z hz => ⟨z.im, ?_⟩⟩
    simp only [off] at hz
    apply Complex.ext <;> simp_all [axis]

/-- A point over an axis depends on the angle modulo a full turn. -/
theorem atAngles_axis_iff {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hs' : 0 < s') (hs1' : s' ≤ 1)
    (i : Fin (2 * 1)) (x x' : ℝ) :
    atAngles s ((x : ℂ) * axis i) = atAngles s' ((x' : ℂ) * axis i) ↔
      s = s' ∧ exp ((x : ℂ) * I) = exp ((x' : ℂ) * I) := by
  rw [atAngles_eq_iff hs hs1 hs' hs1']
  fin_cases i <;> simp [axis]

/-- The points of an arc. -/
theorem mem_range_arc (i : Fin (2 * 1)) (q : AngleTorus) :
    q ∈ range (solidTorus.arc i) ↔ off i (lift q) = 0 := by
  obtain ⟨h1, h2, -, -⟩ := lift_spec q
  fin_cases i
  · refine (Set.ext_iff.1 (AnalyticDiagramTest.range_horizontal 1) q).trans
      ⟨fun h : q.2 = 1 => ?_, fun h => ?_⟩
    · simp [off, lift, h]
    · refine Circle.ext ?_
      rw [← h2, show (lift q).im = 0 from h]
      simp
  · refine (Set.ext_iff.1 (AnalyticDiagramTest.range_vertical 1) q).trans
      ⟨fun h : q.1 = 1 => ?_, fun h => ?_⟩
    · simp [off, lift, h]
    · refine Circle.ext ?_
      rw [← h1, show (lift q).re = 0 from h]
      simp

/-- The arcs lie on the wall over the axes. -/
theorem image_arc (i : Fin (2 * 1)) :
    wallMap '' (range (solidTorus.arc i) \ {solidTorus.puncture}) =
      {y | ∃ b : ℝ, radius < |b| ∧ |b| ≤ π ∧
        y = atAngles (1 - depth |b|) ((b : ℂ) * axis i)} := by
  obtain ⟨ha, haxis, hoff⟩ := axis_spec i
  ext y
  constructor
  · rintro ⟨q, ⟨hq, hne⟩, rfl⟩
    obtain ⟨-, hR, -, hs, -⟩ := blow_spec (lift_ne_zero hne)
    have hb : off i (blow (lift q)) = 0 := by
      have h0 := (mem_range_arc i q).1 hq
      unfold off at h0 ⊢
      split_ifs at h0 ⊢ <;> simp [blow, h0]
    obtain ⟨b, hb'⟩ := hoff _ hb
    have hn : ‖blow (lift q)‖ = |b| := by
      rw [hb', norm_mul, ha, mul_one, norm_real, Real.norm_eq_abs]
    refine ⟨b, hn ▸ hR, ?_, ?_⟩
    · rw [← (haxis b).1, ← hb']
      exact hs (lift_spec q).2.2.1
    · rw [wallMap, hn, hb']
  · rintro ⟨b, hb, hb', rfl⟩
    obtain ⟨d0, d1, -⟩ := depth_spec |b|
    have hd : angleDist (atAngles (1 - depth |b|) ((b : ℂ) * axis i)) = |b| := by
      rw [angleDist_atAngles (by linarith) (by linarith) (by rw [(haxis b).1]; exact hb'),
        norm_mul, ha, mul_one, norm_real, Real.norm_eq_abs]
    have hy : atAngles (1 - depth |b|) ((b : ℂ) * axis i) ∈ wallMap '' {solidTorus.puncture}ᶜ := by
      rw [image_wallMap]
      exact ⟨by rw [hd]; exact hb, by rw [wall, hd, norm_fst_atAngles (by linarith) (by linarith)]⟩
    obtain ⟨q, hq, he⟩ := hy
    refine ⟨q, ⟨(mem_range_arc i q).2 ?_, hq⟩, he⟩
    obtain ⟨-, hR, -, hs, -⟩ := blow_spec (lift_ne_zero hq)
    obtain ⟨e0, e1, -⟩ := depth_spec ‖blow (lift q)‖
    obtain ⟨-, h1, h2⟩ := (atAngles_eq_iff (by linarith) (by linarith) (by linarith) (by linarith)
      _ _).1 he
    have hside := hs (lift_spec q).2.2.1
    have hz : ∀ x : ℝ, |x| ≤ π → exp ((x : ℂ) * I) = 1 → x = 0 := fun x hx h => by
      rcases exp_eq_cases hx (show |(0 : ℝ)| ≤ π by simp [Real.pi_pos.le]) (by simpa using h) with
        h' | ⟨-, h'⟩
      · exact h'
      · simp [Real.pi_pos.ne] at h'
    have hb0 : off i (blow (lift q)) = 0 := by
      fin_cases i
      · change (blow (lift q)).im = 0
        exact hz _ ((le_max_right _ _).trans hside) (by simpa [axis] using h2)
      · change (blow (lift q)).re = 0
        exact hz _ ((le_max_left _ _).trans hside) (by simpa [axis] using h1)
    have hp := norm_pos_iff.2 (lift_ne_zero hq)
    have hk : swell ‖lift q‖ / ‖lift q‖ ≠ 0 :=
      (div_pos (radius_mem.1.trans (swell_spec.2.2.2.1 _ hp)) hp).ne'
    unfold off blow at hb0
    unfold off
    split_ifs at hb0 ⊢ <;> simp only [re_ofReal_mul, im_ofReal_mul, mul_eq_zero] at hb0 <;>
      exact hb0.resolve_left hk

/-! ### The discs -/

/-- The wall beyond the unit disc is half way to the core. -/
theorem coe_wallMap_of_one_le {q : AngleTorus} (h : 1 ≤ ‖lift q‖) :
    coe (wallMap q) = (((1 / 2 : ℝ) : ℂ) * q.1, (q.2 : ℂ)) := by
  obtain ⟨h1, h2, -, -⟩ := lift_spec q
  rw [coe_wallMap, graphMap, (blow_spec (norm_pos_iff.1 (by linarith))).2.2.1 h,
    (depth_spec _).2.2.2.2 h, h1, h2]
  norm_num

/-- The circle bounds a meridian disc inside the wall. -/
theorem exists_beta_disc : ∃ F : Metric.closedBall (0 : ℂ) 1 → SolidModel,
    Topology.IsEmbedding F ∧ range F ⊆ innerPiece ∧
      (∀ z, ‖(coe (F z)).1‖ = wall (F z) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ j, F '' {z | ‖(z : ℂ)‖ = 1} = wallMap '' range (solidTorus.beta j) := by
  let F : Metric.closedBall (0 : ℂ) 1 → SolidModel := fun z => point ((((1 / 2 : ℝ)) : ℂ) * z, -1)
  have hF : ∀ z : Metric.closedBall (0 : ℂ) 1, coe (F z) = (((1 / 2 : ℝ) : ℂ) * z, -1) ∧
      ‖(coe (F z)).1‖ = ‖(z : ℂ)‖ / 2 ∧ wall (F z) = 1 / 2 := fun z => by
    have hz := mem_closedBall_zero_iff.1 z.2
    have hn : ‖((1 / 2 : ℝ) : ℂ) * (z : ℂ)‖ = ‖(z : ℂ)‖ / 2 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      ring
    have he : coe (F z) = (((1 / 2 : ℝ) : ℂ) * z, -1) :=
      coe_point ⟨by rw [hn]; linarith, by simp⟩
    refine ⟨he, by rw [he]; exact hn, ?_⟩
    have hd : 1 ≤ angleDist (F z) := by
      rw [angleDist, he, torusDist]
      refine le_trans ?_ (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
      simp only [neg_re, one_re, Real.arccos_neg_one, Real.sqrt_sq Real.pi_pos.le]
      linarith [Real.pi_gt_three]
    rw [wall, (depth_spec _).2.2.2.2 hd]
    norm_num
  have hcont : Continuous F := by
    rw [isEmbedding_coe.continuous_iff, show coe ∘ F = _ from funext fun z => (hF z).1]
    fun_prop
  have hinj : Function.Injective F := fun z z' h => Subtype.ext (by
    have h' := congrArg (fun y => (coe y).1) h
    simp only [(hF z).1, (hF z').1] at h'
    exact mul_left_cancel₀ (by norm_num) h')
  have hiff : ∀ z, ‖(coe (F z)).1‖ = wall (F z) ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    rw [(hF z).2.1, (hF z).2.2]
    constructor <;> intro h <;> linarith
  refine ⟨F, (hcont.isClosedEmbedding hinj).isEmbedding, ?_, hiff, fun j => ?_⟩
  · rintro _ ⟨z, rfl⟩
    change ‖(coe (F z)).1‖ ≤ wall (F z)
    rw [(hF z).2.1, (hF z).2.2]
    linarith [mem_closedBall_zero_iff.1 z.2]
  have hbeta : range (solidTorus.beta j) = {q : AngleTorus | q.2 = Circle.exp π} :=
    AnalyticDiagramTest.range_horizontal _
  have hpi : ((Circle.exp π : Circle) : ℂ) = -1 := by rw [Circle.coe_exp, exp_pi_mul_I]
  have hwall : ∀ q : AngleTorus, q.2 = Circle.exp π →
      coe (wallMap q) = (((1 / 2 : ℝ) : ℂ) * q.1, -1) := fun q hq => by
    rw [coe_wallMap_of_one_le ?_, hq, hpi]
    refine le_trans ?_ (abs_im_le_norm _)
    simp [lift, hq, hpi, abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖(z : ℂ)‖ = 1 := hz
    let u : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz'⟩
    refine ⟨AngleTorus.mk u (Circle.exp π), (Set.ext_iff.1 hbeta _).2 rfl,
      isEmbedding_coe.injective ?_⟩
    exact (hwall (AngleTorus.mk u (Circle.exp π)) rfl).trans (hF z).1.symm
  · rintro ⟨q, hq', rfl⟩
    change AngleTorus at q
    have hq : q.2 = Circle.exp π := (Set.ext_iff.1 hbeta q).1 hq'
    refine ⟨⟨(q.1 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, Circle.norm_coe _,
      isEmbedding_coe.injective ?_⟩
    rw [(hF _).1, hwall q hq]

/-- The drop below the boundary over a point of the disc. -/
def dip (ζ : ℂ) : ℝ :=
  depth (π - (π - radius) * |ζ.re|) * (1 + ζ.im / √(1 - ζ.re ^ 2)) / 2

/-- The disc of an arc. -/
def arcPoint (i : Fin (2 * 1)) (ζ : ℂ) : SolidModel :=
  atAngles (1 - dip ζ) (((π + (π - radius) * ζ.re : ℝ) : ℂ) * axis i)

/-- The drop, and the place of the disc. -/
theorem arcPoint_spec (i : Fin (2 * 1)) {ζ : ℂ} (h : ‖ζ‖ ≤ 1) :
    let m := π - (π - radius) * |ζ.re|
    radius ≤ m ∧ (m = radius ↔ |ζ.re| = 1) ∧ 0 ≤ dip ζ ∧ dip ζ ≤ depth m ∧
      (∃ b : ℝ, |b| = m ∧ arcPoint i ζ = atAngles (1 - dip ζ) ((b : ℂ) * axis i)) ∧
      ‖(coe (arcPoint i ζ)).1‖ = 1 - dip ζ ∧ angleDist (arcPoint i ζ) = m := by
  intro m
  obtain ⟨hR0, hR1⟩ := radius_mem
  have hπ := Real.pi_gt_three
  have hA : 0 < π - radius := by linarith
  have hre : |ζ.re| ≤ 1 := (abs_re_le_norm ζ).trans h
  have hmul : (π - radius) * |ζ.re| ≤ π - radius := mul_le_of_le_one_right hA.le hre
  have hm : radius ≤ m := by simp only [m]; linarith
  have hmeq : m = radius ↔ |ζ.re| = 1 := by
    simp only [m]
    constructor
    · intro e
      exact mul_left_cancel₀ hA.ne' (by linarith)
    · intro e
      rw [e]
      ring
  obtain ⟨d0, d1, -⟩ := depth_spec m
  have hsq : ζ.im ^ 2 ≤ 1 - ζ.re ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg ζ) h 2
    rw [← normSq_eq_norm_sq, normSq_apply, one_pow] at this
    nlinarith
  have hq : |ζ.im / √(1 - ζ.re ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt hsq) (Real.sqrt_nonneg _)
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have g0 : 0 ≤ dip ζ :=
    div_nonneg (mul_nonneg d0 (by linarith)) two_pos.le
  have g1 : dip ζ ≤ depth m := by
    change depth m * (1 + ζ.im / √(1 - ζ.re ^ 2)) / 2 ≤ depth m
    have := mul_le_mul_of_nonneg_left (show 1 + ζ.im / √(1 - ζ.re ^ 2) ≤ 2 by linarith) d0
    linarith
  obtain ⟨b, hb, hexp⟩ : ∃ b : ℝ, |b| = m ∧
      exp (((π + (π - radius) * ζ.re : ℝ) : ℂ) * I) = exp ((b : ℂ) * I) := by
    rcases le_total ζ.re 0 with hs | hs
    · have hb : π + (π - radius) * ζ.re = m := by
        simp only [m, abs_of_nonpos hs]; ring
      exact ⟨_, by rw [hb, abs_of_nonneg (by linarith)], rfl⟩
    · refine ⟨(π - radius) * ζ.re - π, ?_, ?_⟩
      · rw [abs_of_nonneg hs] at hmul
        simp only [m, abs_of_nonneg hs]
        rw [abs_of_nonpos (by linarith)]
        ring
      · rw [exp_eq_exp_iff_exists_int]
        exact ⟨1, by push_cast; ring⟩
  have hs0 : 0 < 1 - dip ζ := by linarith
  have hpt : arcPoint i ζ = atAngles (1 - dip ζ) ((b : ℂ) * axis i) :=
    (atAngles_axis_iff hs0 (by linarith) hs0 (by linarith) i _ _).2 ⟨rfl, hexp⟩
  obtain ⟨ha, haxis, -⟩ := axis_spec i
  refine ⟨hm, hmeq, g0, g1, ⟨b, hb, hpt⟩, norm_fst_atAngles hs0.le (by linarith) _, ?_⟩
  rw [hpt, angleDist_atAngles hs0 (by linarith) (by
    rw [(haxis b).1, hb]
    simp only [m]
    linarith [mul_nonneg hA.le (abs_nonneg ζ.re)]), norm_mul, ha, mul_one, norm_real,
    Real.norm_eq_abs, hb]

/-- On the circle the drop is all or nothing. -/
theorem dip_cases {ζ : ℂ} (h : ‖ζ‖ = 1) :
    (0 ≤ ζ.im → dip ζ = depth (π - (π - radius) * |ζ.re|)) ∧ (ζ.im ≤ 0 → dip ζ = 0) := by
  have hsq : 1 - ζ.re ^ 2 = ζ.im ^ 2 := by
    have := normSq_eq_norm_sq ζ
    rw [h, normSq_apply] at this
    linarith
  rcases eq_or_ne ζ.im 0 with h0 | h0
  · have hre : |ζ.re| = 1 := (abs_re_eq_norm.2 h0).trans h
    have hz : depth (π - (π - radius) * |ζ.re|) = 0 :=
      (depth_spec _).2.2.1.2 (by rw [hre]; linarith)
    simp [dip, hz]
  · unfold dip
    rw [hsq, Real.sqrt_sq_eq_abs]
    constructor <;> intro hs
    · rw [abs_of_nonneg hs, div_self h0]
      ring
    · rw [abs_of_nonpos hs, div_neg, div_self h0]
      ring

/-- Where the drop is all or nothing. -/
theorem norm_eq_one_of_dip {ζ : ℂ} (h : ‖ζ‖ ≤ 1)
    (hd : dip ζ = 0 ∨ dip ζ = depth (π - (π - radius) * |ζ.re|)) : ‖ζ‖ = 1 := by
  obtain ⟨hm, hmeq, -⟩ := arcPoint_spec 0 h
  rcases hm.lt_or_eq with hlt | heq
  · have hdep := (depth_spec _).2.2.2.1 hlt
    have hq : |ζ.im / √(1 - ζ.re ^ 2)| = 1 := by
      rw [abs_eq zero_le_one]
      rcases hd with hd | hd <;> simp only [dip] at hd
      · exact Or.inr (mul_left_cancel₀ hdep.ne' (by linarith))
      · exact Or.inl (mul_left_cancel₀ hdep.ne' (by linarith))
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)] at hq
    have hs : |ζ.im| = √(1 - ζ.re ^ 2) := (div_eq_one_iff_eq fun e => by simp [e] at hq).1 hq
    have hnn : 0 ≤ 1 - ζ.re ^ 2 := by
      nlinarith [abs_re_le_norm ζ, abs_nonneg ζ.re, sq_abs ζ.re]
    rw [Complex.norm_eq_sqrt_sq_add_sq, ← sq_abs ζ.im, hs, Real.sq_sqrt hnn]
    simp
  · exact le_antisymm h ((hmeq.1 heq.symm).ge.trans (abs_re_le_norm ζ))

/-- The disc of an arc varies continuously. -/
theorem continuous_arcPoint (i : Fin (2 * 1)) :
    Continuous fun z : Metric.closedBall (0 : ℂ) 1 => arcPoint i z := by
  have hre : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re := by fun_prop
  have hdip : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => dip z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have hle : |(z : ℂ).re| ≤ 1 := (abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 z.2)
    have hdep : Continuous fun w : Metric.closedBall (0 : ℂ) 1 =>
        depth (π - (π - radius) * |(w : ℂ).re|) :=
      contDiff_depth.continuous.comp (by fun_prop)
    rcases hle.lt_or_eq with hz | hz
    · have hpos : 0 < 1 - (z : ℂ).re ^ 2 := by
        nlinarith [abs_nonneg (z : ℂ).re, sq_abs (z : ℂ).re]
      have him : Continuous fun w : Metric.closedBall (0 : ℂ) 1 => (w : ℂ).im := by fun_prop
      exact (hdep.continuousAt.mul (continuousAt_const.add (him.continuousAt.div
        (continuous_const.sub (hre.pow 2)).sqrt.continuousAt
          (Real.sqrt_pos.2 hpos).ne'))).div_const 2
    · have h0 : depth (π - (π - radius) * |(z : ℂ).re|) = 0 :=
        (depth_spec _).2.2.1.2 (by rw [hz]; linarith)
      have hd0 : dip (z : ℂ) = 0 := by simp [dip, h0]
      rw [ContinuousAt, hd0]
      refine squeeze_zero_norm (fun w => ?_) (h0 ▸ hdep.tendsto z)
      obtain ⟨-, -, g0, g1, -⟩ := arcPoint_spec i (mem_closedBall_zero_iff.1 w.2)
      rw [Real.norm_of_nonneg g0]
      exact g1
  refine continuousOn_univ.1 (continuousOn_point (Continuous.continuousOn ?_) fun z _ => ?_)
  · have hx : Continuous fun z : Metric.closedBall (0 : ℂ) 1 =>
        (((π + (π - radius) * (z : ℂ).re : ℝ) : ℂ) * axis i) := by fun_prop
    exact ((continuous_ofReal.comp (continuous_const.sub hdip)).mul
      (continuous_exp.comp ((continuous_ofReal.comp (continuous_re.comp hx)).mul
        continuous_const))).prodMk
      (continuous_exp.comp ((continuous_ofReal.comp (continuous_im.comp hx)).mul continuous_const))
  · obtain ⟨-, -, g0, g1, -⟩ := arcPoint_spec i (mem_closedBall_zero_iff.1 z.2)
    obtain ⟨d0, d1, -⟩ := depth_spec (π - (π - radius) * |(z : ℂ).re|)
    refine ⟨?_, norm_exp_ofReal_mul_I _⟩
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith

/-- An arc completed by the core of its handle bounds a disc outside the wall. -/
theorem exists_arc_disc (i : Fin (2 * 1)) : ∃ F : Metric.closedBall (0 : ℂ) 1 → SolidModel,
    Topology.IsEmbedding F ∧ range F ⊆ outerPiece ∧
      (∀ z, (radius ≤ angleDist (F z) ∧ (‖(coe (F z)).1‖ = wall (F z) ∨ ‖(coe (F z)).1‖ = 1)) ↔
        ‖(z : ℂ)‖ = 1) ∧
      F '' {z | ‖(z : ℂ)‖ = 1} = wallMap '' (range (solidTorus.arc i) \ {solidTorus.puncture}) ∪
        boundaryMap '' Surface.handleCore torusCircle i := by
  obtain ⟨hR0, hR1⟩ := radius_mem
  have hπ := Real.pi_gt_three
  have hA : 0 < π - radius := by linarith
  let F : Metric.closedBall (0 : ℂ) 1 → SolidModel := fun z => arcPoint i z
  have hspec := fun z : Metric.closedBall (0 : ℂ) 1 =>
    arcPoint_spec i (mem_closedBall_zero_iff.1 z.2)
  have hinj : Function.Injective F := fun z z' h => by
    obtain ⟨-, -, g0, g1, -⟩ := hspec z
    obtain ⟨-, -, g0', g1', -⟩ := hspec z'
    obtain ⟨d0, d1, -⟩ := depth_spec (π - (π - radius) * |(z : ℂ).re|)
    obtain ⟨d0', d1', -⟩ := depth_spec (π - (π - radius) * |(z' : ℂ).re|)
    obtain ⟨hd, he⟩ := (atAngles_axis_iff (by linarith) (by linarith) (by linarith) (by linarith)
      i _ _).1 h
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
    have hn' : (π - radius) * ((z : ℂ).re - (z' : ℂ).re) = n * (2 * π) := by
      have := congrArg im hn
      simp at this
      linarith
    have hb : |(π - radius) * ((z : ℂ).re - (z' : ℂ).re)| < 2 * π := by
      rw [abs_mul, abs_of_pos hA]
      have h2 : |(z : ℂ).re - (z' : ℂ).re| ≤ 2 :=
        (abs_sub _ _).trans (by
          linarith [(abs_re_le_norm (z : ℂ)).trans (mem_closedBall_zero_iff.1 z.2),
            (abs_re_le_norm (z' : ℂ)).trans (mem_closedBall_zero_iff.1 z'.2)])
      have := mul_le_mul_of_nonneg_left h2 hA.le
      linarith
    rw [hn', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hb
    have hn0 : n = 0 := by
      have : |(n : ℝ)| < 1 :=
        lt_of_mul_lt_mul_right (a := 2 * π) (by linarith) (by positivity)
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hn0, Int.cast_zero, zero_mul, mul_eq_zero] at hn'
    have hre : (z : ℂ).re = (z' : ℂ).re := sub_eq_zero.1 (hn'.resolve_left hA.ne')
    refine Subtype.ext (Complex.ext hre ?_)
    simp only [sub_right_inj] at hd
    rcases ((hspec z).1).lt_or_eq with hlt | heq
    · have hdep := (depth_spec _).2.2.2.1 hlt
      have hlt1 : |(z : ℂ).re| < 1 := lt_of_le_of_ne
        ((abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 z.2))
        fun e => hlt.ne' ((hspec z).2.1.2 e)
      have hpos : 0 < √(1 - (z : ℂ).re ^ 2) :=
        Real.sqrt_pos.2 (by nlinarith [abs_nonneg (z : ℂ).re, sq_abs (z : ℂ).re])
      unfold dip at hd
      rw [← hre] at hd
      have hh := mul_left_cancel₀ hdep.ne' ((div_left_inj' two_ne_zero).1 hd)
      exact (div_left_inj' hpos.ne').1 (by linarith)
    · have h1 := (hspec z).2.1.1 heq.symm
      have key : ∀ w : Metric.closedBall (0 : ℂ) 1, |(w : ℂ).re| = 1 → (w : ℂ).im = 0 := fun w hw =>
        abs_re_eq_norm.1 (le_antisymm (abs_re_le_norm _)
          ((mem_closedBall_zero_iff.1 w.2).trans hw.ge))
      rw [key z h1, key z' (by rw [← hre]; exact h1)]
  have hwall : ∀ z, wall (F z) = 1 - depth (π - (π - radius) * |(z : ℂ).re|) := fun z => by
    rw [wall, (hspec z).2.2.2.2.2.2]
  refine ⟨F, ((continuous_arcPoint i).isClosedEmbedding hinj).isEmbedding, ?_, fun z => ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨hm, -, g0, g1, -, hn, hd⟩ := hspec z
    exact ⟨hd.symm ▸ hm, by rw [hwall, show ‖(coe (F z)).1‖ = _ from hn]; linarith⟩
  · obtain ⟨hm, -, g0, g1, -, hn, hd⟩ := hspec z
    rw [hd, hwall, show ‖(coe (F z)).1‖ = _ from hn, sub_right_inj, sub_eq_self,
      and_iff_right hm]
    refine ⟨fun h => norm_eq_one_of_dip (mem_closedBall_zero_iff.1 z.2) h.symm, fun h => ?_⟩
    rcases le_total (z : ℂ).im 0 with hs | hs
    · exact Or.inr ((dip_cases h).2 hs)
    · exact Or.inl ((dip_cases h).1 hs)
  · rw [image_arc, image_handleCore]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖(z : ℂ)‖ = 1 := hz
      obtain ⟨hm, hmeq, -, -, ⟨b, hb, hpt⟩, -, -⟩ := hspec z
      have hbπ : |b| ≤ π := by
        rw [hb]
        linarith [mul_nonneg hA.le (abs_nonneg (z : ℂ).re)]
      rcases le_or_gt (z : ℂ).im 0 with hs | hs
      · refine Or.inr ⟨b, by rw [hb]; exact hm, hbπ, ?_⟩
        rw [show F z = _ from hpt, (dip_cases hz1).2 hs, sub_zero]
      · refine Or.inl ⟨b, ?_, hbπ, ?_⟩
        · rw [hb]
          refine hm.lt_of_ne fun e => ?_
          have h1 := hmeq.1 e.symm
          exact hs.ne' (abs_re_eq_norm.1 (h1.trans hz1.symm))
        · rw [show F z = _ from hpt, (dip_cases hz1).1 hs.le, hb]
    · have hsol : ∀ b : ℝ, radius ≤ |b| → |b| ≤ π → ∃ a : ℝ, |a| ≤ 1 ∧
          π - (π - radius) * |a| = |b| ∧
          exp (((π + (π - radius) * a : ℝ) : ℂ) * I) = exp ((b : ℂ) * I) := by
        intro b hb hb'
        rcases le_total 0 b with hs | hs
        · rw [abs_of_nonneg hs] at hb hb' ⊢
          have h0 : (b - π) / (π - radius) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hA.le
          refine ⟨(b - π) / (π - radius), ?_, ?_, ?_⟩
          · rw [abs_of_nonpos h0, ← neg_div, div_le_one hA]
            linarith
          · rw [abs_of_nonpos h0]
            field_simp
            ring
          · rw [mul_div_cancel₀ _ hA.ne', add_sub_cancel]
        · rw [abs_of_nonpos hs] at hb hb' ⊢
          have h0 : 0 ≤ (b + π) / (π - radius) := div_nonneg (by linarith) hA.le
          refine ⟨(b + π) / (π - radius), ?_, ?_, ?_⟩
          · rw [abs_of_nonneg h0, div_le_one hA]
            linarith
          · rw [abs_of_nonneg h0, mul_div_cancel₀ _ hA.ne']
            ring
          · rw [mul_div_cancel₀ _ hA.ne', exp_eq_exp_iff_exists_int]
            exact ⟨1, by push_cast; ring⟩
      have hput : ∀ a : ℝ, |a| ≤ 1 → ∀ ε : ℝ, |ε| = 1 →
          ‖(⟨a, ε * √(1 - a ^ 2)⟩ : ℂ)‖ = 1 := fun a ha ε hε => by
        have h2 : 0 ≤ 1 - a ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
        rw [Complex.norm_eq_sqrt_sq_add_sq, mul_pow, ← sq_abs ε, hε, Real.sq_sqrt h2]
        simp
      rintro (⟨b, hb, hb', rfl⟩ | ⟨b, hb, hb', rfl⟩)
      · obtain ⟨a, ha, hm, he⟩ := hsol b hb.le hb'
        have hn := hput a ha 1 abs_one
        refine ⟨⟨_, mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_⟩
        obtain ⟨d0, d1, -⟩ := depth_spec |b|
        have hd : dip ⟨a, 1 * √(1 - a ^ 2)⟩ = depth |b| := by
          rw [(dip_cases hn).1 (by simp [Real.sqrt_nonneg]), hm]
        exact (atAngles_axis_iff (by rw [hd]; linarith) (by rw [hd]; linarith) (by linarith)
          (by linarith) i _ _).2 ⟨by rw [hd], he⟩
      · obtain ⟨a, ha, -, he⟩ := hsol b hb hb'
        have hn := hput a ha (-1) (by simp)
        refine ⟨⟨_, mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_⟩
        have hd : dip ⟨a, -1 * √(1 - a ^ 2)⟩ = 0 :=
          (dip_cases hn).2 (by simp [Real.sqrt_nonneg])
        exact (atAngles_axis_iff (by rw [hd]; norm_num) (by rw [hd]; norm_num) one_pos le_rfl
          i _ _).2 ⟨by rw [hd, sub_zero], he⟩

/-! ### Outside the wall -/

/-- The size of the square less the width of the arms. -/
def armStart : ℝ := π - footHalf

/-- The frame of the square that lies over the cross. -/
def frame : Set (ℂ × ℝ) := {x | armStart ≤ side x.1 ∧ side x.1 ≤ π ∧ x.2 ∈ Icc (0 : ℝ) 1}

/-- The proportion of a point of the frame from the round circle to the square. -/
def level (x : ℂ × ℝ) : ℝ :=
  (side x.1 - armStart) / footHalf + (1 - (side x.1 - armStart) / footHalf) * x.2 / 2

/-- The height of a point of the frame under the boundary. -/
def height (x : ℂ × ℝ) : ℝ := x.2 * (1 + (side x.1 - armStart) / footHalf) / 2

/-- The point of the outer piece over a point of the frame. -/
def outerPoint (x : ℂ × ℝ) : SolidModel :=
  atAngles (1 - depth ‖place x.1 (level x)‖ * (height x / level x)) (place x.1 (level x))

/-- The point of the cross under a point of the frame. -/
def crossPoint (x : ℂ × ℝ) : ℂ × ℂ × ℝ :=
  (-exp ((x.1.re : ℂ) * I), -exp ((x.1.im : ℂ) * I), x.2)

/-- Levels and heights. -/
theorem frame_spec {x : ℂ × ℝ} (hx : x ∈ frame) :
    x.1 ≠ 0 ∧ level x ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ height x ∧ height x ≤ level x ∧
      (level x = 1 ↔ side x.1 = π) ∧ (height x = 0 ↔ x.2 = 0) ∧
      (height x = level x ↔ x.2 = 1 ∨ side x.1 = armStart) := by
  obtain ⟨h1, h2, ht⟩ := hx
  obtain ⟨f0, f1, -, -⟩ := footHalf_pos
  have hx0 : x.1 ≠ 0 := fun e => by
    rw [e, show side (0 : ℂ) = 0 by simp [side], armStart] at h1
    linarith [Real.pi_pos]
  set l := (side x.1 - armStart) / footHalf with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) f0.le
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one f0, armStart]
    linarith
  have h01 : l = 0 ↔ side x.1 = armStart := by
    rw [hl, div_eq_zero_iff, sub_eq_zero, or_iff_left f0.ne']
  have h11 : l = 1 ↔ side x.1 = π := by
    rw [hl, div_eq_one_iff_eq f0.ne', armStart]
    constructor <;> intro h <;> linarith
  have eL : level x = l + (1 - l) * x.2 / 2 := rfl
  have eT : height x = x.2 * (1 + l) / 2 := rfl
  have hd : level x - height x = l * (1 - x.2) := by rw [eL, eT]; ring
  have hprod : 0 ≤ l * (1 - x.2) := mul_nonneg hl0 (by linarith [ht.2])
  have hT : 0 ≤ height x := by
    rw [eT]
    exact div_nonneg (mul_nonneg ht.1 (by linarith)) two_pos.le
  refine ⟨hx0, ⟨by linarith, ?_⟩, hT, by linarith, ?_, ?_, ?_⟩
  · rw [eL]
    nlinarith [ht.1, ht.2]
  · rw [eL, ← h11]
    constructor
    · intro h
      have hh : (1 - l) * (1 - x.2 / 2) = 0 := by linarith
      linarith [(mul_eq_zero.1 hh).resolve_right (by linarith [ht.2])]
    · intro h
      rw [h]
      ring
  · rw [eT, div_eq_zero_iff, or_iff_left two_ne_zero, mul_eq_zero, or_iff_left (by linarith)]
  · rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, hd, mul_eq_zero, h01, sub_eq_zero, or_comm,
      eq_comm (a := (1 : ℝ))]

/-- The place of the point over a point of the frame. -/
theorem outerPoint_spec {x : ℂ × ℝ} (hx : x ∈ frame) :
    let s := 1 - depth ‖place x.1 (level x)‖ * (height x / level x)
    let z := place x.1 (level x)
    0 < s ∧ s ≤ 1 ∧ side z ≤ π ∧ outerPoint x ∈ outerPiece ∧
      ((‖(coe (outerPoint x)).1‖ = wall (outerPoint x) ∨ ‖(coe (outerPoint x)).1‖ = 1) ↔
        height x = level x ∨ height x = 0) := by
  intro s z
  obtain ⟨hx0, hL, hT, hTL, -, -, -⟩ := frame_spec hx
  obtain ⟨-, g1, g2, -, g4⟩ := place_spec hx0 hL
  obtain ⟨d0, d1, -, d3, -⟩ := depth_spec ‖z‖
  have hq0 : 0 ≤ height x / level x := div_nonneg hT hL.1
  have hq1 : height x / level x ≤ 1 := div_le_one_of_le₀ hTL hL.1
  have hm0 : 0 ≤ depth ‖z‖ * (height x / level x) := mul_nonneg d0 hq0
  have hm1 : depth ‖z‖ * (height x / level x) ≤ depth ‖z‖ := mul_le_of_le_one_right d0 hq1
  have hs0 : 0 < s := by change 0 < 1 - depth ‖z‖ * _; linarith
  have hs1 : s ≤ 1 := by change 1 - depth ‖z‖ * _ ≤ 1; linarith
  have hd : angleDist (outerPoint x) = ‖z‖ := angleDist_atAngles hs0 hs1 g2
  have hn : ‖(coe (outerPoint x)).1‖ = s := norm_fst_atAngles hs0.le hs1 z
  refine ⟨hs0, hs1, g2, ⟨hd.symm ▸ g1, by rw [wall, hd, hn]; change _ ≤ 1 - _; linarith⟩, ?_⟩
  rw [wall, hd, hn]
  change (1 - depth ‖z‖ * _ = 1 - depth ‖z‖ ∨ 1 - depth ‖z‖ * _ = 1) ↔ _
  rw [sub_right_inj, sub_eq_self]
  rcases hL.1.lt_or_eq with hL0 | hL0
  · have hdep : 0 < depth ‖z‖ := d3 (g1.lt_of_ne fun e => hL0.ne' (g4.1 e.symm))
    rw [mul_eq_left₀ hdep.ne', div_eq_one_iff_eq hL0.ne', mul_eq_zero, or_iff_right hdep.ne',
      div_eq_zero_iff, or_iff_left hL0.ne']
  · have hT0 : height x = 0 := le_antisymm (hTL.trans hL0.ge) hT
    simp [hT0]

/-- The frame covers the outer piece. -/
theorem exists_outerPoint {y : SolidModel} (hy : y ∈ outerPiece) :
    ∃ x ∈ frame, outerPoint x = y := by
  obtain ⟨hd, hn⟩ := hy
  obtain ⟨f0, f1, -, -⟩ := footHalf_pos
  have hw : 0 < ‖(coe y).1‖ := by linarith [(wall_mem y).1]
  rw [wall, angleDist_eq (norm_pos_iff.1 hw)] at hn
  rw [angleDist_eq (norm_pos_iff.1 hw)] at hd
  obtain ⟨hz, hback⟩ := angles_spec y
  obtain ⟨hz0, hL, hpl⟩ := place_proportion hd hz
  set z := angles y
  set L := proportion z
  obtain ⟨d0, -, d2, -, -⟩ := depth_spec ‖z‖
  set T := (1 - ‖(coe y).1‖) / depth ‖z‖ * L with hTdef
  have hT0 : 0 ≤ T := mul_nonneg (div_nonneg (by linarith [norm_fst y]) d0) hL.1
  have hTL : T ≤ L := mul_le_of_le_one_left hL.1 (div_le_one_of_le₀ (by linarith) d0)
  obtain ⟨t, ht, l, hl, eA, eB⟩ := exists_bilinear (A := 2 * T) (B := L - T) (by linarith)
    (by linarith) (by linarith [hL.2])
  have hc : 0 < (armStart + footHalf * l) / side z := by
    refine div_pos ?_ (side_pos hz0)
    have := mul_nonneg f0.le hl.1
    rw [armStart]
    linarith [Real.pi_pos]
  set x : ℂ × ℝ := (((((armStart + footHalf * l) / side z : ℝ)) : ℂ) * z, t) with hx
  have hside : side x.1 = armStart + footHalf * l := by
    rw [hx, side_smul hc.le, div_mul_cancel₀ _ (side_pos hz0).ne']
  have hxm : x ∈ frame := by
    refine ⟨?_, ?_, ht⟩ <;> rw [hside]
    · linarith [mul_nonneg f0.le hl.1]
    · rw [armStart]
      linarith [mul_le_of_le_one_right f0.le hl.2]
  have hlx : (side x.1 - armStart) / footHalf = l := by
    rw [hside, add_sub_cancel_left, mul_div_cancel_left₀ _ f0.ne']
  have eT : height x = T := by
    rw [height, hlx]
    change t * (1 + l) / 2 = T
    linarith
  have eL : level x = L := by
    rw [level, hlx]
    change l + (1 - l) * t / 2 = L
    linarith
  refine ⟨x, hxm, ?_⟩
  rw [outerPoint, eT, eL, hx, place_smul hc, hpl]
  conv_rhs => rw [← hback]
  congr 1
  rcases hL.1.lt_or_eq with hL0 | hL0
  · have hdep : depth ‖z‖ ≠ 0 := fun e => by
      have h1 : ‖place z L‖ = radius := by rw [hpl]; exact le_antisymm (d2.1 e) hd
      exact hL0.ne' ((place_spec hz0 hL).2.2.2.2.1 h1)
    rw [hTdef, mul_div_assoc, div_self hL0.ne', mul_one, mul_div_cancel₀ _ hdep, sub_sub_cancel]
  · have hz' : ‖z‖ = radius := by
      have := (place_spec hz0 hL).2.2.2.2.2 hL0.symm
      rwa [hpl] at this
    have hdep : depth ‖z‖ = 0 := d2.2 hz'.le
    rw [hdep] at hn ⊢
    linarith [norm_fst y]

/-- Both maps from the frame forget the same: the side glued to the opposite one. -/
theorem outerPoint_eq_iff {x x' : ℂ × ℝ} (hx : x ∈ frame) (hx' : x' ∈ frame) :
    outerPoint x = outerPoint x' ↔ crossPoint x = crossPoint x' := by
  obtain ⟨s0, s1, hz, -, -⟩ := outerPoint_spec hx
  obtain ⟨s0', s1', hz', -, -⟩ := outerPoint_spec hx'
  obtain ⟨hx0, hL, hT, hTL, hL1, -, -⟩ := frame_spec hx
  obtain ⟨hx0', hL', hT', hTL', hL1', -, -⟩ := frame_spec hx'
  have hfix : ∀ {w : ℂ}, w ≠ 0 → side w = π → place w 1 = w ∧ 1 ≤ ‖w‖ := fun {w} hw hs => by
    refine ⟨?_, by linarith [side_le_norm w, Real.pi_gt_three]⟩
    rw [place, reach, hs, mul_div_cancel_left₀ _ Real.pi_pos.ne', one_mul, add_sub_cancel,
      div_self (norm_ne_zero_iff.2 hw), ofReal_one, one_mul]
  have hexp : ∀ {a b : ℂ}, crossPoint (a, x.2) = crossPoint (b, x'.2) ↔
      exp ((a.re : ℂ) * I) = exp ((b.re : ℂ) * I) ∧ exp ((a.im : ℂ) * I) = exp ((b.im : ℂ) * I) ∧
        x.2 = x'.2 := fun {a b} => by
    simp [crossPoint]
  rw [show crossPoint x = crossPoint (x.1, x.2) from rfl,
    show crossPoint x' = crossPoint (x'.1, x'.2) from rfl, hexp, outerPoint, outerPoint,
    atAngles_eq_iff s0 s1 s0' s1']
  obtain ⟨f0, -, -, -⟩ := footHalf_pos
  have hbi : height x = height x' → level x = level x' →
      x.2 = x'.2 ∧ side x.1 = side x'.1 := fun eT eL => by
    simp only [height, level] at eT eL
    have b := fun {y : ℂ × ℝ} (hy : y ∈ frame) =>
      show (side y.1 - armStart) / footHalf ∈ Icc (0 : ℝ) 1 from
        ⟨div_nonneg (by linarith [hy.1]) f0.le, by
          rw [div_le_one f0, armStart]; linarith [hy.2.1]⟩
    obtain ⟨e1, e2⟩ := bilinear_inj hx.2.2 (b hx) hx'.2.2 (b hx') (by linarith) (by linarith)
    refine ⟨e1, ?_⟩
    have := (div_left_inj' f0.ne').1 e2
    linarith
  constructor
  · rintro ⟨es, e1, e2⟩
    rcases eq_or_side_eq hz hz' e1 e2 with e | ⟨e, e'⟩
    · obtain ⟨eL, c, hc, ec⟩ := place_eq hx0 hx0' hL hL' e
      have eT : height x = height x' := by
        rcases hL.1.lt_or_eq with hL0 | hL0
        · rw [← e, ← eL] at es
          have hdep : 0 < depth ‖place x.1 (level x)‖ := (depth_spec _).2.2.2.1
            ((place_spec hx0 hL).2.1.lt_of_ne fun h =>
              hL0.ne' ((place_spec hx0 hL).2.2.2.2.1 h.symm))
          exact (div_left_inj' hL0.ne').1 (mul_left_cancel₀ hdep.ne' (sub_right_inj.1 es))
        · exact le_antisymm ((hTL.trans hL0.ge).trans hT')
            ((hTL'.trans (eL ▸ hL0.ge)).trans hT)
      obtain ⟨et, eside⟩ := hbi eT eL
      have hc1 : c = 1 := by
        rw [ec, side_smul hc.le] at eside
        exact mul_right_cancel₀ (side_pos hx0).ne' (by rw [one_mul]; exact eside.symm)
      rw [hc1, ofReal_one, one_mul] at ec
      rw [ec]
      exact ⟨rfl, rfl, et⟩
    · have eL := (place_spec hx0 hL).2.2.2.1.1 e
      have eL' := (place_spec hx0' hL').2.2.2.1.1 e'
      obtain ⟨p1, p2⟩ := hfix hx0 (hL1.1 eL)
      obtain ⟨p1', p2'⟩ := hfix hx0' (hL1'.1 eL')
      rw [eL, eL', p1, p1', (depth_spec _).2.2.2.2 p2, (depth_spec _).2.2.2.2 p2', div_one,
        div_one] at es
      rw [eL, p1] at e1 e2
      rw [eL', p1'] at e1 e2
      obtain ⟨et, -⟩ := hbi (by linarith) (eL.trans eL'.symm)
      exact ⟨e1, e2, et⟩
  · rintro ⟨e1, e2, et⟩
    rcases eq_or_side_eq hx.2.1 hx'.2.1 e1 e2 with e | ⟨e, e'⟩
    · rw [show x = x' from Prod.ext e et]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨p1, p2⟩ := hfix hx0 e
      obtain ⟨p1', p2'⟩ := hfix hx0' e'
      have eT : height x = height x' := by rw [height, height, e, e', et]
      rw [hL1.2 e, hL1'.2 e', p1, p1', (depth_spec _).2.2.2.2 p2, (depth_spec _).2.2.2.2 p2', eT]
      exact ⟨rfl, e1, e2⟩

/-- The frame maps continuously onto the outer piece. -/
theorem continuousOn_outerPoint : ContinuousOn outerPoint frame := by
  intro x hx
  obtain ⟨hx0, hL, -⟩ := frame_spec hx
  have hl : Continuous level := by
    unfold level
    have := continuous_side
    fun_prop
  have hh : Continuous height := by
    unfold height
    have := continuous_side
    fun_prop
  have hz : ContinuousAt (fun y : ℂ × ℝ => place y.1 (level y)) x :=
    ContinuousAt.comp (g := fun y : ℂ × ℝ => place y.1 y.2)
      (f := fun y : ℂ × ℝ => (y.1, level y)) (continuousAt_place hx0)
      (continuousAt_fst.prodMk hl.continuousAt)
  have hdep : ContinuousAt (fun y : ℂ × ℝ => depth ‖place y.1 (level y)‖) x :=
    contDiff_depth.continuous.continuousAt.comp hz.norm
  have hs : ContinuousWithinAt
      (fun y : ℂ × ℝ => depth ‖place y.1 (level y)‖ * (height y / level y)) frame x := by
    rcases hL.1.lt_or_eq with hL0 | hL0
    · exact (hdep.mul (hh.continuousAt.div hl.continuousAt hL0.ne')).continuousWithinAt
    · have h0 : depth ‖place x.1 (level x)‖ = 0 :=
        (depth_spec _).2.2.1.2 ((place_spec hx0 hL).2.2.2.2.2 hL0.symm).le
      rw [ContinuousWithinAt, h0, zero_mul]
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun y hy => ?_)
        (h0 ▸ hdep.continuousWithinAt.tendsto)
      obtain ⟨-, hL', hT', hTL', -⟩ := frame_spec hy
      obtain ⟨d0, -, -⟩ := depth_spec ‖place y.1 (level y)‖
      rw [Real.norm_of_nonneg (mul_nonneg d0 (div_nonneg hT' hL'.1))]
      exact mul_le_of_le_one_right d0 (div_le_one_of_le₀ hTL' hL'.1)
  have hre : ContinuousWithinAt (fun y : ℂ × ℝ => exp (((place y.1 (level y)).re : ℂ) * I))
      frame x := (continuous_exp.continuousAt.comp ((continuous_ofReal.continuousAt.comp
        (continuous_re.continuousAt.comp hz)).mul continuousAt_const)).continuousWithinAt
  have him : ContinuousWithinAt (fun y : ℂ × ℝ => exp (((place y.1 (level y)).im : ℂ) * I))
      frame x := (continuous_exp.continuousAt.comp ((continuous_ofReal.continuousAt.comp
        (continuous_im.continuousAt.comp hz)).mul continuousAt_const)).continuousWithinAt
  have hcoe : ∀ y ∈ frame, coe (outerPoint y) =
      (((1 - depth ‖place y.1 (level y)‖ * (height y / level y) : ℝ) : ℂ) *
        exp (((place y.1 (level y)).re : ℂ) * I),
        exp (((place y.1 (level y)).im : ℂ) * I)) := fun y hy => by
    obtain ⟨s0, s1, -, -, -⟩ := outerPoint_spec hy
    exact coe_atAngles (abs_le.2 ⟨by linarith, s1⟩) _
  refine (Topology.IsInducing.continuousWithinAt_iff isEmbedding_coe.isInducing).2 ?_
  refine ContinuousWithinAt.congr ?_ hcoe (hcoe x hx)
  exact ((continuous_ofReal.continuousAt.comp_continuousWithinAt
    (continuousWithinAt_const.sub hs)).mul hre).prodMk him

/-- The cross point: membership, border and surjectivity. -/
theorem crossPoint_spec : (∀ x ∈ frame, crossPoint x ∈ crossBody ∧
      (IsOuter (crossPoint x) ↔ x.2 = 0 ∨ x.2 = 1 ∨ side x.1 = armStart)) ∧
    ∀ p ∈ crossBody, ∃ x ∈ frame, crossPoint x = p := by
  obtain ⟨f0, f1, -, -⟩ := footHalf_pos
  have hcos : ∀ a : ℝ, |a| ≤ π → ((armCos ≤ (-exp ((a : ℂ) * I)).re ↔ armStart ≤ |a|) ∧
      ((-exp ((a : ℂ) * I)).re ≤ armCos ↔ |a| ≤ armStart)) := fun a ha => by
    have hH : armStart ∈ Icc (0 : ℝ) π := by
      constructor <;> rw [armStart] <;> linarith [Real.pi_pos]
    have he : armCos = -Real.cos armStart := by rw [armStart, Real.cos_pi_sub, neg_neg, armCos]
    rw [neg_re, exp_ofReal_mul_I_re, ← Real.cos_abs, he, neg_le_neg_iff, neg_le_neg_iff]
    exact ⟨Real.strictAntiOn_cos.le_iff_ge ⟨abs_nonneg a, ha⟩ hH,
      Real.strictAntiOn_cos.le_iff_ge hH ⟨abs_nonneg a, ha⟩⟩
  constructor
  · intro x hx
    obtain ⟨c1, c1'⟩ := hcos x.1.re ((le_max_left _ _).trans hx.2.1)
    obtain ⟨c2, c2'⟩ := hcos x.1.im ((le_max_right _ _).trans hx.2.1)
    have hn : ∀ a : ℝ, ‖-exp ((a : ℂ) * I)‖ = 1 := fun a => by
      rw [norm_neg, norm_exp_ofReal_mul_I]
    refine ⟨⟨hn _, hn _, hx.2.2, ?_⟩, ?_⟩
    · simp only [crossPoint]
      rw [c1, c2]
      exact le_max_iff.1 hx.1
    · simp only [IsOuter, crossPoint]
      rw [c1', c2', ← max_le_iff]
      exact or_congr_right (or_congr_right ⟨fun h => le_antisymm h hx.1, le_of_eq⟩)
  · rintro ⟨u, v, t⟩ ⟨hu, hv, ht, harm⟩
    dsimp only at hu hv ht harm
    have hback : ∀ w : ℂ, ‖w‖ = 1 → -exp (((-w).arg : ℂ) * I) = w := fun w hw => by
      rw [exp_arg_of_norm (by rw [norm_neg, hw]), neg_neg]
    refine ⟨(⟨(-u).arg, (-v).arg⟩, t), ⟨?_, max_le (abs_arg_le_pi _) (abs_arg_le_pi _), ht⟩, ?_⟩
    · refine le_max_iff.2 (harm.imp (fun h => ?_) fun h => ?_)
      · exact (hcos _ (abs_arg_le_pi _)).1.1 (by rwa [hback u hu])
      · exact (hcos _ (abs_arg_le_pi _)).1.1 (by rwa [hback v hv])
    · simp only [crossPoint, hback u hu, hback v hv]

/-- The outer piece is a handlebody of genus two. -/
theorem exists_homeomorph_outerPiece : ∃ f : outerPiece ≃ₜ Manifold3.handlebody 2,
    ∀ y : outerPiece, (radius ≤ angleDist (y : SolidModel) ∧
        (‖(coe (y : SolidModel)).1‖ = wall y ∨ ‖(coe (y : SolidModel)).1‖ = 1)) ↔
      (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 2) := by
  have hcomp : IsCompact frame := by
    refine ((isCompact_closedBall (0 : ℂ) (2 * π)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      |>.of_isClosed_subset ?_ fun x hx => ⟨mem_closedBall_zero_iff.2
        ((norm_le_side x.1).trans (by linarith [hx.2.1])), hx.2.2⟩
    exact (isClosed_le continuous_const (continuous_side.comp continuous_fst)).inter
      ((isClosed_le (continuous_side.comp continuous_fst) continuous_const).inter
        (isClosed_Icc.preimage continuous_snd))
  have : CompactSpace frame := isCompact_iff_compactSpace.1 hcomp
  let g : frame → crossBody := fun x => ⟨crossPoint x, (crossPoint_spec.1 x x.2).1⟩
  let f : frame → outerPiece := fun x => ⟨outerPoint x, (outerPoint_spec x.2).2.2.2.1⟩
  have hg : Topology.IsQuotientMap g := by
    refine Topology.IsQuotientMap.of_surjective_continuous (fun p => ?_)
      (Continuous.subtype_mk (by unfold crossPoint; fun_prop) _)
    obtain ⟨x, hx, e⟩ := crossPoint_spec.2 p p.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have hf : Topology.IsQuotientMap f := by
    refine Topology.IsQuotientMap.of_surjective_continuous (fun y => ?_)
      (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 continuousOn_outerPoint) _)
    obtain ⟨x, hx, e⟩ := exists_outerPoint y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  obtain ⟨Φ, hΦ⟩ := hg.exists_homeomorph hf fun x x' => by
    simp only [g, f, Subtype.ext_iff]
    exact (outerPoint_eq_iff x.2 x'.2).symm
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_crossBody
  refine ⟨Φ.symm.trans Θ, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf.surjective y
  rw [Homeomorph.trans_apply, ← hΦ x, Homeomorph.symm_apply_apply, hΘ, hΦ x]
  obtain ⟨-, -, -, hmem, hiff⟩ := outerPoint_spec x.2
  obtain ⟨-, -, -, -, -, h0, h1⟩ := frame_spec x.2
  change (radius ≤ angleDist (outerPoint x) ∧ _) ↔ IsOuter (crossPoint x)
  rw [and_iff_right hmem.1, hiff, (crossPoint_spec.1 x x.2).2, h0, h1]
  tauto

end BorderedFloer.SolidModel
