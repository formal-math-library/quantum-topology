/-
The figure of the graph of a gluing cobordism.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Graph
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingParametrisation

/-!
# The figure of the graph of a gluing cobordism

The strands of the drawing are carried onto the vertical ribbons of the glued cylinder, those over
the centres up to the height `3 / 4`, and the squares onto the coupons across the identified discs.

## Main results

* `DefectTQFT.FRS.CapProjection.figure_graph_fst`: the ribbons.
* `DefectTQFT.FRS.CapProjection.figure_graph_snd`: the coupons.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Manifold Function
open CGP (tube tubeCentre tubeWidth planeEuclid)
open CGP.GluingExists (mfderiv_velocity)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open CapModel HalfAngle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The image of a drawing at a point carried to a line.**  The differential carries the
velocity to a positive multiple of the velocity of the line, in the direction of the marked point,
and the framing to a positive multiple of that of the marked point. -/
theorem image_at_line {A B : Boundary C} (F : Diagram A B) {M : ClosedOrientedManifold 2}
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    {Ψ : ℝ × M.carrier → X} {φ : ℝ × ℝ × ℝ → X} {x τ ν : ℝ × ℝ × ℝ} {p : MarkedPoint C M}
    {v d k : ℝ} (hd : 0 < d) (hk : 0 < k) (hpt : φ x = Ψ (v, p.pt))
    (htan : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x τ : EuclideanSpace ℝ (Fin (2 + 1))) =
      (d * outward p.positive) • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) v 1 :
        EuclideanSpace ℝ (Fin (2 + 1))))
    (hnor : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x ν : EuclideanSpace ℝ (Fin (2 + 1))) =
      k • (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (v, y)) p.pt p.vec :
        EuclideanSpace ℝ (Fin (2 + 1))))
    (hF : (x, τ, ν, p.colour) ∈ F.figure.1) :
    pushPoint φ '' {z ∈ F.figure.1 | z.1 = x} = coreFigure Ψ p v := by
  set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x
  set E : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) v 1
  set N : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (v, y)) p.pt p.vec
  replace htan : L τ = (d * outward p.positive) • E := htan
  replace hnor : L ν = k • N := hnor
  have ho : outward p.positive * outward p.positive = 1 := by
    cases p.positive <;> simp [outward]
  rw [F.figure_fst_at hF]
  ext z
  constructor
  · rintro ⟨_, ⟨α, hα, β, hβ, c, rfl⟩, rfl⟩
    refine ⟨α * d, mul_pos hα hd, β * k, mul_pos hβ hk, c * d * outward p.positive,
      figurePoint_ext hpt ?_ ?_ _⟩
    · show L (α • τ) = (α * d * outward p.positive) • E
      rw [map_smul, htan, smul_smul, mul_assoc]
    · show L (β • ν + c • τ) = (β * k) • N + (c * d * outward p.positive) • E
      rw [map_add, map_smul, map_smul, htan, hnor, smul_smul, smul_smul, mul_assoc c]
  · rintro ⟨α, hα, β, hβ, c, rfl⟩
    refine ⟨_, ⟨α / d, div_pos hα hd, β / k, div_pos hβ hk, c / d * outward p.positive, rfl⟩,
      figurePoint_ext hpt ?_ ?_ _⟩
    · show L ((α / d) • τ) = (α * outward p.positive) • E
      rw [map_smul, htan, smul_smul]
      exact congrArg (· • E) (by field_simp)
    · show L ((β / k) • ν + (c / d * outward p.positive) • τ) = β • N + c • E
      rw [map_add, map_smul, map_smul, htan, hnor, smul_smul, smul_smul,
        div_mul_cancel₀ _ hk.ne']
      refine congrArg (β • N + · • E) ?_
      field_simp
      linear_combination c * ho

variable {S T : DecoratedSurface C} {P : ArcPairs S}
  {glue : S.surface.carrier → T.surface.carrier} {n : ℕ} {D : MarkTubes S n} {L : CapLayout P D}

namespace CapLayout

/-- The depth along a ribbon of a pair is on its side and at least `1 / 4`. -/
theorem depth_param {b : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 / 4 ≤ side b * depthAt (param b s) := by
  obtain ⟨hp, h0, h1⟩ := param_mem (b := b) hs
  have h2 := couponBase_bounds
  cases b
  · rcases (h0 rfl).lt_or_eq with h | h
    · have := depthAt_lt h (by linarith [h2.2.2])
      rw [depthAt_couponBase] at this
      simp [outward, side] at this ⊢
      linarith
    · rw [h, depthAt_couponBase]
      norm_num [outward, side]
  · rcases (h1 rfl).lt_or_eq with h | h
    · have := depthAt_lt h hp.2
      rw [depthAt_couponBase] at this
      simp [outward, side] at this ⊢
      linarith
    · rw [← h, depthAt_couponBase]
      norm_num [outward, side]

/-- The height of a depth at least `1 / 4` on one side is met once by the ribbon there. -/
theorem exists_param {b : Bool} {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hv' : v ≤ 3 / 4) :
    ∃ s ∈ Icc (0 : ℝ) 1, param b s ∈ Ioo (0 : ℝ) 1 ∧ 1 - side b * depthAt (param b s) = v := by
  set σ := side b * (1 - v) with hσ
  have hle : σ ≤ 1 ∧ -1 < σ ∧ σ < 1 := by
    cases b <;> simp [hσ, side] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [hv.1, hv.2]
  have h0 : 0 < depthInv σ := by
    have := depthInv_lt hle.2.1 hle.1
    norm_num [depthInv] at this ⊢
    exact this
  have h1 : depthInv σ < 1 := by
    have := depthInv_lt hle.2.2 le_rfl
    norm_num [depthInv] at this ⊢
    exact this
  obtain ⟨hb0, hb, hb1⟩ := couponBase_bounds
  suffices h : ∃ s ∈ Icc (0 : ℝ) 1, param b s = depthInv σ by
    obtain ⟨s, hs, e⟩ := h
    refine ⟨s, hs, e ▸ ⟨h0, h1⟩, ?_⟩
    rw [e, depthAt_depthInv hle.1, hσ, side_mul_side_mul]
    ring
  cases b
  · have h : depthInv σ ≤ couponBase false := by
      have : σ ≤ outward false / 4 := by simp [hσ, side, outward]; linarith
      rcases this.lt_or_eq with h | h
      · exact (depthInv_lt h (by norm_num [outward])).le
      · rw [h, couponBase]
    exact ⟨depthInv σ / couponBase false, ⟨by positivity, (div_le_one hb0).2 h⟩,
      by simp [param, mul_div_cancel₀ _ hb0.ne']⟩
  · have h : couponBase true ≤ depthInv σ := by
      have : outward true / 4 ≤ σ := by simp [hσ, side, outward]; linarith
      rcases this.lt_or_eq with h | h
      · exact (depthInv_lt h hle.1).le
      · rw [← h, couponBase]
    have hb1' : (1 : ℝ) - couponBase true ≠ 0 := by linarith
    refine ⟨(depthInv σ - couponBase true) / (1 - couponBase true),
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    simp [param, mul_div_cancel₀ _ hb1']

end CapLayout

namespace CapProjection

variable (G : CapProjection P glue)

theorem mdifferentiableAt_lift {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (y : S.surface.carrier) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (cylinderLift G.proj) (v, y) := by
  have hseam : ((projIcc (0 : ℝ) 1 zero_le_one v, y) : Icc (0 : ℝ) 1 × S.surface.carrier) ∉
      P.seam := fun h' => hv.2.ne (by
    have h1 : ((projIcc (0 : ℝ) 1 zero_le_one v : Icc (0 : ℝ) 1) : ℝ) = 1 := h'.1
    rwa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv)] at h1)
  exact ((G.smooth _ hseam).1.comp (v, y)
    (CGP.contMDiffAt_projIcc_prodMk hv y)).mdifferentiableAt (by simp)

/-- The image at a point of a strand over a marked point off the centres. -/
theorem image_free (h : (G.drawingNhd L).Nonempty) {i : Fin n} (hi : (D.mark i).pt ∉ P.centres)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    pushPoint (G.drawingChart L h) ''
        {z ∈ L.diagram.figure.1 | z.1 = ((tubeCentre n i).1, (tubeCentre n i).2, t)} =
      coreFigure (cylinderLift G.proj) (D.mark i) t := by
  have hp : (((tubeCentre n i).1, (tubeCentre n i).2, t) : ℝ × ℝ × ℝ) ∈ G.drawingNhd L :=
    Or.inl ⟨i, hi, CGP.tubeCentre_mem_tube n i, ht, by
      simpa [D.coord_centre] using G.mark_mem_safe _ (D.mark_mem i) hi⟩
  refine image_at_core (γ := fun _ => tubeCentre n i) (γ' := 0) (A := fun x => (x.1, x.2.1))
    (l := id) (g := D.coord i) (ν := D.frame i) (a := tubeCentre n i) (v := D.frame i)
    L.diagram (G.mdifferentiableAt_lift ht _)
    ((G.contMDiffAt_drawingChart L h hp).1.mdifferentiableAt (by simp))
    (G.eventuallyEq_chart_free L h hi (CGP.tubeCentre_mem_tube n i)) (by fun_prop)
    ((D.contMDiff_coord i).mdifferentiableAt (by simp)) differentiableAt_id (by simp)
    (hasDerivAt_const _ _) (Eventually.of_forall fun _ => rfl) ?_ (D.coord_centre i)
    (D.mfderiv_coord_frame i) ?_
  · have hπ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) _
        ((tubeCentre n i).1, (tubeCentre n i).2, t) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ (hasFDerivAt_snd (𝕜 := ℝ)))
    simp [hπ.fderiv]
  · refine ⟨L.number (Sum.inl ⟨i, hi⟩), t, Ioo_subset_Icc_self ht, 1, one_pos, 1, one_pos, 0, ?_⟩
    simp only [CapLayout.diagram, CapLayout.colouring, Function.comp_apply, Equiv.symm_apply_apply,
      CapLayout.direction, CapLayout.colour]
    have hd : deriv (L.curve (Sum.inl ⟨i, hi⟩)) t = (0, 0, 1) :=
      ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))).deriv
    simp [hd, CapLayout.curve, CapLayout.normal]

/-- Near a point of the arch over the centre of a pair the chart is the lift. -/
theorem eventuallyEq_lift_arch (h : (G.drawingNhd L).Nonempty) (j : Fin P.num) {b : Bool}
    {c : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hc : ContinuousAt c t) (hm : c t ∈ archDomain n (L.col j))
    (hside : 0 < side b * depthAt (c t).1) :
    (fun r => G.drawingChart L h (archPoint n (L.col j) (c r))) =ᶠ[𝓝 t] fun r =>
      cylinderLift G.proj (1 - side b * depthAt (c r).1,
        P.cap j b (discPoint b (planeEuclid ((c r).2.1, -(c r).2.2)))) := by
  obtain ⟨-, -, -, hU, -, -, -, -, -, ho⟩ := archCoord_spec n (L.col j)
  have h1 : ∀ᶠ r in 𝓝 t, c r ∈ archDomain n (L.col j) := hc.eventually (ho.mem_nhds hm)
  have h2 : ∀ᶠ r in 𝓝 t, 0 < side b * depthAt (c r).1 :=
    (continuousAt_const.mul (contDiff_depthAt.continuous.continuousAt.comp hc.fst)).eventually
      (Ioi_mem_nhds hside)
  filter_upwards [h1, h2] with r hr hr'
  obtain ⟨-, -, ht, -, hinv⟩ := hU _ hr
  rw [G.chart_of_mem_col L h ht, hinv]
  show P.through G.proj j (depthAt (c r).1, (c r).2.1, (c r).2.2) = _
  rw [P.through_side G.proj j hr' (depthShape_mem hr)]
  rfl

/-- The image at a point of a ribbon of a pair. -/
theorem image_arch (h : (G.drawingNhd L).Nonempty) (j : Fin P.num) (b : Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hp : CapLayout.param b s ∈ Ioo (0 : ℝ) 1)
    {m : MarkedPoint C S.surface} (hpt : m.pt = P.cap j b (pole b)) (hpos : m.positive = false)
    (hcol : m.colour = P.colour j b)
    (hvec : (m.vec : EuclideanSpace ℝ (Fin 2)) = L.scale j b •
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (pole b) (0, 1, 0) :
        EuclideanSpace ℝ (Fin 2))) :
    pushPoint (G.drawingChart L h) ''
        {z ∈ L.diagram.figure.1 | z.1 = L.curve (Sum.inr (j, b)) s} =
      coreFigure (cylinderLift G.proj) m (1 - side b * depthAt (CapLayout.param b s)) := by
  set p := CapLayout.param b s with hpdef
  set v := 1 - side b * depthAt p with hvdef
  set x := L.curve (Sum.inr (j, b)) s with hxdef
  have hx : x = archPoint n (L.col j) (p, 0, 0) := rfl
  have hside : 1 / 4 ≤ side b * depthAt p := CapLayout.depth_param hs
  have hv : v ∈ Ioo (0 : ℝ) 1 := by
    have := abs_depthAt_lt hp
    rw [← abs_side_mul b, abs_of_pos (by linarith)] at this
    exact ⟨by linarith, by linarith⟩
  obtain ⟨-, -, -, hU, haxis, -⟩ := archCoord_spec n (L.col j)
  have hmem : ((p, 0, 0) : ℝ × ℝ × ℝ) ∈ archDomain n (L.col j) := haxis p hp
  have hxN : x ∈ G.drawingNhd L := Or.inr (mem_iUnion.2 ⟨j, _, hmem, hx.symm⟩)
  have hφd := (G.contMDiffAt_drawingChart L h hxN).1.mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hlift := G.mdifferentiableAt_lift hv m.pt
  have hpole : P.cap j b (discPoint b (planeEuclid (0, -0))) = m.pt := by
    simp [Prod.mk_zero_zero, discPoint_zero, hpt]
  set a := L.scaleAt j p with hadef
  have ha : 0 < a := L.scaleAt_pos j p
  refine image_at_line (τ := outward b • deriv (L.curve (Sum.inr (j, b))) s)
    (ν := L.normal (Sum.inr (j, b)) s) (d := 8 * (1 - p) ^ 3 * CapLayout.rate b)
    (k := a / L.scale j b) L.diagram
    (mul_pos (mul_pos (by norm_num) (pow_pos (sub_pos.2 hp.2) 3)) (CapLayout.rate_pos b))
    (div_pos ha (L.scale_pos j b)) ?_ ?_ ?_ ?_
  · have h0 := (G.eventuallyEq_lift_arch h j (b := b) (c := fun r => (r, 0, 0)) (t := p)
      (by fun_prop) hmem (by linarith)).self_of_nhds
    simp only [hpole] at h0
    exact hx ▸ h0
  · -- along the ribbon
    have hc : HasDerivAt (L.curve (Sum.inr (j, b))) (deriv (L.curve (Sum.inr (j, b))) s) s :=
      (DifferentiableAt.hasDerivAt (((contDiff_archPoint n _).comp
        ((CapLayout.contDiff_param b).prodMk (contDiff_const.prodMk contDiff_const))).differentiable
          (by simp) s))
    have hl : HasDerivAt (fun r => 1 - side b * depthAt (CapLayout.param b r))
        (-(side b * (8 * (1 - p) ^ 3 * CapLayout.rate b))) s :=
      ((((show HasDerivAt depthAt (8 * (1 - p) ^ 3) (CapLayout.param b s) from
        hasDerivAt_depthAt p).comp s (CapLayout.hasDerivAt_param b s)).const_mul
          (side b)).const_sub 1)
    have e : (G.drawingChart L h ∘ L.curve (Sum.inr (j, b))) =ᶠ[𝓝 s]
        (fun r => cylinderLift G.proj (r, m.pt)) ∘
          fun r => 1 - side b * depthAt (CapLayout.param b r) := by
      filter_upwards [G.eventuallyEq_lift_arch h j (b := b)
        (c := fun r => (CapLayout.param b r, 0, 0)) (t := s)
        ((CapLayout.contDiff_param b).continuous.continuousAt.prodMk continuousAt_const)
        hmem (show 0 < side b * depthAt p by linarith)] with r hr
      simp only [hpole] at hr
      exact hr
    have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun r => cylinderLift G.proj (r, m.pt)) v :=
      MDifferentiableAt.comp (f := fun r : ℝ => (r, m.pt)) v hlift
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    set A : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.drawingChart L h) x
    set E : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => cylinderLift G.proj (r, m.pt)) v
    have key : A (deriv (L.curve (Sum.inr (j, b))) s) =
        E (-(side b * (8 * (1 - p) ^ 3 * CapLayout.rate b))) := by
      refine (mfderiv_velocity hφd hc).trans ?_
      rw [e.mfderiv_eq, mfderiv_comp s hline hl.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hl.hasFDerivAt.fderiv]
      show E (ContinuousLinearMap.toSpanSingleton ℝ
        (-(side b * (8 * (1 - p) ^ 3 * CapLayout.rate b))) 1) = _
      rw [ContinuousLinearMap.toSpanSingleton_apply_one]
    have hEd : outward b • E (-(side b * (8 * (1 - p) ^ 3 * CapLayout.rate b))) =
        (8 * (1 - p) ^ 3 * CapLayout.rate b * outward m.positive) • E 1 := by
      rw [← map_smul, ← map_smul]
      refine congrArg E ?_
      cases b <;> simp [outward, side, hpos]
    exact (A.map_smul _ _).trans ((congrArg (outward b • ·) key).trans hEd)
  · -- across the ribbon
    set f : ℝ → ℝ × ℝ × ℝ := fun r => discPoint b (planeEuclid (0, -(-a * r)))
    have hc : HasDerivAt (fun r : ℝ => x + r • L.normal (Sum.inr (j, b)) s)
        (L.normal (Sum.inr (j, b)) s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add x
    have hf : HasDerivAt f (0, a, 0) 0 := by
      have he : f = fun r => ((0 : ℝ), a * r, side b * √(1 - (a * r) ^ 2)) := by
        funext r
        simp [f, discPoint, CGP.norm_planeEuclid_sq]
      rw [he]
      refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ ?_)
      · simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
      · simpa using ((((((hasDerivAt_id (0 : ℝ)).const_mul a).pow 2).const_sub 1).sqrt
          (by simp)).const_mul (side b))
    have hf0 : f 0 = pole b := by simp [f, Prod.mk_zero_zero, discPoint_zero]
    have e : (G.drawingChart L h ∘ fun r : ℝ => x + r • L.normal (Sum.inr (j, b)) s) =ᶠ[𝓝 0]
        (fun y => cylinderLift G.proj (v, y)) ∘ P.cap j b ∘ f := by
      filter_upwards [G.eventuallyEq_lift_arch h j (b := b) (c := fun r => (p, 0, -a * r)) (t := 0)
        (by fun_prop) (by simpa using hmem) (show 0 < side b * depthAt p by linarith)] with r hr
      refine (congrArg (G.drawingChart L h) ?_).trans hr
      show x + r • L.normal (Sum.inr (j, b)) s = _
      rw [archPoint_snd_coord, hx]
      simp only [CapLayout.normal, ← hpdef, ← hadef, smul_smul]
      refine congrArg (_ + ·) (congrArg (· • archNormal n p) ?_)
      ring
    obtain ⟨O, hO, hsub, hcap⟩ := P.contMDiffOn_cap j b
    have hcap' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (f 0) := by
      rw [hf0]
      exact (hcap.contMDiffAt
        (hO.mem_nhds (hsub (CapLayout.pole_mem_hemisphere b)))).mdifferentiableAt (by simp)
    have hm : (P.cap j b ∘ f) 0 = m.pt := by rw [Function.comp_apply, hf0, hpt]
    have hsurf : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => cylinderLift G.proj (v, y))
        ((P.cap j b ∘ f) 0) := by
      rw [hm]
      exact hlift.comp m.pt (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    set A : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.drawingChart L h) x
    set N : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => cylinderLift G.proj (v, y)) m.pt
    set K : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (pole b)
    have key : A (L.normal (Sum.inr (j, b)) s) = N (K (0, a, 0)) := by
      have h0 : x + (0 : ℝ) • L.normal (Sum.inr (j, b)) s = x := by simp
      refine (congrArg (fun y => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.drawingChart L h) y
        (L.normal (Sum.inr (j, b)) s) : EuclideanSpace ℝ (Fin (2 + 1)))) h0.symm).trans
        ((mfderiv_velocity (by rw [h0]; exact hφd) hc).trans ?_)
      rw [e.mfderiv_eq, mfderiv_comp 0 hsurf (hcap'.comp 0 hf.differentiableAt.mdifferentiableAt),
        mfderiv_comp 0 hcap' hf.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        hf.hasFDerivAt.fderiv]
      show mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => cylinderLift G.proj (v, y)) ((P.cap j b ∘ f) 0)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (f 0)
          (ContinuousLinearMap.toSpanSingleton ℝ ((0, a, 0) : ℝ × ℝ × ℝ) 1)) = _
      rw [ContinuousLinearMap.toSpanSingleton_apply_one, hm, hf0]
      rfl
    have hNK : N (K (0, a, 0)) = (a / L.scale j b) • N (L.scale j b • K (0, 1, 0)) := by
      rw [map_smul, smul_smul, div_mul_cancel₀ _ (L.scale_pos j b).ne', ← map_smul, ← map_smul]
      exact congrArg (fun y => N (K y)) (by simp)
    exact key.trans (hNK.trans (congrArg (fun y => (a / L.scale j b) • N y) hvec.symm))
  · refine ⟨L.number (Sum.inr (j, b)), s, hs, 1, one_pos, 1, one_pos, 0, ?_⟩
    simp only [CapLayout.diagram, CapLayout.colouring, Function.comp_apply, Equiv.symm_apply_apply,
      CapLayout.direction, CapLayout.colour, hcol]
    simp [hxdef]

/-- **The ribbons of the graph.** -/
theorem figure_graph_fst (hf : IsFolded P glue) (hL : L.IsFitted) :
    (G.graph hf hL).figure.1 =
      {z ∈ (verticalFigure S fun t x => G.proj (projIcc (0 : ℝ) 1 zero_le_one t, x)).1 |
        ∀ a, z.1 = G.proj a → a ∈ P.ribbonRange} := by
  have hval : ∀ v ∈ Ioo (0 : ℝ) 1,
      ((projIcc (0 : ℝ) 1 zero_le_one v : Icc (0 : ℝ) 1) : ℝ) = v := fun v hv => by
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv)]
  rw [verticalFigure_fst]
  ext z
  rw [mem_ofPred_eq, mem_ribbonsOver_iff, CobordismGraph.mem_figure_fst_iff]
  constructor
  · rintro ⟨h, w, hw, hcube, rfl⟩
    obtain ⟨r, s, hs, α, hα, β, hβ, c, e⟩ := hw
    obtain ⟨k, rfl⟩ := L.number.surjective r
    have hwf : w ∈ L.diagram.figure.1 := ⟨_, s, hs, α, hα, β, hβ, c, e⟩
    have hw1 : w.1 = L.curve k s := by
      rw [e]
      exact congrArg (fun k => L.curve k s) (L.number.symm_apply_apply k)
    rw [hw1] at hcube
    have hm : pushPoint (G.drawingChart L h) w ∈
        pushPoint (G.drawingChart L h) '' {z ∈ L.diagram.figure.1 | z.1 = L.curve k s} :=
      mem_image_of_mem _ ⟨hwf, hw1⟩
    have fin : ∀ m ∈ S.marks, ∀ v ∈ Ioo (0 : ℝ) 1, (3 / 4 < v → m.pt ∉ P.centres) →
        pushPoint (G.drawingChart L h) w ∈ coreFigure (cylinderLift G.proj) m v →
        (∃ p ∈ S.marks, ∃ v ∈ Ioo (0 : ℝ) 1, pushPoint (G.drawingChart L h) w ∈
          coreFigure (fun q => G.proj (projIcc (0 : ℝ) 1 zero_le_one q.1, q.2)) p v) ∧
        ∀ a, (pushPoint (G.drawingChart L h) w).1 = G.proj a → a ∈ P.ribbonRange := by
      intro m hm v hv hr hz
      refine ⟨⟨m, hm, v, hv, hz⟩, fun a ha h34 => ?_⟩
      have e := (fst_of_mem_coreFigure hz).symm.trans ha
      rcases (G.proj_eq_iff _ _).1 e with e' | ⟨e', -⟩
      · subst e'
        exact hr (by rwa [hval v hv] at h34)
      · exact absurd ((hval v hv).symm.trans e') hv.2.ne
    rcases k with i | ⟨j, b⟩
    · have ht : s ∈ Ioo (0 : ℝ) 1 := hcube.2
      rw [show L.curve (Sum.inl i) s = ((tubeCentre n i.1).1, (tubeCentre n i.1).2, s) from rfl,
        G.image_free h i.2 ht] at hm
      exact fin _ (D.mark_mem i.1) s ht (fun _ => i.2) hm
    · obtain ⟨m, hmm, h1, h2, h3, h4⟩ := hL.exists_mark j b
      have hp : CapLayout.param b s ∈ Ioo (0 : ℝ) 1 := by
        obtain ⟨hp0, -⟩ := CapLayout.param_mem (b := b) hs
        refine ⟨lt_of_le_of_ne hp0.1 fun e => ?_, lt_of_le_of_ne hp0.2 fun e => ?_⟩
        · refine hcube.2.1.ne' ?_
          show (archPoint n (L.col j) (CapLayout.param b s, 0, 0)).2.2 = 0
          rw [← e, archPoint_of_lt n _ (by norm_num)]
        · refine hcube.2.1.ne' ?_
          show (archPoint n (L.col j) (CapLayout.param b s, 0, 0)).2.2 = 0
          rw [e, show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = DGGPR.Spanning.arcEnd false true 0 0 0 by
            simp [DGGPR.Spanning.arcEnd], archPoint_arcEnd n _ true (by norm_num)]
      have hd := CapLayout.depth_param (b := b) hs
      have hd' := abs_depthAt_lt hp
      rw [← abs_side_mul b, abs_of_pos (by linarith)] at hd'
      rw [G.image_arch h j b hs hp h1 h2 h3 h4] at hm
      exact fin m hmm _ ⟨by linarith, by linarith⟩ (fun h34 => by linarith) hm
  · rintro ⟨⟨m, hm, v, hv, hz⟩, hr⟩
    have hr' : 3 / 4 < v → m.pt ∉ P.centres := fun h34 =>
      hr (projIcc (0 : ℝ) 1 zero_le_one v, m.pt) (fst_of_mem_coreFigure hz) (by rwa [hval v hv])
    by_cases hc : m.pt ∈ P.centres
    · obtain ⟨⟨j, b⟩, e⟩ := hc
      obtain ⟨m', hm', h1, h2, h3, h4⟩ := hL.exists_mark j b
      obtain rfl := S.injOn_pt hm' hm (h1.trans e)
      obtain ⟨s, hs, hp, rfl⟩ := CapLayout.exists_param (b := b) hv
        (not_lt.1 fun h34 => hr' h34 ⟨(j, b), e⟩)
      have h := G.nonempty_of_pair (L := L) j
      obtain ⟨w, ⟨hw, hw1⟩, e'⟩ := (G.image_arch h j b hs hp h1 h2 h3 h4).ge hz
      refine ⟨h, w, hw, ?_, e'⟩
      rw [hw1]
      have := L.diagram.strand_mem_openCube (L.number (Sum.inr (j, b))) s hs fun e₁ he => by
        intro hse
        rw [hse, (L.isFree_iff _ _).1 he j b rfl] at hp
        cases b <;> simp [CapLayout.param, level] at hp
      simpa [CapLayout.diagram] using this
    · obtain ⟨i, rfl⟩ := D.exists_mark m hm
      have h := G.nonempty_of_free (L := L) hc
      obtain ⟨w, ⟨hw, hw1⟩, e'⟩ := (G.image_free h hc hv).ge hz
      refine ⟨h, w, hw, ?_, e'⟩
      rw [hw1]
      exact ⟨CGP.tubeCentre_mem_openSquare n i, hv⟩

/-- The parameter of the drawn coupon at a parameter of the coupon in the glued cylinder. -/
def couponParam (t : ℝ) : ℝ :=
  (depthInv (t / 2 - 1 / 4) - couponBase false) / (couponBase true - couponBase false)

/-- The parameter of the coupon in the glued cylinder at a parameter of the drawn one. -/
def couponParamInv (t : ℝ) : ℝ :=
  2 * (depthAt (couponBase false + (couponBase true - couponBase false) * t) + 1 / 4)

theorem couponParam_spec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (couponParam t ∈ Icc (0 : ℝ) 1 ∧ couponParamInv (couponParam t) = t) ∧
      couponParamInv t ∈ Icc (0 : ℝ) 1 ∧ couponParam (couponParamInv t) = t := by
  obtain ⟨hb0, hb, hb1⟩ := couponBase_bounds
  have hne : couponBase true - couponBase false ≠ 0 := by linarith
  have e0 : couponBase false = depthInv (-(1 / 4)) := by norm_num [couponBase, outward]
  have e1 : couponBase true = depthInv (1 / 4) := by norm_num [couponBase, outward]
  have mono : ∀ {σ σ' : ℝ}, σ ≤ σ' → σ' ≤ 1 → depthInv σ ≤ depthInv σ' := fun {σ σ'} h h' =>
    h.lt_or_eq.elim (fun h => (depthInv_lt h h').le) fun h => h ▸ le_rfl
  have mono' : ∀ {p p' : ℝ}, p ≤ p' → p' ≤ 1 → depthAt p ≤ depthAt p' := fun {p p'} h h' =>
    h.lt_or_eq.elim (fun h => (depthAt_lt h h').le) fun h => h ▸ le_rfl
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine div_nonneg ?_ (by linarith)
    linarith [mono (σ := -(1 / 4)) (σ' := t / 2 - 1 / 4) (by linarith [ht.1]) (by linarith [ht.2])]
  · rw [couponParam, div_le_one (by linarith)]
    linarith [mono (σ := t / 2 - 1 / 4) (σ' := 1 / 4) (by linarith [ht.2]) (by norm_num)]
  · rw [couponParamInv, couponParam, mul_div_cancel₀ _ hne, add_sub_cancel,
      depthAt_depthInv (by linarith [ht.2])]
    ring
  · have := mono' (p := couponBase false)
      (p' := couponBase false + (couponBase true - couponBase false) * t)
      (by nlinarith [ht.1]) (by nlinarith [ht.2])
    rw [depthAt_couponBase] at this
    simp [couponParamInv, outward] at this ⊢
    linarith
  · have := mono' (p := couponBase false + (couponBase true - couponBase false) * t)
      (p' := couponBase true) (by nlinarith [ht.2]) (by linarith)
    rw [depthAt_couponBase] at this
    simp [couponParamInv, outward] at this ⊢
    linarith
  · rw [couponParam, couponParamInv, show ∀ y : ℝ, 2 * (y + 1 / 4) / 2 - 1 / 4 = y from
      fun y => by ring, depthInv_depthAt (by nlinarith [ht.2]), add_sub_cancel_left,
      mul_div_cancel_left₀ _ hne]

theorem couponParam_zero_one : couponParam 0 = 0 ∧ couponParam 1 = 1 := by
  obtain ⟨-, hb, -⟩ := couponBase_bounds
  have hne : couponBase true - couponBase false ≠ 0 := by linarith
  constructor
  · rw [couponParam, show (0 : ℝ) / 2 - 1 / 4 = outward false / 4 by norm_num [outward],
      ← couponBase, sub_self, zero_div]
  · rw [couponParam, show (1 : ℝ) / 2 - 1 / 4 = outward true / 4 by norm_num [outward],
      ← couponBase, div_self hne]

/-- The change of parameters of the coupons. -/
def couponReparam : unitSquare ≃ₜ unitSquare where
  toFun a := ⟨((a : ℝ × ℝ).1, couponParam (a : ℝ × ℝ).2), a.2.1, (couponParam_spec a.2.2).1.1⟩
  invFun a :=
    ⟨((a : ℝ × ℝ).1, couponParamInv (a : ℝ × ℝ).2), a.2.1, (couponParam_spec a.2.2).2.1⟩
  left_inv a := Subtype.ext (Prod.ext rfl (couponParam_spec a.2.2).1.2)
  right_inv a := Subtype.ext (Prod.ext rfl (couponParam_spec a.2.2).2.2)
  continuous_toFun := by
    unfold couponParam depthInv
    fun_prop
  continuous_invFun := by
    unfold couponParamInv depthAt
    fun_prop

/-- A square of the drawing is carried to the coupon of its pair. -/
theorem isSameCoupon_square (hL : L.IsFitted) (h : (G.drawingNhd L).Nonempty) (j : Fin P.num) :
    IsSameCoupon (G.drawingChart L h ∘ unitSquare.domRestrict (L.square j))
      (P.couponSquare G.proj L.width j) := by
  refine ⟨couponReparam, fun a => ?_, fun a => ⟨?_, ?_⟩, fun a a' _ _ hle => hle⟩
  · obtain ⟨⟨ha1, ha1'⟩, ha2, ha2'⟩ := a.2
    obtain ⟨⟨hmem, hinv⟩, -⟩ := couponParam_spec a.2.2
    set t := (a : ℝ × ℝ).2
    set δ := L.width * ((a : ℝ × ℝ).1 - 1 / 2)
    set p := couponBase false + (couponBase true - couponBase false) * couponParam t
    have hσ : depthAt p = t / 2 - 1 / 4 := by
      simp only [couponParamInv] at hinv
      show depthAt p = _
      linarith [show 2 * (depthAt p + 1 / 4) = t from hinv]
    obtain ⟨-, -, -, hU, -, hbox, -⟩ := archCoord_spec n (L.col j)
    have hδ : |δ| < archRadius n (L.col j) := by
      rw [abs_mul, abs_of_pos L.width_pos]
      have : |(a : ℝ × ℝ).1 - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [L.width_pos, hL.width_lt j]
    have hdom : ((p, δ, 0) : ℝ × ℝ × ℝ) ∈ archDomain n (L.col j) := by
      have h0 := sub_pos.2 couponBase_bounds.2.1
      refine hbox p ⟨?_, ?_⟩ δ hδ <;> nlinarith [hmem.1, hmem.2]
    obtain ⟨-, -, ht, -, hinv'⟩ := hU _ hdom
    have hth := depthShape_mem hdom
    show P.couponSquare G.proj L.width j a =
      G.drawingChart L h (archPoint n (L.col j) (p, δ, 0))
    rw [G.chart_of_mem_col L h ht, hinv']
    have hdisc : ∀ b, discPoint b (planeEuclid (δ, -0)) = (δ, 0, side b * √(1 - δ ^ 2)) :=
      fun b => by simp [discPoint, CGP.norm_planeEuclid_sq]
    show _ = P.through G.proj j (depthAt p, δ, 0)
    have hth' : (depthAt p, δ, 0) ∈ throughDomain := hth
    rw [hσ] at hth' ⊢
    rcases lt_trichotomy (t / 2 - 1 / 4) 0 with hneg | hzero | hpos
    · rw [P.through_side G.proj j (b := false) (by simp [side]; linarith) hth', hdisc]
      simp only [ArcPairs.couponSquare, show t ≤ 1 / 2 by linarith, if_true, topHeight, side,
        Bool.false_eq_true, if_false, neg_mul, one_mul, t, δ]
      ring_nf
    · rw [P.through_eq G.proj j hth']
      simp only [throughPlane, hzero, abs_zero, sideOf, le_refl, decide_true, hdisc]
      have hle : t ≤ 1 / 2 := by linarith
      simp only [ArcPairs.couponSquare, t, hle, if_true]
      refine (G.proj_eq_iff _ _).2 (Or.inr ⟨?_, ?_, j, (δ, 0, √(1 - δ ^ 2)), ?_, Or.inr ⟨?_, ?_⟩⟩)
      · rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
        show 3 / 4 + t / 2 = 1
        linarith
      · simp [topHeight]
      · have := discPoint_mem (v := planeEuclid (δ, -0)) true hth'.2.le
        rw [hdisc] at this
        simpa [side, hemisphere] using this
      · simp [side]
      · simp [flipZ, δ]
    · rw [P.through_side G.proj j (b := true) (by simp [side]; linarith) hth', hdisc]
      simp only [ArcPairs.couponSquare, show ¬ t ≤ 1 / 2 by linarith, if_false, topHeight, side,
        if_true, one_mul, t, δ]
      ring_nf
  · show couponParam (a : ℝ × ℝ).2 = 0 ↔ _
    refine ⟨fun e => ?_, fun e => by rw [e, couponParam_zero_one.1]⟩
    rw [← (couponParam_spec a.2.2).1.2, e]
    simpa [couponParam_zero_one.1] using
      (couponParam_spec (t := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩).1.2
  · show couponParam (a : ℝ × ℝ).2 = 1 ↔ _
    refine ⟨fun e => ?_, fun e => by rw [e, couponParam_zero_one.2]⟩
    rw [← (couponParam_spec a.2.2).1.2, e]
    simpa [couponParam_zero_one.2] using
      (couponParam_spec (t := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩).1.2

/-- **The coupons of the graph.** -/
theorem figure_graph_snd (hf : IsFolded P glue) (hL : L.IsFitted) :
    (G.graph hf hL).figure.2 = {w | ∃ i, w.2 = Arrow.mk (P.coupon i) ∧
      IsSameCoupon (P.couponSquare G.proj L.width i) w.1} := by
  ext z
  rw [CobordismGraph.mem_figure_snd_iff]
  constructor
  · rintro ⟨h, _, ⟨c, rfl⟩, e, hs⟩
    exact ⟨c, e.trans (L.arrow_coupon c), (G.isSameCoupon_square hL h c).symm.trans hs⟩
  · rintro ⟨c, e, hs⟩
    have h := G.nonempty_of_pair (L := L) c
    exact ⟨h, _, ⟨c, rfl⟩, e.trans (L.arrow_coupon c).symm,
      (G.isSameCoupon_square hL h c).trans hs⟩

end CapProjection

end DefectTQFT.FRS

end
