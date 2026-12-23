/-
The graph of the keychain in `S² × S¹`: the images of the three loops.
-/
import Canon.CGP.Sphere
import Canon.Lemmas.CGP.Keychain.Circles
import Canon.Lemmas.CGP.Keychain.Instance
import Canon.Lemmas.CGP.Keychain.LoopImage
import Canon.Lemmas.Manifold.SphereCurve

/-!
# The graph of the keychain in `S² × S¹`

The surgery map carries the loops over the top, the left and the right pole onto the circles over
the marked points of `Ŝ_k`, with the signs, framings and colours of the points.

## Main results

* `CGP.Keychain.figure_drawing_loops`: the figure of the graph of the loops.
* `CGP.Keychain.support_drawing_loops`: its points.
* `CGP.Keychain.figure_loopsKeychain`, `CGP.Keychain.support_loopsKeychain`: the same for the
  graph of the closed keychain.

This file contains lemmas and the auxiliary objects they are about.
-/

open Set Filter RibbonGraphB BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

namespace Keychain

open QuantumGroup.UnrolledSl2 Manifold3.UnknotSurgery Knot.SphereTube

variable {r : ℕ} [NeZero r]

variable (r) in
/-- The marked points of `Ŝ_k` over which the three loops go: top, left, right. -/
def loopMark (k : ℤ) : Fin 3 → MarkedPoint r ((ClosedOrientedManifold.sphere 2)) :=
  ![sphereTopMark r k, sphereLeftMark r, sphereRightMark r]

/-- The three points are the marked points of `Ŝ_k`, for `k ≠ 0`. -/
theorem range_loopMark {k : ℤ} (hk : k ≠ 0) : range (loopMark r k) = (sphere r k).marks := by
  ext p
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    exacts [Or.inr ⟨hk, rfl⟩, Or.inl (Or.inl rfl), Or.inl (Or.inr rfl)]
  · rintro ((rfl | rfl) | ⟨-, rfl⟩)
    exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩]

/-- The colours of the loops are those of the marked points of `Ŝ_k`. -/
theorem tail_loopColours (k : ℤ) (U : WeightModuleB r) (j : Fin 3) :
    Fin.tail (α := fun _ : Fin 4 => WeightModuleB r) (loopColours r k U) j =
      (loopMark r k j).colour := by
  fin_cases j <;>
    simp [Fin.tail, loopColours, loopMark, sphereTopMark, sphereLeftMark, sphereRightMark,
      sphereMark]

/-- The image `F (ρ / 2 · e^{2πiθ})` of the circle of slope `ρ` in the half-plane of parameter
`θ`, on the sphere. -/
def slopeArc (θ ρ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  frontPoint (((ρ / 2 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))

theorem mdifferentiableAt_slopeArc (θ ρ : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (slopeArc θ) ρ :=
  ((contMDiff_frontPoint.mdifferentiable (by simp)) _).comp ρ
    (((Complex.ofRealCLM.differentiable.comp
      (differentiable_id.div_const 2)).mul_const _) ρ).mdifferentiableAt

theorem coe_slopeArc (θ ρ : ℝ) :
    (slopeArc θ ρ : EuclideanSpace ℝ (Fin 3)) =
      !₂[ρ / (1 + ρ ^ 2 / 4) * Real.cos (2 * Real.pi * θ), (ρ ^ 2 / 4 - 1) / (1 + ρ ^ 2 / 4),
        ρ / (1 + ρ ^ 2 / 4) * Real.sin (2 * Real.pi * θ)] := by
  set ζ : ℂ := ((ρ / 2 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) with hζ
  have hre : ζ.re = ρ / 2 * Real.cos (2 * Real.pi * θ) := by
    rw [hζ, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : ζ.im = ρ / 2 * Real.sin (2 * Real.pi * θ) := by
    rw [hζ, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hn : Complex.normSq ζ = ρ ^ 2 / 4 := by
    rw [Complex.normSq_apply, hre, him]
    linear_combination (ρ ^ 2 / 4) * Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
  show frontVector ζ = _
  ext i
  fin_cases i <;>
    simp [frontVector_apply_zero, frontVector_apply_one, frontVector_apply_two, hn, hre, him] <;>
    ring

/-- At slope `2` the arc crosses the great circle `y = 0` upwards in `y` with velocity `1 / 2`. -/
theorem spaceVector_mfderiv_slopeArc (θ : ℝ) :
    spaceVector (slopeArc θ 2) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (slopeArc θ) 2 1) =
      (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  have hd : HasDerivAt (fun ρ => (slopeArc θ ρ : EuclideanSpace ℝ (Fin 3)))
      ((1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 := by
    have he : ∀ ρ, (slopeArc θ ρ : EuclideanSpace ℝ (Fin 3)) =
        (ρ / (1 + ρ ^ 2 / 4)) •
            !₂[Real.cos (2 * Real.pi * θ), 0, Real.sin (2 * Real.pi * θ)] +
          ((ρ ^ 2 / 4 - 1) / (1 + ρ ^ 2 / 4)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :=
      fun ρ => by
        rw [coe_slopeArc]
        ext i
        fin_cases i <;> simp
    simp only [he]
    have hden : HasDerivAt (fun ρ : ℝ => 1 + ρ ^ 2 / 4) 1 2 := by
      refine ((((hasDerivAt_id (2 : ℝ)).pow 2).div_const 4).const_add 1).congr_deriv ?_
      norm_num
    have h0 := (hasDerivAt_id (2 : ℝ)).div hden (by norm_num)
    have h1 := ((((hasDerivAt_id (2 : ℝ)).pow 2).div_const 4).sub_const 1).div hden (by norm_num)
    exact ((h0.smul_const _).add (h1.smul_const _)).congr_deriv (by norm_num)
  have h := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
    (Manifold.mfderiv_coe_sphere_comp (m := 2) (mdifferentiableAt_slopeArc θ 2))
  rw [hd.hasFDerivAt.fderiv] at h
  exact h.symm.trans (one_smul ℝ _)

/-- The velocity of the arc at a point of the great circle, against a vector `w` there with image
`(0, 1, 0)`. -/
theorem mfderiv_slopeArc (θ : ℝ) {x : ((ClosedOrientedManifold.sphere 2)).carrier} (hx : slopeArc θ
    2 = x)
    {w : EuclideanSpace ℝ (Fin 2)}
    (hw : spaceVector x w = EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (slopeArc θ) 2 1 = ((-(1 / 2) : ℝ) • -w : EuclideanSpace ℝ (Fin 2)) := by
  subst hx
  have key : ∀ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (a : EuclideanSpace ℝ (Fin 2)) (e : EuclideanSpace ℝ (Fin 3)), Function.Injective L →
      L a = (1 / 2 : ℝ) • e → L w = e → a = (-(1 / 2) : ℝ) • -w := fun L a e hL ha he =>
    hL (by rw [ha, neg_smul_neg, map_smul, he])
  exact key _ _ _ (spaceVector_injective _) (spaceVector_mfderiv_slopeArc θ) hw

theorem slopeArc_loopAngle (k : ℤ) (j : Fin 3) :
    slopeArc (loopAngle j) 2 = (loopMark r k j).pt := by
  have h4 : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have h2 : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  apply Subtype.ext
  rw [coe_slopeArc]
  fin_cases j <;>
    refine PiLp.ext fun i => ?_ <;>
    fin_cases i <;>
    simp [loopAngle, loopMark, sphereTopMark, sphereLeftMark, sphereRightMark, sphereMark,
      topPole, leftPole, rightPole] <;>
    norm_num [h4, h2]

omit [NeZero r] in
/-- The circle over a marked point, in the parameter of the angle. -/
theorem setOf_angleCircle_eq' (p : MarkedPoint r ((ClosedOrientedManifold.sphere 2)))
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x = p.pt) {ε : ℝ}
    (hε : 0 < ε * if p.positive then 1 else -1) (v : TangentSpace (𝓡 2) x)
    (hv : (v : EuclideanSpace ℝ (Fin 2)) = -(p.vec : EuclideanSpace ℝ (Fin 2))) :
    {z : Σ y : Space, TangentSpace (𝓡∂ 3) y × TangentSpace (𝓡∂ 3) y × WeightModuleB r |
      ∃ t, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ, z = ⟨ofProd (x, Circle.exp t),
        (a * ε) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => ofProd (x, Circle.exp t)) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ 3) (fun y => ofProd (y, Circle.exp t)) x v +
          e • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => ofProd (x, Circle.exp t)) t 1, p.colour⟩} =
      {z | ∃ s, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = circlePoint p s a b c} := by
  subst hx
  obtain rfl : v = -p.vec := hv
  exact setOf_angleCircle_eq p hε

/-- The points of the loops are off the round link. -/
theorem sphereChart_slopePoint_mem_complement {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 4) (θ u : ℝ) :
    sphereChart (slopePoint θ ρ u) ∈ roundLink.complement := by
  obtain ⟨k, hk, hz, hw⟩ := roundChart_slope hρ θ u
  have hr : roundSimilarity (sphereChart (slopePoint θ ρ u)) = roundChart (slopePoint θ ρ u) :=
    roundSimilarity_stereoInv _
  rw [← straighten_mem_complement_iff, mem_complement_greatCircle,
    straighten_eq_roundSimilarity, hr]
  · simp only [slopePoint, meridionalPoint]
    rw [hw]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hk.ne') (Complex.exp_ne_zero _)
  · rw [hr]
    simp only [slopePoint, meridionalPoint]
    rw [hz, hw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hk.le]
    nlinarith

/-- A loop goes onto the circle over its marked point. -/
theorem image_loop (k : ℤ) (j : Fin 3) :
    (Figure.image (𝓡∂ 3) (surgeryMap ∘ sphereChart)
        (curveFigure (loops.curve j.succ) (loops.normal j.succ) 1 (loopMark r k j).colour)).1 =
      {z | ∃ s, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = circlePoint (loopMark r k j) s a b c} := by
  have hx := slopeArc_loopAngle (r := r) k j
  have hw : spaceVector (loopMark r k j).pt (loopMark r k j).vec =
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    fin_cases j <;> exact spaceVector_sphereTangent (loopMark r k _).pt _ (inner_single_one
      (by simp [loopMark, sphereTopMark, sphereLeftMark, sphereRightMark, sphereMark, topPole,
        leftPole, rightPole]))
  have hε : 0 < (loopSense j * 1) * if (loopMark r k j).positive then 1 else -1 := by
    fin_cases j <;> simp [loopSense, loopMark, sphereTopMark, sphereLeftMark, sphereRightMark,
      sphereMark]
  refine (image_slopeLoop (ρ := fun _ => (2 : ℝ)) (A := slopeArc (loopAngle j)) (η := 1)
    (c' := 0) (l := -(1 / 2))
    (v := (-(loopMark r k j).vec : EuclideanSpace ℝ (Fin 2)))
    (surgeryMap ∘ sphereChart) j _ one_ne_zero (mdifferentiableAt_slopeArc _ _)
    (mfderiv_slopeArc _ hx hw) (fun _ => by norm_num) (fun u => ?_) (fun u => ?_)).trans
      (setOf_angleCircle_eq' _ hx hε _ rfl)
  · exact (contMDiffAt_comp_sphereChart isSurgeryMap_surgeryMap
      (sphereChart_slopePoint_mem_complement two_pos (by norm_num) _ u)).1.mdifferentiableAt
        (by simp)
  · filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) < 4 by norm_num)]
      with ρ hρ
    rw [one_mul, add_zero]
    exact surgeryMap_sphereChart_slope hρ.1 hρ.2.le (loopAngle j) u

variable {k : ℤ} (hk : k ≠ 0) (U : WeightModuleB r)
include hk

/-- **The figure of the graph of the loops**: the circles over the marked points of `Ŝ_k`. -/
theorem figure_drawing_loops :
    (drawing isSurgeryMap_surgeryMap loops.isLoopSystem (loopColours r k U)
        (isAnnulusOf_loops _)).graph.figure = (circlesFigure r k univ, ∅) := by
  rw [InManifold.Drawing.figure_graph]
  show Figure.image (𝓡∂ 3) (surgeryMap ∘ sphereChart)
    (Diagram.ofLoops loops.isLoopSystem.tail (Fin.tail (loopColours r k U))).figure = _
  rw [Diagram.figure_ofLoops, circlesFigure_univ_eq_iUnion k (loopMark r k)
    (range_loopMark hk)]
  refine Prod.ext ?_ ?_
  · show _ '' (⋃ j, _) = _
    rw [image_iUnion]
    refine iUnion_congr fun j => ?_
    rw [tail_loopColours]
    exact image_loop k j
  · refine eq_empty_of_forall_notMem ?_
    rintro w ⟨w₀, hw₀, -⟩
    exact hw₀

/-- **The points of the graph of the loops.** -/
theorem support_drawing_loops :
    (drawing isSurgeryMap_surgeryMap loops.isLoopSystem (loopColours r k U)
        (isAnnulusOf_loops _)).graph.support = circlesSupport r k := by
  rw [InManifold.Drawing.support_graph]
  show (surgeryMap ∘ sphereChart) ''
    (Diagram.ofLoops loops.isLoopSystem.tail (Fin.tail (loopColours r k U))).support = _
  have hval : ∀ j s, (surgeryMap ∘ sphereChart) (loops.curve j.succ s) =
      ofProd ((loopMark r k j).pt, Circle.exp (2 * Real.pi * (loopSense j * s + 0))) :=
    fun j s => by
    rw [← slopeArc_loopAngle k j, show loops.curve j.succ s =
      slopePoint (loopAngle j) 2 (2 * Real.pi * (loopSense j * s + 0)) from
        meridionalLoop_eq_slopePoint two_pos _ _ _ _]
    exact surgeryMap_sphereChart_slope two_pos (by norm_num) _ _
  have hsupp : (Diagram.ofLoops loops.isLoopSystem.tail (Fin.tail (loopColours r k U))).support =
      ⋃ j : Fin 3, loops.curve j.succ '' Icc 0 1 :=
    union_eq_left.2 (iUnion_subset fun c => c.elim0)
  rw [hsupp]
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨j, s, -, rfl⟩ := mem_iUnion.1 hq
    show _ ∈ MarkedPoint.pt '' (sphere r k).marks
    rw [hval, ofProd.symm_apply_apply]
    exact ⟨_, range_loopMark (r := r) hk ▸ mem_range_self j, rfl⟩
  · rintro ⟨p, hp, hpy⟩
    rw [← range_loopMark hk] at hp
    obtain ⟨j, rfl⟩ := hp
    obtain ⟨t, ht⟩ : ∃ t, Circle.exp t = (ofProd.symm y).2 := ⟨_, Circle.exp_arg _⟩
    have hne : loopSense j ≠ 0 := by fin_cases j <;> norm_num [loopSense]
    set s := t / (2 * Real.pi) / loopSense j with hs
    obtain ⟨s', hs', e⟩ := loops.isLoopSystem.exists_mem_Icc j.succ s
    refine ⟨_, mem_iUnion.2 ⟨j, s', hs', e⟩, ?_⟩
    rw [hval, hpy, add_zero, hs, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ (by positivity), ht]
    exact (congrArg ofProd Prod.mk.eta).trans (ofProd.apply_symm_apply y)

omit U in
/-- **The figure of the closed keychain** of the loops. -/
theorem figure_loopsKeychain (hr : Odd r) (a : ℂ) (n : ℤ) :
    (loopsKeychain hr k a n).graph.figure =
      ((circlesFigure r k univ, ∅) : ManifoldFigure r Space) := by
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier := inferInstance
  set P := drawing isSurgeryMap_surgeryMap loops.isLoopSystem
    (loopColours r k (typicalModule r 0)) (isAnnulusOf_loops _) with hP
  have hne : P.nhd.Nonempty := ⟨loops.curve (Fin.succ 0) 0, P.support_subset_nhd
    (Or.inl (mem_iUnion.2 ⟨(0 : Fin 3), mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)⟩))⟩
  have hc : P.diagram.figure.2 = ∅ :=
    congrArg Prod.snd (Diagram.figure_ofLoops loops.isLoopSystem.tail _)
  refine (CobordismGraph.figure_ofDrawing (BordismB.ofClosed Space orientation) P hne).trans
    (Prod.ext ((congrArg Prod.fst (figure_drawing_loops hk (typicalModule r 0)) :)) ?_)
  exact image_eq_empty.2 hc

omit U in
/-- **The points of the closed keychain** of the loops. -/
theorem support_loopsKeychain (hr : Odd r) (a : ℂ) (n : ℤ) :
    (loopsKeychain hr k a n).graph.support = circlesSupport r k := by
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier := inferInstance
  exact (CobordismGraph.support_ofDrawing (BordismB.ofClosed Space orientation) _).trans
    (support_drawing_loops hk (typicalModule r 0))

end Keychain

end CGP

end
