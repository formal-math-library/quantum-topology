/-
The area of the curves in the flat part is a multiple of their winding number.
-/
import Canon.Lemmas.BareCurves.BoundaryTurns
import Canon.Lemmas.BareCurves.Brane.Parameter
import Canon.Lemmas.BareCurves.Path.FlatEmbedding
import Canon.Lemmas.BareCurves.SpaceTube
import Canon.Lemmas.Knot.RectSurface.Framed.Angle
import Canon.Lemmas.FurtherProofs.SkeinCount.Degree
import Canon.Lemmas.SkeinCount.Bands.Loops

/-!
# The area of the curves in the flat part

The symplectic form of the cotangent bundle is `d (y dx)`.  On the shifted conormal of a knot, with
a suitable parameter of the knot, `y dx` is a multiple of the differential of the parameter.

## Main results

* `BareCurves.exists_contDiff_parameter`: smooth curves on a knot have a smooth parameter.
* `BareCurves.integral_phaseForm_eq_sum`: the area is an integral along the boundary.
* `BareCurves.IsFlatConormal.sum_integral_eq`: this is a multiple of the winding number.
* `BareCurves.IsFlatConormal.integral_phaseForm`: so is the area.
-/

open AlgebraicTopology KnotContact Manifold Set SkeinCount
open Homfly (Annulus.region)
open FurtherProofs.OoguriVafa
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space}

/-- A smooth curve on a knot has a smooth parameter. -/
theorem exists_contDiff_parameter (h : IsSpaceFrame K N N') {x : ℝ → Space} (hx : ContDiff ℝ ∞ x)
    (hK : ∀ t, x t ∈ range (K 0)) : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ ∀ t, K 0 (s t) = x t := by
  -- the angle is a smooth function near the knot
  obtain ⟨δ, hδ, h1, h2⟩ := exists_tube_radius h
  let χ : ContDiffBump (0 : Fin 2 → ℝ) := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  obtain ⟨Θ, hΘ, hΘG, -⟩ := exists_contDiff_of_tube h (by linarith : δ / 2 < δ)
    (fun q hq => (h1 q hq).ne') h2 (G := fun q => (χ q.2 : ℂ) * Complex.exp (q.1 * Complex.I))
    (e := 0) (fun q _ => ((Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp contDiff_snd)).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp).contDiffAt)
    (fun t k x => by
      have h3 : ((t + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          t * Complex.I + k * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]) fun q hq _ => by
      rw [χ.zero_of_le_dist (by simpa using hq.le), Complex.ofReal_zero, zero_mul]
  have hΘK (t : ℝ) : Θ (K 0 t) = Complex.exp (t * Complex.I) := by
    have h3 := hΘG (t, 0) (by simpa using hδ)
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)] at h3
    simpa [tubeBase] using h3
  choose s₀ hs₀ using hK
  have hf (t : ℝ) : Θ (x t) = Complex.exp (s₀ t * Complex.I) := by rw [← hs₀, hΘK]
  obtain ⟨s, hs, hse⟩ := Knot.SpineModel.Framing.exists_contDiff_angle (hΘ.comp hx) fun t => by
    rw [Function.comp_apply, hf]
    exact Complex.exp_ne_zero _
  refine ⟨s, hs, fun t => ?_⟩
  have h3 := hse t
  rw [Function.comp_apply, hf, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul,
    Complex.exp_eq_exp_iff_exists_int] at h3
  obtain ⟨k, hk⟩ := h3
  have h4 : s₀ t = s t + k * (2 * Real.pi) := by
    have h5 : (s₀ t : ℂ) = s t + k * (2 * Real.pi) :=
      mul_right_cancel₀ Complex.I_ne_zero (hk.trans (by ring))
    exact_mod_cast h5
  rw [← hs₀, h4, (K.periodic 0).int_mul]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- The integral of the form is an integral along the boundary. -/
theorem integral_phaseForm_eq_sum {v : S → Phase} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ v) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ) :
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
      (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Phase) v fun _ => phaseForm) =
        ∑ k, ∫ t in (0 : ℝ)..1, ⟪(v (γ k t)).2, deriv (fun t => (v (γ k t)).1) t⟫ := by
  let F : Phase →L[ℝ] Phase →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ Phase Space ℝ).flip
    (.fst ℝ Space Space) |>.comp ((innerSL ℝ).comp (.snd ℝ Space Space))
  have hF (q w : Phase) : F q w = ⟪q.2, w.1⟫ := rfl
  obtain ⟨a, ha, hav, had⟩ := exists_oneForm hv (F.contDiff.contMDiff.comp hv)
  have h1 (j p) : partialDeriv (F ∘ v) j p = F (partialDeriv v j p) := by
    have h2 := partialDeriv_comp_fderiv (A := F) (f := v) (p := p) F.differentiableAt
      (hv.mdifferentiableAt (by simp)) j
    rwa [F.fderiv] at h2
  refine (integral_congr_density ?_ ha.extDeriv.continuousInCharts fun p => ?_).trans
    ((integral_extDeriv_eq_sum hγ ha).trans ?_)
  · exact ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero
      phase).1.pullback hv).continuousInCharts
  · rw [had, h1, h1, hF, hF]
    refine Eq.trans (congrArg phaseForm (funext fun j => ?_))
      (phaseForm_apply (partialDeriv v 1 p) (partialDeriv v 0 p))
    fin_cases j <;> rfl
  · refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun t _ => ?_
    have h2 : DifferentiableAt ℝ (fun t => v (γ k t)) t :=
      (contMDiff_iff_contDiff.1 (hv.comp (hγ.1 k).1)).differentiable (by simp) t
    have h3 : deriv (fun t => (v (γ k t)).1) t = (deriv (fun t => v (γ k t)) t).1 :=
      ((ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt t h2.hasDerivAt).deriv
    refine (congrArg (_ * ·) (hav (γ k t) 1)).trans (Eq.symm ?_)
    rw [h3, deriv_comp_loop_eq_smul hγ hv, Prod.smul_fst, real_inner_smul_right]
    rfl

variable {R h : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] {e : X → Coord} {i : thickening Annulus.region → X}

/-- The integral of `y dx` along the boundary is a multiple of the winding number. -/
theorem IsFlatConormal.sum_integral_eq (hK : IsFlatConormal E K b g N N' R h e i) {φ : ℝ → ℝ}
    {K₁ : SpaceKnot} {β : ℝ} (hφ : IsParameter K b φ K₁ β)
    {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
    (hd : IsDegree e i d) {u : S → X} {A} (hA : HasClass (range i) u A) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ) {q : Fin n → ℝ → Phase}
    (hq : ∀ k, ContDiff ℝ ∞ (q k))
    (hu : ∀ k t, (q k t).2 ≠ 0 ∧ e (u (γ k t)) = flatPoint (q k t)) :
    ∑ k, ∫ t in (0 : ℝ)..1, ⟪(q k t).2, deriv (fun t => (q k t).1) t⟫ =
      (d A).1 * (2 * Real.pi * β) := by
  obtain ⟨H, hH⟩ := exists_torusHomotopyEquiv hK.isClosedEmbedding.isEmbedding
  obtain ⟨-, hL, -⟩ := hasClass_iff.1 hA
  choose m hm using fun k t => hL ((hγ.1 k).2 t).2.1
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin n → ℝ → ℝ, θ = fun k t => (torusCoord 0 (m k t)).1 := ⟨_, rfl⟩
  -- the boundary runs on the shifted conormal
  have hqm (k t) : q k t = conormalPoint K b g N N' 0 0 0 (torusCoord 0 (m k t)) := by
    refine injOn_flatPoint (hu _ _).1 (fun h0 => ?_)
      ((hu _ _).2.symm.trans ((congrArg e (hm k t).symm).trans (hK.apply_eq _)))
    have h1 := (inner_conormalPoint_zero hK.toIsConormalFrame (torusCoord 0 (m k t))).2.2
    rw [h0, inner_zero_left] at h1
    exact (hK.shift_pos _).1.ne h1
  have hq1 (k t) : K 0 (θ k t) = (q k t).1 := by
    rw [hqm, hθ]
    simp [conormalPoint]
  have hq2 (k t) : ⟪(q k t).2, deriv (K 0) (θ k t)⟫ = b (θ k t) := by
    rw [hqm, hθ]
    exact (inner_conormalPoint_zero hK.toIsConormalFrame _).2.2
  have hqβ (k t) : q k t ∈ knotConormal K₁ fun _ => β :=
    hφ.knotConormal_eq.ge ⟨θ k t, hq1 k t, hq2 k t⟩
  -- its parameter
  choose s hs hsK using fun k => exists_contDiff_parameter (hφ.isSpaceFrame hK.toIsSpaceFrame)
    (contDiff_fst.comp (hq k)) fun t => (hqβ k t).imp fun _ => And.left
  have hK₁ : Function.Periodic (deriv (K₁ 0)) (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const, funext (K₁.periodic 0)]
  have hβ (k t) : ⟪(q k t).2, deriv (K₁ 0) (s k t)⟫ = β := by
    obtain ⟨t', h1, h2⟩ := hqβ k t
    obtain ⟨-, j, hj⟩ := K₁.injective ((hsK k t).trans h1.symm)
    rw [eq_add_of_sub_eq' hj, hK₁.int_mul, h2]
  have hint (k) : ∫ t in (0 : ℝ)..1, ⟪(q k t).2, deriv (fun t => (q k t).1) t⟫ =
      β * (s k 1 - s k 0) := by
    have hd' : Differentiable ℝ (s k) := (hs k).differentiable (by simp)
    have h1 (t) : ⟪(q k t).2, deriv (fun t => (q k t).1) t⟫ = β * deriv (s k) t := by
      have h2 := ((K₁.contDiff 0).differentiable (by simp) (s k t)).hasDerivAt.scomp t
        (hd' t).hasDerivAt
      have h3 : (fun t => (q k t).1) = K₁ 0 ∘ s k := funext fun t => (hsK k t).symm
      rw [h3, h2.deriv, real_inner_smul_right, hβ, mul_comm]
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hd' t) (((hs k).continuous_deriv (by simp)).intervalIntegrable _ _)]
  have hφp : Function.Periodic (fun t => φ t - t) (2 * Real.pi) := fun t => by
    simp [hφ.add_period]
  have hφs (k) : φ (s k 1) - φ (s k 0) = s k 1 - s k 0 := by
    have h1 : γ k 1 = γ k 0 := by simpa using ((hγ.1 k).2 0).1
    have h2 : q k 1 = q k 0 := injOn_flatPoint (hu _ _).1 (hu _ _).1
      ((hu _ _).2.symm.trans ((congrArg (fun p => e (u p)) h1).trans (hu _ _).2))
    obtain ⟨-, j, hj⟩ := K₁.injective ((hsK k 1).trans ((congrArg Prod.fst h2).trans
      (hsK k 0).symm))
    have h3 : φ (s k 1) - s k 1 = φ (s k 0) - s k 0 := by
      rw [eq_add_of_sub_eq' hj]
      exact hφp.int_mul j (s k 0)
    linarith
  have h1 := hA.turn_boundary (fun k => ⟨(hγ.1 k).1, fun t => ((hγ.1 k).2 t).1⟩)
    (fun k t => ((hγ.1 k).2 t).2) hγ.2 H.toFun (g := fun k t => φ (s k t))
    (fun k => hφ.contDiff.continuous.comp (hs k).continuous) fun k t ht => by
      refine Circle.ext ((Circle.coe_exp _).trans ?_)
      have h1 := (hH (m k t)).symm.trans
        (congrArg (fun q => (H.toFun q : ℂ)) (Subtype.ext (hm k t) : _ = ⟨u (γ k t), ht⟩))
      have h2 : (torusPoint (torusCoord 0 (m k t)) : EuclideanSpace ℝ (Fin 3)) = m k t :=
        congrArg Subtype.val (torusPoint_torusCoord 0 _)
      have h3 := norm_shadow_torusPoint (torusCoord 0 (m k t))
      have h4 := shadow_torusPoint (torusCoord 0 (m k t))
      have h5 : (0 : ℝ) < 1 + Real.sigmoid (torusCoord 0 (m k t)).2.im :=
        add_pos one_pos (Real.sigmoid_pos _)
      rw [h2] at h3 h4
      rw [← h1, h3, h4, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 h5.ne')]
      obtain ⟨-, j, hj⟩ := K.injective ((hφ.apply_eq _).symm.trans ((hsK k t).trans (hq1 k t).symm))
      rw [eq_add_of_sub_eq' hj, hθ, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨j, ?_⟩
      push_cast
      ring
  rw [hd.turn_boundary hH,
    Finset.sum_congr rfl fun k _ => hφs k] at h1
  rw [Finset.sum_congr rfl fun k _ => hint k, ← Finset.mul_sum, ← h1]
  ring

/-- The area is a multiple of the winding number. -/
theorem IsFlatConormal.integral_phaseForm (hK : IsFlatConormal E K b g N N' R h e i) {φ : ℝ → ℝ}
    {K₁ : SpaceKnot} {β : ℝ} (hφ : IsParameter K b φ K₁ β)
    {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
    (hd : IsDegree e i d) {u : S → X} {v : S → Phase}
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ v) {A} (hA : HasClass (range i) u A)
    (hu : ∀ p, (v p).2 ≠ 0 ∧ e (u p) = flatPoint (v p)) :
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
      (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Phase) v fun _ => phaseForm) = (d A).1 * (2 * Real.pi * β) := by
  obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
    (BorderedRiemannSurface.orientation S) fun _ => rfl
  exact (integral_phaseForm_eq_sum hv hγ).trans (hK.sum_integral_eq hφ hd hA hγ
    (fun k => contMDiff_iff_contDiff.1 (hv.comp (hγ.1 k).1)) fun k t => hu (γ k t))

end BareCurves
