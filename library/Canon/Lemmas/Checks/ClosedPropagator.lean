/-
On a closed three-manifold there is no propagator.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold.SolidAngle
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.DiagonalLimit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# There is no propagator on a closed manifold

The propagators of `Manifold.IsPropagator` are forms on pairs of points that avoid a point at
infinity. On all pairs of distinct points of a closed manifold no closed two-form restricts to the
normalised area form on the sphere of rays at a point: by Stokes' theorem its integral over the
sphere would be zero, since small spheres bound the complement of a ball.

The proof applies Stokes' theorem to the form in the second point, cut off near the first. The
derivative of the result is the product of a radial one-form with the form, and near the first
point this product has one sign.

* `Checks.ClosedPropagator.not_hasBoundaryValue`: the theorem.
-/

open Set Filter Metric Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.ClosedPropagator

open Manifold

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The product of the linear form of `u` and a two-form, on three vectors. -/
def radialWedge (u : E₃) (β : E₃ → E₃ → ℝ) (w : Fin 3 → E₃) : ℝ :=
  ⟪u, w 0⟫ * β (w 1) (w 2) - ⟪u, w 1⟫ * β (w 0) (w 2) + ⟪u, w 2⟫ * β (w 0) (w 1)

/-- The determinant of three vectors. -/
def columnDet (a b c : E₃) : ℝ :=
  Matrix.det (!![a 0, b 0, c 0; a 1, b 1, c 1; a 2, b 2, c 2] : Matrix (Fin 3) (Fin 3) ℝ)

/-- A linear map multiplies the determinant by its own. -/
theorem columnDet_map (A : E₃ →L[ℝ] E₃) (a b c : E₃) :
    columnDet (A a) (A b) (A c) = columnDet (A (EuclideanSpace.single 0 1))
      (A (EuclideanSpace.single 1 1)) (A (EuclideanSpace.single 2 1)) * columnDet a b c := by
  have h : ∀ v : E₃, A v = v 0 • A (EuclideanSpace.single 0 1) +
      v 1 • A (EuclideanSpace.single 1 1) + v 2 • A (EuclideanSpace.single 2 1) := by
    intro v
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [h a, h b, h c]
  unfold columnDet
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The determinant of a basis is not zero. -/
theorem columnDet_ne_zero (b : Basis (Fin 3) ℝ E₃) : columnDet (b 0) (b 1) (b 2) ≠ 0 := by
  have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det b).ne_zero
  rw [Basis.det_apply] at h
  refine ne_of_eq_of_ne (congrArg Matrix.det ?_) h
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The product of the form of `u` and the solid angle pulled back by a linear map, at `u`. -/
theorem radialWedge_solidAngle (A : E₃ →L[ℝ] E₃) (u : E₃) (w : Fin 3 → E₃) :
    radialWedge u (fun a b => solidAngleForm (A u) ![A a, A b]) w =
      (4 * Real.pi * ‖A u‖ ^ 3)⁻¹ * ‖u‖ ^ 2 * (columnDet (A (EuclideanSpace.single 0 1))
        (A (EuclideanSpace.single 1 1)) (A (EuclideanSpace.single 2 1)) *
          columnDet (w 0) (w 1) (w 2)) := by
  have h : ∀ a b : E₃, solidAngleForm (A u) ![A a, A b] =
      (4 * Real.pi * ‖A u‖ ^ 3)⁻¹ * columnDet (A u) (A a) (A b) := fun a b =>
    SolidAngle.apply_eq_det _ _ _
  unfold radialWedge
  simp only [h]
  rw [columnDet_map A u (w 1) (w 2), columnDet_map A u (w 0) (w 2), columnDet_map A u (w 0) (w 1)]
  have h2 : ⟪u, w 0⟫ * columnDet u (w 1) (w 2) - ⟪u, w 1⟫ * columnDet u (w 0) (w 2) +
      ⟪u, w 2⟫ * columnDet u (w 0) (w 1) = ‖u‖ ^ 2 * columnDet (w 0) (w 1) (w 2) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [columnDet, PiLp.inner_apply, Fin.sum_univ_three, Matrix.det_fin_three]
    simp
    ring
  linear_combination (4 * Real.pi * ‖A u‖ ^ 3)⁻¹ * columnDet (A (EuclideanSpace.single 0 1))
        (A (EuclideanSpace.single 1 1)) (A (EuclideanSpace.single 2 1)) * h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {x₀ : M}

/-- The form `η` at the pairs with first point `x₀`, as a form in the second point. -/
def slice (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (x₀ : M) :
    (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ :=
  pullback (𝓡 3) ((𝓡 3).prod (𝓡 3)) (fun y => (x₀, y)) η

/-- In polar coordinates about `x₀` the slice extends to the sphere of rays at `x₀`, and there it is
the solid angle of the direction in the frame. -/
theorem exists_sliceExtension
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ)
    (hb : HasBoundaryValue η
      (fun q => ((extChartAt (𝓡 3) x₀).symm (polarMap q).1,
        (extChartAt (𝓡 3) x₀).symm (polarMap q).2)) (polarDomain x₀)
      (fun _ : Fin 1 => (ContinuousLinearMap.fst ℝ ℝ E₃).comp
        (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) fun q => framedDirection x₀ τ (q.1, q.2.2)) :
    ∃ F : ℝ × E₃ → E₃ [⋀^Fin 2]→L[ℝ] ℝ,
      ContinuousOn F {p | 0 ≤ p.1 ∧ p.2 ≠ 0 ∧
        extChartAt (𝓡 3) x₀ x₀ + p.1 • p.2 ∈ (extChartAt (𝓡 3) x₀).target} ∧
      (∀ (t : ℝ) (u a b : E₃), 0 < t → u ≠ 0 →
        extChartAt (𝓡 3) x₀ x₀ + t • u ∈ (extChartAt (𝓡 3) x₀).target →
        F (t, u) ![a, b] = t ^ 2 * slice η x₀ ((extChartAt (𝓡 3) x₀).symm
          (extChartAt (𝓡 3) x₀ x₀ + t • u))
            ![mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm (extChartAt (𝓡 3) x₀ x₀ + t • u) a,
              mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm
                (extChartAt (𝓡 3) x₀ x₀ + t • u) b]) ∧
      ∀ u a b : E₃, u ≠ 0 → F (0, u) ![a, b] = solidAngleForm (frameCoordinates τ x₀ u)
        ![frameCoordinates τ x₀ a, frameCoordinates τ x₀ b] := by
  obtain ⟨F, hF, hint, hface⟩ := hb
  set z₀ := extChartAt (𝓡 3) x₀ x₀ with hz₀
  set ψ := (extChartAt (𝓡 3) x₀).symm with hψ
  have hψ₀ : ψ z₀ = x₀ := extChartAt_to_inv x₀
  let L : E₃ →L[ℝ] E₃ × ℝ × E₃ :=
    (ContinuousLinearMap.inr ℝ E₃ (ℝ × E₃)).comp (ContinuousLinearMap.inr ℝ ℝ E₃)
  have hLa : ∀ a b : E₃, (⇑L ∘ ![a, b]) = ![(0, 0, a), (0, 0, b)] := by
    intro a b
    funext i
    fin_cases i <;> rfl
  refine ⟨fun p => (F (z₀, p.1, p.2)).compContinuousLinearMap L, ?_, fun t u a b ht hu hq => ?_,
    fun u a b hu => ?_⟩
  · refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM L).continuous.comp_continuousOn
      (hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun p hp => ?_))
    exact ⟨mem_extChartAt_target x₀, hp.2.2, hp.1, hp.2.1⟩
  · show F (z₀, t, u) (⇑L ∘ ![a, b]) = _
    have hdom : ((z₀, t, u) : E₃ × ℝ × E₃) ∈ polarDomain x₀ :=
      ⟨mem_extChartAt_target x₀, hq, ht.le, hu⟩
    rw [hint _ hdom fun _ => ht]
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (z₀ + t • u) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hq)).mdifferentiableAt (by simp)
    have hd₀ : MDifferentiableAt (𝓡 3) (𝓡 3) ψ z₀ :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))).mdifferentiableAt
          (by simp)
    set q : E₃ × ℝ × E₃ := (z₀, t, u) with hqdef
    have hp1 : HasFDerivAt (fun q : E₃ × ℝ × E₃ => (polarMap q).1)
        (ContinuousLinearMap.fst ℝ E₃ (ℝ × E₃)) q := hasFDerivAt_fst
    have hp2 : HasFDerivAt (fun q : E₃ × ℝ × E₃ => (polarMap q).2)
        (ContinuousLinearMap.fst ℝ E₃ (ℝ × E₃) +
          (q.2.1 • ((ContinuousLinearMap.snd ℝ ℝ E₃).comp (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) +
            ((ContinuousLinearMap.fst ℝ ℝ E₃).comp
              (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))).smulRight q.2.2)) q :=
      have h1 : HasFDerivAt (fun q : E₃ × ℝ × E₃ => q.2.1) ((ContinuousLinearMap.fst ℝ ℝ E₃).comp
          (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) q :=
        HasFDerivAt.comp (g := Prod.fst) q hasFDerivAt_fst hasFDerivAt_snd
      have h2 : HasFDerivAt (fun q : E₃ × ℝ × E₃ => q.2.2) ((ContinuousLinearMap.snd ℝ ℝ E₃).comp
          (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) q :=
        HasFDerivAt.comp (g := Prod.snd) q hasFDerivAt_snd hasFDerivAt_snd
      hasFDerivAt_fst.add (h1.smul h2)
    have hQ := (hd₀.hasMFDerivAt.comp q hp1.hasMFDerivAt).prodMk
      (hd.hasMFDerivAt.comp q hp2.hasMFDerivAt)
    have hQv : ∀ c : E₃, mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3))
        (fun q => (ψ (polarMap q).1, ψ (polarMap q).2)) q (0, 0, c) =
          ((0 : E₃), t • (mfderiv (𝓡 3) (𝓡 3) ψ (z₀ + t • u) c : E₃)) := by
      intro c
      refine (congrArg (fun T : E₃ × ℝ × E₃ →L[ℝ] E₃ × E₃ => T (0, 0, c)) hQ.mfderiv).trans ?_
      refine Prod.ext ?_ ?_
      · exact map_zero (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) ψ z₀)
      · show mfderiv (𝓡 3) (𝓡 3) ψ (z₀ + t • u) ((0 : E₃) + (t • c + (0 : ℝ) • u)) = _
        rw [zero_smul, add_zero, zero_add]
        exact map_smul (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) ψ (z₀ + t • u)) t c
    have hs : ∀ c : TangentSpace (𝓡 3) (ψ (z₀ + t • u)),
        mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3)) (fun y => (x₀, y)) (ψ (z₀ + t • u)) c =
          ((0 : E₃), (c : E₃)) := fun c =>
      congrArg (fun T : E₃ →L[ℝ] E₃ × E₃ => T c) (mfderiv_prod_right (x₀ := x₀))
    have hη : ∀ v : Fin 2 → E₃ × E₃, η (ψ z₀, ψ (z₀ + t • u)) v = η (x₀, ψ (z₀ + t • u)) v := by
      rw [hψ₀]
      exact fun _ => rfl
    refine (hη _).trans ?_
    have hv : (fun i => mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3))
        (fun q => (ψ (polarMap q).1, ψ (polarMap q).2)) q ((⇑L ∘ ![a, b]) i)) =
        fun i : Fin 2 => (fun _ : Fin 2 => t) i • ((0 : E₃),
          ((![mfderiv (𝓡 3) (𝓡 3) ψ (z₀ + t • u) a,
            mfderiv (𝓡 3) (𝓡 3) ψ (z₀ + t • u) b] : Fin 2 → E₃) i)) := by
      funext i
      rw [hLa]
      fin_cases i
      · exact (hQv a).trans (Prod.ext (smul_zero t).symm rfl)
      · exact (hQv b).trans (Prod.ext (smul_zero t).symm rfl)
    refine (congrArg (η (x₀, ψ (z₀ + t • u))) hv).trans ?_
    refine ((η (x₀, ψ (z₀ + t • u))).toAlternatingMap.map_smul_univ _ _).trans ?_
    rw [Fin.prod_univ_two, smul_eq_mul, ← pow_two]
    congr 1
    refine congrArg (η (x₀, ψ (z₀ + t • u))) (funext fun i => ?_)
    exact (hs _).symm
  · show F (z₀, 0, u) (⇑L ∘ ![a, b]) = _
    set q : E₃ × ℝ × E₃ := (z₀, 0, u) with hq
    have hpol : (polarMap q).2 = z₀ := by simp [polarMap, q]
    have hqm : q ∈ polarDomain x₀ :=
      ⟨mem_extChartAt_target x₀, by rw [hpol]; exact mem_extChartAt_target x₀, le_refl (0 : ℝ), hu⟩
    rw [hLa, hface 0 q hqm rfl (0, 0, a) (0, 0, b) rfl rfl]
    set G : E₃ × ℝ × E₃ → E₃ := fun q => framedDirection x₀ τ (q.1, q.2.2) with hG
    have hG' : DifferentiableAt ℝ G q :=
      ((contDiffAt_framedDirection isOpen_univ hτ x₀ (w := (z₀, u)) (mem_extChartAt_target x₀)
        (mem_univ _)).comp q (f := fun q : E₃ × ℝ × E₃ => (q.1, q.2.2))
          (contDiffAt_fst.prodMk (contDiffAt_snd.snd))).differentiableAt (by simp)
    have hlin : ∀ c : E₃, fderiv ℝ G q (0, 0, c) = frameCoordinates τ x₀ c := fun c => by
      have h1 : HasDerivAt (fun s : ℝ => q + s • ((0, 0, c) : E₃ × ℝ × E₃)) (0, 0, c) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, c) : E₃ × ℝ × E₃)).const_add q
      have h2 : HasDerivAt (fun s : ℝ => G (q + s • ((0, 0, c) : E₃ × ℝ × E₃)))
          (fderiv ℝ G q (0, 0, c)) 0 :=
        (hG'.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp))
      have h3 : (fun s : ℝ => G (q + s • ((0, 0, c) : E₃ × ℝ × E₃))) =
          fun s => frameCoordinates τ x₀ u + s • frameCoordinates τ x₀ c := by
        funext s
        rw [← map_smul, ← map_add, ← framedDirection_self]
        simp [G, q, z₀]
      rw [h3] at h2
      have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const (frameCoordinates τ x₀ c)).const_add
        (frameCoordinates τ x₀ u)
      simp only [id, one_smul] at h4
      exact h2.unique h4
    rw [hlin, hlin]
    show solidAngleForm (framedDirection x₀ τ (z₀, u)) _ = _
    rw [framedDirection_self]

/-- The derivative of the smooth transition function vanishes off the unit interval. -/
theorem deriv_smoothTransition_eq_zero {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) :
    deriv Real.smoothTransition s = 0 := by
  rcases hs with h | h
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by
      rw [Real.smoothTransition.zero_of_nonpos h]
      exact Real.smoothTransition.nonneg x)
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => by
      rw [Real.smoothTransition.one_of_one_le h]
      exact Real.smoothTransition.le_one x)

/-- The radial bump about `x₀` in the chart there: one within radius `ε`, zero from radius `2 ε`
on. -/
def bump (x₀ : M) (ε : ℝ) (y : M) : ℝ :=
  open Classical in
  if y ∈ (extChartAt (𝓡 3) x₀).source then
    Real.smoothTransition (2 - (‖extChartAt (𝓡 3) x₀ y - extChartAt (𝓡 3) x₀ x₀‖ / ε) ^ 2)
  else 0

omit [IsManifold (𝓡 3) ∞ M] in
/-- The support of the bump. -/
theorem tsupport_bump_subset [T2Space M] {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (extChartAt (𝓡 3) x₀ x₀) (2 * ε) ⊆ (extChartAt (𝓡 3) x₀).target) :
    tsupport (bump x₀ ε) ⊆
      (extChartAt (𝓡 3) x₀).symm '' closedBall (extChartAt (𝓡 3) x₀ x₀) (2 * ε) := by
  refine closure_minimal (fun y hy => ?_) (((isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm x₀).mono hball)).isClosed)
  by_cases hs : y ∈ (extChartAt (𝓡 3) x₀).source
  · refine ⟨extChartAt (𝓡 3) x₀ y, ?_, (extChartAt (𝓡 3) x₀).left_inv hs⟩
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    refine hy ?_
    rw [bump, if_pos hs, Real.smoothTransition.zero_of_nonpos]
    have h1 : 2 < ‖extChartAt (𝓡 3) x₀ y - extChartAt (𝓡 3) x₀ x₀‖ / ε := by
      rw [lt_div_iff₀ hε]
      exact not_le.1 h
    nlinarith
  · exact absurd (if_neg hs) hy

/-- The bump is smooth. -/
theorem contMDiff_bump [T2Space M] {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (extChartAt (𝓡 3) x₀ x₀) (2 * ε) ⊆ (extChartAt (𝓡 3) x₀).target) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (bump x₀ ε) := by
  refine contMDiff_of_tsupport fun y hy => ?_
  have hys : y ∈ (extChartAt (𝓡 3) x₀).source := by
    obtain ⟨z, hz, rfl⟩ := tsupport_bump_subset hε hball hy
    exact (extChartAt (𝓡 3) x₀).map_target (hball hz)
  have h1 : ContDiff ℝ ∞ fun z : E₃ =>
      Real.smoothTransition (2 - (‖z - extChartAt (𝓡 3) x₀ x₀‖ / ε) ^ 2) := by
    refine Real.smoothTransition.contDiff.comp (contDiff_const.sub ?_)
    simp only [div_pow]
    exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _
  refine (h1.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' (n := ∞)
    (by rwa [← extChartAt_source (𝓡 3)]))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hys] with x hx
  exact if_pos hx

/-- The differential of the bump at the point with coordinates `z`, on the vector with
coordinates `a`. -/
theorem mfderiv_bump [T2Space M] {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (extChartAt (𝓡 3) x₀ x₀) (2 * ε) ⊆ (extChartAt (𝓡 3) x₀).target)
    {z : E₃} (hz : z ∈ (extChartAt (𝓡 3) x₀).target) (a : E₃) :
    mvfderiv (𝓡 3) (bump x₀ ε) ((extChartAt (𝓡 3) x₀).symm z)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm z a) =
      -(2 * deriv Real.smoothTransition (2 - (‖z - extChartAt (𝓡 3) x₀ x₀‖ / ε) ^ 2) *
        ⟪z - extChartAt (𝓡 3) x₀ x₀, a⟫ / ε ^ 2) := by
  set z₀ := extChartAt (𝓡 3) x₀ x₀ with hz₀
  set ψ := (extChartAt (𝓡 3) x₀).symm with hψ
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ z :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (bump x₀ ε) (ψ z) :=
    (contMDiff_bump hε hball).mdifferentiable (by simp) _
  have hev : bump x₀ ε ∘ ψ =ᶠ[𝓝 z] fun z => Real.smoothTransition (2 - ‖z - z₀‖ ^ 2 / ε ^ 2) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with z' hz'
    show bump x₀ ε (ψ z') = _
    rw [bump, if_pos ((extChartAt (𝓡 3) x₀).map_target hz'), (extChartAt (𝓡 3) x₀).right_inv hz',
      div_pow]
  set T : E₃ →L[ℝ] ℝ := -((ε ^ 2)⁻¹ • (2 • (innerSL ℝ (z - z₀) : E₃ →L[ℝ] ℝ))) with hT
  have h1 : HasFDerivAt (fun z : E₃ => 2 - ‖z - z₀‖ ^ 2 / ε ^ 2) T z := by
    have := (((hasFDerivAt_id z).sub_const z₀).norm_sq.mul_const (ε ^ 2)⁻¹).const_sub 2
    simpa [div_eq_mul_inv, hT] using this
  have h2 : HasFDerivAt (fun z : E₃ => Real.smoothTransition (2 - ‖z - z₀‖ ^ 2 / ε ^ 2))
      (deriv Real.smoothTransition (2 - ‖z - z₀‖ ^ 2 / ε ^ 2) • T) z :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by simp) _).hasDerivAt.comp_hasFDerivAt z h1
  have h3 := (mfderiv_comp z hb hd).symm.trans (hev.mfderiv_eq.trans
    (mfderiv_eq_fderiv.trans h2.fderiv))
  refine (congrArg (fun T : E₃ →L[ℝ] ℝ => T a) h3).trans ?_
  simp only [hT, div_pow, smul_neg, neg_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The slice of a form smooth and closed off the diagonal is smooth and closed off `x₀`. -/
theorem isSmoothFormOn_slice [T2Space M]
    (hη : ∀ p₀ : M × M, ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ η)
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
        (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹' {p | p.1 ≠ p.2}))
    (hd : ∀ p : M × M, p.1 ≠ p.2 → Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) η p = 0) (x₀ : M) :
    IsSmoothFormOn (𝓡 3) {x₀}ᶜ (slice η x₀) ∧
      ∀ y, y ≠ x₀ → Manifold.extDeriv (𝓡 3) (slice η x₀) y = 0 := by
  have hW : IsOpen {p : M × M | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hs : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) {p : M × M | p.1 ≠ p.2} η := fun p hp =>
    contDiffWithinAt_formInChartB_of_contDiffOn hW hp (hη p)
  have hi : ∀ y ∈ ({x₀}ᶜ : Set M), ContMDiffAt (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (fun y => (x₀, y)) y :=
    fun y _ => (contMDiff_const.prodMk contMDiff_id) y
  have hm : MapsTo (fun y => (x₀, y)) ({x₀}ᶜ : Set M) {p : M × M | p.1 ≠ p.2} :=
    fun y hy => Ne.symm hy
  refine ⟨hs.pullback isOpen_compl_singleton hi hm, fun y hy => ?_⟩
  rw [slice, hs.extDeriv_pullback isOpen_compl_singleton hi hm hy]
  ext v
  rw [pullback_apply, hd _ (hm hy)]
  rfl

/-- The derivative of the slice cut off near `x₀`. -/
theorem extDeriv_cutoff_apply [T2Space M] {ε κ : ℝ} (hε : 0 < ε)
    (hball : closedBall (extChartAt (𝓡 3) x₀ x₀) (2 * ε) ⊆ (extChartAt (𝓡 3) x₀).target)
    (hs : IsSmoothFormOn (𝓡 3) {x₀}ᶜ (slice η x₀))
    (hd : ∀ y, y ≠ x₀ → Manifold.extDeriv (𝓡 3) (slice η x₀) y = 0) {y : M} (hy : y ≠ x₀)
    (v : Fin 3 → TangentSpace (𝓡 3) y) :
    Manifold.extDeriv (𝓡 3) (fun y => (κ * (1 - bump x₀ ε y)) • slice η x₀ y) y v =
      -κ * (mvfderiv (𝓡 3) (bump x₀ ε) y (v 0) * slice η x₀ y ![v 1, v 2] -
        mvfderiv (𝓡 3) (bump x₀ ε) y (v 1) * slice η x₀ y ![v 0, v 2] +
        mvfderiv (𝓡 3) (bump x₀ ε) y (v 2) * slice η x₀ y ![v 0, v 1]) := by
  have hb : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (bump x₀ ε) y :=
    (contMDiff_bump hε hball).mdifferentiable (by simp) _
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => 1 - bump x₀ ε y) y :=
    mdifferentiableAt_const.sub hb
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => κ * (1 - bump x₀ ε y)) y :=
    mdifferentiableAt_const.mul h1
  have hv : ∀ a : TangentSpace (𝓡 3) y, mvfderiv (𝓡 3) (fun y => κ * (1 - bump x₀ ε y)) y a =
      -κ * mvfderiv (𝓡 3) (bump x₀ ε) y a := fun a => by
    rw [mvfderiv_fun_mul mdifferentiableAt_const h1, mvfderiv_fun_sub mdifferentiableAt_const hb,
      mvfderiv_const, mvfderiv_const]
    simp
  refine (extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ ℝ) hf
    ((hs y hy).differentiableWithinAt (by simp)) v).trans ?_
  rw [hd y hy, Fin.sum_univ_three]
  have e0 : Fin.removeNth 0 v = ![v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  have e1 : Fin.removeNth 1 v = ![v 0, v 2] := by
    funext i
    fin_cases i <;> rfl
  have e2 : Fin.removeNth 2 v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [e0, e1, e2]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (fun r : ℝ => (-1 : ℤ) ^ 0 • (r * slice η x₀ y ![v 1, v 2])) (hv (v 0)))
    (congrArg (fun r : ℝ => (-1 : ℤ) ^ 1 • (r * slice η x₀ y ![v 0, v 2])) (hv (v 1))))
    (congrArg (fun r : ℝ => (-1 : ℤ) ^ 2 • (r * slice η x₀ y ![v 0, v 1])) (hv (v 2))))
    (mul_zero (κ * (1 - bump x₀ ε y)))).trans ?_
  simp only [pow_zero, pow_one, one_smul, neg_smul, neg_one_sq]
  ring

/-- Near the first point the product of the radial form and the form has one sign on the shells
about the point. -/
theorem eventually_pos_radialWedge {T : Set E₃} (hT : IsOpen T) {z₀ : E₃} (hz₀ : z₀ ∈ T)
    {F : ℝ × E₃ → E₃ [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ContinuousOn F {p | 0 ≤ p.1 ∧ p.2 ≠ 0 ∧ z₀ + p.1 • p.2 ∈ T})
    {A : E₃ →L[ℝ] E₃} (hinj : Function.Injective A)
    (hface : ∀ u a b : E₃, u ≠ 0 → F (0, u) ![a, b] = solidAngleForm (A u) ![A a, A b])
    {w : Fin 3 → E₃} {κ₁ : ℝ} (hκ₁ : κ₁ = columnDet (A (EuclideanSpace.single 0 1))
      (A (EuclideanSpace.single 1 1)) (A (EuclideanSpace.single 2 1)) *
        columnDet (w 0) (w 1) (w 2)) (hκ₁0 : κ₁ ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u ∈ closedBall (0 : E₃) 2 ∩ {u | 1 ≤ ‖u‖},
      0 < κ₁ * radialWedge u (fun a b => F (t, u) ![a, b]) w := by
  have hK : IsCompact (closedBall (0 : E₃) 2 ∩ {u | 1 ≤ ‖u‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have h := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun t u => 0 < t → 0 < κ₁ * radialWedge u (fun a b => F (t, u) ![a, b]) w) ?_
  · exact eventually_nhdsWithin_iff.2 (h.mono fun t ht ht0 u hu => ht u hu ht0)
  · intro u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      have := hu.2
      simp only [mem_ofPred_eq, norm_zero] at this
      linarith
    set dom : Set (ℝ × E₃) := {p | 0 ≤ p.1 ∧ p.2 ≠ 0 ∧ z₀ + p.1 • p.2 ∈ T}
    have hmem : ((0, u) : ℝ × E₃) ∈ dom :=
      ⟨le_rfl, hu0, by
        show z₀ + (0 : ℝ) • u ∈ _
        rw [zero_smul, add_zero]
        exact hz₀⟩
    have hv : ∀ a b : E₃, ContinuousWithinAt (fun p => F p ![a, b]) dom (0, u) := fun a b =>
      (ContinuousAlternatingMap.apply ℝ E₃ ℝ
        ![a, b]).continuous.continuousAt.comp_continuousWithinAt (hF _ hmem)
    have hi : ∀ a : E₃, ContinuousWithinAt (fun p : ℝ × E₃ => ⟪p.2, a⟫) dom (0, u) := fun a =>
      (continuous_snd.inner continuous_const).continuousWithinAt
    have hc : ContinuousWithinAt (fun p : ℝ × E₃ => κ₁ * radialWedge p.2
        (fun a b => F p ![a, b]) w) dom (0, u) :=
      continuousWithinAt_const.mul ((((hi _).mul (hv _ _)).sub ((hi _).mul (hv _ _))).add
        ((hi _).mul (hv _ _)))
    have h0 : 0 < κ₁ * radialWedge u (fun a b => F (0, u) ![a, b]) w := by
      have hu1 : A u ≠ 0 := fun h => hu0 (hinj (h.trans (map_zero A).symm))
      have hA1 := norm_pos_iff.2 hu1
      have hu2 := norm_pos_iff.2 hu0
      simp only [hface u _ _ hu0]
      rw [radialWedge_solidAngle, ← hκ₁]
      have := mul_self_pos.2 hκ₁0
      have h4 : 0 < (4 * Real.pi * ‖A u‖ ^ 3)⁻¹ * ‖u‖ ^ 2 := by positivity
      nlinarith
    have hev := hc.eventually (lt_mem_nhds h0)
    rw [eventually_nhdsWithin_iff] at hev
    have hpT : ∀ᶠ p : ℝ × E₃ in 𝓝 (0, u), p.2 ≠ 0 ∧ z₀ + p.1 • p.2 ∈ T := by
      refine (continuousAt_snd.eventually_ne hu0).and ?_
      have hcont : Continuous fun p : ℝ × E₃ => z₀ + p.1 • p.2 := by fun_prop
      exact hcont.continuousAt.eventually_mem (hT.mem_nhds hmem.2.2)
    filter_upwards [hev, hpT] with p hp hp' hp0
    exact hp ⟨hp0.le, hp'.1, hp'.2⟩

/-- **There is no propagator on a closed manifold.** Let `τ` be a smooth framing of a closed
oriented three-manifold. No smooth closed two-form on the pairs of distinct points restricts, on the
sphere of rays at a single point `x₀`, to the normalised area form of the direction in the frame. -/
theorem not_hasBoundaryValue [T2Space M] [CompactSpace M] (o : Orientation (𝓡 3) M)
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ)
    (hη : ∀ p₀ : M × M, ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ η)
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
        (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹' {p | p.1 ≠ p.2}))
    (hd : ∀ p : M × M, p.1 ≠ p.2 → Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) η p = 0) (x₀ : M) :
    ¬ HasBoundaryValue η
      (fun q => ((extChartAt (𝓡 3) x₀).symm (polarMap q).1,
        (extChartAt (𝓡 3) x₀).symm (polarMap q).2)) (polarDomain x₀)
      (fun _ : Fin 1 => (ContinuousLinearMap.fst ℝ ℝ E₃).comp
        (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) fun q => framedDirection x₀ τ (q.1, q.2.2) := by
  intro hb
  obtain ⟨F, hF, hint, hface⟩ := exists_sliceExtension hτ hb
  obtain ⟨hs, hsd⟩ := isSmoothFormOn_slice hη hd x₀
  set z₀ := extChartAt (𝓡 3) x₀ x₀ with hz₀
  set ψ := (extChartAt (𝓡 3) x₀).symm with hψ
  set A := frameCoordinates τ x₀ with hA
  have h3 : 3 = finrank ℝ E₃ := finrank_euclideanSpace_fin.symm
  let w : Fin 3 → E₃ := fun i => finBasis ℝ E₃ (Fin.cast h3 i)
  have hinj : Function.Injective A := (τ x₀).symm.injective
  -- the constant which gives the sign
  set κ₁ : ℝ := columnDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1))
    (A (EuclideanSpace.single 2 1)) * columnDet (w 0) (w 1) (w 2) with hκ₁
  have hκ₁0 : κ₁ ≠ 0 := by
    let T : E₃ ≃ₗ[ℝ] E₃ := (τ x₀).symm
    refine mul_ne_zero ?_ ?_
    · have h := columnDet_ne_zero ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map T)
      simp only [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
      exact h
    · have h := columnDet_ne_zero ((finBasis ℝ E₃).reindex (finCongr h3.symm))
      simp only [Basis.reindex_apply] at h
      exact h
  have hpos := eventually_pos_radialWedge (isOpen_extChartAt_target x₀) (mem_extChartAt_target x₀)
    hF hinj hface (κ₁ := κ₁) rfl hκ₁0
  set κ₂ := frameSign (o.toFun x₀) (chartFrame (𝓡 3) x₀ x₀) with hκ₂
  have hsign : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ closedBall z₀ (2 * t),
      z ∈ (extChartAt (𝓡 3) x₀).target ∧
        frameSign (o.toFun (ψ z)) (chartFrame (𝓡 3) x₀ (ψ z)) = κ₂ := by
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ (extChartAt (𝓡 3) x₀).target ∧
        frameSign (o.toFun (ψ z)) (chartFrame (𝓡 3) x₀ (ψ z)) = κ₂ := by
      refine ((isOpen_extChartAt_target x₀).eventually_mem (mem_extChartAt_target x₀)).and ?_
      have h2 := frameSign_chartFrame_eventuallyEq (𝓡 3) o (mem_extChartAt_source (I := 𝓡 3) x₀)
      have h3 : ContinuousAt ψ z₀ := continuousAt_extChartAt_symm x₀
      rw [ContinuousAt, hψ, hz₀, extChartAt_to_inv x₀] at h3
      exact h3.eventually h2
    obtain ⟨δ, hδ, h2⟩ := (nhds_basis_closedBall.eventually_iff).1 h1
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with t ht z hz
    exact h2 (closedBall_subset_closedBall (by linarith [ht.2]) hz)
  obtain ⟨ε, ⟨hε1, hε2⟩, hε⟩ := ((hpos.and hsign).and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  have hball : closedBall z₀ (2 * ε) ⊆ (extChartAt (𝓡 3) x₀).target := fun z hz => (hε2 z hz).1
  set ζ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ :=
    fun y => (κ₁ * κ₂ * (1 - bump x₀ ε y)) • slice η x₀ y with hζ
  set α := Manifold.extDeriv (𝓡 3) ζ with hα
  -- the form cut off near the point is smooth
  have hzero : ∀ᶠ y in 𝓝 x₀, κ₁ * κ₂ * (1 - bump x₀ ε y) = 0 := by
    have h1 : ContinuousAt (extChartAt (𝓡 3) x₀) x₀ := continuousAt_extChartAt x₀
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source (I := 𝓡 3) x₀),
      h1.eventually (ball_mem_nhds z₀ hε)] with y hy hy'
    rw [bump, if_pos hy, Real.smoothTransition.one_of_one_le, sub_self, mul_zero]
    have h2 : ‖extChartAt (𝓡 3) x₀ y - z₀‖ / ε ≤ 1 := by
      rw [div_le_one hε, ← dist_eq_norm]
      exact (mem_ball.1 hy').le
    have h3 : 0 ≤ ‖extChartAt (𝓡 3) x₀ y - z₀‖ / ε := by positivity
    nlinarith
  have hζs : IsSmoothForm (𝓡 3) ζ := by
    refine (IsSmoothFormOn.fun_smul (W := univ) (U := {x₀}ᶜ) (hs.mono inter_subset_right)
      (contMDiff_const.mul (contMDiff_const.sub (contMDiff_bump hε hball))) ?_).isSmoothForm
    rintro y hy rfl
    exact notMem_tsupport_iff_eventuallyEq.2 hzero hy
  have hα0 : α x₀ = 0 := by
    refine (extDeriv_congr_of_eventuallyEq (η' := 0) ?_).trans ?_
    · filter_upwards [hzero] with y hy
      show (κ₁ * κ₂ * (1 - bump x₀ ε y)) • slice η x₀ y = 0
      rw [hy, zero_smul]
    · simpa using congrFun (Manifold.extDeriv_smul (I := 𝓡 3) 0
        (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ)) x₀
  have hcf : ∀ z ∈ (extChartAt (𝓡 3) x₀).target, ∀ i : Fin 3,
      chartFrame (𝓡 3) x₀ (ψ z) (Fin.cast h3 i) = mfderiv (𝓡 3) (𝓡 3) ψ z (w i) := by
    intro z hz i
    have h1 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) (x₀ := x₀)
      (x := ψ z) (by
        rw [← extChartAt_source (𝓡 3)]
        exact (extChartAt (𝓡 3) x₀).map_target hz)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ, (extChartAt (𝓡 3) x₀).right_inv hz]
      at h1
    exact (congrArg (fun T : E₃ →L[ℝ] E₃ => T (w i)) h1).symm
  -- the value of its derivative on the coordinate vectors
  have hval : ∀ u : E₃, u ≠ 0 → z₀ + ε • u ∈ (extChartAt (𝓡 3) x₀).target →
      α (ψ (z₀ + ε • u)) (fun i => chartFrame (𝓡 3) x₀ (ψ (z₀ + ε • u)) (Fin.cast h3 i)) =
        κ₁ * κ₂ * (2 * deriv Real.smoothTransition (2 - ‖u‖ ^ 2) / ε ^ 3) *
          radialWedge u (fun a b => F (ε, u) ![a, b]) w := by
    intro u hu hz
    have hne : ψ (z₀ + ε • u) ≠ x₀ := by
      intro h
      have h1 := congrArg (extChartAt (𝓡 3) x₀) h
      rw [(extChartAt (𝓡 3) x₀).right_inv hz, add_eq_left, smul_eq_zero] at h1
      exact h1.elim hε.ne' hu
    have hsl : ∀ a b : E₃, slice η x₀ (ψ (z₀ + ε • u))
        ![mfderiv (𝓡 3) (𝓡 3) ψ (z₀ + ε • u) a, mfderiv (𝓡 3) (𝓡 3) ψ (z₀ + ε • u) b] =
          F (ε, u) ![a, b] / ε ^ 2 := fun a b => by
      rw [hint ε u a b hε hu hz]
      field_simp
    have hdb : ∀ a : E₃, mvfderiv (𝓡 3) (bump x₀ ε) (ψ (z₀ + ε • u))
        (mfderiv (𝓡 3) (𝓡 3) ψ (z₀ + ε • u) a) =
          -(2 * deriv Real.smoothTransition (2 - ‖u‖ ^ 2) * ⟪u, a⟫ / ε) := fun a => by
      rw [mfderiv_bump hε hball hz a, ← hz₀, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε.le, mul_div_cancel_left₀ _ hε.ne', inner_smul_left]
      simp only [conj_trivial]
      field_simp
    have hfr : (fun i => chartFrame (𝓡 3) x₀ (ψ (z₀ + ε • u)) (Fin.cast h3 i)) =
        fun i => mfderiv (𝓡 3) (𝓡 3) ψ (z₀ + ε • u) (w i) := funext (hcf _ hz)
    rw [hfr, hα]
    refine (extDeriv_cutoff_apply hε hball hs hsd hne _).trans ?_
    rw [hdb, hdb, hdb, hsl, hsl, hsl, radialWedge]
    field_simp
    ring
  have hκ₂1 : κ₂ * κ₂ = 1 := by
    rw [hκ₂]
    unfold frameSign
    split_ifs <;> norm_num
  have hderiv : ∀ s, 0 ≤ deriv Real.smoothTransition s := fun s =>
    Real.smoothTransition.monotone.deriv_nonneg
  -- it is nowhere negative
  have hnn : ∀ y, 0 ≤ formDensity (𝓡 3) o α h3 (finBasis ℝ E₃) y := by
    intro y
    by_cases hy : y ∈ ψ '' closedBall z₀ (2 * ε)
    · obtain ⟨z, hz, rfl⟩ := hy
      by_cases hz0 : z = z₀
      · rw [formDensity_eq_zero (𝓡 3) o α h3]
        rw [hz0, hψ, hz₀, extChartAt_to_inv x₀, hα0]
      · obtain ⟨u, rfl⟩ : ∃ u, z = z₀ + ε • u := ⟨ε⁻¹ • (z - z₀), by
          rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]⟩
        have hu : u ≠ 0 := by
          rintro rfl
          simp at hz0
        have h1 := frameSign_smul_apply_chartFrame (𝓡 3) o α h3 x₀ (ψ (z₀ + ε • u))
        rw [(hε2 _ hz).2, hval u hu (hball hz)] at h1
        have hjac : 0 < chartJac (𝓡 3) x₀ (ψ (z₀ + ε • u)) :=
          abs_pos.2 (det_tangentCoordChange_ne_zero (𝓡 3)
            ((extChartAt (𝓡 3) x₀).map_target (hball hz)))
        have hu2 : ‖u‖ ≤ 2 := by
          have h4 := mem_closedBall.1 hz
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le] at h4
          nlinarith
        have h5 : 0 ≤ κ₂ • (κ₁ * κ₂ * (2 * deriv Real.smoothTransition (2 - ‖u‖ ^ 2) / ε ^ 3) *
            radialWedge u (fun a b => F (ε, u) ![a, b]) w) := by
          rcases le_or_gt 1 ‖u‖ with h6 | h6
          · have h7 := hε1 u ⟨by simpa using hu2, h6⟩
            have h8 : 0 ≤ 2 * deriv Real.smoothTransition (2 - ‖u‖ ^ 2) / ε ^ 3 :=
              div_nonneg (mul_nonneg zero_le_two (hderiv _)) (by positivity)
            calc (0 : ℝ) ≤ (κ₂ * κ₂) * ((2 * deriv Real.smoothTransition (2 - ‖u‖ ^ 2) / ε ^ 3) *
                  (κ₁ * radialWedge u (fun a b => F (ε, u) ![a, b]) w)) := by
                  rw [hκ₂1, one_mul]
                  exact mul_nonneg h8 h7.le
              _ = _ := by
                  rw [smul_eq_mul]
                  ring
          · rw [deriv_smoothTransition_eq_zero (Or.inr (by nlinarith [norm_nonneg u]))]
            simp
        rw [h1, smul_eq_mul] at h5
        exact nonneg_of_mul_nonneg_right h5 hjac
    · have hyx : y ≠ x₀ := by
        rintro rfl
        exact hy ⟨z₀, mem_closedBall_self (by positivity), extChartAt_to_inv y⟩
      have hb0 : mvfderiv (𝓡 3) (bump x₀ ε) y = 0 := by
        have h1 : bump x₀ ε =ᶠ[𝓝 y] fun _ => 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun h => hy (tsupport_bump_subset hε hball h)
        exact h1.mfderiv_eq.trans mfderiv_const
      rw [formDensity_eq_zero (𝓡 3) o α h3]
      ext v
      refine (extDeriv_cutoff_apply hε hball hs hsd hyx v).trans ?_
      rw [hb0]
      simp
  have hαz : α = 0 := eq_zero_of_formDensity_nonneg o h3 (hζs.extDeriv).continuousInCharts hnn
    (integral_extDeriv_eq_zero o h3 hζs)
  -- but not zero
  obtain ⟨s, hs01, hs1⟩ := exists_deriv_eq_slope Real.smoothTransition zero_lt_one
    Real.smoothTransition.continuous.continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableOn
  rw [Real.smoothTransition.one, Real.smoothTransition.zero] at hs1
  let u : E₃ := EuclideanSpace.single 0 (√(2 - s))
  have hu2 : ‖u‖ ^ 2 = 2 - s := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith [hs01.2])]
  have hu1 : 1 ≤ ‖u‖ := by
    by_contra h
    nlinarith [norm_nonneg u, hs01.2]
  have hu3 : ‖u‖ ≤ 2 := by
    by_contra h
    nlinarith [norm_nonneg u, hs01.1]
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by linarith)
  have hz : z₀ + ε • u ∈ closedBall z₀ (2 * ε) := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    nlinarith
  have h1 := hval u hu0 (hball hz)
  rw [hαz, hu2, sub_sub_cancel, hs1] at h1
  have h2 := hε1 u ⟨by simpa using hu3, hu1⟩
  have h3 : radialWedge u (fun a b => F (ε, u) ![a, b]) w ≠ 0 := (mul_ne_zero_iff.1 h2.ne').2
  have h4 : κ₂ ≠ 0 := fun h => by
    rw [h, mul_zero] at hκ₂1
    exact zero_ne_one hκ₂1
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hκ₁0 h4) ?_) h3 h1.symm
  rw [sub_zero, div_one, mul_one]
  positivity

end Checks.ClosedPropagator
