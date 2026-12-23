/-
Tests for holonomy perturbations of the Chern-Simons functional.
-/
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.OpenPos
import Canon.InstantonFloer.Closed.Connection.Sanity
import Canon.InstantonFloer.Closed.Perturbation
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.InstantonFloer.Closed.HolonomyLoop
import Canon.Lemmas.InstantonFloer.Closed.PerturbationExists
import Canon.Lemmas.InstantonFloer.ConstantFamily
import Canon.Lemmas.InstantonFloer.ModelTubes
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GradientFamily
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.GaugeAnalysis.PerturbationDataValues
import Canon.Lemmas.GaugeAnalysis.PerturbationSmoothClause
import Canon.Lemmas.GaugeAnalysis.PerturbationSpaceLoops
import Canon.Lemmas.GaugeAnalysis.PerturbationSpaceValues
import Canon.Lemmas.InstantonFloer.PerturbationBanach
import Canon.Lemmas.InstantonFloer.PerturbationLipschitz
import Canon.Lemmas.InstantonFloer.PerturbationSeries
import Canon.Lemmas.InstantonFloer.StereographicDegree

/-!
# Tests for holonomy perturbations

On the flat torus: cylinder data built from parallel loops round the first circle, with the trace
as invariant function; their value at `(π i, 0, 0)` is `-1`; the gradient of a linear function is
its kernel, and is unique.  A space of perturbations has loops near any given ones, so not all
its loops are the same tube.  Each of its functions is smooth along affine families of connections.
-/

namespace InstantonFloer.Closed

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory
open Manifold.FlatTorus (proj)

noncomputable section

/-- The data of `l` copies of the loops round the first circle with the function `c + a Σ re`. -/
def axisData (l : ℕ) (c a : ℝ) : CylinderData (Manifold.FlatTorus 3) where
  l := l
  q _ := tube
  h w := c + a * ∑ j, (w j).re
  μ := discDensity
  contMDiff_q _ := (Manifold.FlatTorus.contMDiff_proj ∞).comp tubeMap.contMDiff
  periodic_q _ y τ := by
    have e : tubeMap (τ + 2 * Real.pi, y) =
        tubeMap (τ, y) + EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      rw [tubeMap_apply, tubeMap_apply, add_div, div_self (by positivity), add_smul, one_smul]
      abel
    change proj (tubeMap (τ + 2 * Real.pi, y)) = proj (tubeMap (τ, y))
    rw [e, Manifold.FlatTorus.proj_add_single_one]
  immersion_q _ τ y _ := injective_mfderiv_tube τ y
  base_q := ⟨1, one_pos, fun _ _ _ _ _ _ => rfl⟩
  contDiff_h := by
    refine contDiff_const.add (contDiff_const.mul (ContDiff.sum fun j _ => ?_))
    exact (LinearMap.toContinuousLinearMap
      ({ toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        ℍ[ℝ] →ₗ[ℝ] ℝ)).contDiff.comp (contDiff_apply ℝ ℍ[ℝ] j)
  invariant_h g w hg := by
    have hg' : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hg, one_mul]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
    linear_combination (w j).re * hg'
  contDiff_μ := ContDiffBump.contDiff_normed _
  nonneg_μ y := ContDiffBump.nonneg_normed _ y
  support_μ := ⟨1 / 2, by norm_num, fun y hy => Function.notMem_support.1 fun h => by
    rw [discDensity, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h
    exact absurd h hy.not_gt⟩
  integral_μ := ContDiffBump.integral_normed _

/-- The data with a constant function have that constant as value at every connection. -/
theorem eval_axisData_const (l : ℕ) (c : ℝ) (A : Form (Manifold.FlatTorus 3)) :
    (axisData l c 0).eval torusModel A = c := by
  simp only [CylinderData.eval, axisData, zero_mul, add_zero]
  rw [integral_const_mul, show (∫ y, discDensity y) = 1 from ContDiffBump.integral_normed _,
    mul_one]

open Classical in
theorem holonomy_congr {A : Form (Manifold.FlatTorus 3)} {c c' : ℝ → Manifold.FlatTorus 3}
    (h : ∀ τ, alongCurve torusModel A c τ = alongCurve torusModel A c' τ) :
    holonomy torusModel A c = holonomy torusModel A c' := by
  have e : IsTransport torusModel A c = IsTransport torusModel A c' := by
    funext u
    simp only [IsTransport, h]
  exact congrArg (fun T : (ℝ → ℍ[ℝ]) → Prop =>
    if h : ∃! w, ∃ u, T u ∧ u (2 * Real.pi) = w then h.choose else 1) e

/-- The trace of the holonomy of `(π i, 0, 0)` round the first circle gives the value `-1`. -/
theorem eval_axisData_loop :
    (axisData 1 0 1).eval torusModel (constForm ![Real.pi • qi, 0, 0]) = -1 := by
  have hy : ∀ y, holonomy torusModel (constForm ![Real.pi • qi, 0, 0])
      (fun τ => tube τ y) = -1 := by
    intro y
    have e : ∀ τ, alongCurve torusModel (constForm ![Real.pi • qi, 0, 0]) (fun s => tube s y) τ =
        alongCurve torusModel (constForm ![Real.pi • qi, 0, 0]) axisLoop τ := by
      intro τ
      have hline : HasDerivAt (fun s : ℝ => tubeMap (s, y))
          ((1 / (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) τ := by
        simp only [tubeMap_apply]
        exact ((((hasDerivAt_id τ).div_const _).smul_const _).add_const _).add_const _
      have h1 := mfderiv_comp τ
        (((Manifold.FlatTorus.contMDiff_proj 1) (tubeMap (τ, y))).mdifferentiableAt one_ne_zero)
        hline.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, Manifold.FlatTorus.mfderiv_proj] at h1
      have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => tube s y) τ (1 : ℝ) =
          ((1 / (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 3)) :=
        (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans
          ((congrFun (congrArg DFunLike.coe hline.hasFDerivAt.fderiv) (1 : ℝ)).trans
            (one_smul ℝ _))
      rw [alongCurve_axisLoop]
      have hc : ∀ a, torusModel.isFrame.coeff a (tube τ y)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => tube s y) τ (1 : ℝ)) =
          (1 / (2 * Real.pi)) * if a = 0 then 1 else 0 := by
        intro a
        rw [h2]
        change torusModel.isFrame.coeff a (tube τ y)
          ((1 / (2 * Real.pi)) • torusModel.toFun 0 (tube τ y)) = _
        rw [map_smul, smul_eq_mul, IsLocalFrameOn.coeff, dif_pos (Set.mem_univ _),
          ← IsLocalFrameOn.toBasisAt_coe torusModel.isFrame (Set.mem_univ _) 0,
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        congr 1
        simp [eq_comm]
      simp [alongCurve, hc, constForm]
    rw [← holonomy_axisLoop]
    exact holonomy_congr e
  simp only [CylinderData.eval, axisData, zero_add, one_mul, Fin.sum_univ_one, hy]
  simp only [Quaternion.re_neg, Quaternion.re_one]
  rw [integral_const_mul, show (∫ y, discDensity y) = 1 from ContDiffBump.integral_normed _,
    mul_one]

section TrivialConnection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- At the trivial connection all holonomies are `1`, and the value of the cylinder function is that
of the invariant function: it is a mean. -/
theorem eval_zero_eq (D : CylinderData M) : D.eval e 0 = D.h fun _ => 1 := by
  have hol : ∀ j y, holonomy e (0 : Form M) (fun τ => D.q j τ y) = 1 := fun j y =>
    holonomy_eq_of_isTransport e (A := 0) (fun _ => continuous_const (y := (0 : ℍ[ℝ])))
      (((D.contMDiff_q j).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ fun τ => (τ, y))).of_le (by simp))
      (u := fun _ => 1) ⟨rfl, fun τ _ => (hasDerivWithinAt_const _ _ _).congr_deriv
        ((by simp : (0 : ℍ[ℝ]) = -0 * 1).trans (congrArg (fun z => -z * 1)
          (Finset.sum_eq_zero fun a _ => smul_zero _).symm))⟩
  simp only [CylinderData.eval, hol]
  rw [integral_const_mul, D.integral_μ, mul_one]

end TrivialConnection

/-- At the trivial connection of the torus every cylinder function takes the value of its invariant
function. -/
theorem eval_zero_torus :
    ∀ D : CylinderData (Manifold.FlatTorus 3), D.eval torusModel 0 = D.h fun _ => 1 :=
  eval_zero_eq torusModel

/-- The trace of the holonomy of the trivial connection round the first circle gives `1`. -/
theorem eval_axisData_zero : (axisData 1 0 1).eval torusModel 0 = 1 := by
  rw [eval_zero_torus]
  simp [axisData]

/-- In a family that contains the trace of the holonomy round the first circle its gradient is
not zero at every connection: the trivial connection and `(π i, 0, 0)` have different values. -/
theorem exists_grad_ne_zero (P : PerturbationFamily torusModel) {i : ℕ}
    (hi : P.data i = axisData 1 0 1) : ∃ A, IsConnection A ∧ P.grad i A ≠ 0 := by
  by_contra hne
  push Not at hne
  set v : Form (Manifold.FlatTorus 3) := constForm ![Real.pi • qi, 0, 0] with hv
  have hvc : IsConnection v := fun a => ⟨contMDiff_const, fun x => by
    fin_cases a <;> simp [hv, constForm]⟩
  have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (P.data i).eval torusModel (r • v)) 0 s := by
    intro s
    have h := (P.isGradient i (s • v) (hvc.smul s)).2 v hvc fun _ => .of_compactSpace _
    rw [hne _ (hvc.smul s)] at h
    have h0 : l2Inner torusModel 0 v = 0 := by simp [l2Inner]
    rw [h0, ← sub_self s] at h
    have h2 := h.comp_sub_const s s
    simpa [← add_smul] using h2
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 0 1
  simp only [zero_smul, one_smul, hi, eval_axisData_zero, hv, eval_axisData_loop] at h
  norm_num at h

/-- No data have the function `(w ↦ imaginary i-part)`: it is not invariant under conjugation. -/
theorem not_cylinderData_imI (D : CylinderData (Manifold.FlatTorus 3)) (j : Fin D.l) :
    D.h ≠ fun w => (w j).imI := by
  intro h
  have h1 := D.invariant_h qj (fun _ => qi) (norm_imUnit 1)
  simp only [h] at h1
  simp at h1
  linarith

/-- No data have the density zero. -/
theorem not_cylinderData_zero_density (D : CylinderData (Manifold.FlatTorus 3)) :
    D.μ ≠ fun _ => 0 := by
  intro h
  have h1 := D.integral_μ
  simp [h] at h1

/-! ### One loop: the functions of Kronheimer and Mrowka -/

section OneLoop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- A solid torus, a class function and a density give data with one loop, whose value is the
mean of the class function of the holonomies. -/
theorem exists_oneLoop (q : ℝ → EuclideanSpace ℝ (Fin 2) → M) (φ : ℍ[ℝ] → ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q p.1 p.2)
    (hper : ∀ y, Function.Periodic (fun τ => q τ y) (2 * Real.pi))
    (himm : ∀ τ y, ‖y‖ ≤ 1 → Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q p.1 p.2) (τ, y)))
    (hφ : ContDiff ℝ ∞ φ) (hinv : ∀ g w : ℍ[ℝ], ‖g‖ = 1 → φ (g * w * star g) = φ w)
    (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ y, 0 ≤ μ y) (hμs : ∃ r < 1, ∀ y, r ≤ ‖y‖ → μ y = 0)
    (hμ1 : ∫ y, μ y = 1) :
    ∃ D : CylinderData M, D.l = 1 ∧
      ∀ A, D.eval e A = ∫ y, φ (holonomy e A fun τ => q τ y) * μ y :=
  ⟨{ l := 1
     q := fun _ => q
     h := fun w => φ (w 0)
     μ := μ
     contMDiff_q := fun _ => hq
     periodic_q := fun _ => hper
     immersion_q := fun _ => himm
     base_q := ⟨1, one_pos, fun _ _ _ _ _ _ => rfl⟩
     contDiff_h := hφ.comp (contDiff_apply ℝ ℍ[ℝ] 0)
     invariant_h := fun g w hg => hinv g (w 0) hg
     contDiff_μ := hμ
     nonneg_μ := hμ0
     support_μ := hμs
     integral_μ := hμ1 }, rfl, fun _ => rfl⟩

/-- Conversely data with one loop are the mean of a class function of its holonomies, and that
function is given on the circle `exp (t i)` by an even `2π`-periodic function. -/
theorem exists_classFunction_of_oneLoop (D : CylinderData M) (hl : D.l = 1) :
    ∃ (j : Fin D.l) (φ : ℍ[ℝ] → ℝ),
      (∀ g w : ℍ[ℝ], ‖g‖ = 1 → φ (g * w * star g) = φ w) ∧
      (∀ A, D.eval e A = ∫ y, φ (holonomy e A fun τ => D.q j τ y) * D.μ y) ∧
      Function.Periodic (fun t => φ ((Real.cos t : ℍ[ℝ]) + Real.sin t • qi)) (2 * Real.pi) ∧
      Function.Even fun t => φ ((Real.cos t : ℍ[ℝ]) + Real.sin t • qi) := by
  set j : Fin D.l := ⟨0, by omega⟩
  have hj : ∀ k : Fin D.l, k = j := fun k => Fin.ext (by
    have := k.isLt
    change (k : ℕ) = 0
    omega)
  refine ⟨j, fun w => D.h fun _ => w, fun g w hg => D.invariant_h g _ hg, fun A => ?_,
    fun t => by simp, fun t => ?_⟩
  · simp only [CylinderData.eval]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [show (fun k => holonomy e A fun τ => D.q k τ y) =
        fun _ => holonomy e A fun τ => D.q j τ y from funext fun k => by rw [hj k]]
  · dsimp only
    rw [← D.invariant_h qj (fun _ => (Real.cos t : ℍ[ℝ]) + Real.sin t • qi) (norm_imUnit 1)]
    congr 1
    funext _
    ext <;> simp

end OneLoop

/-! ### Gauge invariance -/

section Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **Cylinder functions are gauge invariant**: the holonomies round the loops through one point
are conjugated by the value at their common base point. -/
theorem eval_gaugeTransform (D : CylinderData M) (A : Form M) (hA : IsConnection A)
    (g : M → ℍ[ℝ]) (hg : g ∈ gaugeGroup M) :
    D.eval e (gaugeTransform e g A) = D.eval e A := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  by_cases hy : ‖y‖ ≤ 1
  · congr 1
    obtain ⟨η, hη, hb⟩ := D.base_q
    rcases isEmpty_or_nonempty (Fin D.l) with hl | ⟨⟨j₀⟩⟩
    · exact congrArg D.h (Subsingleton.elim _ _)
    have hb0 : ∀ j, D.q j 0 y = D.q j₀ 0 y := fun j => hb j j₀ 0 y (by simpa using hη.le) hy
    set u := g (D.q j₀ 0 y)
    have hu : ‖u‖ = 1 := hg.2 _
    have hinv : u⁻¹ = star u := inv_eq_of_mul_eq_one_right (by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu]; simp)
    have hc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 fun τ => D.q j τ y := fun j =>
      ((D.contMDiff_q j).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ fun τ => (τ, y))).of_le (by simp)
    have hj : ∀ j, holonomy e (gaugeTransform e g A) (fun τ => D.q j τ y) =
        star u * holonomy e A (fun τ => D.q j τ y) * star (star u) := fun j => by
      rw [holonomy_gaugeTransform e (fun a => (hA a).1.continuous) (hc j)
        (by simpa using D.periodic_q j y 0) hg.1 fun x h0 => by simpa [h0] using hg.2 x]
      simp only [hb0 j, star_star]
      rw [← hinv]
    simp only [hj]
    exact D.invariant_h (star u) _ (by rw [Quaternion.norm_star, hu])
  · obtain ⟨r, hr, hμ⟩ := D.support_μ
    simp [hμ y (hr.le.trans (le_of_not_ge hy))]

end Gauge

/-! ### Gradients -/

theorem frameVolume_torusModel :
    Manifold.frameVolume torusModel.toFun = Manifold.FlatTorus.haar 3 :=
  Manifold.FlatTorus.frameVolume_torusFrame_eq_haar

theorem integrable_inner_of_isConnection {ν b : Form (Manifold.FlatTorus 3)}
    (hν : IsConnection ν) (hb : IsConnection b) :
    Integrable (fun x => ∑ a, ⟪ν a x, b a x⟫) (Manifold.frameVolume torusModel.toFun) := by
  rw [frameVolume_torusModel]
  refine (Manifold.FlatTorus.memLp_haar_of_continuous ?_ 1).integrable le_rfl
  exact continuous_finsetSum _ fun a _ => (hν a).1.continuous.inner (hb a).1.continuous

/-- The gradient of the function `A ↦ ⟨ν, A⟩` is `ν`. -/
theorem isGradient_linear (A ν : Form (Manifold.FlatTorus 3)) (hA : IsConnection A)
    (hν : IsConnection ν) :
    IsGradient torusModel (fun B => l2Inner torusModel ν B) A ν := by
  refine ⟨hν, fun b hb _ => ?_⟩
  have e : ∀ s : ℝ, l2Inner torusModel ν (A + s • b) =
      l2Inner torusModel ν A + s * l2Inner torusModel ν b := by
    intro s
    simp only [l2Inner, Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [integral_add (integrable_inner_of_isConnection hν hA)
      ((integrable_inner_of_isConnection hν hb).const_mul s), integral_const_mul]
  simp only [e]
  exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (one_mul _)

/-- There is one gradient at most. -/
theorem isGradient_unique {f : Form (Manifold.FlatTorus 3) → ℝ}
    {A ν ν' : Form (Manifold.FlatTorus 3)}
    (h : IsGradient torusModel f A ν) (h' : IsGradient torusModel f A ν') : ν = ν' := by
  have hd : IsConnection (ν - ν') := fun a =>
    ⟨(h.1 a).1.sub (h'.1 a).1, fun x => by simp [(h.1 a).2 x, (h'.1 a).2 x]⟩
  have he := (h.2 _ hd fun _ => .of_compactSpace _).unique (h'.2 _ hd fun _ => .of_compactSpace _)
  have hzero : l2Inner torusModel (ν - ν') (ν - ν') = 0 := by
    have : l2Inner torusModel (ν - ν') (ν - ν') =
        l2Inner torusModel ν (ν - ν') - l2Inner torusModel ν' (ν - ν') := by
      simp only [l2Inner]
      rw [← integral_sub (integrable_inner_of_isConnection h.1 hd)
        (integrable_inner_of_isConnection h'.1 hd)]
      simp only [Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib]
    rw [this, he, sub_self]
  have hopen : (Manifold.FlatTorus.haar 3).IsOpenPosMeasure :=
    inferInstanceAs ((Measure.pi fun _ : Fin 3 =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle)).IsOpenPosMeasure)
  unfold l2Inner at hzero
  have hint := integrable_inner_of_isConnection hd hd
  rw [integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg)
    hint, frameVolume_torusModel] at hzero
  have hall := (Continuous.ae_eq_iff_eq _ (continuous_finsetSum _ fun a _ =>
    ((hd a).1.continuous.inner (hd a).1.continuous)) continuous_const).1 hzero
  funext a x
  have hx := congrFun hall x
  have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => real_inner_self_nonneg).1 hx a
    (Finset.mem_univ _)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- Zero is not the gradient of `A ↦ ⟨ν, A⟩` for `ν ≠ 0`. -/
theorem not_isGradient_zero {ν : Form (Manifold.FlatTorus 3)} (hν : IsConnection ν) (h : ν ≠ 0) :
    ¬ IsGradient torusModel (fun B => l2Inner torusModel ν B) 0 0 := fun h0 =>
  h (isGradient_unique (isGradient_linear 0 ν (fun _ => ⟨contMDiff_const, fun _ => by simp⟩) hν) h0)

/-- On a closed manifold the gradient gives the derivative in every direction. -/
theorem isGradient_iff_all_directions (f : Form (Manifold.FlatTorus 3) → ℝ)
    (A ν : Form (Manifold.FlatTorus 3)) :
    IsGradient torusModel f A ν ↔ IsConnection ν ∧ ∀ b, IsConnection b →
      HasDerivAt (fun s : ℝ => f (A + s • b)) (l2Inner torusModel ν b) 0 :=
  ⟨fun h => ⟨h.1, fun b hb => h.2 b hb fun _ => .of_compactSpace _⟩,
    fun h => ⟨h.1, fun b hb _ => h.2 b hb⟩⟩

/-- The square of the norm has the derivative `2 ⟨A, b⟩` in the direction `b`, if the inner products
are integrable. -/
theorem hasDerivAt_l2Inner_self {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {A b : Form M}
    (hA : Integrable (fun x => ∑ a, ⟪A a x, A a x⟫) (Manifold.frameVolume e.toFun))
    (hAb : Integrable (fun x => ∑ a, ⟪A a x, b a x⟫) (Manifold.frameVolume e.toFun))
    (hb : Integrable (fun x => ∑ a, ⟪b a x, b a x⟫) (Manifold.frameVolume e.toFun)) :
    HasDerivAt (fun s : ℝ => l2Inner e (A + s • b) (A + s • b)) (l2Inner e ((2 : ℝ) • A) b) 0 := by
  have h2 : l2Inner e ((2 : ℝ) • A) b = 2 * l2Inner e A b := by
    simp only [l2Inner, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, integral_const_mul]
  have h : ∀ s : ℝ, l2Inner e (A + s • b) (A + s • b) =
      l2Inner e A A + (s * (2 * l2Inner e A b) + s ^ 2 * l2Inner e b b) := by
    intro s
    simp only [l2Inner, ← integral_const_mul]
    rw [← integral_add (hAb.const_mul 2 |>.const_mul s) (hb.const_mul (s ^ 2)),
      ← integral_add hA ((hAb.const_mul 2 |>.const_mul s).fun_add (hb.const_mul (s ^ 2)))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum, real_inner_comm (A _ x)]
    ring
  simp only [h, h2]
  exact ((((hasDerivAt_id (0 : ℝ)).mul_const _).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).const_add _).congr_deriv (by simp)

/-- The gradient of the square of the norm at `A` is `2 A`. -/
theorem isGradient_sq (A : Form (Manifold.FlatTorus 3)) (hA : IsConnection A) :
    IsGradient torusModel (fun B => l2Inner torusModel B B) A ((2 : ℝ) • A) :=
  ⟨hA.smul 2, fun _ hb _ => hasDerivAt_l2Inner_self _ (integrable_inner_of_isConnection hA hA)
    (integrable_inner_of_isConnection hA hb) (integrable_inner_of_isConnection hb hb)⟩

/-- On `ℝ³`, which is not compact, the gradient of the square of the norm at a connection `A` of
compact support is `2 A` as well: only directions of compact support count. -/
theorem isGradient_sq_euclidean (A : Form (EuclideanSpace ℝ (Fin 3))) (hA : IsConnection A)
    (hc : ∀ a, HasCompactSupport (A a)) :
    IsGradient euclideanFrameModel (fun B => l2Inner euclideanFrameModel B B) A ((2 : ℝ) • A) := by
  have h : ∀ u v : Form (EuclideanSpace ℝ (Fin 3)), IsConnection u → IsConnection v →
      (∀ a, HasCompactSupport (v a)) → Integrable (fun x => ∑ a, ⟪u a x, v a x⟫)
        (Manifold.frameVolume euclideanFrameModel.toFun) := by
    intro u v hu hv hvc
    rw [frameVolume_euclideanFrameModel]
    refine integrable_finsetSum _ fun a _ => ((hu a).1.continuous.inner
      (hv a).1.continuous).integrable_of_hasCompactSupport ?_
    exact (hvc a).mono fun x hx h0 => hx (by simp only [h0, inner_zero_right])
  exact ⟨hA.smul 2, fun b hb hbc => hasDerivAt_l2Inner_self _ (h A A hA hA hc) (h A b hA hb hbc)
    (h b b hb hb hbc)⟩

/-- The value of a component at a point has no `L²` gradient. -/
theorem not_isGradient_eval (A ν : Form (Manifold.FlatTorus 3)) :
    ¬ IsGradient torusModel (fun B => (B 0 (proj 0)).imI) A ν := by
  intro hg
  set φ : Manifold.FlatTorus 3 → ℝ := fun x =>
    1 - (Manifold.FlatTorus.torusPhase ![1, 0, 0] x).re with hφdef
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ :=
    contMDiff_const.sub (Complex.reCLM.contMDiff.comp
      ((Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).2
        (Manifold.FlatTorus.contDiff_torusPhase ![1, 0, 0])))
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => by
    have := (Complex.re_le_norm _).trans_eq (Manifold.FlatTorus.norm_torusPhase ![1, 0, 0] x)
    simp only [hφdef]
    linarith
  have hd : ∀ b, IsConnection b → l2Inner torusModel ν b = (b 0 (proj 0)).imI := by
    intro b hb
    have h := hg.2 b hb fun _ => .of_compactSpace _
    have h' : HasDerivAt (fun s : ℝ => ((A + s • b) 0 (proj 0)).imI) (b 0 (proj 0)).imI 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (b 0 (proj 0)).imI).const_add
        (A 0 (proj 0)).imI)
    exact h.unique h'
  set b : Form (Manifold.FlatTorus 3) := fun a x => φ x • ν a x with hbdef
  have hb : IsConnection b := fun a =>
    ⟨hφ.smul (hg.1 a).1, fun x => by simp [hbdef, (hg.1 a).2 x]⟩
  have h0 := hd b hb
  have hz : φ (proj 0) = 0 := by
    simp [hφdef, Manifold.FlatTorus.torusPhase_proj]
  have hint := integrable_inner_of_isConnection hg.1 hb
  simp only [hbdef, hz, zero_smul, l2Inner, real_inner_smul_right]
    at h0 hint
  have hnn : ∀ x, 0 ≤ ∑ a, φ x * ⟪ν a x, ν a x⟫ := fun x =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hφ0 x) real_inner_self_nonneg
  have hopen : (Manifold.FlatTorus.haar 3).IsOpenPosMeasure :=
    inferInstanceAs ((Measure.pi fun _ : Fin 3 =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle)).IsOpenPosMeasure)
  replace h0 : ∫ x, ∑ a, φ x * ⟪ν a x, ν a x⟫ ∂Manifold.frameVolume torusModel.toFun = 0 :=
    h0.trans rfl
  rw [integral_eq_zero_iff_of_nonneg hnn hint, frameVolume_torusModel] at h0
  have hall := (Continuous.ae_eq_iff_eq _ (continuous_finsetSum _ fun a _ =>
    hφ.continuous.fun_mul ((hg.1 a).1.continuous.inner (hg.1 a).1.continuous)) continuous_const).1 h0
  have hν : ν 0 = 0 := by
    funext x
    obtain ⟨v, rfl⟩ := Manifold.FlatTorus.proj_surjective x
    set c : ℝ → Manifold.FlatTorus 3 := fun t =>
      proj (v + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hc : Continuous fun t => ν 0 (c t) :=
      (hg.1 0).1.continuous.comp ((Manifold.FlatTorus.contMDiff_proj 0).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    have hdense : Dense {t : ℝ | ν 0 (c t) = 0} := by
      refine ((Set.countable_range fun n : ℤ => (n : ℝ) - v 0).dense_compl ℝ).mono fun t ht => ?_
      have hne : φ (c t) ≠ 0 := by
        intro h
        simp only [c, hφdef, Manifold.FlatTorus.torusPhase_proj, Fin.sum_univ_three] at h
        simp [Complex.exp_re] at h
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (2 * Real.pi * (v 0 + t))).1 (by linarith)
        exact ht ⟨n, by
          have : (2 * Real.pi) * (v 0 + t) = (2 * Real.pi) * n := by linarith
          have := mul_left_cancel₀ (by positivity) this
          simp only
          linarith⟩
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hφ0 _)
        real_inner_self_nonneg).1 (congrFun hall (c t)) 0 (Finset.mem_univ _)
      exact inner_self_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hne)
    have h2 := congrFun ((continuous_const (y := (0 : ℍ[ℝ]))).ext_on hdense hc fun t ht => ht.symm)
      0
    simpa [c] using h2.symm
  have h1 := hd (constForm ![qi, 0, 0]) (fun a => ⟨contMDiff_const, fun _ => by
    fin_cases a <;> simp [constForm, qi, SingularInstanton.imUnit]⟩)
  simp [l2Inner, constForm, Fin.sum_univ_three, hν] at h1

/-- The inner product of the constant form `(i, 0, 0)` with itself is `1`: `su(2)` carries the
inner product of the imaginary quaternions and the torus the volume one. -/
theorem l2Inner_qi :
    l2Inner torusModel (constForm ![qi, 0, 0]) (constForm ![qi, 0, 0]) = 1 := by
  simp [l2Inner, constForm, Fin.sum_univ_three, frameVolume_torusModel, norm_imUnit]

/-- The gradient of the mean of the `i`-coefficient of the first component, over the torus of volume
one, is the constant form `(i, 0, 0)`: this fixes the scale of the inner product. -/
theorem isGradient_imI (A : Form (Manifold.FlatTorus 3)) (hA : IsConnection A) :
    IsGradient torusModel (fun B => ∫ x, (B 0 x).imI ∂Manifold.FlatTorus.haar 3) A
      (fun a _ => if a = 0 then qi else 0) := by
  have hν : IsConnection (fun a _ => if a = 0 then qi else 0 : Form (Manifold.FlatTorus 3)) :=
    fun a => ⟨contMDiff_const, fun _ => by
      fin_cases a <;> simp [qi, SingularInstanton.imUnit]⟩
  have e : (fun B : Form (Manifold.FlatTorus 3) =>
      ∫ x, (B 0 x).imI ∂Manifold.FlatTorus.haar 3) =
      fun B => l2Inner torusModel (fun a _ => if a = 0 then qi else 0) B := funext fun B => by
    simp [l2Inner, frameVolume_torusModel, Fin.sum_univ_three, qi, SingularInstanton.imUnit,
      Quaternion.inner_def]
  rw [e]
  exact isGradient_linear A _ hA hν

/-- The `L^p` norm of `(i, 0, 0)` on the torus of volume one is `1`, for every `p > 0`. -/
theorem sobolevNorm_constForm_qi (p : ℝ) (hp : 0 < p) :
    sobolevNorm torusModel 0 p (constForm ![qi, 0, 0]) = 1 := by
  simp [sobolevNorm, OrientedFrame.iteratedDeriv, constForm, Fin.sum_univ_three,
    frameVolume_torusModel, norm_imUnit, Real.zero_rpow hp.ne']

/-- No data contain the cubic loops: they are not immersed at the middle of the disc. -/
theorem not_cylinderData_cubicTube (D : CylinderData (Manifold.FlatTorus 3)) (j : Fin D.l) :
    D.q j ≠ cubicTube := by
  intro h
  have h1 := D.immersion_q j 0 0 (by simp)
  rw [h] at h1
  exact not_injective_mfderiv_cubicTube h1

/-- No data contain the cubic loops moved to the rim: they are not immersed at a point of the
boundary circle. -/
theorem not_cylinderData_rimCubic (D : CylinderData (Manifold.FlatTorus 3)) (j : Fin D.l) :
    D.q j ≠ fun τ y => cubicTube τ (y - EuclideanSpace.single 0 1) := by
  intro h
  have h1 := D.immersion_q j 0 (EuclideanSpace.single 0 1) (by simp)
  rw [h] at h1
  have hs : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (p.1, p.2 - EuclideanSpace.single 0 1)) (ContinuousLinearMap.id ℝ _)
      ((0 : ℝ), (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) :=
    ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).sub_const _)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => cubicTube p.1 p.2)
      ((0 : ℝ), (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) -
        EuclideanSpace.single 0 1) :=
    ((contMDiff_tube_comp (g := fun p => (p.1, ‖p.2‖ ^ 2 • p.2))
      (contDiff_fst.prodMk ((contDiff_snd.norm_sq ℝ).smul contDiff_snd))).mdifferentiable
        (by simp)) _
  have h2 := mfderiv_comp ((0 : ℝ), (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) hc
    hs.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hs.fderiv, sub_self] at h2
  exact not_injective_mfderiv_cubicTube fun v w hvw =>
    h1 (((congrFun (congrArg DFunLike.coe h2) v).trans hvw).trans
      (congrFun (congrArg DFunLike.coe h2) w).symm)

/-- No data contain the loops and the shifted loops: their base points differ in the middle. -/
theorem not_cylinderData_shiftedTube (D : CylinderData (Manifold.FlatTorus 3)) (j j' : Fin D.l) :
    ¬ (D.q j = shiftedTube ∧ D.q j' = tube) := by
  rintro ⟨h, h'⟩
  obtain ⟨η, hη, hb⟩ := D.base_q
  have h1 := hb j j' 0 0 (by simpa using hη.le) (by simp)
  rw [h, h'] at h1
  exact shiftedTube_zero_ne h1

/-- No data contain the loops and loops which cross them at the base time only. -/
theorem not_cylinderData_swayingTube (D : CylinderData (Manifold.FlatTorus 3)) (j j' : Fin D.l) :
    ¬ (D.q j = swayingTube (fun τ => Real.sin τ / 2) ∧ D.q j' = tube) := by
  rintro ⟨h, h'⟩
  obtain ⟨η, hη, hb⟩ := D.base_q
  set t : ℝ := min η 1
  have ht : 0 < t := lt_min hη one_pos
  have h1 := hb j j' t 0 (by rw [abs_of_pos ht]; exact min_le_left _ _) (by simp)
  rw [h, h'] at h1
  have hsin : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_gt_three]))
  exact swayingTube_ne_tube (φ := fun τ => Real.sin τ / 2) (τ := t) (by linarith)
    (by linarith [Real.sin_le_one t]) 0 h1

/-- No data contain loops which close only after two periods. -/
theorem not_cylinderData_slowTube (D : CylinderData (Manifold.FlatTorus 3)) (j : Fin D.l) :
    D.q j ≠ fun τ y => tube (τ / 2) y :=
  GaugeAnalysis.not_cylinderData_halfTube D j

/-- No data contain two families of loops whose base points differ only towards the rim. -/
theorem not_cylinderData_rimShift (D : CylinderData (Manifold.FlatTorus 3)) (j j' : Fin D.l) :
    ¬ (D.q j = (fun τ y => shiftedTube τ (y - EuclideanSpace.single 0 1)) ∧
      D.q j' = fun τ y => tube τ (y - EuclideanSpace.single 0 1)) :=
  GaugeAnalysis.not_cylinderData_rimShift D j j'

/-- The function of the holonomies need not be invariant when each is conjugated by itself. -/
theorem exists_not_separately_invariant :
    ∃ (D : CylinderData (Manifold.FlatTorus 3)) (g w : Fin D.l → ℍ[ℝ]),
      (∀ j, ‖g j‖ = 1) ∧ D.h (fun j => g j * w j * star (g j)) ≠ D.h w :=
  GaugeAnalysis.exists_cylinderData_not_separately_invariant

/-- No data have a density of integral one that is negative somewhere. -/
theorem not_cylinderData_signedDensity (D : CylinderData (Manifold.FlatTorus 3)) :
    D.μ ≠ fun y => 2 * discDensity y - discDensity (y - EuclideanSpace.single 0 (1 / 4)) :=
  GaugeAnalysis.not_cylinderData_signedDensity D

/-- No data have a density that reaches across the rim. -/
theorem not_cylinderData_rimDensity (D : CylinderData (Manifold.FlatTorus 3)) :
    D.μ ≠ fun y => discDensity (y - EuclideanSpace.single 0 1) :=
  GaugeAnalysis.not_cylinderData_rimDensity D

/-- The modulus of a linear functional has no gradient at its corner. -/
theorem not_isGradient_abs (ν : Form (Manifold.FlatTorus 3)) :
    ¬ IsGradient torusModel (fun B =>
      |l2Inner torusModel
        (fun a _ => ![SingularInstanton.imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3)) B|) 0 ν :=
  GaugeAnalysis.not_isGradient_abs ν

/-- The sway of the example: none while `cos τ ≥ 0`, one half at the time `π`. -/
def lateSway (τ : ℝ) : ℝ := Real.smoothTransition (-Real.cos τ) / 2

/-- Two different loops through each point of the disc, which coincide for the times in
`[-π/2, π/2]`, with the function `re (w 0 * w 1)` of their holonomies. -/
def pairOfLoops : CylinderData (Manifold.FlatTorus 3) where
  l := 2
  q := ![swayingTube lateSway, tube]
  h w := (w 0 * w 1).re
  μ := discDensity
  contMDiff_q j := by
    fin_cases j
    · exact contMDiff_swayingTube
        ((Real.smoothTransition.contDiff.comp Real.contDiff_cos.neg).div_const _)
    · exact contMDiff_tube_comp contDiff_id
  periodic_q j y τ := by
    fin_cases j
    · exact swayingTube_add_two_pi (fun s => by simp [lateSway]) τ y
    · exact tube_add_two_pi τ y
  immersion_q j τ y _ := by
    fin_cases j
    · exact injective_mfderiv_swayingTube
        (((Real.smoothTransition.contDiff.comp Real.contDiff_cos.neg).div_const _).differentiable
          (n := ∞) (by simp)) τ y
    · exact injective_mfderiv_tube τ y
  base_q := ⟨Real.pi / 2, by positivity, fun j j' τ y hτ _ => by
    have e : ∀ i : Fin 2, (![swayingTube lateSway, tube] : Fin 2 → _) i τ y = tube τ y := by
      intro i
      fin_cases i
      · have hc : 0 ≤ Real.cos τ :=
          Real.cos_nonneg_of_mem_Icc ⟨(abs_le.1 hτ).1, (abs_le.1 hτ).2⟩
        simp [swayingTube, lateSway, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hc)]
      · rfl
    rw [e j, e j']⟩
  contDiff_h := by
    exact (LinearMap.toContinuousLinearMap
      ({ toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        ℍ[ℝ] →ₗ[ℝ] ℝ)).contDiff.comp
      ((contDiff_apply ℝ ℍ[ℝ] 0).mul (contDiff_apply ℝ ℍ[ℝ] 1))
  invariant_h g w hg := by
    have hg' : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hg, one_mul]
    have hs : star g * g = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hg]; simp
    have e : g * w 0 * star g * (g * w 1 * star g) = g * (w 0 * w 1) * star g := by
      calc g * w 0 * star g * (g * w 1 * star g)
          = g * w 0 * (star g * g) * w 1 * star g := by simp only [mul_assoc]
        _ = g * (w 0 * w 1) * star g := by rw [hs]; simp [mul_assoc]
    rw [e]
    simp
    linear_combination ((w 0).re * (w 1).re - (w 0).imI * (w 1).imI - (w 0).imJ * (w 1).imJ -
      (w 0).imK * (w 1).imK) * hg'
  contDiff_μ := ContDiffBump.contDiff_normed _
  nonneg_μ y := ContDiffBump.nonneg_normed _ y
  support_μ := ⟨1 / 2, by norm_num, fun y hy => Function.notMem_support.1 fun h => by
    rw [discDensity, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h
    exact absurd h hy.not_gt⟩
  integral_μ := ContDiffBump.integral_normed _

/-- There are data of several loops which coincide near the base time and differ elsewhere. -/
theorem exists_cylinderData_pairOfLoops : ∃ (D : CylinderData (Manifold.FlatTorus 3))
    (j j' : Fin D.l), D.q j Real.pi 0 ≠ D.q j' Real.pi 0 :=
  ⟨pairOfLoops, (0 : Fin 2), (1 : Fin 2),
    swayingTube_ne_tube (φ := lateSway) (by simp [lateSway, Real.smoothTransition.one_of_one_le])
      (by simp [lateSway, Real.smoothTransition.one_of_one_le]; norm_num) 0⟩

/-- Two data with one loop each and the same function and density are not within `1` of each
other when their loops differ by half a turn in the middle of the disc. -/
theorem not_isNear_shiftedTube (D D' : CylinderData (Manifold.FlatTorus 3)) (hl : D.l = 1)
    (hq : ∀ j, D.q j = shiftedTube) (_hl' : D'.l = 1) (hq' : ∀ j, D'.q j = tube) :
    ¬ D.IsNear D' (![fun q => (Manifold.FlatTorus.torusPhase ![1, 0, 0] q).re] :
      Fin 1 → Manifold.FlatTorus 3 → ℝ) 0 := by
  rintro ⟨hll, h⟩
  have h1 := (h 0 le_rfl).1 ⟨0, by omega⟩ 0 0 (0 : EuclideanSpace ℝ (Fin 2)) (by simp)
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h1
  simp only [hq, hq', Matrix.cons_val_zero] at h1
  have e : ∀ t, (Manifold.FlatTorus.torusPhase ![1, 0, 0] (tube t 0)).re = Real.cos t := by
    intro t
    rw [tube, Manifold.FlatTorus.torusPhase_proj, tubeMap_apply]
    have hs : (2 * Real.pi * Complex.I * ∑ j : Fin 3, ((![1, 0, 0] : Fin 3 → ℤ) j : ℂ) *
        (((t / (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) j : ℂ)) = (t : ℂ) * Complex.I := by
      simp [Fin.sum_univ_three]
      field_simp
    simp only [PiLp.zero_apply]
    rw [hs, Complex.exp_ofReal_mul_I_re]
  have hb : discBump (0 : EuclideanSpace ℝ (Fin 2)) = 1 :=
    discBump.one_of_mem_closedBall (by simp [discBump])
  rw [shiftedTube, hb, mul_one, zero_add, e, e, Real.cos_pi, Real.cos_zero] at h1
  norm_num at h1

/-- One loop through each point of the disc, swaying by `φ`, with the function `0`. -/
def swayData (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hp : Function.Periodic φ (2 * Real.pi)) :
    CylinderData (Manifold.FlatTorus 3) where
  l := 1
  q _ := swayingTube φ
  h _ := 0
  μ := discDensity
  contMDiff_q _ := contMDiff_swayingTube hφ
  periodic_q _ y τ := swayingTube_add_two_pi hp τ y
  immersion_q _ τ y _ := injective_mfderiv_swayingTube (hφ.differentiable (by simp)) τ y
  base_q := ⟨1, one_pos, fun _ _ _ _ _ _ => rfl⟩
  contDiff_h := contDiff_const
  invariant_h _ _ _ := rfl
  contDiff_μ := ContDiffBump.contDiff_normed _
  nonneg_μ y := ContDiffBump.nonneg_normed _ y
  support_μ := ⟨1 / 2, by norm_num, fun y hy => Function.notMem_support.1 fun h => by
    rw [discDensity, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h
    exact absurd h hy.not_gt⟩
  integral_μ := ContDiffBump.integral_normed _

/-- Across the swaying loops the phase of the second coordinate is that of the sway. -/
theorem torusPhase_swayingTube (φ : ℝ → ℝ) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.FlatTorus.torusPhase ![0, 1, 0] (swayingTube φ τ y)).im =
      Real.sin (2 * Real.pi * (y 0 + φ τ)) := by
  rw [swayingTube, tube, Manifold.FlatTorus.torusPhase_proj, tubeMap_apply]
  rw [show (2 * Real.pi * Complex.I * ∑ j : Fin 3, ((![0, 1, 0] : Fin 3 → ℤ) j : ℂ) *
      ((((τ / (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (y + φ τ • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) 0 •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (y + φ τ • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) 1 •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) j : ℝ) : ℂ)) =
      ((2 * Real.pi * (y 0 + φ τ) : ℝ) : ℂ) * Complex.I by
    simp [Fin.sum_univ_three]
    ring, Complex.exp_ofReal_mul_I_im]

/-- **Nearness sees velocities**: loops which sway fast by a small amount are close to the straight
ones point by point, with the same function and density, but not near to the order one. -/
theorem exists_close_loops_not_isNear :
    ∃ (D D' : CylinderData (Manifold.FlatTorus 3)) (Φ : Fin 1 → Manifold.FlatTorus 3 → ℝ),
      D.l = 1 ∧ D'.l = 1 ∧ (∀ w, D.h w = 0) ∧ (∀ w, D'.h w = 0) ∧ D.μ = D'.μ ∧
      (∀ j j' τ y, |Φ 0 (D.q j τ y) - Φ 0 (D'.q j' τ y)| < 1 / 2) ∧ ¬ D.IsNear D' Φ 1 := by
  set φ : ℝ → ℝ := fun τ => Real.sin (8 * τ) / 16 with hφ
  have hc : ContDiff ℝ ∞ φ := (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
  have hp : Function.Periodic φ (2 * Real.pi) := fun τ => by
    rw [hφ]
    simp only
    rw [show 8 * (τ + 2 * Real.pi) = 8 * τ + (8 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  refine ⟨swayData (fun _ => 0) contDiff_const fun _ => rfl, swayData φ hc hp,
    fun _ q => (Manifold.FlatTorus.torusPhase ![0, 1, 0] q).im, rfl, rfl, fun _ => rfl,
    fun _ => rfl, rfl, fun _ _ τ y => ?_, fun ⟨hl, h⟩ => ?_⟩
  · simp only [swayData, torusPhase_swayingTube, add_zero]
    refine (Real.dist_eq _ _ ▸ Real.lipschitzWith_sin.dist_le_mul _ _).trans_lt ?_
    have hs : |φ τ| ≤ 1 / 16 := by
      rw [hφ, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by norm_num)
    rw [Real.dist_eq, mul_add, sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
    simp only [NNReal.coe_one, one_mul]
    nlinarith [Real.pi_lt_d2, abs_nonneg (φ τ), Real.pi_pos]
  · have h1 := (h 1 le_rfl).1 (0 : Fin 1) 0 0 0 (by simp)
    set f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p => Real.sin (2 * Real.pi * p.2 0)
    set g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p => Real.sin (2 * Real.pi * (p.2 0 + φ p.1))
    have hy : Differentiable ℝ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 :=
      ((EuclideanSpace.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).differentiable
    have hg : Differentiable ℝ g := Real.differentiable_sin.comp
      ((hy.add ((hc.differentiable (by simp)).comp differentiable_fst)).const_mul _)
    have hf : Differentiable ℝ f := Real.differentiable_sin.comp (hy.const_mul _)
    have line : HasDerivAt (fun t : ℝ => (t, (0 : EuclideanSpace ℝ (Fin 2)))) (1, 0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)
    have hf1 : fderiv ℝ f (0, 0) (1, 0) = 0 :=
      ((hf (0, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) line).unique (by
        simpa [f, Function.comp_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hg1 : fderiv ℝ g (0, 0) (1, 0) = Real.pi :=
      ((hg (0, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) line).unique (by
        have h8 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (Real.sin (8 * t) / 16))
            (2 * Real.pi * (Real.cos (8 * 0) * (8 * 1) / 16)) 0 :=
          ((((hasDerivAt_id (0 : ℝ)).const_mul 8).sin).div_const 16).const_mul _
        have := h8.sin
        simp only [mul_zero, Real.sin_zero, zero_div, Real.cos_zero] at this
        simp only [g, Function.comp_def, PiLp.zero_apply, zero_add]
        refine this.congr_deriv ?_
        ring)
    have h2 : ‖iteratedFDeriv ℝ 1 f (0, 0) - iteratedFDeriv ℝ 1 g (0, 0)‖ < 1 / 2 := by
      simp only [swayData, torusPhase_swayingTube] at h1
      norm_num at h1
      exact h1
    have h3 := (iteratedFDeriv ℝ 1 f (0, 0) - iteratedFDeriv ℝ 1 g (0, 0)).le_opNorm
      fun _ => (1, 0)
    rw [sub_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
      hf1, hg1, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h3
    simp [Prod.norm_def] at h3
    linarith [Real.pi_gt_three]

/-- Data without loops, with the constant `c` as function. -/
def constantData (c : ℝ) : CylinderData (Manifold.FlatTorus 3) := axisData 0 c 0

/-- Data with one loop are near, to the order zero, when their functions differ only outside the
ball of radius `2`, which contains all values of holonomies, and the rest agrees. -/
theorem isNear_of_eq_inside : ∀ D D' : CylinderData (Manifold.FlatTorus 3), D.l = 1 → D'.l = 1 →
    (∀ w, D.h w = 0) → (∀ w, (∀ j, (w j).re ≤ 2) → D'.h w = 0) → D.μ = D'.μ →
    D.IsNear D' (Fin.elim0 : Fin 0 → Manifold.FlatTorus 3 → ℝ) 0 := by
  intro D D' hl hl' h0 h2 hμ
  refine ⟨hl'.trans hl.symm, fun i hi => ?_⟩
  obtain rfl : i = 0 := Nat.le_zero.1 hi
  refine ⟨fun j n => n.elim0, fun w hw => ?_, fun y => by simp [hμ]⟩
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, h0, h2 _ fun j => ?_]
  · norm_num
  · have h3 := (norm_le_pi_norm w (Fin.cast (hl'.trans hl.symm) j)).trans hw
    have h1 : (w (Fin.cast (hl'.trans hl.symm) j)).re ^ 2 ≤
        ‖w (Fin.cast (hl'.trans hl.symm) j)‖ ^ 2 := by
      rw [sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      nlinarith
    nlinarith [norm_nonneg (w (Fin.cast (hl'.trans hl.symm) j))]

/-- The constants `0` and `3/5` are near to the order zero, where the tolerance is one. -/
theorem isNear_constants : ∀ D D' : CylinderData (Manifold.FlatTorus 3), D.l = 0 → D'.l = 0 →
    (∀ w, D.h w = 0) → (∀ w, D'.h w = 3 / 5) → D.μ = D'.μ →
    D.IsNear D' (Fin.elim0 : Fin 0 → Manifold.FlatTorus 3 → ℝ) 0 := by
  intro D D' hl hl' h0 h1 hμ
  refine ⟨hl'.trans hl.symm, fun i hi => ?_⟩
  obtain rfl : i = 0 := Nat.le_zero.1 hi
  refine ⟨fun j n => n.elim0, fun w _ => ?_, fun y => by simp [hμ]⟩
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, h0, h1]
  norm_num

/-- They are not near to the order one: the values themselves count and the tolerance is one
half. -/
theorem not_isNear_constants : ∀ D D' : CylinderData (Manifold.FlatTorus 3),
    D.l = 0 → D'.l = 0 → (∀ w, D.h w = 0) → (∀ w, D'.h w = 3 / 5) → D.μ = D'.μ →
    ¬ D.IsNear D' (Fin.elim0 : Fin 0 → Manifold.FlatTorus 3 → ℝ) 1 := by
  rintro D D' - - h0 h1 - ⟨hl, h⟩
  have h2 := (h 0 (Nat.zero_le 1)).2.1 0 (by simp)
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, h0, h1] at h2
  norm_num at h2

/-- The data with one loop round the first circle and the function `sin (4 re w) / 4`. -/
def waveData : CylinderData (Manifold.FlatTorus 3) :=
  { axisData 1 0 0 with
    h := fun w => Real.sin (4 * (axisData 1 0 1).h w) / 4
    contDiff_h := (Real.contDiff_sin.comp
      (contDiff_const.mul (axisData 1 0 1).contDiff_h)).div_const 4
    invariant_h := fun g w hg =>
      congrArg (fun x => Real.sin (4 * x) / 4) ((axisData 1 0 1).invariant_h g w hg) }

/-- The derivatives count: functions that differ by less than one half everywhere are not near to
the order one when their first derivatives differ by one. -/
theorem exists_close_not_isNear : ∃ D D' : CylinderData (Manifold.FlatTorus 3),
    D.l = 1 ∧ D'.l = 1 ∧ D.μ = D'.μ ∧ (∀ w w', |D.h w - D'.h w'| < 1 / 2) ∧
      ¬ D.IsNear D' (Fin.elim0 : Fin 0 → Manifold.FlatTorus 3 → ℝ) 1 := by
  refine ⟨axisData 1 0 0, waveData, rfl, rfl, rfl, fun w w' => ?_, ?_⟩
  · rw [show (axisData 1 0 0).h w = 0 by simp [axisData], zero_sub, abs_neg,
      show waveData.h w' = Real.sin (4 * (axisData 1 0 1).h w') / 4 from rfl, abs_div,
      abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith [Real.abs_sin_le_one (4 * (axisData 1 0 1).h w')]
  · rintro ⟨hl, h⟩
    have h1 := (h 1 le_rfl).2.1 0 (by simp)
    have e0 : (axisData 1 0 0).h = fun _ => (0 : ℝ) := funext fun w => by simp [axisData]
    rw [e0, iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, zero_sub, norm_neg,
      norm_iteratedFDeriv_one] at h1
    let f : (Fin 1 → ℍ[ℝ]) → ℝ := waveData.h
    have hf : Differentiable ℝ f := waveData.contDiff_h.differentiable (by simp)
    change ‖fderiv ℝ f 0‖ < _ at h1
    have hd : HasDerivAt (fun s : ℝ => f (s • fun _ => 1)) 1 0 := by
      have e : (fun s : ℝ => f (s • fun _ => (1 : ℍ[ℝ]))) = fun s => Real.sin (4 * s) / 4 :=
        funext fun s => by simp [f, waveData, axisData]
      rw [e]
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 4).sin).div_const 4
    have hc : HasDerivAt (fun s : ℝ => f (s • fun _ => 1))
        (fderiv ℝ f 0 fun _ => 1) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => s • fun _ : Fin 1 => (1 : ℍ[ℝ])) (fun _ => 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (fun _ : Fin 1 => (1 : ℍ[ℝ]))
      exact (hf 0).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)
    have h2 := (fderiv ℝ f 0).le_opNorm fun _ => 1
    rw [hc.unique hd, pi_norm_const, norm_one, norm_one, mul_one] at h2
    norm_num at h1
    linarith

/-- A bump about the point `(1/2, 0)` of the disc. -/
def offBump : ContDiffBump (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The data without loops, with the function `0` and the density about `(1/2, 0)`. -/
def offCentreData : CylinderData (Manifold.FlatTorus 3) :=
  { axisData 0 0 0 with
    μ := offBump.normed volume
    contDiff_μ := ContDiffBump.contDiff_normed _
    nonneg_μ := fun y => ContDiffBump.nonneg_normed _ y
    support_μ := ⟨3 / 4, by norm_num, fun y hy => Function.notMem_support.1 fun h => by
      rw [ContDiffBump.support_normed_eq, mem_ball_iff_norm] at h
      have h1 := norm_le_norm_add_norm_sub' y (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ))
      rw [PiLp.norm_single] at h1
      norm_num [offBump] at h h1
      linarith⟩
    integral_μ := ContDiffBump.integral_normed _ }

/-- The densities count: data without loops and with the same constant are not near when their
densities are bumps about different points. -/
theorem exists_densities_not_isNear : ∃ D D' : CylinderData (Manifold.FlatTorus 3),
    D.l = 0 ∧ D'.l = 0 ∧ (∀ w w', D.h w = D'.h w') ∧
      ¬ D.IsNear D' (Fin.elim0 : Fin 0 → Manifold.FlatTorus 3 → ℝ) 0 := by
  refine ⟨axisData 0 0 0, offCentreData, rfl, rfl, fun w w' => by
    simp [axisData, offCentreData], ?_⟩
  rintro ⟨hl, h⟩
  have h1 := (h 0 le_rfl).2.2 (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ))
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h1
  have e : (axisData 0 0 0).μ (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) = 0 :=
    Function.notMem_support.1 fun h2 => by
      simp only [axisData, discDensity, ContDiffBump.support_normed_eq, mem_ball_zero_iff,
        PiLp.norm_single] at h2
      norm_num at h2
  rw [e, zero_sub, norm_neg, Real.norm_eq_abs] at h1
  have hi : ∫ y, offBump y ∂volume ≤ (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (Metric.closedBall (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) offBump.rOut) :=
    offBump.integral_le_measure_closedBall volume
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two] at hi
  norm_num [offBump, Real.pi_pos.le] at hi
  have hpos : (0 : ℝ) < ∫ y, offBump y ∂volume := offBump.integral_pos
  have hone : offBump (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) = 1 :=
    offBump.one_of_mem_closedBall (Metric.mem_closedBall_self offBump.rIn_pos.le)
  simp only [offCentreData, ContDiffBump.normed_def, hone] at h1
  rw [abs_of_pos (div_pos one_pos hpos), div_lt_iff₀ hpos] at h1
  unfold offBump at h1
  norm_num at h1 hi
  nlinarith [Real.pi_lt_d2]

/-- The density of the disc with a ripple of the height `a` and the frequency `b` in the first
coordinate. -/
def rippledDensity (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  discDensity y * (1 + a * Real.sin (b * y 0))

theorem discDensity_neg (y : EuclideanSpace ℝ (Fin 2)) : discDensity (-y) = discDensity y :=
  ContDiffBump.normed_neg _ y

/-- The ripple does not change the integral. -/
theorem integral_rippledDensity (a b : ℝ) : ∫ y, rippledDensity a b y = 1 := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin 2) => a * Real.sin (b * y 0) := by fun_prop
  have hi : Integrable discDensity := ContDiffBump.integrable_normed _
  have hcs : HasCompactSupport discDensity := ContDiffBump.hasCompactSupport_normed _
  have hd : Continuous discDensity := ContDiffBump.continuous_normed _
  have hodd : ∫ y, discDensity y * (a * Real.sin (b * y 0)) = 0 := by
    have h := integral_neg_eq_self (fun y => discDensity y * (a * Real.sin (b * y 0))) volume
    have e : (fun y : EuclideanSpace ℝ (Fin 2) =>
        discDensity (-y) * (a * Real.sin (b * (-y) 0))) =
        fun y => -(discDensity y * (a * Real.sin (b * y 0))) := funext fun y => by
      simp [discDensity_neg]
    rw [e, integral_neg] at h
    linarith
  have hi' : Integrable fun y : EuclideanSpace ℝ (Fin 2) =>
      discDensity y * (a * Real.sin (b * y 0)) :=
    (hd.mul hc).integrable_of_hasCompactSupport hcs.mul_right
  simp only [rippledDensity, mul_add, mul_one]
  rw [integral_add hi hi', hodd, add_zero]
  exact ContDiffBump.integral_normed _

/-- The density is positive and largest at the centre. -/
theorem discDensity_zero_pos_and_le :
    0 < discDensity 0 ∧ ∀ y, discDensity y ≤ discDensity 0 := by
  unfold discDensity
  set f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have h0 : f 0 = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  have hp : 0 < ∫ y, f y := f.integral_pos
  refine ⟨?_, fun y => ?_⟩
  · rw [f.normed_def, h0]
    exact div_pos one_pos hp
  · rw [f.normed_def, f.normed_def, h0]
    exact div_le_div_of_nonneg_right f.le_one hp.le

/-- At the centre the ripple changes the derivative in the first direction by its slope. -/
theorem fderiv_rippledDensity (a b : ℝ) :
    fderiv ℝ (rippledDensity a b) 0 (EuclideanSpace.single 0 1) =
      fderiv ℝ discDensity 0 (EuclideanSpace.single 0 1) + discDensity 0 * (a * b) := by
  have hd : HasFDerivAt discDensity (fderiv ℝ discDensity 0) 0 :=
    ((ContDiffBump.contDiff_normed _ (n := 1)).differentiable (by simp) _).hasFDerivAt
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => 1 + a * Real.sin (b * y 0))
      ((a * b) • p) 0 := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => b * y 0)
        (b • p) 0 :=
      p.hasFDerivAt.const_mul b
    refine ((h1.sin.const_mul a).const_add 1).congr_fderiv ?_
    simp [smul_smul]
  rw [show fderiv ℝ (rippledDensity a b) 0 = _ from (hd.mul hs).fderiv]
  simp [p]
  ring

/-- Data without loops, with the function `0` and a rippled density. -/
def rippledData (a b : ℝ) (ha : |a| ≤ 1) : CylinderData (Manifold.FlatTorus 3) :=
  { axisData 0 0 0 with
    μ := rippledDensity a b
    contDiff_μ := (axisData 0 0 0).contDiff_μ.mul
      (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff))))
    nonneg_μ := fun y => mul_nonneg ((axisData 0 0 0).nonneg_μ y) (by
      have h := abs_le.1 ((abs_mul a (Real.sin (b * y 0))).trans_le
        (mul_le_one₀ ha (abs_nonneg _) (Real.abs_sin_le_one _)))
      linarith [h.1])
    support_μ := by
      obtain ⟨r, hr, h⟩ := (axisData 0 0 0).support_μ
      exact ⟨r, hr, fun y hy => mul_eq_zero_of_left (h y hy) _⟩
    integral_μ := integral_rippledDensity a b }

/-- The derivatives of the densities count: densities that differ by less than one half everywhere
are not near to the order one when a small fast ripple tells them apart. -/
theorem exists_close_densities_not_isNear : ∃ D D' : CylinderData (Manifold.FlatTorus 3),
    D.l = 0 ∧ D'.l = 0 ∧ (∀ w w', D.h w = D'.h w') ∧ (∀ y, |D.μ y - D'.μ y| < 1 / 2) ∧
      ¬ D.IsNear D' (Fin.elim0 : Fin 0 → Manifold.FlatTorus 3 → ℝ) 1 := by
  obtain ⟨hS, hle⟩ := discDensity_zero_pos_and_le
  set S := discDensity 0
  set a := 1 / (2 * (S + 1)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]
    linarith
  have haS : S * a < 1 / 2 := by
    rw [ha, mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  refine ⟨axisData 0 0 0, rippledData a (1 / (S * a)) (by rwa [abs_of_pos ha0]), rfl, rfl,
    fun w w' => by simp [axisData, rippledData], fun y => ?_, ?_⟩
  · change |discDensity y - discDensity y * (1 + a * Real.sin (1 / (S * a) * y 0))| < 1 / 2
    have h0 : 0 ≤ discDensity y := (axisData 0 0 0).nonneg_μ y
    rw [show discDensity y - discDensity y * (1 + a * Real.sin (1 / (S * a) * y 0)) =
      -(discDensity y * a * Real.sin (1 / (S * a) * y 0)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (mul_nonneg h0 ha0.le)]
    exact (mul_le_of_le_one_right (mul_nonneg h0 ha0.le) (Real.abs_sin_le_one _)).trans_lt
      ((mul_le_mul_of_nonneg_right (hle y) ha0.le).trans_lt haS)
  · rintro ⟨hl, h⟩
    have h1 := (h 1 le_rfl).2.2 0
    have h2 := (iteratedFDeriv ℝ 1 discDensity 0 -
      iteratedFDeriv ℝ 1 (rippledDensity a (1 / (S * a))) 0).le_opNorm
        fun _ => EuclideanSpace.single 0 1
    rw [sub_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
      fderiv_rippledDensity] at h2
    have h3 : S * (a * (1 / (S * a))) = 1 := by field_simp
    change ‖iteratedFDeriv ℝ 1 discDensity 0 -
      iteratedFDeriv ℝ 1 (rippledDensity a (1 / (S * a))) 0‖ < _ at h1
    rw [h3] at h2
    norm_num at h1 h2
    linarith

/-- Only the values count for the `C⁰` size. -/
theorem hasCBound_zero_order : ∀ A : Form (Manifold.FlatTorus 3), (∀ a x, ‖A a x‖ ≤ 1) →
    HasCBound torusModel 0 1 A := by
  intro A hA w hw a x
  obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
  exact hA a x

/-- The derivative of order one counts for the `C¹` size. -/
theorem not_hasCBound_circleLoop : ¬ HasCBound torusModel 1 1 ![circleLoop qi, 0, 0] := by
  intro h
  have h1 := h [0] le_rfl 0 (0 : Manifold.FlatTorus 3)
  simp [OrientedFrame.iteratedDeriv, norm_smul, norm_imUnit, abs_of_pos Real.pi_pos] at h1
  nlinarith [Real.pi_gt_three]

/-! ### Spaces of perturbations -/

/-- Families of perturbations exist, with all weights one. -/
theorem exists_family_weight_one :
    ∃ F : PerturbationFamily torusModel, ∀ i, F.weight i = 1 :=
  ⟨constantFamily, fun _ => rfl⟩

/-- On an open manifold, such as Euclidean space, there are no families of perturbations. -/
theorem isEmpty_family_euclidean : IsEmpty (PerturbationFamily euclideanFrameModel) :=
  ⟨fun P => not_compactSpace_iff.2 inferInstance P.compactSpace⟩

/-- The weights dominate the functions: no family with weights one has values `i` at the `i`-th
place. -/
theorem not_family_unbounded :
    ¬ ∃ F : PerturbationFamily torusModel,
      (∀ i, F.weight i = 1) ∧ ∀ (i : ℕ) (A : Form (Manifold.FlatTorus 3)),
        IsConnection A → (F.data i).eval torusModel A = i := by
  rintro ⟨F, hw, hF⟩
  obtain ⟨K, hK⟩ := F.bound_eval 0
  obtain ⟨i, hi⟩ := exists_nat_gt K
  have hz : IsConnection (0 : Form (Manifold.FlatTorus 3)) := fun _ =>
    ⟨contMDiff_const, fun _ => by simp⟩
  have h := hK i 0 0 hz hz fun w _ a x => by
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 ‹_›)
    simp [OrientedFrame.iteratedDeriv]
  rw [hw, mul_one, iteratedDeriv_zero] at h
  simp only [smul_zero, add_zero, hF i 0 hz] at h
  rw [abs_of_nonneg (Nat.cast_nonneg i)] at h
  linarith

section Space

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- The element with the coefficient `c` at `i` and zero elsewhere. -/
def singleElement (i : ℕ) (c : ℝ) : P.Element :=
  ⟨Pi.single i c, summable_of_ne_finset_zero (s := {i}) fun j hj => by
    simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hj)]⟩

/-- Zero has norm zero. -/
theorem norm_zero_element : P.norm P.zero = 0 := by
  simp [PerturbationFamily.norm, PerturbationFamily.zero]

/-- The norm of the element with one coefficient `c` at `i` is `C i |c|`. -/
theorem norm_singleElement (i : ℕ) (c : ℝ) :
    P.norm (singleElement P i c) = P.weight i * |c| := by
  rw [PerturbationFamily.norm, tsum_eq_single i fun j hj => by
    simp [singleElement, Pi.single_eq_of_ne hj]]
  simp [singleElement]

/-- The norms of elements with coefficients at two indices add: the norm is a weighted sum and not
a supremum. -/
theorem norm_of_two_indices (π : P.Element) (i j : ℕ) (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → π.1 k = 0) :
    P.norm π = P.weight i * |π.1 i| + P.weight j * |π.1 j| := by
  rw [PerturbationFamily.norm, tsum_eq_sum (s := {i, j}) fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [h k hk.1 hk.2]]
  exact Finset.sum_pair hij

/-- The norm is subadditive. -/
theorem norm_le_add (π π' ρ : P.Element) (h : ρ.1 = π.1 + π'.1) :
    P.norm ρ ≤ P.norm π + P.norm π' := by
  rw [PerturbationFamily.norm, PerturbationFamily.norm, PerturbationFamily.norm,
    ← π.2.tsum_add π'.2]
  refine ρ.2.tsum_le_tsum (fun k => ?_) (π.2.add π'.2)
  rw [h, Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (P.weight_pos k).le

/-- The norm is absolutely homogeneous. -/
theorem norm_eq_mul (π ρ : P.Element) (c : ℝ) (h : ρ.1 = c • π.1) :
    P.norm ρ = |c| * P.norm π := by
  rw [PerturbationFamily.norm, PerturbationFamily.norm, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [h, Pi.smul_apply, smul_eq_mul, abs_mul]
  ring

/-- Only zero has norm zero. -/
theorem eq_zero_of_norm_eq_zero (π : P.Element) (h : P.norm π = 0) : π = P.zero := by
  refine Subtype.ext (funext fun i => ?_)
  have hn : ∀ j, 0 ≤ P.weight j * |π.1 j| := fun j =>
    mul_nonneg (P.weight_pos j).le (abs_nonneg _)
  have hs : HasSum (fun j => P.weight j * |π.1 j|) 0 := h ▸ π.2.hasSum
  have hi := congrFun ((hasSum_zero_iff_of_nonneg hn).1 hs) i
  exact abs_eq_zero.1 ((mul_eq_zero.1 hi).resolve_left (P.weight_pos i).ne')

/-- The zero perturbation has gradient zero. -/
theorem gradient_zero (A : Form M) : P.gradient P.zero A = 0 := by
  funext a x
  simp [PerturbationFamily.gradient, PerturbationFamily.zero]

/-- The gradient of the element with one coefficient is that multiple of the gradient. -/
theorem gradient_singleElement (i : ℕ) (c : ℝ) (A : Form M) :
    P.gradient (singleElement P i c) A = c • P.grad i A := by
  funext a x
  rw [PerturbationFamily.gradient, tsum_eq_single i fun j hj => by
    simp [singleElement, Pi.single_eq_of_ne hj]]
  simp [singleElement]

/-- The zero perturbation has derivative of the gradient zero. -/
theorem gradientDeriv_zero (A b : Form M) : P.gradientDeriv P.zero A b = 0 := by
  funext a x
  simp [PerturbationFamily.gradientDeriv, gradient_zero]

/-- The gradient of the element with one coefficient is the `L²` gradient of the function which
that element stands for. -/
theorem isGradient_gradient_singleElement (i : ℕ) (c : ℝ) (A : Form M) (hA : IsConnection A) :
    IsGradient e (P.eval (singleElement P i c)) A (P.gradient (singleElement P i c) A) := by
  obtain ⟨hν, hd⟩ := P.isGradient i A hA
  rw [gradient_singleElement]
  have heval : P.eval (singleElement P i c) = fun B => c * (P.data i).eval e B := by
    funext B
    rw [PerturbationFamily.eval, tsum_eq_single i fun j hj => by
      simp [singleElement, Pi.single_eq_of_ne hj]]
    simp [singleElement]
  rw [heval]
  refine ⟨fun a => ⟨((c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hν a).1),
    fun x => by simp [(hν a).2 x]⟩, fun b hb hc => ?_⟩
  refine ((hd b hb hc).const_mul c).congr_deriv ?_
  simp only [l2Inner, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, integral_const_mul]

/-- The norm of the normed space is the weighted sum, its zero the zero perturbation and its sum
the sum of the coefficients. -/
theorem element_structure (π π' : P.Element) :
    ‖π‖ = P.norm π ∧ (0 : P.Element) = P.zero ∧ (π + π').1 = π.1 + π'.1 :=
  ⟨rfl, rfl, rfl⟩

/-- Up to the weights the elements are Mathlib's space `ℓ¹`: multiplying the coefficients by the
weights is a linear isometry onto it. -/
theorem exists_linearIsometryEquiv_lp :
    ∃ T : P.Element ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 1, ∀ π i, T π i = P.weight i * π.1 i :=
  ⟨{ P.toLp with
      map_add' := fun _ _ => lp.ext (funext fun _ => mul_add _ _ _)
      map_smul' := fun _ _ => lp.ext (funext fun _ => mul_left_comm _ _ _)
      norm_map' := P.isometry_toLp.norm_map_of_map_zero
        (lp.ext (funext fun _ => mul_zero _)) }, fun _ _ => rfl⟩

/-- The elements form a separable Banach space. -/
theorem separable_banach :
    CompleteSpace P.Element ∧ TopologicalSpace.SeparableSpace P.Element :=
  ⟨P.completeSpace_element, P.separableSpace_element⟩

/-- The series of every element converges to a function which is bounded by a multiple of the
norm. -/
theorem summable_and_bounded :
    (∀ (π : P.Element) A, IsConnection A →
      Summable fun i => π.1 i * (P.data i).eval e A) ∧
    ∃ K : ℝ, ∀ (π : P.Element) A, IsConnection A → |P.eval π A| ≤ K * P.norm π :=
  ⟨fun π _ hA => P.summable_eval π hA, P.exists_abs_eval_le⟩

/-- For every element the series of the gradients converges, to a smooth imaginary form bounded
by a multiple of the norm, which is the gradient of the function of the element. -/
theorem gradient_converges :
    (∀ (π : P.Element) A, IsConnection A →
      (∀ a x, Summable fun i => π.1 i • P.grad i A a x) ∧ IsConnection (P.gradient π A) ∧
        IsGradient e (P.eval π) A (P.gradient π A)) ∧
    ∃ K : ℝ, ∀ (π : P.Element) A, IsConnection A → ∀ a x,
      ‖P.gradient π A a x‖ ≤ K * P.norm π :=
  ⟨fun π _ hA => ⟨P.summable_gradient π hA, P.isConnection_gradient π hA,
    P.isGradient_gradient π hA⟩, P.exists_norm_gradient_le⟩

/-- The gradient of every element is Lipschitz in every `L^p`, `p ≥ 1`, with a constant
proportional to the norm. -/
theorem gradient_lipschitz : ∃ K, ∀ (π : P.Element) (p : ℝ) (A A' : Form M), 1 ≤ p →
    IsConnection A → IsConnection A' →
      sobolevNorm e 0 p (P.gradient π A - P.gradient π A') ≤
        K * P.norm π * sobolevNorm e 0 p (A - A') :=
  P.exists_lipschitz_gradient

/-- The gradient of an element with one coefficient grows in `L^p_m` at most like the `m`-th power
of the connection, by the norm of the element. -/
theorem gradient_sobolev (m p : ℕ) (hp : 2 ≤ p) (hmp : 2 < m * p) :
    ∃ K, ∀ i (c : ℝ) A, IsConnection A →
      sobolevNorm e m p (P.gradient (singleElement P i c) A) ≤
        K * P.norm (singleElement P i c) * (1 + sobolevNorm e m p A) ^ m := by
  obtain ⟨K, hK⟩ := P.exists_sobolevNorm_smul_grad_le m p hp hmp
  refine ⟨K, fun i c A hA => ?_⟩
  rw [norm_singleElement, gradient_singleElement]
  exact hK i c A hA

end Space

/-- In the constant family only zero has norm zero: every element has a finite weighted sum of
absolute values. -/
theorem eq_zero_of_norm_eq_zero_constantFamily :
    ∀ π : constantFamily.Element, constantFamily.norm π = 0 → π = constantFamily.zero :=
  eq_zero_of_norm_eq_zero constantFamily

/-- With weights one the element with one coefficient `2` has norm `2`. -/
theorem norm_singleElement_two :
    constantFamily.norm (singleElement constantFamily 0 2) = 2 := by
  rw [norm_singleElement, abs_two]
  exact one_mul 2

/-- With weights one the element with coefficients `1` at two indices has norm `2`. -/
theorem norm_two_indices_constantFamily :
    ∀ π : constantFamily.Element, π.1 = Pi.single 0 1 + Pi.single 1 1 →
      constantFamily.norm π = 2 := by
  intro π hπ
  rw [norm_of_two_indices constantFamily π 0 1 zero_ne_one fun k h0 h1 => by simp [hπ, h0, h1]]
  simp [hπ, constantFamily, PerturbationFamily.ofConstant]
  norm_num

/-- The elements of the constant family are complete: the finite combinations alone would not be. -/
theorem completeSpace_constantFamily : CompleteSpace constantFamily.Element :=
  constantFamily.completeSpace_element

/-- The zero of the constant family has norm zero. -/
theorem norm_zero_constantFamily : constantFamily.norm constantFamily.zero = 0 :=
  norm_zero_element constantFamily

/-- The coefficient `-1` reverses the gradient. -/
theorem gradient_singleElement_neg :
    ∀ (P : PerturbationFamily torusModel) (A : Form (Manifold.FlatTorus 3)),
      P.gradient (singleElement P 0 (-1)) A = (-1 : ℝ) • P.grad 0 A :=
  fun P A => gradient_singleElement P 0 (-1) A

/-- Elements are not only the finite combinations: some element has every coefficient non-zero. -/
theorem exists_element_support_univ :
    ∀ P : PerturbationFamily torusModel, ∃ π : P.Element, ∀ i, π.1 i ≠ 0 := fun P =>
  ⟨⟨fun i => (1 / 2) ^ i / P.weight i, summable_geometric_two.congr fun i => by
      rw [abs_of_pos (div_pos (by positivity) (P.weight_pos i)),
        mul_div_cancel₀ _ (P.weight_pos i).ne']⟩,
    fun i => (div_pos (by positivity) (P.weight_pos i)).ne'⟩

/-- Not every sequence is an element: the reciprocals of the weights are none. -/
theorem not_element_inv_weight (P : PerturbationFamily torusModel) :
    ¬ ∃ π : P.Element, ∀ i, π.1 i = (P.weight i)⁻¹ := by
  rintro ⟨π, h⟩
  have h1 : (fun i => P.weight i * |π.1 i|) = fun _ => (1 : ℝ) := funext fun i => by
    rw [h i, abs_of_pos (inv_pos.2 (P.weight_pos i)), mul_inv_cancel₀ (P.weight_pos i).ne']
  have h2 := (PerturbationFamily.Element.summable P π).tendsto_atTop_zero
  rw [h1] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- A space of perturbations has cylinder data with any number of loops: the sequence is dense. -/
theorem exists_data_l_eq (P : PerturbationSpace torusModel) (n : ℕ) :
    ∃ i, (P.data i).l = n := by
  obtain ⟨i, hl, -⟩ := P.dense (axisData n 0 1) 0 Fin.elim0 (fun j => j.elim0) 0
  exact ⟨i, hl⟩

/-- Constant functions alone are dense in no space: not all the data of a space are without
loops. -/
theorem not_exists_space_without_loops :
    ¬ ∃ P : PerturbationSpace torusModel, ∀ i, (P.data i).l = 0 := by
  rintro ⟨P, hP⟩
  obtain ⟨i, hi⟩ := exists_data_l_eq P 1
  exact one_ne_zero (hi.symm.trans (hP i))

/-- **The loops of a space are dense too**: in no space on the torus do all the data have the loops
round the first circle. -/
theorem not_exists_space_single_tube :
    ¬ ∃ P : PerturbationSpace torusModel, ∀ i j, (P.data i).q j = tube :=
  GaugeAnalysis.not_exists_space_single_tube

/-- **Every space tells connections apart**: on the torus some function of a space differs at the
connection `π i` along the first circle and at the trivial one, which have different holonomies. -/
theorem exists_data_eval_ne_torus (P : PerturbationSpace torusModel) :
    ∃ i, (P.data i).eval torusModel (constForm ![Real.pi • qi, 0, 0]) ≠
      (P.data i).eval torusModel 0 :=
  GaugeAnalysis.exists_data_eval_ne P (axisData 1 0 1)
    ((isConnection_constForm_iff _).2 fun a => by fin_cases a <;> simp [qi])
    (fun _ => ⟨contMDiff_const, fun _ => by simp⟩)
    (by rw [eval_axisData_loop, eval_axisData_zero]; norm_num)

/-- **Spaces of perturbations exist**: any cylinder data on the torus are the first of one. -/
theorem exists_space_on_torus (D : CylinderData (Manifold.FlatTorus 3)) :
    ∃ P : PerturbationSpace torusModel, P.data 0 = D :=
  exists_perturbationSpace torusModel D

/-- A space of perturbations on the torus has a gradient that is not zero at every connection. -/
theorem exists_space_grad_ne_zero :
    ∃ (P : PerturbationSpace torusModel) (A : Form (Manifold.FlatTorus 3)),
      IsConnection A ∧ P.grad 0 A ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_space_on_torus (axisData 1 0 1)
  exact ⟨P, exists_grad_ne_zero P.toPerturbationFamily hP⟩

/-- A space of perturbations on the torus has a function that is at least one half at the trivial
connection: among the data is one near the constant one. -/
theorem exists_data_near_one (P : PerturbationSpace torusModel) :
    ∃ i, (P.data i).h 0 > 1 / 2 := by
  obtain ⟨i, hl, h⟩ := P.dense (axisData 1 1 0) 0 Fin.elim0 (fun j => j.elim0) 1
  refine ⟨i, ?_⟩
  have h1 := (h 0 (Nat.zero_le 1)).2.1 0 (by simp)
  rw [← iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := (P.data i).h) ![]]
  have e : ∀ f g : (Fin (axisData 1 1 0).l → ℍ[ℝ]) → ℝ,
      ‖iteratedFDeriv ℝ 0 f 0 - iteratedFDeriv ℝ 0 g 0‖ = |f 0 - g 0| := fun f g => by
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  rw [e] at h1
  simp only [axisData, zero_mul, add_zero] at h1
  rw [iteratedFDeriv_zero_apply]
  have h2 := (abs_lt.1 h1).2
  norm_num at h2
  change 1 - (P.data i).h 0 < 1 / 2 at h2
  change 1 / 2 < (P.data i).h 0
  linarith

end

noncomputable section

section Spaces

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] in
/-- **Every perturbation of a family is a smooth function of the connection**: along each line of
connections `f_π` has derivatives of every order, and on each finite-dimensional affine family
the value of its gradient at a point depends smoothly on the parameters. -/
theorem contDiff_eval_gradient (P : PerturbationFamily e) (π : P.Element) {A : Form M}
    (hA : IsConnection A) :
    (∀ b, IsConnection b → ContDiff ℝ ∞ fun r : ℝ => P.eval π (A + r • b)) ∧
      ∀ {n : ℕ} (b : Fin n → Form M), (∀ k, IsConnection (b k)) → ∀ c x,
        ContDiff ℝ ∞ fun s : Fin n → ℝ => P.gradient π (A + ∑ k, s k • b k) c x :=
  ⟨fun _ hb => GaugeAnalysis.contDiff_eval_line P π hA hb,
    fun _ hb c x => FarTopology.InstantonClosed.contDiff_gradient_family P π hA hb c x⟩

/-- The smoothness asked of a member is no condition beside its gradient: whatever assigns the
gradient of a cylinder function to each connection is smooth on affine families. -/
theorem smooth_of_hasGradients (D : CylinderData M) (G : Form M → Form M)
    (hG : ∀ A, IsConnection A → IsGradient e (D.eval e) A (G A)) {A : Form M} (hA : IsConnection A)
    {n : ℕ} (b : Fin n → Form M) (hb : ∀ k, IsConnection (b k)) :
    ContDiff ℝ ∞ (fun s : Fin n → ℝ => D.eval e (A + ∑ k, s k • b k)) ∧
      ∀ a, ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : (Fin n → ℝ) × M => G (A + ∑ k, p.1 k • b k) a p.2 :=
  GaugeAnalysis.smooth_of_isGradient D G hG n A b hA hb

omit [T2Space M] [CompactSpace M] in
/-- In every space of perturbations the unperturbed critical points are the flat connections. -/
theorem criticalSet_zero_space (P : PerturbationSpace e) :
    criticalSet P.toPerturbationFamily P.zero = {A | IsConnection A ∧ starCurvature e A = 0} :=
  criticalSet_zero_eq_flat P.toPerturbationFamily

omit [T2Space M] in
/-- **The critical point equation of a space**: the derivative of the function `f_π` of an element
along a line is the inner product with its gradient, the term added to the curvature. -/
theorem hasDerivAt_eval_space (P : PerturbationSpace e) (π : P.Element) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) :
    HasDerivAt (fun r : ℝ => P.eval π (A + r • b))
        (l2Inner e (P.gradient π A) b) 0 ∧
      vectorField P.toPerturbationFamily π A = starCurvature e A + P.gradient π A := by
  refine ⟨?_, rfl⟩
  simpa using FarTopology.InstantonClosed.hasDerivAt_eval_line P.toPerturbationFamily π hA hb 0

omit [T2Space M] [CompactSpace M] in
/-- **Density where the holonomies live**: a space contains, for every cylinder datum and every
tolerance, a datum with as many loops whose function is as close to the given one on all tuples
of unit quaternions. -/
theorem exists_data_near_on_units (P : PerturbationSpace e) (D : CylinderData M) {ε : ℝ}
    (hε : 0 < ε) : ∃ (i : ℕ) (hl : (P.data i).l = D.l), ∀ w : Fin D.l → ℍ[ℝ],
      (∀ j, ‖w j‖ = 1) → |D.h w - (P.data i).h fun j => w (Fin.cast hl j)| < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨i, hl, h⟩ := P.dense D 0 (Fin.elim0 : Fin 0 → M → ℝ) (fun n => n.elim0) k
  refine ⟨i, hl, fun w hw => ?_⟩
  have h1 := (h 0 (Nat.zero_le k)).2.1 w
    (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hw j).le).trans one_le_two)
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h1
  exact h1.trans hk

omit [T2Space M] [CompactSpace M] in
/-- **A space has loops near any given ones**, as seen by finitely many smooth functions: data with
as many loops whose values of the functions along them are as close as wanted on the closed unit
disc. -/
theorem exists_data_near_loops (P : PerturbationSpace e) (D : CylinderData M) {N : ℕ}
    (Φ : Fin N → M → ℝ) (hΦ : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Φ n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : ℕ) (hl : (P.data i).l = D.l), ∀ j n τ y, ‖y‖ ≤ 1 →
      |Φ n (D.q j τ y) - Φ n ((P.data i).q (Fin.cast hl.symm j) τ y)| < ε :=
  GaugeAnalysis.exists_data_near_loops P D Φ hΦ hε

omit [T2Space M] [CompactSpace M] in
/-- **Density is joint**: one member of a space imitates given data in both parts at once, its
loops as the test functions see them, its class function on all tuples of unit quaternions. -/
theorem exists_data_near_jointly (P : PerturbationSpace e) (D : CylinderData M) {N : ℕ}
    (Φ : Fin N → M → ℝ) (hΦ : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Φ n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : ℕ) (hl : (P.data i).l = D.l),
      (∀ j n τ y, ‖y‖ ≤ 1 →
        |Φ n (D.q j τ y) - Φ n ((P.data i).q (Fin.cast hl.symm j) τ y)| < ε) ∧
      (∀ w : Fin D.l → ℍ[ℝ], (∀ j, ‖w j‖ = 1) →
        |D.h w - (P.data i).h fun j => w (Fin.cast hl j)| < ε) ∧
      ∀ y, |D.μ y - (P.data i).μ y| < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨i, hl, h⟩ := P.dense D N Φ hΦ k
  obtain ⟨hq, hh, hμ⟩ := h 0 (Nat.zero_le k)
  refine ⟨i, hl, fun j n τ y hy => ?_, fun w hw => ?_, fun y => ?_⟩
  · have h1 := hq j n τ y hy
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h1
    exact h1.trans hk
  · have h1 := hh w (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hw j).le).trans one_le_two)
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h1
    exact h1.trans hk
  · have h1 := hμ y
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h1
    exact h1.trans hk

/-- **The functions of a space imitate every cylinder function**: a sequence of them converges to
a given one at every connection. -/
theorem exists_seq_tendsto_eval (P : PerturbationSpace e) (D : CylinderData M) :
    ∃ i : ℕ → ℕ, ∀ A, IsConnection A →
      Filter.Tendsto (fun k => (P.data (i k)).eval e A) Filter.atTop (nhds (D.eval e A)) :=
  GaugeAnalysis.exists_seq_tendsto_eval P D

/-- On every closed oriented manifold with a frame there is a space of perturbations. -/
theorem nonempty_space : Nonempty (PerturbationSpace e) :=
  nonempty_perturbationSpace e

end Spaces

end

end InstantonFloer.Closed
