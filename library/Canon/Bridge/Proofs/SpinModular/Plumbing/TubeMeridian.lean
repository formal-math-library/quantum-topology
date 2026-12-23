import Canon.Bridge.Proofs.SpinModular.Pair.ParallelCores
import Canon.Bridge.Proofs.SpinModular.Plumbing.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists

/-!
# A coloured meridian of a tube

A meridian of a tube round a link in space, framed along the tube, has framing number zero.
Coloured by `U`, it multiplies the value of the coloured link by the scalar of a loop round the
colour of its component.

## Main definitions

* `Canon.RibbonValue.meridian`

## Main results

* `Canon.RibbonValue.framingNumber_meridian`
* `Canon.RibbonValue.exists_value_withLoops_meridian`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel
open Skein.Encircled (side side_mul_self)
open CylinderProfile (point)

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {T : Link} {τ : Fin T.numComponents → ℝ × ℂ → E3} (h : T.IsOpenTubeFamily τ)
  (i : Fin T.numComponents)

/-- The meridian of one component in its tube, framed along the component. -/
abbrev meridian : SpatialFramedLink :=
  meridians h (fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)

include h

/-- A meridian of a tube with its framing is the flat circle with a vertical field, in a positive
copy of space with the component as its axis. -/
private theorem exists_meridian_chart : ∃ (o : Bool) (φ : E3 → E3),
    (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧ Injective φ ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
      (∀ x, φ x ∈ T.image ↔ x 0 = 0 ∧ x 1 = 0) ∧
      (∀ z, φ !₂[0, 0, z] = T.curve i (arctan z / (2 * π))) ∧
      (∀ t, τ i (0, unitPoint t) = φ (point o (2 * π * t) 0)) ∧
      ∀ t, fderiv ℝ (τ i) (0, unitPoint t) ((2 * π)⁻¹, 0) =
        fderiv ℝ φ (point o (2 * π * t) 0) ((1 : ℝ) • EuclideanSpace.single 2 1) := by
  obtain ⟨ε, hε, hdet⟩ := h.exists_det_pos i
  obtain ⟨hloc, hinj, hor, hmem, haxis⟩ :=
    h.axisChart_tube i (show ε ≠ 0 by rcases hε with rfl | rfl <;> norm_num) hdet
  set φ : E3 → E3 := fun x => τ i (arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)
  let o : Bool := decide (ε = 1)
  have hpoint : ∀ u z : ℝ, (⟨point o (2 * π * u) z 0, ε * point o (2 * π * u) z 1⟩ : ℂ) =
      unitPoint u := fun u z => by
    have hu : unitPoint u = ⟨cos (2 * π * u), sin (2 * π * u)⟩ := by
      rw [unitPoint, Circle.coe_exp]
      exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
    rw [hu]
    rcases hε with rfl | rfl <;>
      simp [o, point, side, show ¬((-1 : ℝ) = 1) by norm_num]
  refine ⟨o, φ, hloc, hinj, hor, hmem, haxis, fun u => ?_, fun u => ?_⟩
  · show _ = τ i (arctan (point o (2 * π * u) 0 2) / (2 * π), _)
    rw [hpoint]
    simp [point]
  rw [one_smul]
  set p := point o (2 * π * u) 0
  have h1 : HasDerivAt (fun t : ℝ => (arctan t / (2 * π), (unitPoint u : ℂ)))
      ((2 * π)⁻¹, 0) 0 := by
    simpa using ((hasDerivAt_arctan 0).div_const (2 * π)).prodMk
      (hasDerivAt_const (0 : ℝ) (unitPoint u : ℂ))
  have h2 : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single 2 1)
      (EuclideanSpace.single 2 1 : E3) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single 2 1 : E3)).const_add p
  have h3 := ((h.smooth i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h4 := ((hloc p).mdifferentiableAt
    (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) h2 (by simp)
  refine (Eq.trans ?_ (h3.unique (h4.congr_of_eventuallyEq ?_)))
  · simp
  · refine .of_forall fun t => ?_
    show τ i (_, _) = τ i (_, _)
    have : (⟨(p + t • EuclideanSpace.single 2 1 : E3) 0,
        ε * (p + t • EuclideanSpace.single 2 1 : E3) 1⟩ : ℂ) = unitPoint u := by
      simp [p, hpoint]
    rw [this]
    simp [p, point]

omit h in
/-- The flat circle lies in the unit sphere. -/
private theorem norm_point (o : Bool) (t : ℝ) : ‖point o t 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
  simp [point, mul_pow, show side o ^ 2 = 1 by rw [sq, side_mul_self]]

/-- A meridian framed along its tube has framing number zero. -/
theorem framingNumber_meridian (j : Fin 1) : (meridian h i).framingNumber j = 0 := by
  obtain ⟨o, φ, hφ, hinj, ho, -, -, hcurve, hfield⟩ := exists_meridian_chart h i
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn_id
    (Skein.isPositiveEmbedding_of_isOrientationPreserving (fun x => (hφ x).contMDiffAt) hinj ho)
    (isCompact_closedBall (0 : E3) 4)
  set K := meridian h i
  refine (SpatialFramedLink.framingNumber_eq_of_isotopy (F := K) (G := K.stage ψ 1) (Equiv.refl _)
    ψ (fun _ => .id) (fun _ _ => rfl)
    (fun j => ((K.stage ψ 1).isFraming j).homotopic_refl) j).symm.trans
    (framingNumber_eq_zero_of_vertical o (K.stage ψ 1) j rfl (fun j t => ?_) one_ne_zero
      fun j t => ?_)
  · show ψ.toFun 1 (τ i (0, unitPoint t)) = _
    rw [hcurve]
    exact hψ _ (Metric.mem_closedBall.2 (by rw [dist_zero_right, norm_point]; norm_num))
  · show fderiv ℝ (ψ.toFun 1) (τ i (0, unitPoint t))
      (fderiv ℝ (τ i) (0, unitPoint t) ((2 * π)⁻¹, 0)) = _
    rw [hfield, hcurve]
    set p := point o (2 * π * t) 0
    have hev : ψ.toFun 1 ∘ φ =ᶠ[𝓝 p] id :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff, norm_point]; norm_num : p ∈ Metric.ball (0 : E3) 4))
        fun x hx => hψ x (Metric.ball_subset_closedBall hx)
    have hcomp := fderiv_comp p ((ψ.smooth_at 1).differentiable (by simp) (φ p))
      ((hφ _).mdifferentiableAt (by simp)).differentiableAt
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    exact (congrFun (congrArg DFunLike.coe hcomp) _).symm

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]

/-- **A coloured meridian of a tube.** A meridian of colour `U` framed along the tube of the
component `i` multiplies the value of the coloured link by the scalar of a loop round the colour of
the component; the loop has the colour `U` or its dual, whatever the colours. -/
theorem exists_value_withLoops_meridian :
    ∃ o : Bool, ∀ (R : ClosedGraph C) (_ : R.1.numEdges = 0) (_ : R.1.numCoupons = 0)
      (_ : R.1.image = T.image) (a : R.1.Strand) [HasScalarEnd_o k (R.1.strandColour a)]
      (_ : ∀ t, t ∈ R.1.domain a) (_ : ∀ t, R.1.curve a t = T.curve i t) (U : C)
      (hd : Disjoint (meridian h i).toFramedLink.image R.1.image),
      value k (withLoops R (meridian h i).toFramedLink (fun _ => U) hd) =
        loopScalar k (R.1.strandColour a) (bif o then U else Uᘁ) * value k R := by
  obtain ⟨o, φ, hφ, hinj, ho, hmem, haxis, hcurve, hfield⟩ := exists_meridian_chart h i
  refine ⟨o, fun R hE hP him a _ hdom ha U hd => ?_⟩
  exact value_withLoops_meridian R hE hP a U o (meridian h i) rfl hφ hinj ho
    (fun x => by rw [him, hmem]) (s := fun z => arctan z / (2 * π))
    (arctan_strictMono.div_const two_pi_pos) (by fun_prop) (fun z => hdom _)
    (fun z => (haxis z).trans (ha _).symm) (fun _ t => hcurve t) one_ne_zero
    (fun _ t => hfield t) hd

end Canon.RibbonValue

end
