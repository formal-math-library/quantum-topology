/-
A connection on the trivial line over the connections of the circle bundle on the torus.
-/
import Canon.Lemmas.ChernSimons.CircleTorus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# A line with curvature over the connections on the torus

The values `x_i(A)` of a connection of the circle bundle on the torus at two horizontal vectors
are affine functions, and `2π x₀ dx₁` is a connection form on the trivial line over the
connections.  Its transport along a path is `exp (-2πi ∫ x₀ dx₁)` and its curvature is
`2πi dx₀ ∧ dx₁`, by Green's formula.

## Main definitions

* `ChernSimons.CircleTorus.coordPhase`: the transport along a path.
* `ChernSimons.CircleTorus.coordTwoForm`: the two-form `dx₀ ∧ dx₁`.

## Main results

* `ChernSimons.CircleTorus.integral_green`: Green's formula on the unit square.
* `ChernSimons.CircleTorus.coordPhase_square`: the phases around a square.
* `ChernSimons.CircleTorus.exists_square`: a square of area `1/4`.
-/

open Bundle MulOpposite Set MeasureTheory
open scoped Manifold ContDiff
open Manifold (FlatTorus)

noncomputable section

namespace ChernSimons.CircleTorus

/-- Green's formula for `f dg` on the unit square. -/
theorem integral_green {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        (fderiv ℝ f (s, t) (1, 0) * fderiv ℝ g (s, t) (0, 1) -
          fderiv ℝ f (s, t) (0, 1) * fderiv ℝ g (s, t) (1, 0)) =
      (∫ s in (0 : ℝ)..1, f (s, 0) * fderiv ℝ g (s, 0) (1, 0)) +
        (∫ t in (0 : ℝ)..1, f (1, t) * fderiv ℝ g (1, t) (0, 1)) -
        (∫ t in (0 : ℝ)..1, f (0, t) * fderiv ℝ g (0, t) (0, 1)) -
        ∫ s in (0 : ℝ)..1, f (s, 1) * fderiv ℝ g (s, 1) (1, 0) := by
  set P : ℝ × ℝ → ℝ := fun z => f z * fderiv ℝ g z (0, 1)
  set Q : ℝ × ℝ → ℝ := fun z => -(f z * fderiv ℝ g z (1, 0))
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hP : ContDiff ℝ ∞ P := hf.mul (hg'.clm_apply contDiff_const)
  have hQ : ContDiff ℝ ∞ Q := (hf.mul (hg'.clm_apply contDiff_const)).neg
  have hdiv : ∀ z, fderiv ℝ P z (1, 0) + fderiv ℝ Q z (0, 1) =
      fderiv ℝ f z (1, 0) * fderiv ℝ g z (0, 1) -
        fderiv ℝ f z (0, 1) * fderiv ℝ g z (1, 0) := fun z => by
    have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
      ((hf.differentiable (by simp)) z).hasFDerivAt
    have hgd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z :=
      ((hg'.differentiable (by simp)) z).hasFDerivAt
    have hP' : HasFDerivAt P _ z :=
      hfd.mul (hgd.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) z))
    have hQ' : HasFDerivAt Q _ z :=
      (hfd.mul (hgd.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) z))).neg
    rw [hP'.fderiv, hQ'.fderiv]
    have hsym := hg.contDiffAt.isSymmSndFDerivAt (x := z)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
      (0, 1) (1, 0)
    simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
      map_zero, ContinuousLinearMap.flip_apply, smul_eq_mul, zero_add]
    rw [hsym]
    ring
  have h := integral2_divergence_prod_of_hasFDerivAt P Q (fderiv ℝ P) (fderiv ℝ Q) 0 0 1 1
    hP.continuous.continuousOn hQ.continuous.continuousOn
    (fun x _ => ((hP.differentiable (by simp)) x).hasFDerivAt)
    (fun x _ => ((hQ.differentiable (by simp)) x).hasFDerivAt)
    (Continuous.continuousOn (by
      exact ((hP.continuous_fderiv (by simp)).clm_apply continuous_const).add
        ((hQ.continuous_fderiv (by simp)).clm_apply continuous_const))
      |>.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  simp only [hdiv] at h
  rw [h]
  simp only [P, Q, intervalIntegral.integral_neg]
  ring

attribute [local instance] torusAction

/-- A horizontal vector at the point over zero of the section at one. -/
def baseVector (i : Fin 2) : TangentBundle torusBundle.IQ torusBundle.bundle.E :=
  ⟨((FlatTorus.proj 0, 1) : torusBundle.bundle.E),
    ((EuclideanSpace.single i 1, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))⟩

/-- The value of a connection at a horizontal vector. -/
def coord (i : Fin 2) (A : torusBundle.Connection) : ℝ :=
  (@id (EuclideanSpace ℝ (Fin 1)) (A.1 (baseVector i).1 (baseVector i).2)) 0

/-- The derivative of `coord i`. -/
def varCoord (i : Fin 2) : torusBundle.Variation →ₗ[ℝ] ℝ where
  toFun a := (@id (EuclideanSpace ℝ (Fin 1)) (a.1 (baseVector i).1 (baseVector i).2)) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two-form `dx₀ ∧ dx₁` on the connections. -/
def coordTwoForm : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ :=
  (varCoord 0).smulRight (varCoord 1) - (varCoord 1).smulRight (varCoord 0)

/-- The two-form on two variations. -/
theorem coordTwoForm_apply (a b : torusBundle.Variation) :
    coordTwoForm a b = varCoord 0 a * varCoord 1 b - varCoord 1 a * varCoord 0 b :=
  rfl

/-- The transport of `2π x₀ dx₁` along a path. -/
def coordPhase (γ : ℝ → torusBundle.Connection) (a b : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I *
    ((∫ t in a..b, coord 0 (γ t) * deriv (fun t => coord 1 (γ t)) t : ℝ) : ℂ))

/-- The values at a vector are smooth along a smooth family. -/
theorem contDiff_coord {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Γ : V → torusBundle.Connection} (hΓ : torusBundle.IsSmoothFamily Γ) (i : Fin 2) :
    ContDiff ℝ ∞ fun v => coord i (Γ v) :=
  ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contMDiff.comp
    (ContMDiff.comp hΓ (contMDiff_id.prodMk (contMDiff_const (c := baseVector i))))).contDiff

/-- The derivative of a value is the value of the variation. -/
theorem fderiv_coord {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Γ : V → torusBundle.Connection} (hΓ : torusBundle.IsSmoothFamily Γ) {v u : V}
    {a : torusBundle.Variation} (ha : torusBundle.HasVariation Γ v u a) (i : Fin 2) :
    fderiv ℝ (fun v => coord i (Γ v)) v u = varCoord i a := by
  have hd : DifferentiableAt ℝ (fun v => coord i (Γ v)) v :=
    (contDiff_coord hΓ i).differentiable (by simp) v
  rw [← DifferentiableAt.lineDeriv_eq_fderiv hd]
  exact HasDerivAt.deriv
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) (ha (baseVector i).1 (baseVector i).2))

/-- The phases around a square differ by the integral of the two-form. -/
theorem coordPhase_square {Γ : ℝ × ℝ → torusBundle.Connection}
    (hΓ : torusBundle.IsSmoothFamily Γ) {a b : ℝ × ℝ → torusBundle.Variation}
    (h : ∀ z, torusBundle.HasVariation Γ z (1, 0) (a z) ∧
      torusBundle.HasVariation Γ z (0, 1) (b z)) :
    coordPhase (fun t => Γ (1, t)) 0 1 * coordPhase (fun s => Γ (s, 0)) 0 1 =
      Complex.exp (-2 * Real.pi * Complex.I * ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          coordTwoForm (a (s, t)) (b (s, t)) : ℝ) : ℂ)) *
        (coordPhase (fun s => Γ (s, 1)) 0 1 * coordPhase (fun t => Γ (0, t)) 0 1) := by
  have hg := contDiff_coord hΓ 1
  have hd : ∀ v, HasFDerivAt (fun v => coord 1 (Γ v)) (fderiv ℝ (fun v => coord 1 (Γ v)) v) v :=
    fun v => ((hg.differentiable (by simp)) v).hasFDerivAt
  have hs : ∀ c s, deriv (fun s => coord 1 (Γ (s, c))) s =
      fderiv ℝ (fun v => coord 1 (Γ v)) (s, c) (1, 0) := fun c s =>
    (show HasDerivAt (fun s => coord 1 (Γ (s, c))) _ s from
      (hd (s, c)).comp_hasDerivAt (f := fun s => (s, c)) s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s c))).deriv
  have ht : ∀ c t, deriv (fun t => coord 1 (Γ (c, t))) t =
      fderiv ℝ (fun v => coord 1 (Γ v)) (c, t) (0, 1) := fun c t =>
    (show HasDerivAt (fun t => coord 1 (Γ (c, t))) _ t from
      (hd (c, t)).comp_hasDerivAt (f := fun t => (c, t)) t
        ((hasDerivAt_const t c).prodMk (hasDerivAt_id t))).deriv
  have hG := integral_green (contDiff_coord hΓ 0) hg
  simp only [fderiv_coord hΓ (h _).1, fderiv_coord hΓ (h _).2] at hG hs ht
  have hw : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, coordTwoForm (a (s, t)) (b (s, t))) = _ :=
    (intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun t _ => by
      rw [coordTwoForm_apply]; ring).trans hG
  simp only [coordPhase, hs, ht, hw, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A variation is smooth in the tangent vector. -/
theorem contMDiff_variation (a : torusBundle.Variation) :
    ContMDiff torusBundle.IQ.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      fun p : TangentBundle torusBundle.IQ torusBundle.bundle.E =>
        @id (EuclideanSpace ℝ (Fin 1)) (a.1 p.1 p.2) := by
  obtain ⟨A', hA'⟩ := exists_translate a
  refine (A'.2.contMDiff.sub flatConnection.2.contMDiff).congr fun p => ?_
  rw [hA']
  exact (add_sub_cancel_left (@id (EuclideanSpace ℝ (Fin 1)) (flatConnection.1 p.1 p.2)) _).symm

/-- A square in the coordinate directions, of area `1/4`. -/
theorem exists_square :
    ∃ Γ : ℝ × ℝ → torusBundle.Connection, torusBundle.IsSmoothFamily Γ ∧
      (∀ z, torusBundle.HasVariation Γ z (1, 0) ((1 / 4 : ℝ) • coordVariation 0) ∧
        torusBundle.HasVariation Γ z (0, 1) (coordVariation 1)) ∧
      coordTwoForm ((1 / 4 : ℝ) • coordVariation 0) (coordVariation 1) = 1 / 4 := by
  let d (z : ℝ × ℝ) : torusBundle.Variation :=
    (z.1 / 4) • coordVariation 0 + z.2 • coordVariation 1
  let Γ (z : ℝ × ℝ) : torusBundle.Connection :=
    ⟨(d z).1 +ᵥ flatConnection.1,
      AffineSubspace.vadd_mem_of_mem_direction (d z).2 flatConnection.2⟩
  refine ⟨Γ, ?_, fun z => ⟨fun q u => ?_, fun q u => ?_⟩, ?_⟩
  · have h0 := (contMDiff_variation (coordVariation 0)).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ))
    have h1 := (contMDiff_variation (coordVariation 1)).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ))
    exact ((((contDiff_fst.div_const (4 : ℝ)).contMDiff.comp contMDiff_fst).smul h0).add
      ((contDiff_snd.contMDiff.comp contMDiff_fst).smul h1)).add
        (flatConnection.2.contMDiff.comp contMDiff_snd)
  · have h := ((((hasDerivAt_id (0 : ℝ)).const_add z.1).div_const 4).smul_const
      (@id (EuclideanSpace ℝ (Fin 1)) ((coordVariation 0).1 q u))).add_const
        (z.2 • @id (EuclideanSpace ℝ (Fin 1)) ((coordVariation 1).1 q u)) |>.add_const
          (@id (EuclideanSpace ℝ (Fin 1)) (flatConnection.1 q u))
    convert h using 1
    · funext t
      simp [Γ, d, vadd_eq_add]
      rfl
    · rfl
  · have h := (((hasDerivAt_id (0 : ℝ)).const_add z.2).smul_const
      (@id (EuclideanSpace ℝ (Fin 1)) ((coordVariation 1).1 q u))).const_add
        ((z.1 / 4) • @id (EuclideanSpace ℝ (Fin 1)) ((coordVariation 0).1 q u)) |>.add_const
          (@id (EuclideanSpace ℝ (Fin 1)) (flatConnection.1 q u))
    convert h using 1
    · funext t
      simp [Γ, d, vadd_eq_add]
      rfl
    · simp
  · have e : ∀ i j, varCoord i (coordVariation j) =
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) j := fun i j =>
      scalarForm_coordVariation j _ _
    rw [coordTwoForm_apply]
    simp [e]

end ChernSimons.CircleTorus
