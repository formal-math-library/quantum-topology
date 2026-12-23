/-
Flat connections of the circle bundle on the torus and their gauge classes.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.ChernSimons.CircleLevel.ConnectionPeriod
import Canon.Lemmas.ChernSimons.CircleTorus
import Canon.Lemmas.Gauge.FormAlongMap
import Mathlib.Analysis.Convex.Contractible

/-!
# Flat circle connections on the torus

The translates `A₀ + c dx` of the product connection of the circle bundle on the torus are flat,
the gauge transformations that fix one of them are the constants, and for `c = π` the translate
is not gauge equivalent to the product connection: along a closed curve its holonomy is `-1`.

## Main definitions

* `ChernSimons.CircleTorus.shiftedConnection`: the translate.

## Main results

* `ChernSimons.CircleTorus.shiftedConnection_mem_flatConnections`
* `ChernSimons.CircleTorus.isLocallyConstantCentral_of_isPullback`
* `ChernSimons.CircleTorus.not_isPullback_shiftedConnection`
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.CircleTorus

attribute [local instance] torusAction

/-- The product connection translated by `c` times `dx`, in the coordinate in which the derivative
of the exponential is one. -/
def shiftedConnection (c : ℝ) : torusBundle.Connection :=
  ⟨flatConnection.1 + ((c * CircleLevel.expSpeed) • coordVariation 0).1, by
    obtain ⟨A, hA⟩ := exists_translate ((c * CircleLevel.expSpeed) • coordVariation 0)
    exact hA ▸ A.2⟩

/-- The cover of the total space by the plane and the angle. -/
def torusCover (p : EuclideanSpace ℝ (Fin 2) × ℝ) : torusBundle.bundle.E :=
  (FlatTorus.proj p.1, Circle.exp p.2)

/-- The cover is smooth. -/
theorem contMDiff_torusCover :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ ∞ torusCover :=
  ((FlatTorus.contMDiff_proj ∞).comp
      (contDiff_fst : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1).contMDiff).prodMk
    (contMDiff_circleExp.comp
      (contDiff_snd : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2).contMDiff)

/-- Every point is covered. -/
theorem torusCover_surjective : Function.Surjective torusCover := fun q => by
  obtain ⟨z, hz⟩ := FlatTorus.proj_surjective q.1
  exact ⟨(z, Complex.arg (q.2 : ℂ)), Prod.ext hz (Circle.exp_arg q.2)⟩

/-- The value of a translate on the velocity of the cover. -/
theorem levelCoord_shiftedConnection (c : ℝ) (p w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    CircleLevel.levelCoord ((shiftedConnection c).1 (torusCover p)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ torusCover p w)) =
      w.2 + c * w.1 0 := by
  have hr := contMDiff_torusCover.mdifferentiableAt (x := p) (by simp)
  have hd : HasFDerivAt (fun p' : EuclideanSpace ℝ (Fin 2) × ℝ => p'.2 - p.2)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) p :=
    hasFDerivAt_snd.sub_const p.2
  have h0 : flatConnection.1 (torusCover p)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ torusCover p w) =
      w.2 • CircleLevel.expVector := by
    have hm : ContMDiff torusBundle.IQ (𝓡 1) ∞
        fun y : torusBundle.bundle.E => (torusCover p).2⁻¹ * y.2 :=
      contMDiff_const.mul contMDiff_snd
    refine (mfderiv_comp_apply (g := fun y : torusBundle.bundle.E => (torusCover p).2⁻¹ * y.2)
      (f := torusCover) p (hm.mdifferentiableAt (by simp)) hr w).symm.trans ?_
    rw [show ((fun y : torusBundle.bundle.E => (torusCover p).2⁻¹ * y.2) ∘ torusCover) =
      Circle.exp ∘ fun p' : EuclideanSpace ℝ (Fin 2) × ℝ => p'.2 - p.2 from funext fun p' => by
        show (Circle.exp p.2)⁻¹ * Circle.exp p'.2 = Circle.exp (p'.2 - p.2)
        rw [Circle.exp_sub, div_eq_mul_inv, mul_comm]]
    refine (mfderiv_comp_apply_of_eq (g := Circle.exp) (y := (0 : ℝ)) p
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
      hd.differentiableAt.mdifferentiableAt (sub_self p.2) w).trans ?_
    rw [mfderiv_eq_fderiv, hd.fderiv]
    refine Eq.trans ?_ ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0).map_smul w.2 (1 : ℝ))
    exact congrArg _ (mul_one w.2).symm
  have h1 : coordVector 0 (torusCover p)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ torusCover p w) =
      (w.1 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) := by
    have h := mfderiv_comp_apply (g := (Prod.fst : FlatTorus 2 × Circle → FlatTorus 2))
      (f := torusCover) p mdifferentiableAt_fst hr w
    rw [show ((Prod.fst : FlatTorus 2 × Circle → FlatTorus 2) ∘ torusCover) =
      FlatTorus.proj ∘ Prod.fst from rfl] at h
    have hf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 2)
        (FlatTorus.proj ∘ Prod.fst) p w = w.1 := by
      refine (mfderiv_comp_apply (g := FlatTorus.proj) (f := Prod.fst) p
        ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
        differentiableAt_fst.mdifferentiableAt w).trans ?_
      rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv, fderiv_fst]
      rfl
    rw [hf] at h
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) =>
      v 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) h.symm
  show CircleLevel.levelCoord (flatConnection.1 _ _ + (c * CircleLevel.expSpeed) •
    coordVector 0 _ _) = _
  rw [h0, h1, map_add, map_smul, CircleLevel.levelCoord_expVector, smul_eq_mul, mul_one]
  congr 1
  show CircleLevel.expSpeed⁻¹ * ((c * CircleLevel.expSpeed) *
    (w.1 0 * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0)) = c * w.1 0
  have := CircleLevel.expSpeed_ne_zero
  rw [PiLp.single_apply, if_pos rfl, mul_one]
  field_simp

/-- The velocities of the cover fill the tangent spaces. -/
theorem mfderiv_torusCover_surjective (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    Function.Surjective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ torusCover p) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.2
  have hL : L 1 0 ≠ 0 := fun h => Manifold.mfderiv_circleExp_ne_zero p.2
    (ContinuousLinearMap.ext_ring (PiLp.ext fun l => by rw [Subsingleton.elim l 0]; exact h))
  have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 2)
      (fun p' : EuclideanSpace ℝ (Fin 2) × ℝ => FlatTorus.proj p'.1) p =
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ := by
    refine (mfderiv_comp p ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
      differentiableAt_fst.mdifferentiableAt).trans ?_
    rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv, fderiv_fst]
    rfl
  have h2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 1)
      (fun p' : EuclideanSpace ℝ (Fin 2) × ℝ => Circle.exp p'.2) p =
      L.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := by
    refine (mfderiv_comp p ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
      differentiableAt_snd.mdifferentiableAt).trans ?_
    rw [mfderiv_eq_fderiv (f := Prod.snd), fderiv_snd]
    rfl
  intro v
  refine ⟨((v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).1,
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).2 0 / L 1 0), ?_⟩
  have hr : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 2)
      (fun p' : EuclideanSpace ℝ (Fin 2) × ℝ => FlatTorus.proj p'.1) p :=
    ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero).comp p
      differentiableAt_fst.mdifferentiableAt
  have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 1)
      (fun p' : EuclideanSpace ℝ (Fin 2) × ℝ => Circle.exp p'.2) p :=
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).comp p
      differentiableAt_snd.mdifferentiableAt
  show mfderiv _ _ (fun p' : EuclideanSpace ℝ (Fin 2) × ℝ =>
    ((FlatTorus.proj p'.1, Circle.exp p'.2) : FlatTorus 2 × Circle)) p _ = v
  rw [mfderiv_prodMk hr hs, h1, h2]
  refine Prod.ext rfl (PiLp.ext fun l => ?_)
  rw [Subsingleton.elim l 0]
  show L ((v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).2 0 / L 1 0) 0 = _
  set a := (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).2 0
  rw [show a / L 1 0 = (a / L 1 0) • (1 : ℝ) from (mul_one _).symm, map_smul]
  exact div_mul_cancel₀ a hL

/-- The translates are flat. -/
theorem shiftedConnection_mem_flatConnections (c : ℝ) :
    (shiftedConnection c).1 ∈
      torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth := by
  refine ⟨(shiftedConnection c).2, fun q v w => ?_⟩
  obtain ⟨p, rfl⟩ := torusCover_surjective q
  obtain ⟨v, rfl⟩ := mfderiv_torusCover_surjective p v
  obtain ⟨w, rfl⟩ := mfderiv_torusCover_surjective p w
  refine (LieGroup.curvatureForm_mfderiv (r := torusCover) (shiftedConnection c).2.contMDiff
    contMDiff_torusCover.contMDiffAt v w).trans ?_
  rw [CircleLevel.lie_eq_zero, add_zero]
  have hconst : ∀ (u : EuclideanSpace ℝ (Fin 2) × ℝ),
      (fun p' => @id (EuclideanSpace ℝ (Fin 1)) ((shiftedConnection c).1 (torusCover p')
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ torusCover p' u))) =
      fun _ => @id (EuclideanSpace ℝ (Fin 1)) ((u.2 + c * u.1 0) • CircleLevel.expVector) :=
    fun u => funext fun p' =>
      (CircleLevel.eq_levelCoord_smul _).trans
        (congrArg (fun a : ℝ => a • CircleLevel.expVector) (levelCoord_shiftedConnection c p' u))
  have hd : ∀ (u u' : EuclideanSpace ℝ (Fin 2) × ℝ),
      fderiv ℝ (fun p' => @id (EuclideanSpace ℝ (Fin 1)) ((shiftedConnection c).1 (torusCover p')
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ torusCover p' u))) p u' = 0 :=
    fun u u' => by rw [hconst u, fderiv_const_apply]; rfl
  exact (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 1) => a - b) (hd w v) (hd v w)).trans
    (sub_self 0)

/-- A gauge transformation between two translates turns the section at one by a phase whose
differential is the difference of the translations. -/
theorem exists_phase_of_isPullback {φ : torusBundle.Gauge} {c c' : ℝ}
    (h : torusBundle.IsPullback φ (shiftedConnection c) (shiftedConnection c')) :
    ∃ θ : EuclideanSpace ℝ (Fin 2) → ℝ, Differentiable ℝ θ ∧
      (∀ z, φ.toDiffeomorph ((FlatTorus.proj z, 1) : torusBundle.bundle.E) =
        (FlatTorus.proj z, Circle.exp (θ z))) ∧
      ∀ z e, fderiv ℝ θ z e = (c - c') * e 0 := by
  let s : EuclideanSpace ℝ (Fin 2) → torusBundle.bundle.E := fun z => (FlatTorus.proj z, 1)
  have hs : ContMDiff (𝓡 2) torusBundle.IQ ∞ s :=
    (FlatTorus.contMDiff_proj ∞).prodMk contMDiff_const
  have hh : ContMDiff (𝓡 2) (𝓡 1) ∞ fun z => (φ.toDiffeomorph (s z)).2 :=
    contMDiff_snd.comp (φ.toDiffeomorph.contMDiff.comp hs)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_, hh.continuous⟩ (a₀ := 0) (e₀ := Complex.arg ((φ.toDiffeomorph (s 0)).2 : ℂ))
    (Circle.exp_arg _)
  have hθ' : ∀ z, Circle.exp (θ z) = (φ.toDiffeomorph (s z)).2 := fun z => congrFun hθ z
  have hd : ContDiff ℝ ∞ θ := contDiff_iff_contDiffAt.2 fun z =>
    CircleLevel.contDiffAt_of_exp θ.continuous.continuousAt
      (hh.congr fun z => hθ' z).contMDiffAt
  have hφs : ∀ z, φ.toDiffeomorph (s z) = (FlatTorus.proj z, Circle.exp (θ z)) := fun z =>
    Prod.ext (φ.proj_apply _) (hθ' z).symm
  refine ⟨θ, hd.differentiable (by simp), hφs, fun z e => ?_⟩
  let J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
  let T : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun p => (p.1, θ p.1 + p.2)
  have hTd : HasFDerivAt T ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
      ((fderiv ℝ θ z).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) +
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) (z, 0) :=
    hasFDerivAt_fst.prodMk (((hd.differentiable (by simp) z).hasFDerivAt.comp (z, (0 : ℝ))
      hasFDerivAt_fst).add hasFDerivAt_snd)
  have hT : MDifferentiableAt J J T (z, 0) := hTd.differentiableAt.mdifferentiableAt
  have hcov : (φ.toDiffeomorph : torusBundle.bundle.E → _) ∘ torusCover = torusCover ∘ T := by
    funext p
    show φ.toDiffeomorph (FlatTorus.proj p.1, Circle.exp p.2) = _
    rw [show ((FlatTorus.proj p.1, Circle.exp p.2) : torusBundle.bundle.E) =
      op (Circle.exp p.2) • s p.1 from Prod.ext rfl (one_mul _).symm, φ.map_smul, hφs]
    exact Prod.ext rfl (Circle.exp_add _ _).symm
  let u : EuclideanSpace ℝ (Fin 2) × ℝ := (e, 0)
  have hr := contMDiff_torusCover.mdifferentiableAt (x := (z, (0 : ℝ))) (by simp)
  have key : (shiftedConnection c).1 (torusCover (z, 0))
      (mfderiv J torusBundle.IQ torusCover (z, 0) u) =
      (shiftedConnection c').1 (torusCover (T (z, 0)))
        (mfderiv J torusBundle.IQ torusCover (T (z, 0)) (mfderiv J J T (z, 0) u)) := by
    have hφd : MDifferentiableAt torusBundle.IQ torusBundle.IQ φ.toDiffeomorph
        (torusCover (z, 0)) := φ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)
    have hrT : MDifferentiableAt J torusBundle.IQ torusCover (T (z, 0)) :=
      contMDiff_torusCover.mdifferentiableAt (by simp)
    have e2 : @Eq (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        (mfderiv torusBundle.IQ torusBundle.IQ φ.toDiffeomorph (torusCover (z, 0))
          (mfderiv J torusBundle.IQ torusCover (z, 0) u))
        (mfderiv J torusBundle.IQ torusCover (T (z, 0)) (mfderiv J J T (z, 0) u)) :=
      ((mfderiv_comp_apply (z, (0 : ℝ)) hφd hr u).symm.trans
        (congrArg (fun f : EuclideanSpace ℝ (Fin 2) × ℝ → torusBundle.bundle.E =>
          @id (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
            (mfderiv J torusBundle.IQ f (z, 0) u)) hcov)).trans
        (mfderiv_comp_apply (z, (0 : ℝ)) hrT hT u)
    exact ((congrArg (fun L => L (mfderiv J torusBundle.IQ torusCover (z, 0) u))
      (congrFun h (torusCover (z, 0)))).trans
      (congrArg ((shiftedConnection c').1 (φ.toDiffeomorph (torusCover (z, 0)))) e2)).trans
      (PrincipalBundle.form_apply_congr (shiftedConnection c').1 (congrFun hcov (z, 0)) _)
  have k2 := ((levelCoord_shiftedConnection c (z, 0) u).symm.trans
    (congrArg CircleLevel.levelCoord key)).trans
    (levelCoord_shiftedConnection c' (T (z, 0)) (mfderiv J J T (z, 0) u))
  rw [mfderiv_eq_fderiv, hTd.fderiv] at k2
  change (0 : ℝ) + c * e 0 = (fderiv ℝ θ z e + 0) + c' * e 0 at k2
  linarith

/-- A gauge transformation that fixes a translate is the action of one element. -/
theorem isLocallyConstantCentral_of_isPullback {φ : torusBundle.Gauge} {c : ℝ}
    (h : torusBundle.IsPullback φ (shiftedConnection c) (shiftedConnection c)) :
    torusBundle.IsLocallyConstantCentral φ := by
  obtain ⟨θ, hd, hφ, hθ⟩ := exists_phase_of_isPullback h
  have hc : ∀ z, θ z = θ 0 := fun z => is_const_of_fderiv_eq_zero hd
    (fun z' => ContinuousLinearMap.ext fun e => by rw [hθ, sub_self, zero_mul]; rfl) z 0
  refine ⟨LocallyConstant.const _ (Circle.exp (θ 0)),
    fun _ => Subgroup.mem_center_iff.2 fun g => mul_comm _ _, fun q => ?_⟩
  obtain ⟨x, g⟩ := q
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
  rw [show ((FlatTorus.proj z, g) : torusBundle.bundle.E) =
    op g • ((FlatTorus.proj z, 1) : torusBundle.bundle.E) from Prod.ext rfl (one_mul g).symm,
    φ.map_smul, hφ, hc]
  refine Prod.ext rfl ?_
  show Circle.exp (θ 0) * g = 1 * g * Circle.exp (θ 0)
  rw [one_mul, mul_comm]

/-- The translate by `π` is no transform of the product connection. -/
theorem not_isPullback_shiftedConnection (φ : torusBundle.Gauge) :
    ¬ torusBundle.IsPullback φ (shiftedConnection π) (shiftedConnection 0) := fun h => by
  obtain ⟨θ, hd, hφ, hθ⟩ := exists_phase_of_isPullback h
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => θ (t • e₀) - π * t) 0 t := fun t => by
    have h1 := (hd (t • e₀)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const e₀)
    refine (h1.sub ((hasDerivAt_id t).const_mul π)).congr_deriv ?_
    simp [hθ, e₀]
  have h1 := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) 1 0
  simp only [one_smul, zero_smul, mul_one, mul_zero, sub_zero] at h1
  have hp : FlatTorus.proj e₀ = FlatTorus.proj (0 : EuclideanSpace ℝ (Fin 2)) := by
    have := FlatTorus.proj_add_single_one (0 : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2)
    rwa [zero_add] at this
  have he : Circle.exp (θ e₀) = Circle.exp (θ 0) := by
    have := hφ e₀
    rw [hp, hφ] at this
    exact (congrArg Prod.snd this).symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
  have h2 : (2 * n : ℝ) = 1 := by
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    linarith
  have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

end ChernSimons.CircleTorus
