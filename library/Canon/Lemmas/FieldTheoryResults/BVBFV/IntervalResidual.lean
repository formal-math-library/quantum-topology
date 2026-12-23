/-
Residual fields with a differential on the mixed interval.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion

/-!
# An acyclic space of residual fields

The interval with the `A`-representation at `0` and the `B`-representation at `1` has no
cohomology.  The complex `t ↦ dt`, with the dual forms `2 dt` and `2 (1 - t)`, is a space of
residual fields with differential one (`residual` in `IntervalAcyclic`); its propagator is
`H (x - y) - 2 x (1 - y)`.

## Main definitions

* `FieldTheoryResults.BVBFV.IntervalWitness.residualData`: its forms and propagator.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.IntervalWitness

open scoped Manifold ContDiff Topology
open Manifold Manifold.IntervalForms Filter Set

set_option maxSynthPendingDepth 3

open _root_.BVBFV IntervalModel IntervalPropagator

/-- The forms `t` and `dt`. -/
def residualChi : ∀ r : Fin 2,
    relativeForms (𝓡∂ 1) unitInterval (𝓡 0) ends leftEnd (r : ℕ)
  | ⟨0, _⟩ => ⟨ofFun fun z => (z : ℝ), ofFun_mem_relativeForms isSmoothForm_ofFun_coe fun y hy => by
      obtain ⟨w, rfl⟩ := hy
      rfl⟩
  | ⟨1, _⟩ => (closedDt leftEnd).1

/-- The function `2 (1 - t)` is smooth. -/
theorem isSmoothForm_two_mul :
    IsSmoothForm (𝓡∂ 1) (ofFun fun z : unitInterval => 2 * (1 - (z : ℝ))) :=
  (isSmoothForm_ofFun_iff _).2 (contMDiff_const.mul (contMDiff_const.sub contMDiff_subtypeVal_Icc))

/-- The forms `2 dt` and `2 (1 - t)`. -/
def residualChiDual : ∀ r : Fin 2,
    relativeForms (𝓡∂ 1) unitInterval (𝓡 0) ends leftEndᶜ (0 + 1 - (r : ℕ))
  | ⟨0, _⟩ => (2 : ℝ) • (closedDt leftEndᶜ).1
  | ⟨1, _⟩ => ⟨ofFun fun z => 2 * (1 - (z : ℝ)), ofFun_mem_relativeForms isSmoothForm_two_mul
      fun y hy => by
        rcases y with y | y
        · exact absurd ⟨y, rfl⟩ hy
        · simp [ends]⟩

/-- The differential sends `t` to `dt`. -/
def residualDifferential (r s : Fin 2) : ℝ :=
  if r = 0 ∧ s = 1 then 1 else 0

/-- Its values on `t`. -/
theorem residualDifferential_zero :
    residualDifferential 0 0 = 0 ∧ residualDifferential 0 1 = 1 := by
  simp [residualDifferential]

/-- Its values on `dt`. -/
theorem residualDifferential_one (s : Fin 2) : residualDifferential 1 s = 0 := by
  simp [residualDifferential]

/-- The function `H (x - y) - 2 x (1 - y)`. -/
def residualKernel (z : unitInterval × unitInterval) : ℝ :=
  stepAffine (-2) 0 0 z + 2 * ((z.1 : ℝ) * (z.2 : ℝ))

/-- The product of the two parameters is smooth. -/
theorem contMDiff_two_mul_mul :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun z : unitInterval × unitInterval => 2 * ((z.1 : ℝ) * (z.2 : ℝ)) :=
  contMDiff_const.mul ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd))

/-- The kernel `H (x - y) - 2 x (1 - y)` as a form on pairs of points. -/
def residualPropagator : (interval leftEnd).PairForm 0 :=
  pairFun residualKernel

/-- The product `2 x y` as a form on pairs of points. -/
def productForm : (interval leftEnd).PairForm 0 :=
  pairFun fun z => 2 * ((z.1 : ℝ) * (z.2 : ℝ))

/-- The kernel is smooth on the blown-up pairs. -/
theorem isSmoothOnTwoPoints_residualPropagator :
    IsSmoothOnTwoPoints (interval leftEnd) residualPropagator := by
  have h : residualPropagator = kernel leftEnd (-2) 0 0 + productForm := by
    funext z
    ext v
    rfl
  rw [h]
  exact isSmoothOnTwoPointsIn_univ_iff.1
    ((isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_kernel leftEnd (-2) 0 0)).add
      (isSmoothOnTwoPointsIn_of_isSmoothFormOn
        (((isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_two_mul_mul).isSmoothFormOn _)))

/-- Off the diagonal the differential of the kernel is `2 x dy - 2 (1 - y) dx`. -/
theorem extDeriv_residualKernel {x : unitInterval × unitInterval} (hx : x.1 ≠ x.2)
    (v : Fin 1 → TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) x) :
    Manifold.extDeriv ((𝓡∂ 1).prod (𝓡∂ 1)) (pairFun residualKernel) x v =
      (-2 + 2 * (x.2 : ℝ)) * dt x.1 ![(v 0).1] + 2 * (x.1 : ℝ) * dt x.2 ![(v 0).2] := by
  have hv : v = ![v 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hval : ∀ z : unitInterval, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (fun w : unitInterval => (w : ℝ)) z := fun z =>
    contMDiff_subtypeVal_Icc.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 := (hval x.1).hasMFDerivAt.comp x
    (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (x := x))
  have h2 := (hval x.2).hasMFDerivAt.comp x
    (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (x := x))
  have hsum := (hasMFDerivAt_const (I := (𝓡∂ 1).prod (𝓡∂ 1)) (I' := 𝓘(ℝ, ℝ))
    ((if (x.2 : ℝ) < x.1 then (1 : ℝ) else 0) + 0) x).add
      ((h1.const_smul (-2 : ℝ)).add ((h1.mul h2).const_smul (2 : ℝ)))
  have hd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) residualKernel x _ :=
    hsum.congr_of_eventuallyEq ((stepAffine_eventuallyEq (-2) 0 0 hx).mono fun y hy => by
      simp only [residualKernel, hy, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
        Function.comp_apply, smul_eq_mul]
      ring)
  rw [hv]
  refine (extDeriv_constOfIsEmpty_apply _ x hd.mdifferentiableAt (v 0)).trans ?_
  refine (congrArg (fun L => L (v 0)) hd.mfderiv).trans ?_
  have e1 : dt x.1 ![(v 0).1] = mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun w : unitInterval => (w : ℝ)) x.1
      (v 0).1 := extDeriv_constOfIsEmpty_apply _ x.1 (hval x.1) _
  have e2 : dt x.2 ![(v 0).2] = mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun w : unitInterval => (w : ℝ)) x.2
      (v 0).2 := extDeriv_constOfIsEmpty_apply _ x.2 (hval x.2) _
  show (0 : ℝ) + ((-2 : ℝ) * (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (fun w : unitInterval => (w : ℝ)) x.1 (v 0).1) +
    (2 : ℝ) * ((x.1 : ℝ) * (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (fun w : unitInterval => (w : ℝ)) x.2 (v 0).2) +
      (x.2 : ℝ) * (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
        (fun w : unitInterval => (w : ℝ)) x.1 (v 0).1))) = _
  rw [show ![v 0] 0 = v 0 from rfl, ← e1, ← e2]
  ring

/-- The product of forms of degree one and zero on the interval integrates as a primitive. -/
theorem wedgeIntegral_eq_of_primitive {p q : ℕ} (hpq : p + q = 1)
    (η : (x : unitInterval) → TangentSpace (𝓡∂ 1) x [⋀^Fin p]→L[ℝ] ℝ)
    (ζ : (x : unitInterval) → TangentSpace (𝓡∂ 1) x [⋀^Fin q]→L[ℝ] ℝ) {F : ℝ → ℝ}
    (hF : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun z : unitInterval => F z)
    (h : ∀ (z : unitInterval) (v : Fin (p + q) → TangentSpace (𝓡∂ 1) z),
      wedgeForms η ζ z v =
        Manifold.extDeriv (𝓡∂ 1) (ofFun fun w => F w) z fun i => v (Fin.cast hpq.symm i)) :
    (interval leftEnd).wedgeIntegral η ζ = F 1 - F 0 := by
  refine Eq.trans ?_ (integral_extDeriv_ofFun ((isSmoothForm_ofFun_iff _).2 hF))
  exact LocalCohomology.integral_congr_finCongr _ hpq fun z v => h z v

/-- The representatives are dual. -/
theorem residual_duality (r s : Fin 2) (h : (r : ℕ) = s) :
    (r = s → (interval leftEnd).wedgeIntegral (residualChiDual r).1 (residualChi s).1 = 1) ∧
      (r ≠ s → (interval leftEnd).wedgeIntegral (residualChiDual r).1 (residualChi s).1 = 0) := by
  obtain rfl := Fin.ext h
  refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
  have one : ∀ (c : ℝ) (z : unitInterval) (w : Fin 1 → TangentSpace (𝓡∂ 1) z) (F : ℝ → ℝ),
      HasDerivAt F c (z : ℝ) →
      Manifold.extDeriv (𝓡∂ 1) (ofFun fun w => F w) z w = c * dt z w := fun c z w F hF => by
    rw [extDeriv_ofFun_comp_apply z hF, dt_apply]
    ring
  match r with
  | ⟨0, _⟩ =>
    refine (wedgeIntegral_eq_of_primitive (F := fun t => t ^ 2) rfl _ _
      (contMDiff_subtypeVal_Icc.pow 2) fun z v => ?_).trans (by norm_num)
    refine Eq.trans ?_ (one _ z _ (fun t => t ^ 2) (hasDerivAt_pow 2 (z : ℝ))).symm
    refine (wedgeAt_one_zero_apply _ _ _).trans ?_
    show 2 * dt z _ * (z : ℝ) = _
    simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    rw [mul_right_comm]
    rfl
  | ⟨1, _⟩ =>
    refine (wedgeIntegral_eq_of_primitive (F := fun t => 2 * t - t ^ 2) rfl _ _
      ((contMDiff_const.mul contMDiff_subtypeVal_Icc).sub (contMDiff_subtypeVal_Icc.pow 2))
      fun z v => ?_).trans (by norm_num)
    refine Eq.trans ?_ (one _ z _ (fun t => 2 * t - t ^ 2)
      (((hasDerivAt_id' (z : ℝ)).const_mul 2).sub (hasDerivAt_pow 2 (z : ℝ)))).symm
    refine (LocalCohomology.wedgeAt_degree_zero _ _ _).trans ?_
    show 2 * (1 - (z : ℝ)) * dt z _ = _
    simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, mul_one]
    rw [mul_sub, mul_one]
    rfl

/-- The differential of the forms `t` and `dt`. -/
theorem extDeriv_residualChi (r : Fin 2) (x : unitInterval)
    (w : Fin ((r : ℕ) + 1) → EuclideanSpace ℝ (Fin 1)) :
    Manifold.extDeriv (𝓡∂ 1) (residualChi r).1 x w =
      ∑ s : Fin 2, residualDifferential r s *
        wedgeValue [⟨(s : ℕ), (residualChi s).1 x⟩] w := by
  rw [Fin.sum_univ_two]
  match r with
  | ⟨0, _⟩ =>
    show dt x w = residualDifferential 0 0 * _ +
      residualDifferential 0 1 * wedgeValue [⟨1, dt x⟩] w
    rw [residualDifferential_zero.1, residualDifferential_zero.2, zero_mul, zero_add, one_mul]
    exact (wedgeValue_singleton_apply (dt x) w).symm
  | ⟨1, _⟩ =>
    refine Eq.trans (congrArg (fun f : EuclideanSpace ℝ (Fin 1) [⋀^Fin 2]→L[ℝ] ℝ => f w)
      (ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin 1)) (by simp) _)) ?_
    simp [residualDifferential]

/-- The differential of the forms `2 dt` and `2 (1 - t)`. -/
theorem extDeriv_residualChiDual (s : Fin 2) (x : unitInterval)
    (w : Fin (0 + 1 - (s : ℕ) + 1) → EuclideanSpace ℝ (Fin 1)) :
    Manifold.extDeriv (𝓡∂ 1) (residualChiDual s).1 x w =
      ∑ r : Fin 2, (-1) ^ (0 + 1 + (r : ℕ)) * residualDifferential r s *
        wedgeValue [⟨0 + 1 - (r : ℕ), (residualChiDual r).1 x⟩] w := by
  rw [Fin.sum_univ_two]
  match s with
  | ⟨0, _⟩ =>
    refine Eq.trans (congrArg (fun f : EuclideanSpace ℝ (Fin 1) [⋀^Fin 2]→L[ℝ] ℝ => f w)
      (ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin 1)) (by simp) _)) ?_
    simp [residualDifferential]
  | ⟨1, _⟩ =>
    have hF : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) (x : ℝ) := by
      simpa using ((hasDerivAt_id' (x : ℝ)).const_sub 1).const_mul 2
    refine (extDeriv_ofFun_comp_apply x hF w).trans ?_
    show _ = (-1 : ℝ) ^ (0 + 1 + ((0 : Fin 2) : ℕ)) * residualDifferential 0 1 *
        wedgeValue [⟨0 + 1 - ((0 : Fin 2) : ℕ), (residualChiDual 0).1 x⟩] w +
      (-1 : ℝ) ^ (0 + 1 + ((1 : Fin 2) : ℕ)) * residualDifferential 1 1 *
        wedgeValue [⟨0 + 1 - ((1 : Fin 2) : ℕ), (residualChiDual 1).1 x⟩] w
    rw [residualDifferential_zero.2, residualDifferential_one, mul_zero, zero_mul, add_zero,
      mul_one, show (-1 : ℝ) ^ (0 + 1 + ((0 : Fin 2) : ℕ)) = -1 by norm_num]
    have e : ∀ (δ : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ)
        (u : Fin 1 → EuclideanSpace ℝ (Fin 1)),
        (-1 : ℝ) * wedgeValue [(⟨1, δ⟩ : HomForm (EuclideanSpace ℝ (Fin 1)))] u = -1 * δ u :=
      fun δ u => congrArg ((-1 : ℝ) * ·) (wedgeValue_singleton_apply δ u)
    refine Eq.trans ?_ (e ((2 : ℝ) • dt x) w).symm
    refine Eq.trans ?_ (congrArg (fun u : ℝ => (-1 : ℝ) * (2 * u)) (dt_apply x w)).symm
    show chartDirection x * -2 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (w 0) =
      -1 * (2 * (chartDirection x * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (w 0)))
    ring

/-- A multiple of `t` is closed only if it is zero. -/
theorem eq_zero_of_closed {a : ℝ} (β : (z : unitInterval) → TangentSpace (𝓡∂ 1) z [⋀^Fin 0]→L[ℝ] ℝ)
    (hs : IsSmoothForm (𝓡∂ 1) β) (hd : Manifold.extDeriv (𝓡∂ 1) β = 0)
    (h : ∀ z, β z ![] = a * (z : ℝ)) : a = 0 := by
  have := eq_of_extDeriv_eq_zero hs hd 1 0
  rw [h, h] at this
  simpa using this

/-- The forms and the propagator entering the Feynman rules. -/
abbrev residualData : GaugeData 0 (interval leftEnd).M (interval leftEnd).N where
  incl := (interval leftEnd).incl
  aPart := (interval leftEnd).aPart
  Res := Fin 2
  deg r := (r : ℕ)
  chi r := (residualChi r).1
  chiDual r := (residualChiDual r).1
  eta := residualPropagator

/-- The differential raises the degree by one. -/
theorem residualDifferential_eq_zero (r s : Fin 2) (h : (s : ℕ) ≠ (r : ℕ) + 1) :
    residualDifferential r s = 0 :=
  if_neg fun e => h (by rw [e.1, e.2]; rfl)

/-- A cycle of the complex is a boundary. -/
theorem residual_exists_primitive (q : ℕ) (a : Fin 2 → ℝ) (β : (interval leftEnd).closedA q)
    (ha : ∀ r : Fin 2, (r : ℕ) ≠ q → a r = 0)
    (hβ : ∀ (x : (interval leftEnd).M) (w : Fin q → EuclideanSpace ℝ (Fin (0 + 1))),
      β.1.1 x w = ∑ r : Fin 2, a r * wedgeValue [⟨(r : ℕ), (residualChi r).1 x⟩] w) :
    ∃ c : Fin 2 → ℝ, ∀ s, ∑ r, c r * residualDifferential r s = a s := by
    refine ⟨![a 1, 0], fun s => ?_⟩
    have h0 : a 0 = 0 := by
      by_cases hq : q = 0
      swap; · exact ha 0 fun h => hq h.symm
      subst hq
      exact eq_zero_of_closed β.1.1 β.1.2.1 (LinearMap.mem_ker.1 β.2) fun z => by
        refine (hβ z ![]).trans ?_
        rw [Fin.sum_univ_two, ha 1 (by norm_num), zero_mul, add_zero]
        exact congrArg (a 0 * ·) (wedgeValue_singleton_apply _ _)
    fin_cases s <;> simp [residualDifferential, h0]

/-- The kernel vanishes with the first point at the left end. -/
theorem residualPropagator_aPart (z : Ends) (hz : z ∈ leftEnd) (y : (interval leftEnd).M)
    (v : Fin 0 → TangentSpace ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1)))
      (((interval leftEnd).incl z, y) : (interval leftEnd).M × (interval leftEnd).M)) :
    residualPropagator ((interval leftEnd).incl z, y) v = 0 := by
    obtain ⟨z, rfl⟩ := hz
    show residualKernel (0, y) = 0
    simp [residualKernel, stepAffine, not_lt.2 (show (0 : ℝ) ≤ ((show unitInterval from y) : ℝ)
      from (show unitInterval from y).2.1)]

/-- The kernel vanishes with the second point at the right end. -/
theorem residualPropagator_bPart (z : Ends) (hz : z ∈ leftEndᶜ) (x : (interval leftEnd).M)
    (v : Fin 0 → TangentSpace ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1)))
      ((x, (interval leftEnd).incl z) : (interval leftEnd).M × (interval leftEnd).M)) :
    residualPropagator (x, (interval leftEnd).incl z) v = 0 := by
    rcases z with z | z
    · exact absurd ⟨z, rfl⟩ hz
    show residualKernel (x, 1) = 0
    simp [residualKernel, stepAffine, not_lt.2 (show ((show unitInterval from x) : ℝ) ≤ 1
      from (show unitInterval from x).2.2)]

/-- The differential of the kernel is that of the projection onto the complex. -/
theorem extDeriv_residualPropagator (x : (interval leftEnd).M × (interval leftEnd).M)
    (hx : x.1 ≠ x.2)
    (w : Fin (0 + 1) → EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) :
    Manifold.extDeriv ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) residualPropagator x w =
      ∑ r : Fin 2, (-1) ^ (0 + (0 + 1) * (r : ℕ)) *
        crossValue ((residualChi r).1 x.1) ((residualChiDual r).1 x.2) w := by
    refine (extDeriv_residualKernel hx w).trans ?_
    rw [Fin.sum_univ_two]
    refine Eq.trans ?_ (congrArg₂ (fun a b => (-1 : ℝ) ^ (0 + (0 + 1) * 0) * a +
      (-1 : ℝ) ^ (0 + (0 + 1) * 1) * b) (wedgeValue_zero_one _ _ w).symm
        (wedgeValue_one_zero _ _ w).symm)
    show _ = (-1 : ℝ) ^ (0 + (0 + 1) * 0) * ((show unitInterval from x.1 : unitInterval) *
      (2 * dt x.2 fun i => (w i).2) : ℝ) + (-1 : ℝ) ^ (0 + (0 + 1) * 1) *
        ((dt x.1 fun i => (w i).1) * (2 * (1 - ((show unitInterval from x.2) : ℝ))))
    rw [show (fun i => (w i).1) = ![(w 0).1] from funext fun i => by fin_cases i; rfl,
      show (fun i => (w i).2) = ![(w 0).2] from funext fun i => by fin_cases i; rfl]
    have alg : ∀ A B c e : ℝ, (-2 + 2 * e) * A + 2 * c * B =
        (-1 : ℝ) ^ (0 + (0 + 1) * 0) * (c * (2 * B)) +
          (-1 : ℝ) ^ (0 + (0 + 1) * 1) * (A * (2 * (1 - e))) := fun A B c e => by ring
    exact alg _ _ _ _

/-- The kernel is normalised on small spheres. -/
theorem residualPropagator_sphere (y : (interval leftEnd).M)
    (hy : (𝓡∂ (0 + 1)).IsInteriorPoint y) :
    Tendsto (fun r => chartSign (interval leftEnd) y *
      Manifold.integral (𝓡 0) (Manifold.sphereOrientation 0)
        (Manifold.pullback (𝓡 0) ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1)))
          (spherePair (interval leftEnd) y r) residualPropagator))
      (𝓝[>] 0) (𝓝 1) := by
    set b := ((show unitInterval from y) : ℝ)
    have hval : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 - 4 * (1 - b) * r = chartSign (interval leftEnd) y *
        Manifold.integral (𝓡 0) (Manifold.sphereOrientation 0)
          (Manifold.pullback (𝓡 0) ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1)))
            (spherePair (interval leftEnd) y r) residualPropagator) := by
      filter_upwards [eventually_spherePair hy northPoint, eventually_spherePair hy southPoint,
        self_mem_nhdsWithin] with r hn hs hr
      rw [chartSign_eq_one hy, one_mul, integral_sphereZero]
      show _ = residualKernel (spherePair (interval leftEnd) y r northPoint) -
        residualKernel (spherePair (interval leftEnd) y r southPoint)
      have hr0 : (0 : ℝ) < r := hr
      simp only [northPoint, southPoint, PiLp.single_eq_same, PiLp.neg_apply, mul_one,
        mul_neg] at hn hs
      unfold residualKernel stepAffine
      show _ = (if b < _ then (1 : ℝ) else 0) + _ + 2 * (_ * b) -
        ((if b < _ then (1 : ℝ) else 0) + _ + 2 * (_ * b))
      rw [show ((show unitInterval from (spherePair (interval leftEnd) y r northPoint).1) : ℝ) = _
        from hn,
        show ((show unitInterval from (spherePair (interval leftEnd) y r southPoint).1) : ℝ) = _
        from hs]
      rw [if_pos (by linarith), if_neg (by linarith)]
      show _ = 1 + (-2 * _ + 0 * b + 0) + 2 * (_ * b) - (0 + (-2 * _ + 0 * b + 0) + 2 * (_ * b))
      ring
    refine Tendsto.congr' hval (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    have hc : Continuous fun r : ℝ => 1 - 4 * (1 - b) * r :=
      continuous_const.sub (continuous_const.mul continuous_id)
    simpa using hc.tendsto (0 : ℝ)

end FieldTheoryResults.BVBFV.IntervalWitness

end
