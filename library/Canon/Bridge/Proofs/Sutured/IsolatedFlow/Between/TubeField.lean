/-
Fields and functions carried over a tube about a sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Product
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily

/-!
# Fields carried over a tube

The differential of the foot of a tube kills the field of the tube and takes the spread of a
field tangent to the sheet to that field.  So a function of the foot has rate zero across and the
rate of the sheet along a spread field, and the spread of a smooth field is smooth.

## Main results

* `Canon.Sutured.rateAlong_arg_eq_turnRate`
* `Canon.Sutured.SheetTube.rateAlong_comp_foot_field`,
  `Canon.Sutured.SheetTube.rateAlong_comp_foot_spread`
* `Canon.Sutured.SheetTube.contMDiffOn_spread`
-/

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Where the map is off the negative axis and of norm one, the rate of its angle is the rate at
which it turns. -/
theorem rateAlong_arg_eq_turnRate {φ : N → ℂ} {x : N}
    (hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) φ x) (hslit : φ x ∈ Complex.slitPlane)
    (hn : ‖φ x‖ = 1) (X : N → EuclideanSpace ℝ (Fin 3)) :
    rateAlong X (fun y => (φ y).arg) x = turnRate X φ x := by
  have hd : HasFDerivAt (fun z : ℂ => z.arg)
      (Complex.imCLM.comp ((φ x)⁻¹ • (1 : ℂ →L[ℝ] ℂ))) (φ x) :=
    (Complex.imCLM.hasFDerivAt.comp (φ x)
      (Complex.hasStrictFDerivAt_log_real hslit).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (Complex.log_im z).symm)
  have hre := rateAlong_comp X (u := φ) (f := fun z : ℂ => z.re)
    Complex.reCLM.differentiableAt hφ
  have him := rateAlong_comp X (u := φ) (f := fun z : ℂ => z.im)
    Complex.imCLM.differentiableAt hφ
  rw [show (fun z : ℂ => z.re) = Complex.reCLM from rfl, Complex.reCLM.fderiv] at hre
  rw [show (fun z : ℂ => z.im) = Complex.imCLM from rfl, Complex.imCLM.fderiv] at him
  have hinv : Complex.normSq (φ x) = 1 := by rw [Complex.normSq_eq_norm_sq, hn, one_pow]
  set V : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ x (X x)
  rw [turnRate]
  rw [rateAlong_comp X hd.differentiableAt hφ, hd.fderiv]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  rw [show rateAlong X (fun y => (φ y).re) x = V.re from hre,
    show rateAlong X (fun y => (φ y).im) x = V.im from him]
  show ((φ x)⁻¹ * V).im = _
  simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im, hinv, div_one]
  ring

namespace SheetTube

variable [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} {φ : N → ℂ} (T : SheetTube h φ)

/-- The foot is smooth in the domain of the tube. -/
theorem contMDiffOn_foot : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T.foot T.domain :=
  T.isFlow.contMDiff.comp_contMDiffOn (T.contMDiffOn_arg.neg.prodMk contMDiffOn_id)

theorem flow_foot (y : N) : T.flow (φ y).arg (T.foot y) = y := by
  rw [foot, ← T.isFlow.map_add, add_neg_cancel, T.isFlow.map_zero]

/-- The differential of the foot. -/
theorem mfderiv_foot {y : N} (hy : y ∈ T.domain) (X : N → EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) T.foot y (X y) =
      HAdd.hAdd (α := EuclideanSpace ℝ (Fin 3)) (β := EuclideanSpace ℝ (Fin 3))
        (-rateAlong X (fun z => (φ z).arg) y • T.field (T.foot y))
        (mfderiv (𝓡 3) (𝓡 3) (T.flow (-(φ y).arg)) y (X y)) := by
  have hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).arg) y :=
    (T.contMDiffOn_arg.contMDiffAt (T.isOpen_domain.mem_nhds hy)).mdifferentiableAt (by simp)
  refine (mfderiv_flow_moving T.isFlow hθ.neg (X y)).trans ?_
  have hn : rateAlong (fun _ => X y) (-fun z => (φ z).arg) y =
      -rateAlong X (fun z => (φ z).arg) y := by
    rw [rateAlong, mfderiv_neg]; rfl
  rw [hn]
  rfl

/-- The rate of a function of the foot. -/
theorem rateAlong_comp_foot {u : N → ℝ} {y : N} (hy : y ∈ T.domain)
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (T.foot y)) (X : N → EuclideanSpace ℝ (Fin 3)) :
    rateAlong X (fun z => u (T.foot z)) y =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (T.foot y) (mfderiv (𝓡 3) (𝓡 3) T.foot y (X y)) :=
  mfderiv_comp_apply y hu
    ((T.contMDiffOn_foot.contMDiffAt (T.isOpen_domain.mem_nhds hy)).mdifferentiableAt (by simp))
    (X y)

/-- A function of the foot has rate zero across the sheet. -/
theorem rateAlong_comp_foot_field {u : N → ℝ} {y : N} (hy : y ∈ T.domain)
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (T.foot y)) :
    rateAlong T.field (fun z => u (T.foot z)) y = 0 := by
  rw [T.rateAlong_comp_foot hy hu, T.mfderiv_foot hy, T.rate_angle y hy,
    mfderiv_flow_field T.isFlow]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (T.foot y)
  show L ((-1 : ℝ) • T.field (T.foot y) + T.field (T.foot y)) = 0
  rw [neg_one_smul, neg_add_cancel, map_zero]

variable [T2Space N] {X : N → EuclideanSpace ℝ (Fin 3)}

/-- Along the spread of a field tangent to the sheet the angle stays. -/
theorem rateAlong_arg_spread {y : N} (hy : 0 ≤ h y) (ha : |(φ y).arg| ≤ T.width)
    (htan : ∀ x, 0 ≤ h x → φ x = 1 → rateAlong X (fun z => (φ z).im) x = 0) :
    rateAlong (T.spread X) (fun z => (φ z).arg) y = 0 := by
  obtain ⟨hx, hx1, hfl⟩ := T.foot_spec hy ha
  have h1 := T.rateAlong_spread T.isOpen_domain T.contMDiffOn_arg (c := 1) T.rate_angle X hx hx1 ha
    (T.orbit_mem hx hx1 ha)
  rw [hfl] at h1
  rw [h1, rateAlong_arg_of_eq_one ((T.contMDiff_map _).mdifferentiableAt (by simp)) hx1,
    htan _ hx hx1]

/-- A function of the foot has along a spread field the rate of the field of the sheet. -/
theorem rateAlong_comp_foot_spread {u : N → ℝ} {y : N} (hy : 0 ≤ h y)
    (ha : |(φ y).arg| ≤ T.width) (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (T.foot y))
    (htan : ∀ x, 0 ≤ h x → φ x = 1 → rateAlong X (fun z => (φ z).im) x = 0) :
    rateAlong (T.spread X) (fun z => u (T.foot z)) y = rateAlong X u (T.foot y) := by
  have hyD := (T.cover y hy ha).1
  rw [T.rateAlong_comp_foot hyD hu, T.mfderiv_foot hyD, T.rateAlong_arg_spread hy ha htan]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (T.foot y)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (T.flow (-(φ y).arg)) y
  show L ((-0 : ℝ) • T.field (T.foot y) + D (T.spread X y)) = _
  rw [neg_zero, zero_smul, zero_add]
  have h2 := mfderiv_flow_neg T.isFlow (φ y).arg (T.foot y) (X (T.foot y))
  rw [T.flow_foot] at h2
  exact congrArg L h2

omit [T2Space N] in
/-- The spread of a smooth field is smooth. -/
theorem contMDiffOn_spread
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)) :
    ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y, T.spread X y⟩ : TangentBundle (𝓡 3) N)) T.domain := by
  have h1 : ContMDiffOn (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3).tangent) ∞
      (fun y => ((φ y).arg, (⟨T.foot y, X (T.foot y)⟩ : TangentBundle (𝓡 3) N))) T.domain :=
    T.contMDiffOn_arg.prodMk (hX.comp_contMDiffOn T.contMDiffOn_foot)
  refine ((Canon.contMDiff_tangentMap_family (g := T.flow) T.isFlow.contMDiff).comp_contMDiffOn
    h1).congr fun y _ => ?_
  refine TotalSpace.ext (T.flow_foot y).symm ?_
  exact HEq.rfl

end SheetTube

end Canon.Sutured

end
