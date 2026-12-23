/-
Forms on the ends of the interval and the representatives of its residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Lemmas.Manifold.Integral.Segment
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Lemmas.Manifold.WedgeAlgebra.ProductIntegral
import Canon.Manifold.Orientation.Prod

/-!
# Boundary integrals of the interval

The boundary of `[0, 1]` is the negative point `0` and the positive point `1`, so a double
boundary integral against a function of two points is a signed value of that function.

## Main results

* `BVBFV.IntervalBoundary.integral_wedge`: the integral of a product over the ends.
* `BVBFV.IntervalBoundary.integral_kernel`: the double integral with a kernel.
-/

open Set Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.IntervalBoundary

open Manifold IntervalModel

/-- The orientation of the two ends as the boundary of the interval. -/
abbrev endsOrientation : Manifold.Orientation (𝓡 0) Ends :=
  (-Orientation.euclidean 0).sum (Orientation.euclidean 0)

/-- The function with value `a` at the left end and `b` at the right end, as a form. -/
def endFun (a b : ℝ) : (p : Ends) → TangentSpace (𝓡 0) p [⋀^Fin 0]→L[ℝ] ℝ := fun p =>
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) p) (Fin 0)
    (Sum.elim (fun _ => a) (fun _ => b) p)

/-- A function of the two ends is smooth. -/
theorem isSmoothForm_endFun (a b : ℝ) : IsSmoothForm (𝓡 0) (endFun a b) :=
  (isSmoothForm_constOfIsEmpty_iff _).2 (ContMDiff.sumElim contMDiff_const contMDiff_const)

/-- A function that is zero at the right end vanishes off the left one. -/
theorem endFun_eq_zero_right (a : ℝ) {p : Ends} (h : p ∉ IntervalPropagator.leftEnd) :
    endFun a 0 p = 0 := by
  rcases p with p | p
  · exact absurd ⟨p, rfl⟩ h
  · ext v
    rfl

/-- A function that is zero at the left end vanishes on it. -/
theorem endFun_eq_zero_left (b : ℝ) {p : Ends} (h : p ∈ IntervalPropagator.leftEnd) :
    endFun 0 b p = 0 := by
  obtain ⟨p, rfl⟩ := h
  ext v
  rfl

/-- The integral of a function of the ends. -/
theorem integral_endFun (a b : ℝ) :
    Manifold.integral (𝓡 0) endsOrientation (endFun a b) = b - a :=
  integral_endpoints _

/-- The product of two functions as forms. -/
theorem wedgeForms_apply (η θ : (p : Ends) → TangentSpace (𝓡 0) p [⋀^Fin 0]→L[ℝ] ℝ) (p : Ends)
    (v : Fin (0 + 0) → TangentSpace (𝓡 0) p) : wedgeForms η θ p v = η p ![] * θ p ![] := by
  refine (LocalCohomology.wedgeAt_degree_zero (E := EuclideanSpace ℝ (Fin 0)) (η p) (θ p) v).trans ?_
  refine congrArg (fun t : ℝ => η p ![] * t) (congrArg (fun u => θ p u) ?_)
  exact funext fun i => i.elim0

/-- The integral of a product over the ends is the difference of the two products. -/
theorem integral_wedge (η θ : (p : Ends) → TangentSpace (𝓡 0) p [⋀^Fin 0]→L[ℝ] ℝ) :
    Manifold.integral (𝓡 0) endsOrientation (wedgeForms η θ) =
      η (Sum.inr 0) ![] * θ (Sum.inr 0) ![] - η (Sum.inl 0) ![] * θ (Sum.inl 0) ![] :=
  (integral_endpoints _).trans
    (congrArg₂ (· - ·) (wedgeForms_apply η θ _ _) (wedgeForms_apply η θ _ _))

/-- **The double boundary integral with a kernel picks its value at `(1, 0)`.** -/
theorem integral_kernel (s : Set Ends) (η : (interval s).PairForm 0) (a b : ℝ) :
    Manifold.integral ((𝓡 0).prod (𝓡 0)) (endsOrientation.prod endsOrientation)
        (wedgeForms (pullback ((𝓡 0).prod (𝓡 0)) (𝓡 0) Prod.fst (endFun 0 b))
          (wedgeForms
            (pullback ((𝓡 0).prod (𝓡 0)) ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1)))
              (Prod.map (fun z : Ends => (interval s).incl z) (fun z : Ends => (interval s).incl z)) η)
            (pullback ((𝓡 0).prod (𝓡 0)) (𝓡 0) Prod.snd (endFun a 0)))) =
      -(η ((1 : unitInterval), (0 : unitInterval)) ![] * (b * a)) := by
  set c : ℝ := η ((1 : unitInterval), (0 : unitInterval)) ![]
  have he : wedgeForms (pullback ((𝓡 0).prod (𝓡 0)) (𝓡 0) Prod.fst (endFun 0 b))
      (wedgeForms
        (pullback ((𝓡 0).prod (𝓡 0)) ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1)))
          (Prod.map (fun z : Ends => (interval s).incl z) (fun z : Ends => (interval s).incl z)) η)
        (pullback ((𝓡 0).prod (𝓡 0)) (𝓡 0) Prod.snd (endFun a 0))) =
      c • wedgeForms (pullback ((𝓡 0).prod (𝓡 0)) (𝓡 0) Prod.fst (endFun 0 b))
        (pullback ((𝓡 0).prod (𝓡 0)) (𝓡 0) Prod.snd (endFun a 0)) := by
    funext z
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine ((LocalCohomology.wedgeAt_degree_zero
        (E := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)) _ _ v).trans
      (congrArg (_ * ·) (LocalCohomology.wedgeAt_degree_zero
        (E := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)) _ _ _))).trans ?_
    refine Eq.trans ?_ (congrArg (c * ·) (LocalCohomology.wedgeAt_degree_zero
        (E := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0))
      (pullback ((𝓡 0).prod (𝓡 0)) (𝓡 0) Prod.fst (endFun 0 b) z)
      (pullback ((𝓡 0).prod (𝓡 0)) (𝓡 0) Prod.snd (endFun a 0) z) v)).symm
    obtain ⟨z₁, z₂⟩ := z
    rcases z₁ with z₁ | z₁
    · show (0 : ℝ) * _ = c * ((0 : ℝ) * _)
      ring
    rcases z₂ with z₂ | z₂
    · show b * (η ((1 : unitInterval), (0 : unitInterval)) _ * a) = c * (b * a)
      refine (congrArg (fun t : ℝ => b * (t * a))
        (congrArg (fun u => η ((1 : unitInterval), (0 : unitInterval)) u)
          (Subsingleton.elim _ (![] : Fin 0 → _)))).trans ?_
      show b * (c * a) = _
      ring
    · show b * (_ * (0 : ℝ)) = c * (b * 0)
      ring
  rw [he]
  have h := WedgeAlgebra.integral_wedgeForms_fst_snd endsOrientation endsOrientation
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm
    (isSmoothForm_endFun 0 b).continuousInCharts (isSmoothForm_endFun a 0).continuousInCharts
  refine (integral_smul_top _ (by simp) c _).trans ?_
  rw [h, integral_endFun, integral_endFun, smul_eq_mul]
  ring

/-- The representative of the basic class of a line is its form. -/
theorem lineRep_class {s : Set Ends} {q : ℕ} (z : LinearMap.ker (relativeExtDerivLinear (𝓡∂ 1)
      unitInterval (𝓡 0) IntervalForms.ends s q))
    (hz : Function.Bijective fun c : ℝ => c •
      relativeClass (𝓡∂ 1) unitInterval (𝓡 0) IntervalForms.endsMap (IntervalForms.part s) q z) :
    IntervalPropagator.lineRep z hz
      (relativeClass (𝓡∂ 1) unitInterval (𝓡 0) IntervalForms.endsMap (IntervalForms.part s) q z)
      = z := by
  set e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ _
    (relativeClass (𝓡∂ 1) unitInterval (𝓡 0) IntervalForms.endsMap (IntervalForms.part s) q z))
    hz with he
  show e.symm _ • z = z
  rw [(e.symm_apply_eq).2 (show _ = e 1 from (one_smul ℝ _).symm), one_smul]

/-- For two `A`-ends the class of the constant one is represented by it. -/
theorem gaugeA_repB_one :
    IntervalPropagator.gaugeA.repB 0 ((interval univ).classB 0
      (IntervalForms.closedOne (s := (univ : Set Ends)ᶜ) compl_univ)) =
      IntervalForms.closedOne (s := (univ : Set Ends)ᶜ) compl_univ :=
  lineRep_class _ IntervalPropagator.bijective_classOne_compl

/-- For two `B`-ends the class of the constant one is represented by it. -/
theorem gauge_repA_one : gauge.repA 0 (free.classA 0 constantOne) = constantOne := by
  show valueClass _ • constantOne = _
  rw [valueClass_classA]
  exact one_smul ℝ _

end BVBFV.IntervalBoundary

end
