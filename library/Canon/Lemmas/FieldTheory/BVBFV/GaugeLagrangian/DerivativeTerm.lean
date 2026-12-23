/-
The integral of two forms with the derivative of a propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.KernelStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrameSigns
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.PointPair

/-!
# Two forms and the derivative of a propagator

The derivative of a propagator is a sum of products of a form at the first and one at the second
point.  So the integral of its product with a form at each of the points is a sum of products of
integrals over the manifold.

## Main results

* `BVBFV.productIntegral_pair`: the integral of a product of two forms.
* `BVBFV.differentialPairing_eq`: **the integral with the derivative of a propagator.**
-/

open Function Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

open QuantisationTheory.BVBFV QuantisationTheory.BVBFV.TwoVertexThree
open Manifold Manifold.LocalCohomology

variable {n : ℕ} {P : PolarisedManifold n} {η : P.PairForm n} {p q : ℕ}
  {b : P.PointForm q} {a : P.PointForm p}

/-- The integral of the product of two forms of complementary degrees. -/
theorem productIntegral_pair (h : q + p = n + 1) :
    productIntegral [⟨q, b⟩, ⟨p, a⟩] = P.wedgeIntegral b a := by
  rw [PolarisedManifold.wedgeIntegral, ← integral_castForm P.orientation h (wedgeForms b a)]
  refine congrArg (Manifold.integral (𝓡∂ (n + 1)) P.orientation) (funext fun x =>
    ContinuousAlternatingMap.ext fun w => ?_)
  refine (wedgeForm_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ w).trans ?_
  exact (wedgeValue_pair (V := EuclideanSpace ℝ (Fin (n + 1))) (b x) (a x) h w).trans
    (castForm_apply h (wedgeForms b a) x w).symm

/-- If the degrees do not match, it is zero. -/
theorem productIntegral_pair_of_ne (h : q + p ≠ n + 1) :
    productIntegral [⟨q, b⟩, ⟨p, a⟩] = 0 := by
  have h0 : (fun x => wedgeForm (n + 1) (formsAt [⟨q, b⟩, ⟨p, a⟩] x)) =
      fun x : P.M => (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) :=
    funext fun x => by
      rw [zero_smul, wedgeForm, dif_neg]
      simpa [formsAt, degreeSum] using h
  rw [productIntegral, h0]
  exact (integral_smul_form P.orientation 0
    (fun _ : P.M => (0 : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ))
    finrank_euclideanSpace_fin.symm).trans (zero_mul _)

/-- The sign of two bulk points in their order is one. -/
theorem pairSign_eq_one : pairSign n = 1 := by
  rw [pairSign, splitSign_eq_sortingSign, sortingSign_eq_one, sortingSign_eq_one]
  · simp [signValue]
  · simp
  · simp only [pointSplit, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]
    exact Nat.zero_le _

/-- One of the terms of the derivative of a propagator. -/
theorem configurationIntegral_crossTerm (hη : IsSmoothOnTwoPoints P η)
    (hb : Manifold.IsSmoothForm (𝓡∂ (n + 1)) b) (ha : Manifold.IsSmoothForm (𝓡∂ (n + 1)) a)
    {r s : ℕ} {α : P.PointForm r} {β : P.PointForm s}
    (hα : Manifold.IsSmoothForm (𝓡∂ (n + 1)) α) (hβ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) β)
    (c : ℂ) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (fun x (_ : Fin 0 → P.N) (w : Fin (2 * (n + 1) + 0 * n) → ConfigurationVector n 2 0) =>
        c * (wedgeValue (formsOnPair [⟨q, b⟩, ⟨r, α⟩] x 0 ++ formsOnPair [⟨s, β⟩, ⟨p, a⟩] x 1) w :
          ℂ)) ∧
    configurationIntegral P.orientation P.boundaryOrientation
      (fun x (_ : Fin 0 → P.N) (w : Fin (2 * (n + 1) + 0 * n) → ConfigurationVector n 2 0) =>
        c * (wedgeValue (formsOnPair [⟨q, b⟩, ⟨r, α⟩] x 0 ++ formsOnPair [⟨s, β⟩, ⟨p, a⟩] x 1) w :
          ℂ)) =
      c * (productIntegral [⟨q, b⟩, ⟨r, α⟩] * productIntegral [⟨s, β⟩, ⟨p, a⟩] : ℂ) := by
  refine ⟨isConfigurationIntegrable_regular (G := kernelData P η) rfl hη
    [.point (Sum.inl 0) q b, .point (Sum.inl 0) r α, .point (Sum.inl 1) s β,
      .point (Sum.inl 1) p a] ?_ c, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hb, hα, hβ, ha⟩
  · refine (configurationIntegral_pointPair (G := kernelData P η) rfl hη
      (A := [⟨q, b⟩, ⟨r, α⟩]) (B := [⟨s, β⟩, ⟨p, a⟩]) ?_ ?_ c fun x y w => rfl).trans ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hb, hα⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hβ, ha⟩
    · rw [pairSign_eq_one, Complex.ofReal_one, one_mul]

/-- The derivative of a propagator at two points of a configuration, as a sum of products. -/
theorem wedgeValue_differentialFactors {k : Fin (n + 2) → ℕ}
    {α : ∀ r : Fin (n + 2), Fin (k r) → P.PointForm r}
    {β : ∀ r : Fin (n + 2), Fin (k r) → P.PointForm (n + 1 - r)} {x : Fin 2 → P.M}
    (hx : ∀ w, Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η (x 0, x 1) w =
      ∑ r : Fin (n + 2), (-1) ^ (n + (n + 1) * (r : ℕ)) * ∑ i,
        crossValue (α r i (x 0)) (β r i (x 1)) w) (y : Fin 0 → P.N) {N : ℕ}
    (w : Fin N → ConfigurationVector n 2 0) :
    wedgeValue (valueList (kernelData P η) (differentialFactors η b a) x y) w =
      ∑ j : (r : Fin (n + 2)) × Fin (k r), (-1) ^ (n + (n + 1) * (j.1 : ℕ)) *
        wedgeValue (formsOnPair [⟨q, b⟩, ⟨j.1, α j.1 j.2⟩] x 0 ++
          formsOnPair [⟨n + 1 - j.1, β j.1 j.2⟩, ⟨p, a⟩] x 1) w := by
  let A : Fin 2 → ConfigurationVector n 2 0 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun v =>
    (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)
  let at' : ∀ {r : ℕ}, P.PointForm r → Fin 2 → HomForm (ConfigurationVector n 2 0) :=
    fun {r} f v => HomForm.comp (V := EuclideanSpace ℝ (Fin (n + 1))) ⟨r, f (x v)⟩ (A v)
  have hsum : (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      [⋀^Fin (n + 1)]→L[ℝ] ℝ from Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η
        (x 0, x 1)).compContinuousLinearMap ((A 0).prod (A 1)) =
      ∑ j : (r : Fin (n + 2)) × Fin (k r), (-1 : ℝ) ^ (n + (n + 1) * (j.1 : ℕ)) •
        wedgeForm (n + 1) [at' (α j.1 j.2) 0, at' (β j.1 j.2) 1] := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (hx _).trans ?_
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, wedgeForm_apply, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => congrArg _ ?_
    exact crossValue_comp _ _ (A 0) (A 1) v
  refine (congrArg (fun Θ => wedgeValue ([at' b 0] ++ ⟨n + 1, Θ⟩ :: [at' a 1]) w) hsum).trans ?_
  rw [wedgeValue_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wedgeValue_smul, ← wedgeValue_merge _ _ _ _ (show (j.1 : ℕ) + (n + 1 - j.1) = n + 1 by omega)]
  rfl

/-- **The integral with the derivative of a propagator** is a sum over dual bases. -/
theorem differentialPairing_eq (hη : IsSmoothOnTwoPoints P η)
    (hb : Manifold.IsSmoothForm (𝓡∂ (n + 1)) b) (ha : Manifold.IsSmoothForm (𝓡∂ (n + 1)) a)
    {k : Fin (n + 2) → ℕ} {α : ∀ r : Fin (n + 2), Fin (k r) → P.PointForm r}
    {β : ∀ r : Fin (n + 2), Fin (k r) → P.PointForm (n + 1 - r)}
    (hα : ∀ r i, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (α r i))
    (hβ : ∀ r i, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β r i))
    (hx : ∀ x : P.M × P.M, x.1 ≠ x.2 → ∀ w,
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η x w =
        ∑ r : Fin (n + 2), (-1) ^ (n + (n + 1) * (r : ℕ)) * ∑ i,
          crossValue (α r i x.1) (β r i x.2) w) (r : Fin (n + 2)) (hr : q + r = n + 1)
    (hp : (r : ℕ) = p) :
    differentialPairing η b a = (-1) ^ (n + (n + 1) * p) *
      ∑ i, (P.wedgeIntegral b (α r i) * P.wedgeIntegral (β r i) a : ℂ) := by
  have hterm := fun j : (r : Fin (n + 2)) × Fin (k r) =>
    configurationIntegral_crossTerm hη hb ha (hα j.1 j.2) (hβ j.1 j.2)
      ((-1) ^ (n + (n + 1) * (j.1 : ℕ)))
  subst hp
  refine (configurationIntegral_congr (F' := fun x y w =>
    ∑ j : (r : Fin (n + 2)) × Fin (k r), (-1 : ℂ) ^ (n + (n + 1) * (j.1 : ℕ)) *
        (wedgeValue (formsOnPair [⟨q, b⟩, ⟨j.1, α j.1 j.2⟩] x 0 ++
          formsOnPair [⟨n + 1 - j.1, β j.1 j.2⟩, ⟨_, a⟩] x 1) w : ℂ))
      fun x y hinj _ _ w => ?_).2.trans ?_
  · rw [wedgeValue_differentialFactors (hx (x 0, x 1) (hinj.ne (by decide)))]
    push_cast
    rfl
  · rw [(configurationIntegral_finsetSum _ _ fun j _ => (hterm j).1).2, Fintype.sum_sigma,
      Finset.sum_eq_single r]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => (hterm ⟨r, i⟩).2.trans ?_
      rw [productIntegral_pair hr, productIntegral_pair (show n + 1 - (r : ℕ) + r = n + 1 by omega)]
    · refine fun s _ hs => Finset.sum_eq_zero fun i _ => (hterm ⟨s, i⟩).2.trans ?_
      rw [productIntegral_pair_of_ne fun h : q + (s : ℕ) = n + 1 => hs (Fin.ext (by omega))]
      simp
    · exact fun h => absurd (Finset.mem_univ _) h

end BVBFV
