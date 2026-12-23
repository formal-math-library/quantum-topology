/-
The integral over the relative positions of two vertices joined by one edge.
-/
import Canon.Lemmas.Supplements.BVBFV.SphereFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.EdgeLimit

/-!
# The face of two vertices joined by one edge

The fibre of a collapse of two points is the sphere of directions from the first to the second.  The
integral over it of the limit of a propagator, and of constant coefficients, is the product of the
coefficients up to a sign.

## Main results

* `Supplements.chartSign_mul_sphereIntegral`,
  `Supplements.chartSign_mul_sphereIntegral_reversed`.
-/

open scoped Manifold ContDiff Topology
open Filter MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open BVBFV QuantisationTheory.BVBFV FieldTheoryResults.BVBFV.BulkFaceExample

variable {n : ℕ} {P : PolarisedManifold n} {η : P.PairForm n} {x : P.M}

/-- Functions among the factors multiply the product. -/
theorem wedgeValue_replicate_append {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : V [⋀^Fin 0]→L[ℝ] ℝ) (m : ℕ) (l : List (HomForm V)) {N : ℕ} (w : Fin N → V) :
    wedgeValue (List.replicate m ⟨0, c⟩ ++ l) w = c ![] ^ m * wedgeValue l w := by
  induction m with
  | zero => rw [List.replicate_zero, List.nil_append, pow_zero, one_mul]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, wedgeValue_cons_scalar, ih, pow_succ', mul_assoc]

/-- The limit of a form on pairs of points at two points that come together. -/
def pairLimit (η : P.PairForm n) (x : P.M) (a b : Fin 2) (u : RelativePositions n 0) :
    (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n 0) [⋀^Fin n]→L[ℝ] ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t =>
    Manifold.pullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n 0)
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun z => (collapsingPoints x t z a, collapsingPoints x t z b)) η (0, u)

variable {m : ℕ} {c : ℝ} {B : RelativePositions n 0 →
  List (HomForm (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n 0))}

/-- The integral over the directions in terms of the two slices. -/
theorem sphereIntegral_pair (hη : IsSmoothOnTwoPoints P η) (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    {a b : Fin 2} (hab : a ≠ b) (hB : ∀ u, B u = List.replicate m ⟨0,
      ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c⟩ ++ [⟨n, pairLimit η x a b u⟩])
    {A : ℝ → ConfigurationVector n 0 1 →
      (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1) [⋀^Fin n]→L[ℝ] ℝ}
    (hA : ∀ ε u, ε ≠ 0 → Tendsto (fun t => (Manifold.pullback
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1)
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun z => (interiorPoints x ε t z a, interiorPoints x ε t z b)) η (0, u) :
          (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1) [⋀^Fin n]→L[ℝ] ℝ))
        (𝓝[>] 0) (𝓝 (A ε u))) :
    sphereIntegral B ![] =
      c ^ m * ((∫ u in interiorDomain 1, A 1 u fun i => (0, edgeFrame n i)) -
        ∫ u in interiorDomain (-1), A (-1) u fun i => (0, edgeFrame n i)) := by
  obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit hη hx
  have hvalue : ∀ ε : ℝ, ε ≠ 0 → ∫ u in interiorDomain ε, markedValue α α
      (List.replicate m ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
        (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) c⟩)
        ([(a, b)].map (Prod.mk false)) (d := 0) ![] ε u =
      c ^ m * ∫ u in interiorDomain ε, A ε u fun i => (0, edgeFrame n i) := fun ε hε => by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isOpen_interiorSliceDomain ε).measurableSet fun u hu => ?_
    have hlim : edgeTerm α ε u (a, b) = A ε u :=
      tendsto_nhds_unique ((hα 0 ε u a b (hu.ne hab)).congr'
        (FieldTheoryResults.BVBFV.eventually_pullback_interiorPoints η hx ε u a b)) (hA ε u hε)
    have h1 := wedgeValue_edge (ContinuousAlternatingMap.constOfIsEmpty ℝ
      (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1) (Fin 0) (1 : ℝ))
        (edgeTerm α ε u (a, b)) ![]
    rw [wedgeValue_cons_scalar, wedgeValue_cons_scalar,
      show ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1)) ×
        ConfigurationVector n 0 1) (Fin 0) (1 : ℝ) ![] = 1 from rfl, one_mul, one_mul, one_pow]
      at h1
    show markedValue _ _ _ _ _ ε u = c ^ m * A ε u _
    rw [markedValue, List.map_replicate, ← hlim]
    exact (wedgeValue_replicate_append _ m _ _).trans (congrArg (_ * ·) (h1.trans (one_mul _)))
  refine (sphereIntegral_eq_markedFace (L := [(a, b)]) (A := List.replicate m ⟨0,
    ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) c⟩)
      hx hη (by simpa using hab) (fun u _ => ?_) ![] hα).trans ?_
  · rw [hB, collapseForms, List.map_replicate]
    rfl
  · rw [markedFace, hvalue 1 one_ne_zero, hvalue (-1) (neg_ne_zero.2 one_ne_zero), mul_sub]

/-- **The integral over the directions** from the first to the second point of constant coefficients
and the limit of a propagator. -/
theorem chartSign_mul_sphereIntegral (hη : IsSmoothOnTwoPoints P η)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hη1 : IsNormalisedAt η x) (hB : ∀ u, B u =
      List.replicate m ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c⟩ ++
        [⟨n, pairLimit η x 0 1 u⟩]) :
    chartSign P x * sphereIntegral B ![] = (-1) ^ (n + 1) * c ^ m := by
  obtain ⟨A, hA, hone⟩ := exists_edgeLimit hη hx hη1
  rw [sphereIntegral_pair hη hx zero_ne_one hB hA, mul_left_comm, hone, mul_comm]

/-- The integral over the directions from the second to the first point. -/
theorem chartSign_mul_sphereIntegral_reversed (hη : IsSmoothOnTwoPoints P η)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hη1 : IsNormalisedAt η x) (hB : ∀ u, B u =
      List.replicate m ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c⟩ ++
        [⟨n, pairLimit η x 1 0 u⟩]) :
    chartSign P x * sphereIntegral B ![] = c ^ m := by
  obtain ⟨A, hA, hone⟩ := exists_edgeLimit_reversed hη hx hη1
  rw [sphereIntegral_pair hη hx one_ne_zero hB hA, mul_left_comm, hone, mul_one]

end Supplements
