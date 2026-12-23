/-
The fibre integral of a face in the bulk.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Limit
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Orientation
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Sphere

/-!
# The fibre integral of a face in the bulk

The integral of a product of forms over the sphere of relative positions is the face of the cluster
in Stokes' formula, which is written by two slices, up to the sign of the order of the coordinates.

## Main results

* `FieldTheoryResults.BVBFV.fibreValue_eq`: **the fibre integral is the face in Stokes' formula.**
-/

open Filter Function Module MeasureTheory Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV Supplements QuantisationTheory.BVBFV

variable {n k m j r : ℕ} {P : PolarisedManifold n} {σ : Fin (j + 2) ⊕ Fin r ≃ Fin k}
  {x : Fin (r + 1) → P.M} {y : Fin m → P.N} {G : GaugeData n P.M P.N}
  {S : List (PointFactor n k m P.M P.N)}

/-- A product of forms on as many vectors of a factor of the space as it has dimensions. -/
private theorem wedgeValue_eq_det_mul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q N : ℕ} (L : List (HomForm (E × F)))
    (e : Basis (Fin q) ℝ E) (w : Fin q → E) (v : Fin N → F) :
    wedgeValue L (Fin.append (fun i => (w i, 0)) fun i => (0, v i)) =
      e.det w * wedgeValue L (Fin.append (fun i => (e i, 0)) fun i => (0, v i)) := by
  obtain ⟨β, hβ⟩ := exists_form_append (wedgeForm (N + q) L) fun i => (0, v i)
  have key : ∀ w : Fin q → E, wedgeValue L (Fin.append (fun i => (w i, 0)) fun i => (0, v i)) =
      (-1) ^ (q * N) * β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ E F) w := fun w => by
    rw [wedgeValue_append_comm]
    exact congrArg _ ((wedgeForm_apply _ _).symm.trans (hβ _).symm)
  have h : β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ E F) w =
      β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ E F) e * e.det w :=
    congrArg (fun f => f w) (AlternatingMap.eq_smul_basis_det e
      (β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ E F)).toAlternatingMap)
  rw [key, key, h]
  ring

variable {θ : (Fin k → P.M) → (Fin m → P.N) → HomForm (ConfigurationVector n k m)} {c : ℝ}
  (hθ : ∀ x y {D : ℕ} (w : Fin D → ConfigurationVector n k m),
    formValue (θ x y) w = c * wedgeValue (valueList G S x y) w)

include hθ in
/-- The limit of a multiple of the product is a form in the velocities of the relative
positions. -/
private theorem formOfValues_limit {B : List (HomForm (InteriorModel n j r m))}
    {u : RelativePositions n j}
    (hlim : ∀ {D : ℕ} (v : Fin D → RelativePositions n j)
      (w : Fin D → ConfigurationVector n (r + 1) m),
      Tendsto (fun t => wedgeValue (valueList G S (facePoints σ x t u) y) fun i =>
          faceVelocity σ (x 0) t u (v i) (straightTangent P x y (straightBase P x y) (w i)))
        (𝓝[>] 0) (𝓝 (wedgeValue B fun i => (w i, relativeTail (v i)))))
    {q N : ℕ} {w w' : Fin q → ConfigurationVector n (r + 1) m}
    (hw : ∀ i, straightTangent P x y (straightBase P x y) (w' i) = w i)
    (v : Fin N → RelativePositions n j) :
    formOfValues (fun v : Fin N → RelativePositions n j => limUnder (𝓝[>] (0 : ℝ)) fun t =>
        formValue (θ (facePoints σ x t u) y) (Fin.append
          (fun i => faceVelocity σ (x 0) t u (v i) 0)
          fun i => faceVelocity σ (x 0) t u 0 (w i))) v =
      c * (-1) ^ (N * q) * wedgeValue B
        (Fin.append (fun i => (w' i, 0)) fun i => (0, relativeTail (v i))) := by
  have h1 : ∀ v : Fin N → RelativePositions n j, limUnder (𝓝[>] (0 : ℝ)) (fun t =>
      formValue (θ (facePoints σ x t u) y) (Fin.append
        (fun i => faceVelocity σ (x 0) t u (v i) 0) fun i => faceVelocity σ (x 0) t u 0 (w i))) =
      c * (-1) ^ (N * q) * wedgeValue B
        (Fin.append (fun i => (w' i, 0)) fun i => (0, relativeTail (v i))) := fun v => by
    rw [mul_assoc, ← wedgeValue_append_comm]
    refine (((hlim (Fin.append v fun _ : Fin q => 0)
      (Fin.append (fun _ => 0) w')).const_mul c).congr fun t => ?_).limUnder_eq.trans ?_
    · rw [hθ]
      refine congrArg (c * ·) (congrArg _ (funext fun i => ?_))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp
      · simp [hw]
    · refine congrArg (c * ·) (congrArg _ (funext fun i => ?_))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  obtain ⟨β, hβ⟩ := exists_form_append (wedgeForm (q + N) B) fun i => (w' i, 0)
  let γ : RelativePositions n j [⋀^Fin N]→L[ℝ] ℝ := (c * (-1) ^ (N * q)) •
    β.compContinuousLinearMap ((ContinuousLinearMap.inr ℝ _ _).comp relativeTail)
  have hγ : ∀ v, γ v = c * (-1) ^ (N * q) * wedgeValue B
      (Fin.append (fun i => (w' i, 0)) fun i => (0, relativeTail (v i))) := fun v =>
    congrArg (c * (-1) ^ (N * q) * ·) ((hβ _).trans (wedgeForm_apply _ _))
  rw [formOfValues_eq γ fun v => (hγ v).trans (h1 v).symm]
  exact hγ v

include hθ in
/-- **The fibre integral is the face in Stokes' formula**, up to the sign of the order of the
coordinates. -/
theorem fibreValue_eq (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hS : ∀ f ∈ S, f.IsRegular) (hx : Injective x) (hy : Injective y)
    (hxi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v))
    (w : Fin ((r + 1) * (n + 1) + m * n) → ConfigurationVector n (r + 1) m) :
    (-1) ^ (n * m + 1) * (((sortingSign (interiorClusterOrder (n := n) (m := m) σ) : ℤˣ) : ℤ) : ℝ) *
        ((-1) ^ ((j * (n + 1) + n) * ((r + 1) * (n + 1) + m * n)) * fibreValue σ θ x y w) =
      c * interiorClusterFace σ P.orientation (valueList G S) x y w := by
  obtain ⟨B, hlim, hray, hden⟩ := exists_faceLimit σ hincl heta hS hx hy hxi
  choose w' hw' using fun i => surjective_straightTangent_base x y (w i)
  have hw : straightTangent P x y (straightBase P x y) ∘ w' = w := funext hw'
  -- the configuration on the face
  have hlocus : ((interiorCollapse P σ x y).1, y) ∈ interiorLocus P σ := fun i => by
    simp [interiorCollapse]
  have hz₀ : x 0 = (interiorCollapse P σ x y).1 (σ (Sum.inl 0)) := by simp [interiorCollapse]
  have hb : straightBase P x y ∈ straightInterior P
      (Fin.cons (x 0) (outerBulk P (interiorCollapse P σ x y).1 σ)) y := by
    rw [cons_outerBulk]
    exact straightBase_mem_interior hx hy hxi
  have hcol := interiorModelMap_zero_mem_straightRegion σ (x := x) (y := y)
  have hsphere := integral_sphere_eq_slices hray
    (fun u hu => formOfValues_limit hθ (hlim u hu) hw')
    (f := fun ε u => c * (-1) ^ ((j * (n + 1) + n) * ((r + 1) * (n + 1) + m * n)) *
      ((configurationBasis n (r + 1) m).det w' *
        interiorDensity σ P (interiorCollapse P σ x y).1 y G S ε (straightBase P x y, u)))
    (fun ε u hu => by rw [wedgeValue_eq_det_mul _ (configurationBasis n (r + 1) m), ← hden ε u hu])
    fun ε => ((integrableOn_interiorDensity_fibre heta hlocus hz₀ hS hb hcol ε).const_mul
      _).const_mul _
  simp only [integral_const_mul, ← mul_sub] at hsphere
  have hfib : fibreValue σ θ x y w = chartSign P (x 0) ^ (j + 1) * _ :=
    congrArg (chartSign P (x 0) ^ (j + 1) * ·) hsphere
  have hface := interiorClusterFace_straight hincl heta hlocus hz₀ hS hb hcol w'
  have hchart : Manifold.frameSign (P.orientation.toFun (x 0)) (fun a =>
      tangentCoordChange (𝓡∂ (n + 1)) (x 0) (x 0) (x 0)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) = chartSign P (x 0) :=
    congrArg _ (funext fun a => tangentCoordChange_self (mem_extChartAt_source (x 0)))
  rw [straightSign_interiorModelMap_zero hlocus hz₀, cons_outerBulk, straightBulk_straightBase,
    straightBoundary_straightBase, hw, hchart] at hface
  have hs : straightSign P x y (straightBase P x y) ≠ 0 := fun h => by
    have h1 := abs_straightSign (P := P) (x₀ := x) (y₀ := y) (straightBase P x y)
    rw [h, abs_zero] at h1
    exact zero_ne_one h1
  have hsq : ((-1) ^ ((j * (n + 1) + n) * ((r + 1) * (n + 1) + m * n)) : ℝ) *
      (-1) ^ ((j * (n + 1) + n) * ((r + 1) * (n + 1) + m * n)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine mul_left_cancel₀ hs ?_
  rw [hfib, mul_left_comm _ c, hface, pow_succ]
  linear_combination (-(straightSign P x y (straightBase P x y) * (-1) ^ (n * m) *
    (((sortingSign (interiorClusterOrder (n := n) (m := m) σ) : ℤˣ) : ℤ) : ℝ) *
    chartSign P (x 0) ^ (j + 1) * c * (configurationBasis n (r + 1) m).det w' *
    ((∫ u in interiorDomain 1, interiorDensity σ P (interiorCollapse P σ x y).1 y G S 1
        (straightBase P x y, u)) -
      ∫ u in interiorDomain (-1), interiorDensity σ P (interiorCollapse P σ x y).1 y G S (-1)
        (straightBase P x y, u)))) * hsq

end FieldTheoryResults.BVBFV
